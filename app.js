(() => {
        'use strict';

        const $ = (selector, root = document) => root.querySelector(selector);
        const fmt = new Intl.NumberFormat('id-ID');
        const clamp = (value, low, high) => Math.max(low, Math.min(high, value));

        function paintRange(input) {
          const min = Number(input.min) || 0;
          const max = Number(input.max) || 100;
          const value = Number(input.value) || 0;
          const pct = max > min ? clamp((value - min) / (max - min) * 100, 0, 100) : 0;
          input.style.setProperty('--range-pct', pct + '%');
        }

        function mulberry32(seed) {
          let a = seed >>> 0;
          return function () {
            a = (a + 0x6D2B79F5) >>> 0;
            let t = a;
            t = Math.imul(t ^ (t >>> 15), 1 | t);
            t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
            return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
          };
        }

        function makeRng(seed) {
          const next = mulberry32(seed);
          return {
            next,
            range(low, high) { return low + (high - low) * next(); },
            normal() {
              let u = 0;
              let v = 0;
              while (u === 0) u = next();
              while (v === 0) v = next();
              return Math.sqrt(-2 * Math.log(u)) * Math.cos(2 * Math.PI * v);
            },
            shuffle(list) {
              for (let i = list.length - 1; i > 0; i -= 1) {
                const j = Math.floor(next() * (i + 1));
                [list[i], list[j]] = [list[j], list[i]];
              }
              return list;
            }
          };
        }

        const CAP_CODES = [900, 1400, 1800, 2900];
        const CAP_CLASS = ['lokal', 'kolektor', 'kolektor', 'arteri'];
        let baseInstance = null;

        function buildInstance() {
          const data = window.INSTANCE_DATA;
          const hazardRadius = Number(data.hazard) || 9;
          const nodes = data.nodes.map(([x, y], id) => ({ id, x, y }));
          const raw = data.edges.map(([u, v, capCode, t0]) => ({
            u,
            v,
            t0: Number(t0),
            cap: CAP_CODES[capCode] || 900,
            cls: CAP_CLASS[capCode] || 'lokal'
          }));

          const undirected = new Map();
          for (const edge of raw) {
            if (!undirected.has(edge.u)) undirected.set(edge.u, []);
            if (!undirected.has(edge.v)) undirected.set(edge.v, []);
            undirected.get(edge.u).push(edge.v);
            undirected.get(edge.v).push(edge.u);
          }

          const seen = new Set();
          let bestSet = new Set();
          let bestSize = 0;
          for (const node of nodes) {
            if (seen.has(node.id)) continue;
            const stack = [node.id];
            const part = [];
            seen.add(node.id);
            while (stack.length) {
              const current = stack.pop();
              part.push(current);
              for (const neighbor of undirected.get(current) || []) {
                if (!seen.has(neighbor)) {
                  seen.add(neighbor);
                  stack.push(neighbor);
                }
              }
            }
            if (part.length > bestSize) {
              bestSize = part.length;
              bestSet = new Set(part);
            }
          }

          const edges = raw.filter(edge => bestSet.has(edge.u) && bestSet.has(edge.v));
          const edgeMap = new Map();
          const revAdj = new Map();

          for (const edge of edges) {
            const forward = { u: edge.u, v: edge.v, t0: edge.t0, cap: edge.cap, cls: edge.cls };
            edgeMap.set(forward.u + '>' + forward.v, forward);
            if (!revAdj.has(forward.v)) revAdj.set(forward.v, []);
            revAdj.get(forward.v).push({ from: forward.u, w: forward.t0 });
          }

          const radius = id => Math.hypot(nodes[id].x, nodes[id].y);
          const dusun = data.dusun.map(([, label, node, pop, veh], index) => ({
            id: index,
            node,
            name: 'D' + String(index + 1).padStart(2, '0'),
            label,
            pop: Number(pop),
            veh: Number(veh),
            dist: radius(node)
          }));
          const shelters = data.shelters.map(([id, label, node, cap, jenis], index) => ({
            id: index,
            node,
            name: id,
            label,
            cap: Number(cap),
            jenis
          }));
          const totalPop = dusun.reduce((sum, d) => sum + d.pop, 0);
          const nodeCount = nodes.length;

          const paths = shelters.map(shelter => {
            const dist = new Array(nodeCount).fill(Infinity);
            const next = new Array(nodeCount).fill(-1);
            const done = new Array(nodeCount).fill(false);
            dist[shelter.node] = 0;

            for (let step = 0; step < nodeCount; step += 1) {
              let current = -1;
              let best = Infinity;
              for (let i = 0; i < nodeCount; i += 1) {
                if (!done[i] && dist[i] < best) {
                  best = dist[i];
                  current = i;
                }
              }
              if (current < 0) break;
              done[current] = true;
              const incoming = revAdj.get(current);
              if (!incoming) continue;
              for (const entry of incoming) {
                if (dist[entry.from] > dist[current] + entry.w) {
                  dist[entry.from] = dist[current] + entry.w;
                  next[entry.from] = current;
                }
              }
            }
            return { dist, next };
          });

          const routeCache = new Map();
          function route(dusunIndex, shelterIndex) {
            const cacheKey = dusunIndex + ':' + shelterIndex;
            if (routeCache.has(cacheKey)) return routeCache.get(cacheKey);

            const start = dusun[dusunIndex].node;
            const goal = shelters[shelterIndex].node;
            const next = paths[shelterIndex].next;

            if (!Number.isFinite(paths[shelterIndex].dist[start])) {
              routeCache.set(cacheKey, null);
              return null;
            }
            if (start === goal) {
              const same = { nodes: [start], edges: [], exitIdx: -1, t0: 0 };
              routeCache.set(cacheKey, same);
              return same;
            }

            const path = [start];
            let current = start;
            let guard = 0;
            while (current !== goal && guard < nodeCount + 5) {
              const following = next[current];
              if (following < 0) {
                routeCache.set(cacheKey, null);
                return null;
              }
              path.push(following);
              current = following;
              guard += 1;
            }
            if (current !== goal) {
              routeCache.set(cacheKey, null);
              return null;
            }

            const routeEdges = [];
            let exitIdx = -1;
            for (let k = 0; k < path.length - 1; k += 1) {
              const edge = edgeMap.get(path[k] + '>' + path[k + 1]);
              if (!edge) {
                routeCache.set(cacheKey, null);
                return null;
              }
              routeEdges.push(edge);
              if (radius(path[k]) <= hazardRadius) exitIdx = k;
            }

            const result = {
              nodes: path,
              edges: routeEdges,
              exitIdx,
              t0: routeEdges.reduce((sum, edge) => sum + edge.t0, 0)
            };
            routeCache.set(cacheKey, result);
            return result;
          }

          const xs = nodes.map(node => node.x);
          const ys = nodes.map(node => node.y);

          return {
            name: data.name,
            nodes,
            dusun,
            shelters,
            edges,
            edgeMap,
            paths,
            route,
            areas: data.areas || [],
            totalPop,
            hazardRadius,
            bounds: {
              x0: Math.min(...xs) - 0.7,
              x1: Math.max(...xs) + 0.7,
              y0: Math.min(...ys) - 0.7,
              y1: 1.6
            }
          };
        }

        function getInstance() {
          if (!baseInstance) baseInstance = buildInstance();
          return baseInstance;
        }


        function decode(instance, params) {
          const orderRng = makeRng(params.seed ^ 0x9E3779B9);
          const order = instance.dusun.map(d => d.id);

          if (params.strategy === 'nearest') {
            order.sort((a, b) => instance.dusun[a].dist - instance.dusun[b].dist || a - b);
          } else if (params.strategy === 'farthest') {
            order.sort((a, b) => instance.dusun[b].dist - instance.dusun[a].dist || a - b);
          } else {
            orderRng.shuffle(order);
          }

          const remaining = instance.shelters.map(s => s.cap);
          const units = [];
          let wave = 1;
          let waveVehicles = 0;

          for (const dusunIndex of order) {
            const origin = instance.dusun[dusunIndex];
            let thisWave = 1;

            if (params.mode === 'wave') {
              if (waveVehicles > 0 && waveVehicles + origin.veh > params.q) {
                wave += 1;
                waveVehicles = 0;
              }
              waveVehicles += origin.veh;
              thisWave = wave;
            }

            const depart = params.mode === 'wave' ? (thisWave - 1) * params.tau : 0;
            const shelterOrder = instance.shelters
              .map(s => s.id)
              .sort((a, b) => {
                const da = instance.paths[a].dist[origin.node];
                const db = instance.paths[b].dist[origin.node];
                return (Number.isFinite(da) ? da : 1e12) - (Number.isFinite(db) ? db : 1e12) || a - b;
              });

            let left = origin.pop;
            for (const shelterIndex of shelterOrder) {
              if (left <= 0) break;
              if (remaining[shelterIndex] <= 0) continue;
              const path = instance.route(dusunIndex, shelterIndex);
              if (!path) continue;
              const take = Math.min(left, remaining[shelterIndex]);
              if (take <= 0) continue;

              remaining[shelterIndex] -= take;
              left -= take;
              units.push({
                i: dusunIndex,
                s: shelterIndex,
                pop: take,
                veh: origin.veh * take / origin.pop,
                depart,
                wave: thisWave,
                route: path,
                dusunName: origin.label,
                shelterName: instance.shelters[shelterIndex].label
              });
            }

            if (left > 1e-6) {
              throw new Error('Kapasitas TES/TEA tidak cukup untuk ' + origin.name + '.');
            }
          }

          return units;
        }

        function simulate(units) {
          const order = units.map((_, index) => index)
            .sort((a, b) => units[a].depart - units[b].depart || a - b);

          function traverse(unitIndex, records) {
            const unit = units[unitIndex];
            let rate = Math.min(1200, unit.veh * 60);
            let platoonMinutes = Math.max(0.001, unit.veh / Math.max(rate, 1e-6) * 60);
            let head = unit.depart;
            const segments = [];
            let exitTime = null;

            for (let edgeIndex = 0; edgeIndex < unit.route.edges.length; edgeIndex += 1) {
              const edge = unit.route.edges[edgeIndex];
              const key = edge.u + '>' + edge.v;
              const start = head;
              const end = head + platoonMinutes;
              const rateIn = rate;
              let volume = rate;

              const shared = records.get(key);
              if (shared) {
                for (const record of shared) {
                  if (record.key === unitIndex) continue;
                  const overlap = Math.min(end, record.b) - Math.max(start, record.a);
                  if (overlap > 0) volume += record.rate * overlap / platoonMinutes;
                }
              }

              const rho = volume / edge.cap;
              const travel = edge.t0 * (1 + 0.15 * Math.pow(Math.min(rho, 2), 4));
              const outRate = rho > 1 ? Math.min(rateIn, edge.cap * rateIn / Math.max(volume, 1e-9)) : rateIn;

              segments.push({
                edge,
                entry: start,
                exit: start + travel,
                winEnd: end,
                rho,
                rate: rateIn
              });

              head = start + travel;
              platoonMinutes = unit.veh / Math.max(outRate, 1e-6) * 60;
              rate = outRate;

              if (edgeIndex === unit.route.exitIdx) exitTime = head;
            }

            if (exitTime === null) exitTime = unit.depart;
            return { segments, arrive: head, exitTime };
          }

          let records = new Map();
          let results = new Map();

          for (const unitIndex of order) {
            const result = traverse(unitIndex, records);
            results.set(unitIndex, result);
            for (const segment of result.segments) {
              const key = segment.edge.u + '>' + segment.edge.v;
              let list = records.get(key);
              if (!list) {
                list = [];
                records.set(key, list);
              }
              list.push({ key: unitIndex, a: segment.entry, b: segment.winEnd, rate: segment.rate });
            }
          }

          for (let pass = 0; pass < 1; pass += 1) {
            const nextRecords = new Map();
            const nextResults = new Map();

            for (const unitIndex of order) {
              const result = traverse(unitIndex, records);
              nextResults.set(unitIndex, result);
              for (const segment of result.segments) {
                const key = segment.edge.u + '>' + segment.edge.v;
                let list = nextRecords.get(key);
                if (!list) {
                  list = [];
                  nextRecords.set(key, list);
                }
                list.push({ key: unitIndex, a: segment.entry, b: segment.winEnd, rate: segment.rate });
              }
            }

            records = nextRecords;
            results = nextResults;
          }

          let duration = 0;
          let peakRho = 0;
          const edgeRho = new Map();
          const saturated = new Set();
          let saturatedMinutes = 0;

          units.forEach((unit, index) => {
            const result = results.get(index);
            unit.segments = result.segments;
            unit.arrive = result.arrive;
            unit.exitTime = result.exitTime;
            duration = Math.max(duration, result.arrive);
            for (const segment of result.segments) {
              const key = segment.edge.u + '>' + segment.edge.v;
              edgeRho.set(key, Math.max(edgeRho.get(key) || 0, segment.rho));
              peakRho = Math.max(peakRho, segment.rho);
              if (segment.rho > 1) {
                saturated.add(key);
                saturatedMinutes += segment.exit - segment.entry;
              }
            }
          });

          return {
            duration,
            peakRho,
            edgeRho,
            saturatedEdges: saturated.size,
            saturatedMinutes
          };
        }

        function groupWaves(units) {
          const map = new Map();
          for (const unit of units) {
            let wave = map.get(unit.wave);
            if (!wave) {
              wave = {
                wave: unit.wave,
                depart: unit.depart,
                dusun: new Set(),
                pop: 0,
                veh: 0,
                shelters: new Set()
              };
              map.set(unit.wave, wave);
            }
            wave.dusun.add(unit.i);
            wave.pop += unit.pop;
            wave.veh += unit.veh;
            wave.shelters.add(unit.s);
          }
          return Array.from(map.values()).sort((a, b) => a.wave - b.wave);
        }

        function buildSeries(units, duration, totalPop) {
          const count = 100;
          const points = [];
          for (let i = 0; i <= count; i += 1) {
            const time = duration * i / count;
            let evacuated = 0;
            for (const unit of units) {
              if (time >= unit.exitTime) evacuated += unit.pop;
            }
            points.push({ time, evacuated: Math.min(totalPop, evacuated) });
          }
          return points;
        }

        const state = {
          seed: 20261129,
          plan: null,
          time: 0,
          playing: false,
          speed: 10,
          lastFrame: 0,
          lastUi: 0,
          needsRender: true,
          lastHit: null
        };

        const tokens = {};
        const waveColors = [];

        function readTokens() {
          const style = getComputedStyle(document.documentElement);
          const names = ['paper', 'surface', 'ink', 'ink-strong', 'muted', 'line', 'line-strong',
            'accent', 'green', 'blue', 'blue-dark', 'danger', 'active-row', 'shadow',
            'road-lokal', 'road-kolektor', 'road-arteri'];
          for (const name of names) {
            tokens[name] = style.getPropertyValue('--' + name).trim();
          }
          waveColors.length = 0;
          for (let i = 1; i <= 7; i += 1) {
            waveColors.push(style.getPropertyValue('--w' + i).trim());
          }
        }

        const mapCanvas = $('#map');
        const chartCanvas = $('#chart');
        const mapWrap = $('#mapWrap');
        const tooltip = $('#tooltip');
        const playBtn = $('#playBtn');
        const seek = $('#seek');
        const qInput = $('#q');
        const tauInput = $('#tau');
        const speedInput = $('#speed');
        const orderSelect = $('#order');
        const showRoutes = $('#showRoutes');
        const errorBox = $('#error');
        const mapStatus = $('#mapStatus');
        const mapClock = $('#mapClock');
        const chartNote = $('#chartNote');
        let mode = 'wave';
        let view = null;

        function setStatus(text, tone) {
          mapStatus.textContent = text;
          mapStatus.dataset.tone = tone || 'idle';
        }

        function showError(message) {
          errorBox.textContent = message;
          errorBox.hidden = false;
          setStatus('Skenario gagal', 'err');
        }

        function hideError() {
          errorBox.hidden = true;
          errorBox.textContent = '';
        }

        function readParams() {
          return {
            seed: state.seed,
            mode,
            q: Number(qInput.value),
            tau: Number(tauInput.value),
            strategy: orderSelect.value
          };
        }

        function makePlan() {
          const params = readParams();
          const instance = getInstance();
          const units = decode(instance, params);
          const summary = simulate(units);
          const waves = groupWaves(units);
          const series = buildSeries(units, summary.duration, instance.totalPop);
          const assignedByShelter = new Map();
          const unitsByDusun = new Map();

          for (const unit of units) {
            assignedByShelter.set(unit.s, (assignedByShelter.get(unit.s) || 0) + unit.pop);
            if (!unitsByDusun.has(unit.i)) unitsByDusun.set(unit.i, []);
            unitsByDusun.get(unit.i).push(unit);
          }

          return {
            params,
            instance,
            units,
            summary,
            waves,
            series,
            assignedByShelter,
            unitsByDusun
          };
        }

        function recompute() {
          state.playing = false;
          state.time = 0;
          state.lastHit = null;
          tooltip.hidden = true;
          setStatus('Menyusun rencana', 'idle');
          errorBox.hidden = true;

          requestAnimationFrame(() => {
            try {
              const plan = makePlan();
              state.plan = plan;
              hideError();
              seek.disabled = false;
              syncTimeline();
              buildShelters();
              buildTable();
              buildLegend();
              updateUi(true);
              updatePlayLabel();
              setStatus('Siap dijalankan', 'idle');
              state.needsRender = true;
            } catch (error) {
              state.plan = null;
              seek.disabled = true;
              updatePlayLabel();
              showError(error instanceof Error ? error.message : 'Rencana gagal disusun.');
              clearPanels();
              state.needsRender = true;
            }
          });
        }

        function clearPanels() {
          $('#waveBody').replaceChildren();
          $('#waveFoot').replaceChildren();
          $('#shelterList').replaceChildren();
          $('#waveCount').textContent = '0 gelombang';
          $('#shelterMeta').textContent = '0 terpakai';
          $('#statOut').textContent = '0';
          $('#statIn').textContent = '0';
          $('#statArrive').textContent = '0';
          $('#statTime').textContent = '0';
          $('#statRho').textContent = '0,00';
          $('#statSat').textContent = '0';
          $('#statPop').textContent = '0';
          $('#timeNow').textContent = 'Menit 0';
          $('#timeEnd').textContent = '0 menit';
          mapClock.textContent = 'Menit 0';
        }

        function syncTimeline() {
          if (!state.plan) return;
          const duration = state.plan.summary.duration;
          seek.max = String(Math.max(0, duration));
          seek.value = '0';
          paintRange(seek);
          $('#timeNow').textContent = 'Menit 0';
          $('#timeEnd').textContent = fmt.format(Math.round(duration)) + ' menit';
        }

        function buildLegend() {
          if (!state.plan) return;
          const count = state.plan.waves.length;
          const chip = $('#waveChip');
          const colors = [];
          for (let i = 0; i < count; i += 1) {
            colors.push(waveColor(i + 1, count));
          }
          chip.style.background = colors.length
            ? 'linear-gradient(90deg,' + colors.join(',') + ')'
            : tokens.line;
          $('#waveLegendText').textContent = mode === 'all'
            ? 'Satu keberangkatan'
            : (count > 1 ? 'Gelombang 1 sampai ' + count : 'Satu gelombang');
        }

        function buildShelters() {
          if (!state.plan) return;
          const list = $('#shelterList');
          list.replaceChildren();
          const used = state.plan.instance.shelters
            .map(shelter => ({
              shelter,
              assigned: state.plan.assignedByShelter.get(shelter.id) || 0
            }))
            .filter(item => item.assigned > 0)
            .sort((a, b) => b.assigned - a.assigned);

          $('#shelterMeta').textContent = used.length > 6
            ? used.length + ' terpakai, 6 teratas'
            : used.length + ' terpakai';
          const shown = used.slice(0, 6);

          for (const item of shown) {
            const shelter = item.shelter;
            const assigned = item.assigned;
            const row = document.createElement('li');
            row.className = 'shelter-row';
            row.dataset.shelter = String(shelter.id);

            const name = document.createElement('span');
            name.className = 'shelter-name';
            name.textContent = shelter.label;
            name.title = shelter.label;

            const figure = document.createElement('span');
            figure.className = 'shelter-figure';
            figure.textContent = '0 / ' + fmt.format(shelter.cap);

            const bar = document.createElement('span');
            bar.className = 'shelter-bar';
            const fill = document.createElement('span');
            fill.className = 'shelter-fill';
            bar.appendChild(fill);

            const note = document.createElement('span');
            note.className = 'shelter-note';
            note.textContent = shelter.name + ', ditempatkan ' + fmt.format(Math.round(assigned)) + ' jiwa';

            row.append(name, figure, bar, note);
            list.appendChild(row);
          }

          if (!shown.length) {
            const empty = document.createElement('li');
            empty.className = 'shelter-note';
            empty.textContent = 'Belum ada TES/TEA yang menerima rombongan.';
            list.appendChild(empty);
          }
        }

        function buildTable() {
          if (!state.plan) return;
          const body = $('#waveBody');
          const foot = $('#waveFoot');
          body.replaceChildren();
          foot.replaceChildren();

          let totalPop = 0;
          let totalVeh = 0;
          let totalDusun = new Set();

          for (const wave of state.plan.waves) {
            totalPop += wave.pop;
            totalVeh += wave.veh;
            for (const dusun of wave.dusun) totalDusun.add(dusun);

            const row = document.createElement('tr');
            row.dataset.wave = String(wave.wave);
            const cells = [
              mode === 'all' ? 'Serentak' : 'Gelombang ' + wave.wave,
              'Menit ' + fmt.format(Math.round(wave.depart)),
              fmt.format(wave.dusun.size),
              fmt.format(Math.round(wave.pop)),
              fmt.format(Math.round(wave.veh)),
              wave.shelters.size + ' TES/TEA'
            ];
            for (const value of cells) {
              const cell = document.createElement('td');
              cell.textContent = value;
              row.appendChild(cell);
            }
            body.appendChild(row);
          }

          const totalRow = document.createElement('tr');
          const totalCells = [
            'Total',
            '',
            fmt.format(totalDusun.size),
            fmt.format(Math.round(totalPop)),
            fmt.format(Math.round(totalVeh)),
            ''
          ];
          for (const value of totalCells) {
            const cell = document.createElement('td');
            cell.textContent = value;
            totalRow.appendChild(cell);
          }
          foot.appendChild(totalRow);

          $('#tableMeta').textContent = state.plan.waves.length + ' baris';
        }

        function updateWaveHighlight() {
          if (!state.plan) return;
          let current = null;
          for (const wave of state.plan.waves) {
            if (state.time >= wave.depart) current = wave.wave;
          }
          const rows = $('#waveBody').children;
          for (const row of rows) {
            row.dataset.active = String(Number(row.dataset.wave) === current);
          }
        }

        function updateUi() {
          if (!state.plan) return;
          const plan = state.plan;
          const total = plan.instance.totalPop;
          let evacuated = 0;
          let arrived = 0;
          const perShelter = new Map();

          for (const unit of plan.units) {
            if (state.time >= unit.exitTime) evacuated += unit.pop;
            if (state.time >= unit.arrive) {
              arrived += unit.pop;
              perShelter.set(unit.s, (perShelter.get(unit.s) || 0) + unit.pop);
            }
          }

          $('#statOut').textContent = fmt.format(Math.round(evacuated));
          $('#statOutSub').textContent = 'dari ' + fmt.format(total) + ' jiwa';
          $('#statIn').textContent = fmt.format(Math.round(total - evacuated));
          $('#statArrive').textContent = fmt.format(Math.round(arrived));
          $('#statTime').textContent = fmt.format(Math.round(state.time));
          $('#statTimeSub').textContent = 'dari ' + fmt.format(Math.round(plan.summary.duration)) + ' menit';
          $('#statRho').textContent = plan.summary.peakRho.toFixed(2).replace('.', ',');
          $('#statSat').textContent = fmt.format(plan.summary.saturatedEdges);
          $('#statPop').textContent = fmt.format(total);
          $('#waveCount').textContent = mode === 'all'
            ? 'Serentak'
            : plan.waves.length + ' gelombang';
          $('#timeNow').textContent = 'Menit ' + fmt.format(Math.round(state.time));
          mapClock.textContent = 'Menit ' + fmt.format(Math.round(state.time));
          chartNote.textContent = 'Kumulatif sampai menit ' + fmt.format(Math.round(state.time)) + '.';

          seek.value = String(clamp(state.time, 0, plan.summary.duration));
          paintRange(seek);

          for (const shelter of plan.instance.shelters) {
            const row = document.querySelector('[data-shelter="' + shelter.id + '"]');
            if (!row) continue;
            const current = perShelter.get(shelter.id) || 0;
            const ratio = clamp(current / shelter.cap, 0, 1);
            const fill = row.querySelector('.shelter-fill');
            if (fill) fill.style.transform = 'scaleX(' + ratio + ')';
            const figure = row.querySelector('.shelter-figure');
            if (figure) figure.textContent = fmt.format(Math.round(current)) + ' / ' + fmt.format(shelter.cap);
          }

          updateWaveHighlight();
        }

        function waveColor(wave, count) {
          if (count <= 1) return waveColors[3];
          const index = Math.round((wave - 1) / (count - 1) * (waveColors.length - 1));
          return waveColors[clamp(index, 0, waveColors.length - 1)];
        }

        function fitCanvas(canvas) {
          const rect = canvas.getBoundingClientRect();
          const dpr = Math.min(2, window.devicePixelRatio || 1);
          const width = Math.max(1, Math.round(rect.width * dpr));
          const height = Math.max(1, Math.round(rect.height * dpr));
          if (canvas.width !== width || canvas.height !== height) {
            canvas.width = width;
            canvas.height = height;
          }
          const context = canvas.getContext('2d');
          context.setTransform(dpr, 0, 0, dpr, 0, 0);
          return { context, width: rect.width, height: rect.height };
        }

        function drawMap() {
          const { context, width, height } = fitCanvas(mapCanvas);
          context.clearRect(0, 0, width, height);
          context.fillStyle = tokens.surface;
          context.fillRect(0, 0, width, height);

          if (!state.plan) {
            context.fillStyle = tokens.muted;
            context.font = '13px ' + getComputedStyle(document.body).fontFamily;
            context.textAlign = 'center';
            context.fillText('Skenario belum tersedia.', width / 2, height / 2);
            return;
          }

          const plan = state.plan;
          const instance = plan.instance;
          const bounds = instance.bounds;
          const padding = 28;
          const scale = Math.min(
            (width - padding * 2) / (bounds.x1 - bounds.x0),
            (height - padding * 2) / (bounds.y1 - bounds.y0)
          );
          const originX = (width - (bounds.x1 - bounds.x0) * scale) / 2 - bounds.x0 * scale;
          const originY = (height - (bounds.y1 - bounds.y0) * scale) / 2 + bounds.y1 * scale;
          const sx = x => originX + x * scale;
          const sy = y => originY - y * scale;
          view = { scale, sx, sy };

          const craterX = sx(0);
          const craterY = sy(0);

          context.save();
          context.beginPath();
          context.arc(craterX, craterY, instance.hazardRadius * scale, 0, Math.PI * 2);
          context.globalAlpha = 0.065;
          context.fillStyle = tokens.accent;
          context.fill();
          context.globalAlpha = 1;
          context.setLineDash([5, 5]);
          context.lineWidth = 1.2;
          context.strokeStyle = tokens.accent;
          context.stroke();
          context.setLineDash([]);
          context.restore();

          const roadWidth = { lokal: 1.1, kolektor: 1.7, arteri: 2.8 };
          const roadColor = {
            lokal: tokens['road-lokal'],
            kolektor: tokens['road-kolektor'],
            arteri: tokens['road-arteri']
          };

          context.lineCap = 'round';
          context.lineJoin = 'round';

          const drawnRoads = new Set();

          for (const edge of instance.edges) {
            const pair = edge.u < edge.v ? edge.u + '>' + edge.v : edge.v + '>' + edge.u;
            if (drawnRoads.has(pair)) continue;
            drawnRoads.add(pair);
            const A = instance.nodes[edge.u];
            const B = instance.nodes[edge.v];
            context.beginPath();
            context.moveTo(sx(A.x), sy(A.y));
            context.lineTo(sx(B.x), sy(B.y));
            context.strokeStyle = roadColor[edge.cls] || tokens.line;
            context.lineWidth = roadWidth[edge.cls] || 1;
            context.stroke();
          }

          context.globalAlpha = 0.85;
          const drawnCongestion = new Set();
          for (const edge of instance.edges) {
            const pair = edge.u < edge.v ? edge.u + '>' + edge.v : edge.v + '>' + edge.u;
            if (drawnCongestion.has(pair)) continue;
            drawnCongestion.add(pair);
            const forward = plan.summary.edgeRho.get(edge.u + '>' + edge.v) || 0;
            const backward = plan.summary.edgeRho.get(edge.v + '>' + edge.u) || 0;
            const rho = Math.max(forward, backward);
            if (rho <= 1.02) continue;
            const A = instance.nodes[edge.u];
            const B = instance.nodes[edge.v];
            context.beginPath();
            context.moveTo(sx(A.x), sy(A.y));
            context.lineTo(sx(B.x), sy(B.y));
            context.globalAlpha = 0.12 + Math.min(0.34, (rho - 1) * 0.28);
            context.strokeStyle = tokens.accent;
            context.lineWidth = (roadWidth[edge.cls] || 1) + 1.6;
            context.stroke();
          }
          context.globalAlpha = 1;

          if (scale >= 20 && instance.areas.length) {
            context.font = '10px ' + getComputedStyle(document.body).fontFamily;
            context.textAlign = 'center';
            context.textBaseline = 'middle';
            for (const [name, x, y] of instance.areas) {
              if (Math.hypot(x, y) < 14.5) continue;
              context.lineWidth = 3;
              context.strokeStyle = tokens.surface;
              context.strokeText(name, sx(x), sy(y));
              context.globalAlpha = 0.7;
              context.fillStyle = tokens.muted;
              context.fillText(name, sx(x), sy(y));
            }
            context.globalAlpha = 1;
          }

          if (showRoutes.checked) {
            const count = plan.waves.length;
            for (const unit of plan.units) {
              const color = waveColor(unit.wave, count);
              const path = unit.route.nodes;
              if (path.length < 2) continue;
              context.beginPath();
              const first = instance.nodes[path[0]];
              context.moveTo(sx(first.x), sy(first.y));
              for (let i = 1; i < path.length; i += 1) {
                const node = instance.nodes[path[i]];
                context.lineTo(sx(node.x), sy(node.y));
              }
              context.globalAlpha = 0.26;
              context.strokeStyle = color;
              context.lineWidth = 1.4;
              context.stroke();
            }
            context.globalAlpha = 1;
          }

          drawDusun(context, instance, plan, sx, sy);
          drawShelters(context, instance, plan, sx, sy);
          drawUnits(context, instance, plan, sx, sy);

          context.beginPath();
          context.moveTo(craterX, craterY - 7);
          context.lineTo(craterX - 7, craterY + 4);
          context.lineTo(craterX + 7, craterY + 4);
          context.closePath();
          context.fillStyle = tokens.accent;
          context.fill();
          context.lineWidth = 1.5;
          context.strokeStyle = tokens.surface;
          context.stroke();
          context.fillStyle = tokens.muted;
          context.font = '9px ' + getComputedStyle(document.body).fontFamily;
          context.textAlign = 'center';
          context.fillText('Puncak', craterX, craterY + 17);

          const barLength = 5 * scale;
          if (barLength > 24) {
            const x = 16;
            const y = height - 18;
            context.strokeStyle = tokens.muted;
            context.lineWidth = 1;
            context.beginPath();
            context.moveTo(x, y);
            context.lineTo(x + barLength, y);
            context.moveTo(x, y - 3);
            context.lineTo(x, y + 3);
            context.moveTo(x + barLength, y - 3);
            context.lineTo(x + barLength, y + 3);
            context.stroke();
            context.fillStyle = tokens.muted;
            context.font = '9px ' + getComputedStyle(document.body).fontFamily;
            context.textAlign = 'left';
            context.fillText('5 km', x, y - 6);
          }
        }

        function drawDusun(context, instance, plan, sx, sy) {
          for (const dusun of instance.dusun) {
            const node = instance.nodes[dusun.node];
            const x = sx(node.x);
            const y = sy(node.y);
            const units = plan.unitsByDusun.get(dusun.id) || [];
            const started = units.length > 0 && state.time >= Math.min(...units.map(unit => unit.depart));
            const cleared = units.length > 0 && units.every(unit => state.time >= unit.exitTime);
            const color = cleared ? tokens.green : (started ? waveColor(units[0].wave, plan.waves.length) : tokens.ink);

            context.beginPath();
            context.arc(x, y, 4, 0, Math.PI * 2);
            context.fillStyle = color;
            context.fill();
            context.lineWidth = 1.4;
            context.strokeStyle = tokens.surface;
            context.stroke();
          }
        }

        function drawShelters(context, instance, plan, sx, sy) {
          const arrived = new Map();
          for (const unit of plan.units) {
            if (state.time >= unit.arrive) {
              arrived.set(unit.s, (arrived.get(unit.s) || 0) + unit.pop);
            }
          }

          for (const shelter of instance.shelters) {
            const node = instance.nodes[shelter.node];
            const x = sx(node.x);
            const y = sy(node.y);
            const assigned = plan.assignedByShelter.get(shelter.id) || 0;
            const ratio = clamp((arrived.get(shelter.id) || 0) / shelter.cap, 0, 1);

            context.fillStyle = tokens.green;
            context.fillRect(x - 3.5, y - 3.5, 7, 7);
            context.lineWidth = 1.2;
            context.strokeStyle = tokens.surface;
            context.strokeRect(x - 3.5, y - 3.5, 7, 7);

            if (assigned > 0) {
              context.fillStyle = tokens.line;
              context.fillRect(x - 5, y + 6, 11, 2.5);
              context.fillStyle = tokens.green;
              context.fillRect(x - 5, y + 6, 11 * ratio, 2.5);
            }
          }
        }

        function drawUnits(context, instance, plan, sx, sy) {
          const count = plan.waves.length;

          for (let index = 0; index < plan.units.length; index += 1) {
            const unit = plan.units[index];
            if (state.time >= unit.arrive) continue;

            let x;
            let y;
            const segments = unit.segments;
            if (!segments.length) continue;

            if (state.time <= segments[0].entry) {
              const node = instance.nodes[unit.route.nodes[0]];
              const angle = index * 2.399963;
              x = sx(node.x) + Math.cos(angle) * 3;
              y = sy(node.y) + Math.sin(angle) * 3;
            } else {
              let placed = false;
              for (const segment of segments) {
                if (state.time <= segment.exit) {
                  const fraction = clamp((state.time - segment.entry) / Math.max(segment.exit - segment.entry, 1e-6), 0, 1);
                  const A = instance.nodes[segment.edge.u];
                  const B = instance.nodes[segment.edge.v];
                  x = sx(A.x) + (sx(B.x) - sx(A.x)) * fraction;
                  y = sy(A.y) + (sy(B.y) - sy(A.y)) * fraction;
                  placed = true;
                  break;
                }
              }
              if (!placed) {
                const node = instance.nodes[unit.route.nodes[unit.route.nodes.length - 1]];
                x = sx(node.x);
                y = sy(node.y);
              }
            }

            context.beginPath();
            context.arc(x, y, 3.1, 0, Math.PI * 2);
            context.fillStyle = waveColor(unit.wave, count);
            context.fill();
            context.lineWidth = 1.3;
            context.strokeStyle = tokens.surface;
            context.stroke();
          }
        }

        function drawChart() {
          const { context, width, height } = fitCanvas(chartCanvas);
          context.clearRect(0, 0, width, height);
          context.fillStyle = tokens.surface;
          context.fillRect(0, 0, width, height);

          if (!state.plan) return;

          const series = state.plan.series;
          const total = state.plan.instance.totalPop;
          const left = 4;
          const right = 4;
          const top = 8;
          const bottom = 18;
          const plotWidth = Math.max(1, width - left - right);
          const plotHeight = Math.max(1, height - top - bottom);
          const duration = Math.max(state.plan.summary.duration, 1e-6);
          const x = time => left + time / duration * plotWidth;
          const y = value => top + plotHeight - value / Math.max(total, 1) * plotHeight;

          context.beginPath();
          context.moveTo(x(0), y(0));
          for (const point of series) context.lineTo(x(point.time), y(point.evacuated));
          context.lineTo(x(duration), y(0));
          context.closePath();
          context.globalAlpha = 0.12;
          context.fillStyle = tokens.blue;
          context.fill();
          context.globalAlpha = 1;

          context.beginPath();
          context.moveTo(x(series[0].time), y(series[0].evacuated));
          for (const point of series) context.lineTo(x(point.time), y(point.evacuated));
          context.strokeStyle = tokens.blue;
          context.lineWidth = 1.6;
          context.stroke();

          context.beginPath();
          context.moveTo(x(state.time), top);
          context.lineTo(x(state.time), top + plotHeight);
          context.setLineDash([3, 3]);
          context.strokeStyle = tokens.accent;
          context.lineWidth = 1;
          context.stroke();
          context.setLineDash([]);

          context.beginPath();
          context.moveTo(left, top + plotHeight);
          context.lineTo(left + plotWidth, top + plotHeight);
          context.strokeStyle = tokens.line;
          context.lineWidth = 1;
          context.stroke();

          context.fillStyle = tokens.muted;
          context.font = '10px ' + getComputedStyle(document.body).fontFamily;
          context.textAlign = 'left';
          context.textBaseline = 'alphabetic';
          context.fillText('0', left, height - 4);
          context.textAlign = 'right';
          context.fillText(fmt.format(Math.round(duration)) + ' menit', width - right, height - 4);
        }

        function render() {
          drawMap();
          drawChart();
        }

        function frame(timestamp) {
          if (!state.lastFrame) state.lastFrame = timestamp;
          const delta = Math.min(0.1, (timestamp - state.lastFrame) / 1000);
          state.lastFrame = timestamp;

          if (state.playing && state.plan) {
            state.time += delta * state.speed;
            if (state.time >= state.plan.summary.duration) {
              state.time = state.plan.summary.duration;
              state.playing = false;
              setStatus('Selesai', 'done');
              updatePlayLabel();
            }
            state.needsRender = true;
          }

          if (state.needsRender) {
            render();
            state.needsRender = false;
          }

          if (timestamp - state.lastUi > 110) {
            updateUi(false);
            state.lastUi = timestamp;
          }

          requestAnimationFrame(frame);
        }

        function updatePlayLabel() {
          if (!state.plan) {
            playBtn.textContent = 'Menjalankan...';
            playBtn.disabled = true;
            return;
          }
          playBtn.disabled = false;
          if (state.playing) {
            playBtn.textContent = 'Jeda';
          } else if (state.time >= state.plan.summary.duration - 0.01) {
            playBtn.textContent = 'Putar ulang';
          } else if (state.time > 0) {
            playBtn.textContent = 'Lanjutkan';
          } else {
            playBtn.textContent = 'Jalankan simulasi';
          }
        }

        function togglePlay() {
          if (!state.plan) return;
          if (state.playing) {
            state.playing = false;
            setStatus('Dijeda', 'idle');
          } else {
            if (state.time >= state.plan.summary.duration - 0.01) state.time = 0;
            state.playing = true;
            setStatus('Berjalan', 'run');
          }
          updatePlayLabel();
          state.needsRender = true;
          updateUi(true);
        }

        function resetTime() {
          if (!state.plan) return;
          state.playing = false;
          state.time = 0;
          setStatus('Siap dijalankan', 'idle');
          updatePlayLabel();
          updateUi(true);
          state.needsRender = true;
        }

        function setMode(nextMode) {
          mode = nextMode;
          for (const button of document.querySelectorAll('.seg')) {
            button.setAttribute('aria-pressed', String(button.dataset.mode === mode));
          }
          const serentak = mode === 'all';
          qInput.disabled = serentak;
          tauInput.disabled = serentak;
          $('#modeNote').textContent = serentak
            ? 'Serentak: semua dusun berangkat menit 0. Q dan τ tidak dipakai.'
            : 'Gelombang ditutup bila kendaraan berikutnya melewati Q. Gelombang ke-w berangkat pada menit (w - 1) kali τ.';
        }

        function bindEvents() {
          playBtn.addEventListener('click', togglePlay);

          $('#resetBtn').addEventListener('click', resetTime);

          $('#newBtn').addEventListener('click', () => {
            state.seed = Math.floor(Math.random() * 1e9) + 1;
            qInput.value = String(600 + Math.floor(Math.random() * 10) * 200);
            tauInput.value = String(5 + Math.floor(Math.random() * 4) * 5);
            orderSelect.value = 'random';
            $('#qOut').textContent = fmt.format(Number(qInput.value)) + ' kendaraan';
            $('#tauOut').textContent = fmt.format(Number(tauInput.value)) + ' menit';
            paintRange(qInput);
            paintRange(tauInput);
            setMode('wave');
            recompute();
          });

          for (const button of document.querySelectorAll('.seg')) {
            button.addEventListener('click', () => {
              setMode(button.dataset.mode);
              recompute();
            });
          }

          qInput.addEventListener('input', () => {
            $('#qOut').textContent = fmt.format(Number(qInput.value)) + ' kendaraan';
            paintRange(qInput);
            scheduleRecompute();
          });

          tauInput.addEventListener('input', () => {
            $('#tauOut').textContent = fmt.format(Number(tauInput.value)) + ' menit';
            paintRange(tauInput);
            scheduleRecompute();
          });

          speedInput.addEventListener('input', () => {
            state.speed = Number(speedInput.value);
            $('#speedOut').textContent = state.speed + ' menit per detik';
            paintRange(speedInput);
          });

          orderSelect.addEventListener('change', recompute);

          showRoutes.addEventListener('change', () => {
            state.needsRender = true;
          });

          seek.addEventListener('input', () => {
            if (!state.plan) return;
            state.playing = false;
            state.time = clamp(Number(seek.value), 0, state.plan.summary.duration);
            paintRange(seek);
            setStatus('Dijeda', 'idle');
            updatePlayLabel();
            updateUi(true);
            state.needsRender = true;
          });

          mapWrap.addEventListener('pointermove', event => {
            if (!state.plan) return;
            const rect = mapWrap.getBoundingClientRect();
            const px = event.clientX - rect.left;
            const py = event.clientY - rect.top;
            showTooltip(px, py, rect);
          });

          mapWrap.addEventListener('pointerleave', () => {
            tooltip.hidden = true;
            state.lastHit = null;
          });

          window.addEventListener('resize', () => {
            state.needsRender = true;
          });

          const observer = new ResizeObserver(() => {
            state.needsRender = true;
          });
          observer.observe(mapWrap);
          observer.observe($('.chart-wrap'));
        }

        let recomputeTimer = 0;
        function scheduleRecompute() {
          window.clearTimeout(recomputeTimer);
          recomputeTimer = window.setTimeout(recompute, 140);
        }

        function showTooltip(px, py, rect) {
          const plan = state.plan;
          if (!view) return;
          const { sx, sy } = view;
          let hit = null;
          let best = 15;

          for (const dusun of plan.instance.dusun) {
            const node = plan.instance.nodes[dusun.node];
            const distance = Math.hypot(px - sx(node.x), py - sy(node.y));
            if (distance < best) {
              best = distance;
              hit = { kind: 'dusun', data: dusun };
            }
          }

          for (const shelter of plan.instance.shelters) {
            const node = plan.instance.nodes[shelter.node];
            const distance = Math.hypot(px - sx(node.x), py - sy(node.y));
            if (distance < best) {
              best = distance;
              hit = { kind: 'shelter', data: shelter };
            }
          }

          if (!hit) {
            tooltip.hidden = true;
            state.lastHit = null;
            return;
          }

          const key = hit.kind + ':' + hit.data.id;
          if (state.lastHit !== key) {
            state.lastHit = key;
            tooltip.replaceChildren();
            const title = document.createElement('strong');
            title.textContent = hit.data.name + ', ' + hit.data.label;
            tooltip.appendChild(title);

            if (hit.kind === 'dusun') {
              const line1 = document.createElement('span');
              line1.textContent = fmt.format(hit.data.pop) + ' jiwa, ' + fmt.format(hit.data.veh) + ' kendaraan';
              const units = plan.unitsByDusun.get(hit.data.id) || [];
              const wave = units.length ? units[0].wave : null;
              const shelter = units.length ? units[0].shelterName : 'TES/TEA';
              const line2 = document.createElement('span');
              line2.textContent = wave
                ? 'Gelombang ' + wave + ', berangkat menit ' + Math.round(units[0].depart) + ', menuju ' + shelter
                : 'Belum mendapat TES/TEA';
              const line3 = document.createElement('span');
              const cleared = units.length > 0 && units.every(unit => state.time >= unit.exitTime);
              line3.textContent = cleared ? 'Sudah keluar zona' : (state.time >= (units[0] ? units[0].depart : 0) ? 'Dalam perjalanan' : 'Masih menunggu');
              tooltip.append(line1, line2, line3);
            } else {
              const assigned = plan.assignedByShelter.get(hit.data.id) || 0;
              const arrived = plan.units
                .filter(unit => unit.s === hit.data.id && state.time >= unit.arrive)
                .reduce((sum, unit) => sum + unit.pop, 0);
              const line1 = document.createElement('span');
              line1.textContent = 'Kapasitas ' + fmt.format(hit.data.cap) + ' jiwa';
              const line2 = document.createElement('span');
              line2.textContent = 'Ditempatkan ' + fmt.format(Math.round(assigned)) + ' jiwa';
              const line3 = document.createElement('span');
              line3.textContent = 'Sudah tiba ' + fmt.format(Math.round(arrived)) + ' jiwa';
              tooltip.append(line1, line2, line3);
            }
          }

          tooltip.hidden = false;
          const tooltipRect = tooltip.getBoundingClientRect();
          let left = px + 14;
          let top = py + 14;
          if (left + tooltipRect.width > rect.width - 8) left = px - tooltipRect.width - 12;
          if (top + tooltipRect.height > rect.height - 8) top = py - tooltipRect.height - 12;
          tooltip.style.left = Math.max(8, left) + 'px';
          tooltip.style.top = Math.max(8, top) + 'px';
        }

        function init() {
          readTokens();
          bindEvents();
          $('#qOut').textContent = fmt.format(Number(qInput.value)) + ' kendaraan';
          $('#tauOut').textContent = fmt.format(Number(tauInput.value)) + ' menit';
          $('#speedOut').textContent = speedInput.value + ' menit per detik';
          paintRange(qInput);
          paintRange(tauInput);
          paintRange(speedInput);
          paintRange(seek);
          updatePlayLabel();
          recompute();
          requestAnimationFrame(frame);
        }

        init();
      })();

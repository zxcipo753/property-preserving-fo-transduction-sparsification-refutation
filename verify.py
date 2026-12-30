"""Finite checks for the separation argument. Run under python3 -I -B -W error.
Everything used at runtime is here or in the standard library.
The finite tests illustrate lemmas. The general argument is in main.tex.
"""
from fractions import Fraction
from itertools import combinations_with_replacement
import os
from collections import Counter, deque
from functools import lru_cache
from itertools import combinations, permutations, product
from math import comb, factorial

os.environ["OMP_NUM_THREADS"] = "1"
if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def ladder_height_upper_bound(neighborhoods):
    # Ladder rows yield strictly decreasing nonempty intersections.
    # A chain alone need not realize all the required column signatures.
    rows = tuple(set(map(frozenset, neighborhoods)))

    @lru_cache(None)
    def more(common):
        costs = [0]
        for row in rows:
            meet = common & row
            if meet and meet != common:
                costs.append(1 + more(meet))
        return max(costs)

    return max((1 + more(row) for row in rows if row), default=0)


def make_graph(vertices, edges):
    adj = {v: set() for v in vertices}
    for x, y in edges:
        assert x != y and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    return adj


def girth(adj):
    best = len(adj) + 1
    for root in adj:
        dist = {root: 0}
        parent = {root: None}
        queue = deque([root])
        while queue:
            x = queue.popleft()
            for y in adj[x]:
                if y not in dist:
                    dist[y] = dist[x] + 1
                    parent[y] = x
                    queue.append(y)
                elif y != parent[x]:
                    best = min(best, 1 + dist[x] + dist[y])
    return best


def obstruction_a():
    # Three perfect matchings on two copies of the permutations of five points.
    group = list(permutations(range(5)))
    pos = {p: i for i, p in enumerate(group)}
    size = len(group)
    gens = (group[0], (4, 2, 0, 1, 3), (1, 3, 4, 2, 0))
    edges = [(i, size + pos[tuple(s[j] for j in p)])
             for i, p in enumerate(group) for s in gens]
    base = make_graph(range(2 * size), edges)
    g = girth(base)
    assert g > 9 and {len(row) for row in base.values()} == {3}
    twins = {3 * x + j: {3 * y + i for y in ys for i in range(3)}
             for x, ys in base.items() for j in range(3)}
    assert ladder_height_upper_bound(twins.values()) == 2
    # A shared column and one exclusive to the first row witness height two.
    assert any(twins[0] & row and twins[0] - row for row in twins.values())
    profiles = {frozenset(row) for row in twins.values()}
    assert len(profiles) == 2 * size
    # Testing agreement on a column profile for each fiber predicts every bit.
    by_test = {frozenset(y // 3 for y in p): p for p in profiles}
    assert all(by_test[frozenset(base[x // 3])] == row
               for x, row in twins.items())
    # Load-one representation cannot even realize a three-edge path.
    pattern = (True, True, True, False)
    possible = set()
    for x, y, a, b in product(range(5), repeat=4):
        possible.add(tuple(i == j != 0 for i, j in
                           ((x, a), (x, b), (y, b), (y, a))))
    assert pattern not in possible
    # Replay the three-color counting argument on the labelled six-cycle.
    # Label a vertex by its incident edge indices. Intersection gives edges.
    labels = [{(i - 1) % 6, i} for i in range(6)]
    hits = Counter()
    for colors in product(range(3), repeat=6):
        shared = {i for i in range(6) if colors[i] == 2}
        kept = [i for i in range(6) if all(colors[a] != 1 - i % 2
                                            for a in labels[i])]
        charged = {(i, j) for i in kept if i % 2 == 0
                   for j in kept if j % 2 == 1
                   if (labels[i] & shared) == (labels[j] & shared)
                   and labels[i] & labels[j]}
        assert len(charged) <= len(kept)
        hits.update(charged)
    assert len(hits) == 6 and set(hits.values()) == {27}
    assert min(hits.values()) * 3 ** 4 >= 3 ** 6
    print("A controls: cubic girth", g, "twin height 2; load-one path impossible")


def obstruction_b():
    paths = ("x1 b c y4", "x1 b1 c1 y1", "b c2 y2", "c y3",
             "b x2", "c b3 x3", "y4 c4 b4 x4")
    paths = [p.split() for p in paths]
    edges = [(x, y) for p in paths for x, y in zip(p, p[1:])]
    vertices = set().union(*paths)
    tree = make_graph(vertices | {"extra"}, edges)
    assert len(edges) == len(vertices) - 1
    assert girth(tree) > len(tree)
    board = []
    for x in ("x1", "x2", "x3", "x4", "extra"):
        row = {x}
        for prefix in "bcy":
            row = {z for a in row for z in tree[a] if z.startswith(prefix)}
        board.append({int(y[1:]) for y in row})
    upper = [set(range(i, 5)) for i in range(1, 5)]
    assert board == upper + [set()]
    flipped = [{5 - y for y in range(1, 5) if y not in board[x]}
               for x in (4, 3, 2, 1)]
    assert flipped == upper and ladder_height_upper_bound(board) == 4
    # The two forests use shared cells. Contract each row star.
    cells = range(18, 99)
    row = [(i, 18 + 9 * i + j) for i, j in product(range(9), repeat=2)]
    col = [(9 + j, 18 + 9 * i + j) for i, j in product(range(9), repeat=2)]
    assert all(girth(make_graph(range(99), a)) > 99 for a in (row, col))
    grid = make_graph(range(99), row + col)
    assert girth(grid) == 8
    branches = [{i} | grid[i] for i in range(9)]
    assert len(set.union(*branches)) == sum(map(len, branches)) == 9 + len(cells)
    assert all(grid[j] & branch for j in range(9, 18) for branch in branches)
    print("B controls: all 16 bits, both residual ladders, joint depth-one K(9,9)")


def k22_free(adj):
    pairs = set()
    for ns in adj.values():
        for p in combinations(sorted(ns), 2):
            if p in pairs:
                return False
            pairs.add(p)
    return True


def shadow(blocks):
    g = make_graph(range(256), (e for block in blocks for e in combinations(block, 2)))
    # Every edge determines its entire unique clique. This also catches
    # spurious triangles that would destroy labelled recovery.
    recovered = {frozenset({x, y} | (g[x] & g[y])) for x in g for y in g[x] if x < y}
    assert recovered == set(blocks)
    return g


def induced_squares(g):
    nonedges = [(x, y) for x in g for y in g if x < y and y not in g[x]]
    pairs = [g[x] & g[y] for x, y in nonedges]
    count = sum(1 for common in pairs for a, b in combinations(common, 2)
                if b not in g[a])
    assert count % 2 == 0
    return count // 2


def erasure_test():
    # Four layers indexed by color coordinate j. One transversal per point.
    # Each layer is the 4 x 4 x 4 grid of axis lines, with labels permuted.
    # Each point has three same-color blocks and one mixed block. Dropping
    # one same-color incidence preserves its multiplicity capped at two.
    n = 256
    red = frozenset(range(64))
    mixed = tuple(frozenset(i + 64 * j for j in range(4)) for i in range(64))
    lines = [tuple(i + h * step for h in range(4))
             for step in (1, 4, 16) for i in range(64) if i // step % 4 == 0]
    assert len(lines) == 48
    fixed = [frozenset(i + j * 64 for i in block)
             for j in (1, 2, 3) for block in lines]
    wanted = {(i, i + 64 * j) for i in range(64) for j in (1, 2, 3)}
    assert k22_free(make_graph(range(n), wanted))
    seen = set()
    square_counts = set()
    # Test all six-bit tables (RR, RB, BB crossed with near or far)
    # on the unpermuted graph.
    tried = 0
    for order in permutations(range(6)):
        perm = list(order) + list(range(6, 64))
        moving = [frozenset(perm[i] for i in block) for block in lines]
        mono = fixed + moving
        assert all(len(block & red) in (0, 4) for block in mono)
        assert all(len(block & red) == 1 for block in mixed)
        degrees = Counter(x for block in mono for x in block)
        assert len(degrees) == n and set(degrees.values()) == {3}
        # Equitable types at depth zero persist by induction. Every mixed
        # block sees 1 red and 3 blue endpoints. Every mono block sees 4
        # equal endpoints. For a same-color child, 3-1 still reaches cap 2.
        assert all(min(2, k - 1) == min(2, k) for k in degrees.values())
        signature = frozenset(moving)
        assert signature not in seen
        seen.add(signature)
        g = shadow(list(mixed) + mono)
        out = {(x, y) for x in red for y in g[x] if y not in red}
        assert out == wanted
        assert all(set(combinations(sorted(block), 2)).isdisjoint(out)
                   for block in mono)
        if order in ((0, 1, 2, 3, 4, 5), (1, 0, 2, 3, 4, 5)):
            square_counts.add(induced_squares(g))
        if order == tuple(range(6)):
            cells = [[] for _ in range(6)]
            for x, y in combinations(range(n), 2):
                slot = (x not in red) + (y not in red) + 3 * (y not in g[x])
                cells[slot].append((x, y))
            valid = []
            for mask in range(64):
                edges = [e for j in range(6) if mask >> j & 1 for e in cells[j]]
                if k22_free(make_graph(range(n), edges)):
                    valid.append(mask)
                tried += 1
            assert valid == [0, 2]
            assert set(cells[1]) == wanted
    assert len(seen) == 720 and square_counts == {3420, 3456} and tried == 64
    # A fixed retained code reconstructs all output edges.
    rebuilt = {(x, y) for block in mixed for x in block & red for y in block - red}
    assert rebuilt == wanted and len(wanted) == 192
    print("Carrier: 720 labelled shadows, square counts", sorted(square_counts),
          "64 rules, 2 admissible, 192 blocks erased, 192 edges retained")


def path_records():
    # A separate tree test with unequal branch degrees. Radius two sees
    # short point paths of length two or four. One central block is removed.
    # Its incident branches are interchangeable for the tests below.
    edges = []
    tag = [0]
    arm = [-1]
    terminals = []

    def child(parent, label, branch):
        idx = len(tag)
        tag.append(label)
        arm.append(branch)
        edges.append((parent, idx))
        return idx

    for a in range(4):
        top = child(0, 1, a)
        terminals.append(top)
        for _ in range(4 + a):
            block = child(top, 2, a)
            for slot in range(3):
                p = child(block, 3 + slot, a)
                terminals.append(p)
                side = child(p, 6, a)
                for leaf in range(3):
                    child(side, 7 + leaf, a)
    g = make_graph(range(len(tag)), edges)
    kept = {v: g[v] - {0} for v in g if v != 0}

    def capped(counts, cap):
        return tuple(sorted((v, min(n, cap)) for v, n in counts.items() if n))

    @lru_cache(None)
    def message(v, parent, depth, erased):
        if depth == 0:
            return (tag[v], ())
        graph = kept if erased else g
        counts = Counter(message(w, v, depth - 1, erased)
                         for w in graph[v] if w != parent)
        return (tag[v], capped(counts, 2))

    # Only names of retained incidences are recorded. Counts for all
    # original neighbors contain types but no names. Reserve two units.
    saved, directed = {}, {}
    for v in kept:
        for h in (1, 2):
            counts = Counter(message(w, v, h - 1, False) for w in g[v])
            saved[v, h] = capped(counts, 4)
            for w in kept[v]:
                directed[v, w, h] = message(w, v, h - 1, False)

    def signature(path, mode):
        result = []
        for i, v in enumerate(path):
            depth = 2 - min(i, len(path) - 1 - i)
            assert depth >= 0
            omit = set(path[max(0, i - 1):i + 2]) - {v}
            counts = Counter()
            if depth and mode == "restore":
                counts.update(dict(saved[v, depth]))
                for w in omit:
                    key = directed[v, w, depth]
                    assert counts[key] > 0
                    counts[key] -= 1
            elif depth:
                erased = mode == "naive"
                graph = kept if erased else g
                counts.update(message(w, v, depth - 1, erased)
                              for w in graph[v] - omit)
            result.append((tag[v], capped(counts, 2)))
        return tuple(result)

    def short_paths(graph, x):
        queue = [(x,)]
        reached = {}
        for path in queue:
            v = path[-1]
            reached[v] = path
            if len(path) < 6:
                queue.extend(path + (w,) for w in graph[v] if w not in path)
        return reached

    transport, records, decoded = {}, {}, {}
    naive_errors = restored = 0
    for x in terminals:
        paths = short_paths(g, x)
        retained_paths = short_paths(kept, x)
        for y in terminals:
            if x == y or y not in paths:
                continue
            path = paths[y]
            sig = signature(path, "original")
            records[x, y] = sig
            if 0 in path:
                assert arm[x] != arm[y] and y not in retained_paths
                transport.setdefault(sig, {})[arm[x], arm[y]] = (x, y)
            else:
                assert retained_paths[y] == path
                decoded[x, y] = signature(retained_paths[y], "restore")
                assert sig == decoded[x, y]
                restored += 1
                naive_errors += sig != signature(retained_paths[y], "naive")
    for sig, pairs in transport.items():
        assert len(pairs) == 12
        x, y = pairs[0, 2]
        u, v = pairs[1, 3]
        assert len({x, y, u, v}) == 4
        assert all(records[i, j] == sig for i in (x, u) for j in (y, v))
    assert (len(transport), naive_errors, restored) == (7, 132, 1200)
    print("Path test:", len(transport), "crossing types force K(2,2);",
          restored, "restored; naive recomputation loses", naive_errors)
    return g, tag, terminals, records, decoded, transport


def rare_and_budget():
    # For this isolated correction test the far table is one on red/red.
    # Four red points in a clique and one remote red point give a star.
    reds = set(range(5))
    close_lost = set(combinations(range(4), 2))
    tentative = set(combinations(sorted(reds), 2))
    actual = {(i, 4) for i in range(4)}
    assert tentative - close_lost == actual
    assert k22_free(make_graph(reds, actual))
    assert not k22_free(make_graph(reds, tentative))
    assert len(close_lost) <= 2 * 2 * 1 * 4 ** 2
    # Independent arithmetic stress test of the code budget. Compare with
    # all uniform families, not with a claimed count of high-girth ones.
    n, d, m, z, c, exceptions = 1024, 4, 1024, 768, 2, 6
    total = comb(n, d)
    before = comb(total, m)
    kept = m - z
    assert 2 * kept < total
    upper = (factorial(n) * (1 << (c * (1 + n + d * m))) *
             (kept + 1) * comb(total, kept) *
             sum(comb(n ** 2, j) for j in range(exceptions + 1)))
    assert upper * 2 ** 900 < before
    # Check the exact largest-cell probability floor and enough union-bound
    # slack for a separate two-color toy parameter set.
    colors, t, budget = 2, 4096, 2
    den = (2 * colors) ** d
    assert den * comb(n // colors, d) >= total
    assert t > 8 * den * (colors - 1).bit_length()
    assert (d - 1) * (t // (2 * den) - budget - 1) > 1
    print("Rare test: 6 necessary corrections; budget bits", upper.bit_length(),
          "<", before.bit_length(), "(unrestricted counting control)")


def distances(graph):
    out = {}
    for start in graph:
        row = {start: 0}
        todo = deque([start])
        while todo:
            x = todo.popleft()
            for v in graph[x]:
                if v not in row:
                    row[v] = row[x] + 1
                    todo.append(v)
        out[start] = row
    return out


def packing_at_most_three(points, dist):
    for size in (3, 2, 1):
        for sample in combinations(points, size):
            if all(dist[x].get(y, 1000) > 2 for x, y in combinations(sample, 2)):
                return size
    return 0


def locality_check():
    # First rank step, two free coordinates, one predicate, r=0, a=1.
    # Rebuild the actual set of all atomic one-point extensions.
    events = Counter()
    cases = 0

    def check(g, dist, mask):
        nonlocal cases
        color = {x: (mask >> x) & 1 for x in g}
        groups = [[x for x in g if color[x] == c] for c in range(2)]
        ambient = [packing_at_most_three(group, dist) for group in groups]
        bits = tuple(tuple(size <= u for size in (1, 2, 3)) for u in ambient)
        for x, y in product(g, repeat=2):
            # Components of the atomic diagram involving the new entry.
            def extension(z):
                return (color[z], x == z, y == z, z in g[x], z in g[y])

            radii = {z: min(dist[x].get(z, 1000), dist[y].get(z, 1000))
                     for z in g}
            original = {extension(z) for z in g}
            rebuilt = {extension(z) for z in g if radii[z] <= 1}
            for c, group in enumerate(groups):
                near = [z for z in group if radii[z] <= 1]
                u = packing_at_most_three(near, dist)
                assert u <= 2
                annulus = any(1 < radii[z] <= 3 for z in group)
                # A positive annulus or a packing strictly larger than u.
                if annulus or bits[c][u]:
                    rebuilt.add((c, False, False, False, False))
                events['annulus' if annulus else (u, bits[c][u])] += 1
            assert original == rebuilt
            cases += 1

    pairs = list(combinations(range(4), 2))
    for mask in range(1 << len(pairs)):
        g = make_graph(range(4), (e for i, e in enumerate(pairs) if mask >> i & 1))
        dist = distances(g)
        for colors in range(16):
            check(g, dist, colors)
    path = make_graph(range(21), ((i, i + 1) for i in range(20)))
    dist = distances(path)
    for colors in (0, 1, 0x155555, 0x111111, 0x100401):
        check(path, dist, colors)
    assert all(events[j, True] and events[j, False] for j in range(3))
    assert events['annulus'] and cases == 64 * 16 * 16 + 5 * 21 ** 2
    print("Locality:", cases, "ordered tuple tests, all three packing cutoffs")


def copied(g, count):
    ans = {}
    for x in g:
        for i in range(count):
            ans[x, i] = ({(x, j) for j in range(count) if i != j}
                         | {(y, i) for y in g[x]})
    return ans


def interpret(g, witness):
    # Fixed FO edge rule, using also unselected quantified vertices.
    out = {x: set() for x in g}
    for x, y in combinations(g, 2):
        if y in g[x] or g[x] & g[y] & witness:
            out[x].add(y)
            out[y].add(x)
    return out


def subset(items, mask):
    return {x for j, x in enumerate(items) if mask >> j & 1}


def copy_substitution():
    cases = 0
    hit = set()
    for k, ell in ((2, 2), (3, 2), (2, 3)):
        base = make_graph(range(2), [(0, 1)])
        first = copied(base, k)
        possible = list(first)
        all_slots = list(product(possible, range(ell)))
        m = len(possible)
        patterns = range(1 << m) if k == ell == 2 else (0, 1, 7, 13, (1 << m) - 1)

        def first_link(x, y):
            a, i = x
            b, j = y
            return (a == b and i != j) or (i == j and b in base[a])

        for mask in patterns:
            p = subset(possible, mask)
            observed = interpret(first, p)
            pulled = {(x, y): x != y and
                      (first_link(x, y) or
                       any(z in p and first_link(x, z) and first_link(y, z)
                           for z in possible))
                      for x in possible for y in possible}
            for dm in range(1 << m):
                chosen = subset(possible, dm)
                actual = {x: observed[x] & chosen for x in chosen}
                assert all((y in actual[x]) == pulled[x, y] for x in chosen for y in chosen)
                if any(y not in first[x] and not (first[x] & first[y] & p & chosen)
                       for x in actual for y in actual[x]):
                    hit.add('unselected witness')
                second = copied(actual, ell)
                second_marks = {x for j, x in enumerate(all_slots) if (j + dm + mask) % 3 != 1}
                true_second = interpret(second, second_marks)

                def second_link(x, y):
                    a, i = x
                    b, j = y
                    return (a == b and i != j) or (i == j and pulled[a, b])

                domain = [x for x in all_slots if x[0] in chosen]
                flat = {x: set() for x in domain}
                for x, y in combinations(domain, 2):
                    if second_link(x, y) or any(
                            z[0] in chosen and z in second_marks and
                            second_link(x, z) and second_link(y, z) for z in all_slots):
                        flat[x].add(y)
                        flat[y].add(x)
                assert true_second == flat
                if any(x[0][0] == y[0][0] and x[0][1] != y[0][1] and x[1] != y[1]
                       for x in flat for y in flat[x]):
                    hit.add('both tags differ')
                # Exhaust every final restriction for these two-point inputs.
                for sm in range(1 << len(domain)):
                    take = subset(domain, sm)
                    assert all(flat[x] & take == true_second[x] & take for x in take)
                    cases += 1
    assert hit == {'both tags differ', 'unselected witness'}
    print("Two copying steps:", cases, "domain choices including mixed clone tags")


def copied_gluing(data):
    # A small pointed-branch control at radius two. The four arm degrees
    # differ. The experiment uses the actual pre-deletion summaries.
    g, tag, terminals, direct, restored, transport = data
    stars = {x: {y for block in g[x] for y in g[block] if y != x}
             for x in terminals}
    # Each terminal sees all points, including potential non-outputs.
    forced = used = 0
    for k, ell in ((2, 3), (3, 2)):
        for variant in range(8):
            def keep(x, i):
                return i == 0 or (tag[x] + i + variant) % 3 != 0

            def final(x, i, j):
                return keep(x, i) and (tag[x] + 2 * i + j + variant) % 4 != 1

            slots = [(x, i) for x in terminals for i in range(k) if keep(x, i)]
            for sig, board in transport.items():
                x, y = board[0, 2]
                a, b = board[1, 3]
                for i, j in product(range(k), repeat=2):
                    if not (keep(x, i) and keep(y, j)):
                        continue
                    left = [(x, i), (a, i)]
                    right = [(y, j), (b, j)]
                    assert all(z in slots for z in left + right)
                    assert all(direct[s, t] == sig for (s, _), (t, _) in product(left, right))
                    for r in range(ell):
                        assert final(x, i, r) == final(a, i, r)
                        assert final(y, j, r) == final(b, j, r)
                    forced += 1

            # Same-origin paths of clone slots, plus one arm of each star.
            # A visible star edge requires another top neighbor of its center.
            # The latter neighbor is seen through the omitted central block.
            actual, recovered = [], []
            for left, right in combinations(slots, 2):
                x, i = left
                y, j = right
                if x == y:
                    if abs(i - j) == 1:
                        actual.append((left, right))
                        recovered.append((left, right))
                    continue
                if i != 0 or j != 0 or {tag[x], tag[y]} != {1, 3}:
                    continue
                if tag[x] != 1:
                    x, y = y, x
                if y in stars[x] and any(tag[z] == 1 for z in stars[x]):
                    actual.append((left, right))
                path = restored.get((x, y))
                if path and len(path) == 3:
                    if any(typ[0] == 1 for child, _ in path[0][1] for typ, _ in child[1]):
                        recovered.append((left, right))
                        used += 1
            real = make_graph(slots, actual)
            rebuilt = make_graph(slots, recovered)
            assert real == rebuilt and k22_free(real)
            assert any(x[0] == y[0] for x in real for y in real[x])
            # Run an actual second interpretation with independent marks
            # and selection, including edges between different copy layers.
            marked = {((x, i), j) for x, i in slots for j in range(ell)
                      if (tag[x] + i + 2 * j + variant) % 3 == 0}
            take = {((x, i), j) for x, i in slots for j in range(ell) if final(x, i, j)}
            answers = []
            for src in (real, rebuilt):
                full = interpret(copied(src, ell), marked)
                answers.append({x: full[x] & take for x in take})
            assert answers[0] == answers[1]
            assert any(x[1] != y[1] for x in take for y in answers[0][x])
    assert forced > 100 and used == 16 * 22
    print("Copied gluing:", forced, "marked crossing tests,", used, "star edges restored")


def compressed_arms(R=2):
    # Exact finite tree stored by recursively shared subtrees. Center E is
    # a four-point block. Each internal X has u more E children and one
    # mixed block M with three distinguishable leaves. The tree ends at
    # point depth W+1. No large tree is expanded into its individual nodes.
    q, k, ell = 1, 3, 2
    L = 2 * R + 1
    W = 4 * L + 10
    u = q + R + L + 3
    children = {'E': ('X',) * 3, 'X': ('E',) * u + ('M',),
                'M': ('a', 'b', 'c'), 'a': (), 'b': (), 'c': ()}
    labels = {'X': (0, 2), 'a': (1,), 'b': (0, 1, 2), 'c': (2,)}
    intern, sizes = {}, {}

    def make(code, sub):
        key = (code, tuple(sorted(sub)))
        if key not in intern:
            idx = intern[key] = len(intern)
            sizes[idx] = 1 + sum(sizes[i] for i in sub)
        return intern[key]

    @lru_cache(None)
    def tree(kind, h):
        return make(kind, [tree(c, h - 1) for c in children[kind]] if h else [])

    center = make('E', [tree('X', W)] * 4)
    assert sizes[center] > 10 ** 18
    inward = make('E', [tree('X', W - 3)] * 3)
    outward = tree('E', W - 2)
    assert inward == outward
    hist = Counter([inward] + [tree(z, W - 2) for z in children['X']])
    assert hist[inward] == u + 1
    assert min(u, hist[inward] - 1) == min(u, hist[inward])

    # A path is the sequence of states from the central block to a point.
    # Compute the actual rooted ball with all sibling branches and parents.
    def singleton(path, h):
        word = ('E',) + path

        def upward(at, depth):
            kind = word[at]
            if not depth:
                return tree(kind, 0)
            desc = list(children[kind]) if at else ['X'] * 4
            if at + 1 < len(word):
                desc.remove(word[at + 1])
            sub = [tree(c, depth - 1) for c in desc]
            if at:
                sub.append(upward(at - 1, depth - 1))
            return make(kind, sub)
        return upward(len(word) - 1, h)

    paths = [('X',)]
    for _ in range(L - 1):
        more = {path + (child,) for path in paths for child in children[path[-1]]}
        paths = sorted(set(paths) | more)
    paths = [p for p in paths if p[-1] in labels and len(p) <= L]

    steps = set()

    @lru_cache(None)
    def push(path):
        start = len(path)
        while len(path) <= R:
            longer = ('X', 'E') + path
            assert singleton(longer, R) == singleton(path, R)
            path = longer
        steps.add((len(path) - start) // 2)
        assert R < len(path) <= L
        return path

    tests = 0
    for a, c in product(paths, repeat=2):
        if len(a) + len(c) > L:
            continue
        for i, j in product(labels[a[-1]], labels[c[-1]]):
            for r, s in product(range(ell), repeat=2):
                first = (a, i, r)
                second = (c, j, s)
                # These are selected by role in four different arms.
                points = [(arm, first if arm < 2 else second) for arm in range(4)]
                for (x, (f, t, m)), (y, (h, w, n)) in product(points[:2], points[2:]):
                    assert x != y and t in labels[f[-1]] and w in labels[h[-1]]
                    assert (m, n) == (r, s)
                    assert len(f) + len(h) <= L < len(push(f)) + len(push(h))
                tests += 1
    assert tests > 0 and max(steps) == (R + 1) // 2
    print("Full-cap tree:", sizes[center], "vertices represented,", tests, "far transports")


def forest_and_sentences():
    # Fixed copying counts. A row of 3-blocks has pendant 3-blocks at
    # origin zero. Origin 20 is in another component. The red points
    # are entirely outside the forest of terminal neighborhoods.
    k, ell = 2, 2
    terminals = [(0, 0, 0), (0, 1, 0), (0, 0, 1), (2, 0, 0), (4, 1, 0),
                 (4, 1, 1), (20, 0, 0)]
    orders = [tuple(range(len(terminals))), (6, 2, 0, 1, 5, 4, 3)]
    R, cap = 2, 4
    observations, incomplete = {}, {}
    sizes = set()

    def run(copies, remote, order):
        blocks = [(x, x + 1, 10 + x) for x in range(4)]
        blocks += [(0, 30 + 2 * i, 31 + 2 * i) for i in range(copies)]
        yellow = {30 + 2 * i for i in range(copies)}
        red = set(range(80, 80 + remote))
        points = set().union(*blocks) | red | {20}
        block_ids = set(range(100, 100 + len(blocks)))
        g = make_graph(points | block_ids,
                       ((100 + i, x) for i, block in enumerate(blocks) for x in block))
        dist = distances(g)

        def length(x, y):
            return dist[x].get(y, 1000)

        def marks(x):
            return (x in points, x in yellow, x in red)

        centers = {x for x, _, _ in terminals}
        visible = {x for x in g if any(length(c, x) <= R for c in centers)}
        assert not red & visible
        sizes.add(len(visible))
        kset = set(centers)
        # Include all short center paths here. On a tree the spanning
        # paths already contain all paths within their cluster.
        for x, y in combinations(centers, 2):
            if length(x, y) <= 2 * R + 1:
                kset.update(z for z in visible if length(x, z) + length(z, y) == length(x, y))
        assert len(kset) <= (2 * R + 2) * len(centers)
        fg = {x: g[x] & visible for x in visible}
        assert girth(fg) > len(fg)

        def hanging(x, parent):
            sub = Counter(hanging(y, x) for y in fg[x] - kset - {parent})
            return marks(x), tuple(sorted((v, min(n, cap)) for v, n in sub.items()))

        shape, fields, visit, named = [], [], [], []
        def walk(x, parent):
            shape.append(1)
            visit.append(x)
            mask = tuple(sorted((i, j) for v, i, j in terminals if v == x))
            fields.append((hanging(x, None), mask))
            named.extend((x, i, j) for i, j in mask)
            for y in sorted((fg[x] & kset) - {parent}):
                walk(y, x)
            shape.append(0)

        for v in sorted(kset):
            if v not in visit:
                walk(v, None)
        assert len(visit) == len(kset) and len(shape) == 2 * len(kset)
        labels = tuple(order[terminals.index(z)] for z in named)
        local_record = (tuple(shape), tuple(fields), labels)
        # A global basic local sentence with radius one.
        bit = any(length(x, y) > 2 for x, y in combinations(red, 2))
        full_record = local_record + (bit,)

        def output(slots, d, witness, global_answer):
            edges = set()
            for ((x, i, r), a), ((y, j, s), b) in combinations(slots, 2):
                assert i < k and j < k and r < ell and s < ell
                first_edge = ((x == y and i != j) or
                              (x != y and i == j and d(x, y) <= 4 and
                               (witness(x) or witness(y)) and global_answer))
                if (r == s and first_edge) or (r != s and (x, i) == (y, j)):
                    edges.add(tuple(sorted((a, b))))
            return frozenset(edges)

        actual = output(list(zip(terminals, order)), length,
                        lambda x: any(length(x, v) <= 2 for v in yellow), bit)
        # Decode using no vertex names from the original structure.
        code, rows, perm, global_answer = full_record
        stack, pairs, ids, entries = [], [], 0, []
        for opening in code:
            if opening:
                if stack:
                    pairs.append((stack[-1], ids))
                stack.append(ids)
                entries.extend((ids, i, j) for i, j in rows[ids][1])
                ids += 1
            else:
                stack.pop()
        assert not stack and ids == len(rows)
        sd = distances(make_graph(range(ids), pairs))

        def marked_in(tree, budget):
            if tree[0][1]:
                return True
            return budget > 0 and any(marked_in(v, budget - 1) for v, _ in tree[1])

        def recovered_witness(x):
            return any(marked_in(rows[v][0], 2 - d) for v, d in sd[x].items() if d <= 2)

        decoded = output(list(zip(entries, perm)), lambda x, y: sd[x].get(y, 1000),
                         recovered_witness, global_answer)
        assert decoded == actual
        assert observations.setdefault(full_record, actual) == actual
        incomplete.setdefault(local_record, set()).add(actual)

    for args in product((4, 6, 9), (1, 2, 3), orders):
        run(*args)
    assert len(sizes) == 3 and len(observations) == 4 and len(incomplete) == 2
    assert all(len(values) == 2 for values in incomplete.values())
    print("Forest: 18 labeled instances, 4 full records, 2 collisions without ambient bits")


def rarity_check():
    # For three disjoint unions of cliques, try every far cell, with
    # both roles on arbitrary copy indices. Enforce the greedy witness.
    counts = Counter()
    for B, b, k in ((1, 2, 2), (3, 2, 3), (4, 3, 2)):
        n = (6 * b + 1) * B
        g = make_graph(range(n), ((x, y) for x, y in combinations(range(n), 2)
                                  if x // B == y // B))
        balls = {x: g[x] | {x} for x in g}
        assert all(len(ns) == B for ns in balls.values())
        groups = [list(range(b * B)), list(range(b * B, (3 * b + 1) * B)),
                  list(range((3 * b + 1) * B, n))]
        groups = [list(v) for v in groups]
        J = 2 * b * len(groups) * k ** 2 * B ** 2
        for X, Y, i, j in product(groups, groups, range(k), range(k)):
            if min(len(X), len(Y)) <= 2 * b * B:
                errors = {frozenset(((x, i), (y, j))) for x in X for y in Y
                          if x != y and y in balls[x]}
                assert len(errors) <= J
                counts['rare'] += 1
                continue
            picked, used = [], set()
            for pool, role in ((X, i), (Y, j)):
                for _ in range(b):
                    z = next(x for x in pool if x not in used)
                    picked.append((z, role))
                    used.update(balls[z])
            assert len(set(picked)) == 2 * b
            assert all(y not in balls[x] for (x, _), (y, _) in product(picked[:b], picked[b:]))
            counts['biclique'] += 1
    assert counts['biclique'] and counts['rare']
    print("Far cells:", counts['biclique'], "greedy bicliques,", counts['rare'], "rare cases")


def pruning_control():
    # An exact ordered-sample control for the pruning map. Parameters
    # differ from the large-n construction. Count 4- and 6-cycles.
    n, d, m0, h = 8, 3, 3, 1
    blocks = list(combinations(range(n), d))
    D = len(blocks)
    intersections = {(i, j): set(x) & set(y)
                     for i, x in enumerate(blocks) for j, y in enumerate(blocks)}
    kept = Counter()
    total_cycles = good = 0
    for sample in combinations_with_replacement(range(D), m0):
        weight = factorial(m0)
        for mult in Counter(sample).values():
            weight //= factorial(mult)
        a, b, c = sample
        sets = [intersections[i, j] for i, j in ((a, b), (b, c), (c, a))]
        four = [comb(len(z), 2) for z in sets]
        six = sum(len({x, y, z}) == 3 for x, y, z in product(*sets))
        cycle_count = sum(four) + six
        total_cycles += weight * cycle_count
        if cycle_count > h:
            continue
        good += weight
        # Expand only successful multisets to check the actual position map.
        for order in set(permutations(sample)):
            pairs = list(combinations(range(3), 2))
            bad = [(i, j) for i, j in pairs if len(intersections[order[i], order[j]]) >= 2]
            delete = bad[0][0] if bad else 0
            survivors = tuple(sorted(order[i] for i in range(m0) if i != delete))
            assert len(intersections[survivors]) <= 1
            kept[survivors] += 1
    assert good == sum(kept.values()) and 2 * good > D ** m0
    assert Fraction(total_cycles, D ** m0) <= sum(
        (2 * Fraction(m0, n) * d * (d - 1)) ** j for j in (2, 3))
    bound = comb(m0, h) * factorial(m0 - h) * D ** h
    assert max(kept.values()) <= bound and len(kept) >= Fraction(D ** m0, 2 * bound)
    shadows = set()
    for pair in kept:
        g = make_graph(range(n), (e for j in pair for e in combinations(blocks[j], 2)))
        edges = frozenset((x, y) for x in g for y in g[x] if x < y)
        recovered = {tuple(sorted({x, y} | (g[x] & g[y]))) for x, y in edges}
        assert recovered == {blocks[j] for j in pair}
        shadows.add(edges)
    assert len(shadows) == len(kept)
    print("Pruning:", good, "good sequences,", len(shadows), "labeled shadows, max fiber",
          max(kept.values()), "<=", bound)


def ceil_log2(x):
    assert isinstance(x, int) and x >= 1
    return (x - 1).bit_length()


def numerical_controls():
    # Rational lower tails and the elementary binomial inequalities.
    assert 1 + Fraction(3, 4) + Fraction(3, 4) ** 2 / 2 > 2
    for N in range(1, 51):
        for j in range(1, N + 1):
            assert comb(N, j) * j ** j <= (3 * N) ** j
    for N, a, d in product((24, 73, 111), (1, 2, 3), (2, 3, 4)):
        assert N >= 2 * d * a
        s = (N + a - 1) // a
        assert Fraction(comb(s, d), comb(N, d)) >= Fraction(1, (2 * a) ** d)
    for N, numerator, denominator in ((256, 1, 4), (160, 3, 5), (513, 1, 8)):
        h = (N * numerator) // (2 * denominator)
        total = denominator ** N
        tails = sum(comb(N, j) * numerator ** j * (denominator - numerator) ** (N - j)
                    for j in range(h + 1))
        moment = Fraction(2 * denominator - numerator, 2 * denominator) ** N
        assert Fraction(tails, total) <= (1 << h) * moment
        assert (1 << h) * moment <= Fraction(1, 1 << (N * numerator // (8 * denominator)))

    # Arithmetic only. Use (12), including D^h and m!, even for this
    # small parameter example. No eligibility claim is made for it.
    n, d, t, k, ell = 4096, 6, 1, 2, 3
    w, h, z, c, J, C = 12, 64, 3400, 2, 13, 2
    assert 2 ** w == n and h ** 2 == n and k * ell > 1
    m0, D = t * n, comb(n, d)
    m = m0 - h
    lower_num = D ** m0
    lower_den = 2 * comb(m0, h) * factorial(m) * D ** h
    r = m - z
    assert 0 < 2 * r < D
    upper = (factorial(n) * (1 << (c * (1 + n + d * m))) * (r + 1)
             * comb(D, r) * sum(comb((k * n) ** 2, j) for j in range(J + 1)))
    later = 1 << (C * n * (1 + w))
    assert lower_num > (upper + later) * lower_den * (1 << (2 * n))
    print("Pruned-count arithmetic control: floor(N*) bits", (lower_num // lower_den).bit_length(),
          "vs joint upper bits", (upper + later).bit_length())


def stage_bounds():
    # Exercise (15)-(19) for several integer input budgets. The budgets
    # stand in for arbitrary fixed type bounds. These are exact symbolic
    # tests with n=2^w, so even the very large n need not be allocated.
    cases = ((2, 2, 2, 7, 3, 40, 9, 60, 71, 5),
             (3, 4, 5, 101, 27, 10 ** 8, 31, 10 ** 4, 10 ** 7, 19),
             (1, 1, 1, 2, 0, 1, 1, 2, 3, 1),
             (9, 7, 3, (1 << 120) + 1, 2 ** 50, 2 ** 130, 12, 110, 2 ** 90, 63))
    tested = 0
    for k, ell, b, a0, K, A, R, c, C, later_R in cases:
        d = max(4, 2 * b)
        L, later_L = 2 * R + 1, 2 * later_R + 1
        W = 4 * L + 10
        g = max(4 * W + 10, 2 * (later_L * 10 + later_R) + 3)
        unit = 8 * (2 * a0) ** d
        mult = max(ceil_log2(a0) + 1, (K + 5) // 4, (C + 1) // ((d - 1) * unit) + 1)
        t = mult * unit
        pi = Fraction(1, (2 * a0) ** d)
        assert pi * t / 8 >= ceil_log2(a0) + 1 and (d - 1) * t > C + 1
        rho = 4 * mult - K
        assert pi * t / 2 - K == rho and 2 <= rho < t
        tau = t - rho
        base = 2 * t * d * (d - 1)
        # Exact geometric sum for the short-cycle first moment.
        Z = (base ** (g // 2 + 1) - base ** 2) // (base - 1)
        E0 = d + t * (1 + ceil_log2(d ** d * t))
        E1 = c * (2 + d * t) + 3 * tau + 1
        E2 = 2 * b * A * k ** 2 * (L + 1) ** 2 * (3 + 2 * ceil_log2(k))
        alpha, beta = (d - 1) * rho - 1, (d - 1) * t - C
        assert min(alpha, beta) > 0
        # All lower bounds on w independent of its own polynomial.
        target = max(4, ceil_log2(2 * d * a0), ceil_log2(k * ell * 10 + 1),
                     d, 12 * t * d - 1, 2 * ceil_log2(4 * Z + 1),
                     ceil_log2(2 * tau * d ** d),
                     (E0 + E1 + 2) // alpha + 1, (E0 + C + 2) // beta + 1)
        j = ceil_log2(target)
        while 2 ** j < ceil_log2(E2) + (2 * L + 1) * j:
            j += 1
        for more in range(3):
            w = 2 ** (j + more)
            assert w % 2 == 0 and w >= max(4, d)
            assert w + 1 >= 12 * t * d
            # Since e < 3, the degree term in (11) is at most n / 4**(w+1).
            assert 4 * 3 * t * d <= w + 1
            assert w >= max(ceil_log2(2 * d * a0), ceil_log2(k * ell * 10 + 1))
            assert w // 2 >= max(ceil_log2(4 * Z + 1), ceil_log2(w))
            assert (d - 1) * w >= ceil_log2(2 * tau * d ** d)
            assert w >= ceil_log2(E2 * w ** (2 * L + 1))
            assert alpha * w > E0 + E1 + 2 and beta * w > E0 + C + 2
            # Exact comparison after dividing the log bounds by n.
            bottom = (d - 1) * t * w - E0
            top = (1 + (d - 1) * tau) * w + E1
            assert bottom > max(top, C * (1 + w)) + 2
            # Geometric sums and the complete correction cost.
            B = (w ** (L + 1) - 1) // (w - 1)
            J = 2 * b * A * k ** 2 * B ** 2
            assert J * (1 + 2 * w + 2 * ceil_log2(k)) <= E2 * w ** (2 * L + 1)
            tested += 1
    assert tested == 12
    assert Fraction(1, 2 ** 16) + Fraction(1, 4 * 16) + Fraction(1, 4) < Fraction(1, 2)
    print("Exact stage inequalities:", tested, "symbolic parameter checks")


def cap_arithmetic():
    for q in range(1, 12):
        for n in range(30):
            for j in range(min(n, 2) + 1):
                assert min(q, min(n, q + 2) - j) == min(q, n - j)
        # A cap of q+1 loses information if two equal entries are removed.
        x, y = q + 1, q + 2
        assert min(x, q + 1) == min(y, q + 1)
        assert min(x - 2, q) != min(y - 2, q)
    print("Histogram: all cap subtractions passed, smaller-cap collisions reproduced")


def simultaneous_erasure():
    # Appendix B, simultaneous deletions. The matching test has rank two
    # on the incidence graph after common-block substitution.
    def budget(f, m):
        if f == 0:
            return 0, 0
        r, t = budget(f - 1, m + 1)
        a = 2 * r + 1
        return 5 * a + 2, t + r + 3 * a + m + 2

    R, q = budget(2, 2)
    L = 2 * R + 1
    W = 4 * L + 10
    u = q + R + L + 3
    assert (R, q, L, W, u) == (77, 64, 155, 630, 299)
    # Exact marked rooted-tree isomorphism IDs, not hash digests.
    index = {}
    def node(color, children=()):
        totals = Counter()
        for v, count in children:
            if count:
                totals[v] += count
        descriptor = (color, tuple(sorted(totals.items())))
        return index.setdefault(descriptor, len(index))
    yellow, other = node("yellow"), node("other")
    red, pure, mixed = [node("red")], [node("block")], [node("block")]
    for depth in range(1, W + 5):
        mixed.append(node("block", [(yellow, 1), (other, 2)]))
        pure.append(node("block", [(red[depth - 1], 3)]))
        red.append(node("red", [(pure[depth - 1], u), (mixed[depth - 1], 1)]))
    assert pure[0] == mixed[0]
    assert red[1] == node("red", [(pure[0], u + 1)])
    # At each point of a central pure block, deleting the parent
    # direction leaves u pure children and one mixed child.
    root_without_one = node("red", [(pure[W - 4], u), (mixed[W - 4], 1)])
    assert root_without_one == red[W - 3]
    toward_root = node("block", [(root_without_one, 1), (red[W - 3], 2)])
    assert toward_root == pure[W - 2]
    at_root = Counter({pure[W - 2]: u + 1, mixed[W - 2]: 1})
    at_child = Counter({pure[W - 2]: u, mixed[W - 2]: 1})
    at_child[toward_root] += 1
    assert at_root == at_child and at_child[toward_root] == u + 1

    # Two labeled point sets. The same components occur in either
    # ambient graph, hence isomorphism preserves every global sentence.
    # A component code retains its central point and every detached
    # red-rooted arm when the central pure blocks are absent.
    def component(pure_count):
        return (pure_count, 1, 3 * (u + 1 - pure_count))
    intact, missing = component(u + 1), component(0)
    first, second = (intact, missing), (missing, intact)
    assert sorted(first) == sorted(second)

    def erase(components):
        assert sum(item[0] for item in components) == u + 1
        return tuple(component(0) for item in components)
    assert erase(first) == erase(second)
    # Apply the red-yellow test within each tag only. Cross-tag pairs
    # are nonedges. Each (x, i) names one edge at an intact center.
    def original(components):
        return {(x, i) for x, item in enumerate(components) if item[0] > 0 for i in (0, 1)}

    def record(components):
        return tuple({pure[R - 1]: min(q + 2, item[0]), mixed[R - 1]: item[1]}
                     for item in components)
    assert original(first) != original(second) and record(first) != record(second)
    for inputs in (first, second):
        restored = set()
        for x, hist in enumerate(record(inputs)):
            # Subtract the retained mixed direction on the two-edge path.
            hist[mixed[R - 1]] -= 1
            assert hist[mixed[R - 1]] == 0
            if min(q, hist[pure[R - 1]]) > 0:
                restored.update((x, i) for i in (0, 1))
        assert restored == original(inputs)
    print("Simultaneous erasure:", u + 1, "blocks, collision separated by original histograms")


def height_boundary():
    # A central block of size four with pendant blocks at two points.
    # Exhaust all induced subgraphs and all disjoint role choices.
    blocks = [(0, 1, 2, 3), (0, 4, 5, 6), (1, 7, 8, 9)]
    full = make_graph(range(10), (e for block in blocks for e in combinations(block, 2)))
    # Reflexive incidence host with a separate predicate for block vertices.
    block_ids = set(range(10, 10 + len(blocks)))
    host = make_graph(range(10 + len(blocks)),
                      ((10 + i, x) for i, block in enumerate(blocks) for x in block))
    for x in host:
        host[x].add(x)
    reflexive = {x: {y for y in full if y in host[x] or host[x] & host[y] & block_ids}
                 for x in full}
    counts = Counter()

    def has_board(g, size, comatching=False):
        # For fixed rows the column signatures are different, so one
        # occurrence of each outside the row set suffices.
        if len(g) < 2 * size:
            return False
        wanted = {((1 << size) - 1) ^ (1 << j) if comatching else (2 << j) - 1
                  for j in range(size)}
        for rows in combinations(g, size) if comatching else permutations(g, size):
            provided = {sum(1 << j for j, r in enumerate(rows) if x in g[r])
                        for x in g if x not in rows}
            if wanted <= provided:
                return True
        return False

    for mask in range(1 << len(full)):
        vertices = subset(range(len(full)), mask)
        g = {v: full[v] & vertices for v in vertices}
        assert all(reflexive[x] & vertices == g[x] | {x} for x in vertices)
        # In the separate tuple model, both orientations of every edge
        # name the same block via their common neighbors.
        names = {frozenset({x, y} | (g[x] & g[y])) for x in g for y in g[x]}
        traces = {frozenset(b) & vertices for b in blocks}
        assert names == {b for b in traces if len(b) >= 2}
        assert all((y in g[x]) == any(x in b and y in b for b in names)
                   for x, y in combinations(vertices, 2))
        assert not has_board(g, 4) and not has_board(g, 3, True)
        if has_board(g, 3):
            counts[3] += 1
            continue
        owners = {}
        for x in g:
            profile = frozenset(g[x] | {x})
            owners.setdefault(profile, x)
        rep = {x: owners[frozenset(g[x] | {x})] for x in g}
        selected = set(rep.values())
        edges = [(x, y) for x, y in combinations(selected, 2) if y in g[x]]
        edges += [(x, rep[x]) for x in vertices - selected]
        host = make_graph(vertices, edges)
        assert k22_free(host)
        decoded = {x: x if x in selected else next(iter(host[x])) for x in host}
        assert all((y in g[x]) == (decoded[x] == decoded[y] or decoded[y] in host[decoded[x]])
                   for x, y in combinations(vertices, 2))
        counts[2] += 1
    assert counts[3] == 49 and counts[2] == 975
    print("Height boundary:", counts[3], "order-three examples,", counts[2], "positive encodings")


def mixed_neighborhoods():
    # Try to realize overlapping, unequal sets of missed points on three
    # columns. Only inspect cross bits forced by the hypotheses.
    A, Y = range(4), range(4, 7)
    v, w, p = 7, 8, 9

    def ladder(g, rows, cols):
        assert len(set(rows + cols)) == 6
        return all((y in g[x]) == (i <= j)
                   for i, x in enumerate(rows) for j, y in enumerate(cols))

    for patterns, extra in product(product(range(4), repeat=4), (0, 1)):
        # v misses 4 and sees 5. w misses 4,5 and sees 6.
        edges = list(product(A, Y)) + [(v, 5), (w, 6)]
        if extra:
            edges.append((v, 6))
        edges += [(a, x) for a in A for bit, x in ((2, v), (1, w))
                  if patterns[a] & bit]
        if len(set(patterns)) == 4:
            rows = tuple(patterns.index(t) for t in (3, 2, 0))
            assert ladder(make_graph(range(9), edges), rows, (w, v, 4))
            continue
        for a, b in permutations(A, 2):
            if patterns[a] != patterns[b]:
                continue
            for mask in range(4):
                links = [(a, p)] + [(x, p) for bit, x in ((1, v), (2, w)) if mask & bit]
                g = make_graph(range(10), edges + links)
                assert (ladder(g, (a, b, v), (p, 4, 5))
                        or ladder(g, (a, b, w), (p, 4, 6))
                        or ladder(g, (a, v, w), (4, 5, p)))
    # Three different patterns, with no further distinguisher on that side.
    # The rows must be a clique or independent. For 00,10,01, reverse
    # the sides and test a representative pair with a repeated pattern.
    rows = range(3)
    for patterns, clique, link in product(combinations(range(4), 3), range(2), range(2)):
        edges = list(product(rows, Y)) + [(v, 5), (w, 6)]
        edges += [(a, x) for a in rows for bit, x in ((2, v), (1, w))
                  if patterns[a] & bit]
        if clique:
            edges += list(combinations(rows, 2))
        if link:
            edges.append((v, w))
        if patterns == (0, 1, 2):
            # Add two columns to Y. Columns 3 and 4 agree on v,w.
            edges += list(product(rows, (3, 10)))
            for mask in range(4):
                links = [(3, p)] + [(x, p) for bit, x in ((1, v), (2, w)) if mask & bit]
                g = make_graph(range(11), edges + links)
                assert (ladder(g, (3, 4, v), (p, 0, 2))
                        or ladder(g, (3, 4, w), (p, 0, 1))
                        or ladder(g, (3, v, w), (0, 2, p)))
            continue
        g = make_graph(range(9), edges)
        if 0 in patterns:
            cols = (w, v, 4) if 2 in patterns else (v, w, 4)
            assert ladder(g, (2, 1, 0), cols)
        elif clique:
            assert ladder(g, (2, 1, 4), (w, v, 0))
        elif not link:
            assert ladder(g, (2, 1, v), (w, 4, 5))
        else:
            assert ladder(g, (5, w, 2), (1, 0, v))
    # On B = {v,w,c,d}, w is simultaneously the only neighbor of v in
    # B and the witness distinguishing c from d.
    a, b, c, d = 0, 1, 4, 5
    core = list(product((a, b), (v, w, c, d))) + [(a, p), (v, w), (w, c)]
    for mask in range(4):
        g = make_graph(range(10), core + [(x, p) for bit, x in ((1, v), (2, w)) if mask & bit])
        assert (ladder(g, (a, b, v), (p, d, w))
                or ladder(g, (a, b, w), (p, d, c))
                or ladder(g, (a, w, v), (d, c, p)))

    # Three points per side do not suffice if twins across sides are allowed.
    clique = list(combinations(range(6), 2))
    g = make_graph(range(8), clique + [(6, 0), (6, 3), (7, 1), (7, 4), (6, 7)])
    for side in (range(3), range(3, 6)):
        assert all((g[x] ^ g[y]) - {x, y} for x, y in combinations(side, 2))
        assert len(g[6].intersection(side)) == 1
    assert not any(ladder(g, seq[:3], seq[3:]) for seq in permutations(g, 6))
    print("Mixed neighborhoods: forced ladders and the three-column obstruction passed")


def dense_components():
    # The representative graph only. A missing pair at a hub has to
    # survive the star replacement. Test every hub and matching size.
    for bipartite in (False, True):
        n = 24 if bipartite else 12
        half = n // 2
        pairs = set(combinations(range(n), 2))
        possible = {(x, y) for x, y in pairs if not bipartite or x < half <= y}
        for size in range(half + 1):
            missing = {(i, i + half) for i in range(size)}
            original = possible - missing
            graph = make_graph(range(n), original)
            assert all(len(d) == n and max(d.values()) <= 3 for d in distances(graph).values())
            for hub in range(n):
                star = {e for e in pairs if hub in e}
                encoded = star | (missing - star)
                assert k22_free(make_graph(range(n), encoded))
                flag = {x for e in missing & star for x in e if x != hub}
                restored = {e for e in possible if
                            not (bool(flag.intersection(e)) if hub in e else e in encoded)}
                assert restored == original
    print("Dense components: star and missing-pair decoding passed")


if __name__ == "__main__":
    obstruction_a()
    obstruction_b()
    erasure_test()
    copied_gluing(path_records())
    rare_and_budget()
    cap_arithmetic()
    locality_check()
    copy_substitution()
    compressed_arms()
    compressed_arms(R=5)
    simultaneous_erasure()
    forest_and_sentences()
    rarity_check()
    pruning_control()
    numerical_controls()
    stage_bounds()
    height_boundary()
    mixed_neighborhoods()
    dense_components()
    print("PASS. Finite controls only. The unbounded quantifiers are proved in main.tex.")

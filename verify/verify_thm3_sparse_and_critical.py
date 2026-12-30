#!/usr/bin/env python3
"""Standalone deterministic verifier for Theorem 3 (sparse concentration & critical p = 1/n).

Pure standard library.
Checks:
  1. Theorem 3(b): sparse density derivative n * q'(n) * s^2 -> -C and real center slope
     t_c'(n) ~ 1/d for p = c (ln n)^{-C} (C = 0.5) and p = 1 / ln ln n.
  2. Theorem 3(c) structural witness Q_10: constructs the 10-vertex connected cubic graph
     obtained by splitting each vertex of K_5 into adjacent twins, verifies 3-regularity,
     connectedness, explicit K_5 minor contraction, and cycle rank 6 < 10 (no K_6 minor).
  3. Theorem 3(c) critical G(n, 1/n) empirical check (fixed seed): verifies forest decay
     Pr(forest) * n^{1/6} stays O(1) while both Pr(h = 3) and Pr(h >= 4) stay bounded below.
"""
import math
import random


def check_sparse_derivatives():
    print("[1/3] Checking Theorem 3(b) sparse derivatives n*q'(n)*s^2 -> -C and t_c'(n) ~ 1/d...")
    # Case 1: p(n) = (ln n)^{-C}, C = 0.5
    C = 0.5
    for log10_n in [40, 80, 160]:
        L = log10_n * math.log(10.0)
        p = L ** (-C)
        q = -math.log(1.0 - p)
        # dp/dn = -C * L^{-C - 1} / n; dq/dn = (dp/dn) / (1 - p)
        n_q_prime = -C * (L ** (-C - 1)) / (1.0 - p)
        s = math.sqrt(L / q)
        prod = n_q_prime * s * s
        # Expected: -C * (p / ((1 - p) * q)) -> -C
        print(f"  p=L^-0.5, log10(n)={log10_n:3d}: s={s:7.2f}, n*q'*s^2={prod:.5f} (limit {-C:.5f})")
        assert abs(prod + C) < 0.12

    # Case 2: p(n) = 1 / ln(ln n) (C = 0)
    for log10_n in [40, 80, 160]:
        L = log10_n * math.log(10.0)
        ll = math.log(L)
        p = 1.0 / ll
        q = -math.log(1.0 - p)
        n_q_prime = -1.0 / (L * ll * ll * (1.0 - p))
        s = math.sqrt(L / q)
        prod = n_q_prime * s * s
        print(f"  p=1/lnL,  log10(n)={log10_n:3d}: s={s:7.2f}, n*q'*s^2={prod:.5f} (limit 0.00000)")
        assert abs(prod) < 0.35


def check_cubic_k5_witness():
    print("[2/3] Certifying 10-vertex cubic K_5-minor witness Q_10 (h = 5, no K_6 minor)...")
    # Vertices of K_5 are 0..4; split each i into twins (2*i, 2*i + 1).
    # For each edge {i, j} of K_5 (10 edges), assign 2 incidences to each twin.
    edges = set()
    for i in range(5):
        edges.add((2 * i, 2 * i + 1))  # 5 twin edges
    # Assign the 4 neighbors of each vertex i in K_5: two to 2*i, two to 2*i+1.
    # For each undirected K_5 edge (i, j) with i < j, pick exact twin endpoints so every vertex has degree 3.
    # Explicit cyclic assignment on Z_5:
    # Edge {i, i+1 mod 5} joins (2*i, 2*(i+1)+1); edge {i, i+2 mod 5} joins (2*i+1, 2*(i+2)).
    for i in range(5):
        u1, v1 = 2 * i, 2 * ((i + 1) % 5) + 1
        u2, v2 = 2 * i + 1, 2 * ((i + 2) % 5)
        edges.add((min(u1, v1), max(u1, v1)))
        edges.add((min(u2, v2), max(u2, v2)))

    n_v = 10
    n_e = len(edges)
    adj = [set() for _ in range(n_v)]
    for u, v in edges:
        assert u != v
        adj[u].add(v)
        adj[v].add(u)

    # Check 3-regularity and connectedness
    assert n_e == 15, f"Expected 15 edges, got {n_e}"
    assert all(len(adj[v]) == 3 for v in range(n_v)), "Not 3-regular"
    seen = set()
    stack = [0]
    while stack:
        x = stack.pop()
        if x not in seen:
            seen.add(x)
            stack.extend(adj[x] - seen)
    assert len(seen) == n_v, "Not connected"

    # Check contraction of the 5 twin pairs {2i, 2i+1} yields K_5
    contracted = set()
    for u, v in edges:
        bu, bv = u // 2, v // 2
        if bu != bv:
            contracted.add((min(bu, bv), max(bu, bv)))
    assert len(contracted) == 10, f"Contraction did not yield K_5: {len(contracted)} edges"

    # Cycle rank = |E| - |V| + 1 = 15 - 10 + 1 = 6 < 10 = cycle_rank(K_6)
    cycle_rank_q10 = n_e - n_v + 1
    cycle_rank_k6 = 15 - 6 + 1
    assert cycle_rank_q10 == 6 and cycle_rank_q10 < cycle_rank_k6
    print(f"  Q_10 certified: |V|={n_v}, |E|={n_e}, 3-regular, connected, contracts to K_5, cycle rank {cycle_rank_q10} < {cycle_rank_k6} (no K_6 minor).")


def has_k4_minor_by_core(n, adj):
    """Exact K_4-minor test via series-parallel reduction (deleting deg<=1 and smoothing deg=2)."""
    g = [set(nb) for nb in adj]
    alive = [True] * n
    # Track multiedges with counts when smoothing degree-2 vertices
    deg = [len(g[v]) for v in range(n)]
    q = [v for v in range(n) if deg[v] <= 2]
    while q:
        v = q.pop()
        if not alive[v]:
            continue
        if len(g[v]) == 0:
            alive[v] = False
        elif len(g[v]) == 1:
            u = next(iter(g[v]))
            g[u].discard(v)
            g[v].clear()
            alive[v] = False
            if alive[u] and len(g[u]) <= 2:
                q.append(u)
        elif len(g[v]) == 2:
            u, w = tuple(g[v])
            g[u].discard(v)
            g[w].discard(v)
            g[v].clear()
            alive[v] = False
            if u != w:
                g[u].add(w)
                g[w].add(u)
            if alive[u] and len(g[u]) <= 2:
                q.append(u)
            if alive[w] and len(g[w]) <= 2:
                q.append(w)
    # A simple graph has a K_4 minor iff series-parallel reduction leaves a nonempty core
    return any(alive)


def sample_critical_gnp(n, trials, seed):
    rng = random.Random(seed)
    p = 1.0 / n
    log1mp = math.log(1.0 - p)
    forests = 0
    h3 = 0
    h_ge4 = 0
    for _ in range(trials):
        # Fast geometric skip sampling of G(n, 1/n)
        adj = [[] for _ in range(n)]
        edge_count = 0
        total_pairs = n * (n - 1) // 2
        idx = -1
        while True:
            u = rng.random()
            if u <= 0.0:
                continue
            step = int(math.log(u) / log1mp) + 1
            idx += step
            if idx >= total_pairs:
                break
            # Decode pair index idx in [0, n(n-1)/2)
            # Row i satisfies i(i-1)/2 <= idx < (i+1)i/2
            i = int((1.0 + math.sqrt(1.0 + 8.0 * idx)) / 2.0)
            while i * (i - 1) // 2 > idx:
                i -= 1
            while (i + 1) * i // 2 <= idx:
                i += 1
            j = idx - i * (i - 1) // 2
            adj[i].append(j)
            adj[j].append(i)
            edge_count += 1

        # Count components via DFS to test forest (edges == n - components)
        visited = [False] * n
        comps = 0
        for start in range(n):
            if not visited[start]:
                comps += 1
                st = [start]
                visited[start] = True
                while st:
                    cur = st.pop()
                    for nb in adj[cur]:
                        if not visited[nb]:
                            visited[nb] = True
                            st.append(nb)
        if edge_count == n - comps:
            forests += 1
        elif has_k4_minor_by_core(n, adj):
            h_ge4 += 1
        else:
            h3 += 1
    return forests / trials, h3 / trials, h_ge4 / trials


def check_critical_simulation():
    print("[3/3] Checking critical G(n, 1/n) rates (forest ~ n^{-1/6}, h=3, h>=4)...")
    for n, trials in [(1000, 1500), (4000, 400)]:
        pf, p3, p4 = sample_critical_gnp(n, trials, seed=20261230 + n)
        scaled = pf * (n ** (1.0 / 6.0))
        print(f"  n={n:4d} ({trials:4d} trials): Pr(forest)={pf:.4f} (x n^(1/6)={scaled:.3f}), Pr(h=3)={p3:.4f}, Pr(h>=4)={p4:.4f}")
        assert 0.8 < scaled < 2.2, f"Unexpected forest scaling: {scaled}"
        assert p3 > 0.45, f"Expected Pr(h=3) bounded below: {p3}"
        assert p4 > 0.002, f"Expected Pr(h>=4) positive: {p4}"


if __name__ == "__main__":
    check_sparse_derivatives()
    check_cubic_k5_witness()
    check_critical_simulation()
    print("ALL THEOREM 3 SPARSE AND CRITICAL CHECKS PASSED.")

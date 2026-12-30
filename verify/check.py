"""
Clean-room standalone verifier for the sharp minimum-degree theorem on
minimally t-tough claw-free graphs (t >= 2):
  2t <= delta(G) <= ceil(3t) - 2, sharp for every half-integer t >= 2.

Zero bare asserts (safe under both python3 -B and python3 -B -O).
Pure standard library, single thread, deterministic JSON report.
"""
from fractions import Fraction
from itertools import combinations
import json
import math
import os


def require(cond, msg):
    if not cond:
        raise RuntimeError(msg)


def components_count(adj, live_mask):
    count = 0
    n = len(adj)
    rem = live_mask
    while rem:
        count += 1
        frontier = rem & -rem
        while frontier:
            rem ^= frontier
            nxt = 0
            f = frontier
            while f:
                lsb = f & -f
                f ^= lsb
                nxt |= adj[lsb.bit_length() - 1]
            frontier = nxt & rem
    return count


def exact_toughness(adj):
    n = len(adj)
    full = (1 << n) - 1
    if all(adj[i] == (full ^ (1 << i)) for i in range(n)):
        return None
    best_num, best_den = n, 1
    for mask in range(0, full):
        live = full ^ mask
        s_sz = mask.bit_count()
        if s_sz >= n - 1:
            continue
        if s_sz * best_den >= best_num * (n - s_sz):
            continue
        c = components_count(adj, live)
        if c >= 2 and s_sz * best_den < best_num * c:
            best_num, best_den = s_sz, c
    g = math.gcd(best_num, best_den)
    return Fraction(best_num // g, best_den // g)


def is_claw_free(adj):
    n = len(adj)
    for v in range(n):
        nb = [u for u in range(n) if (adj[v] >> u) & 1]
        m = len(nb)
        for i in range(m):
            ai = adj[nb[i]]
            for j in range(i + 1, m):
                if (ai >> nb[j]) & 1:
                    continue
                aj = adj[nb[j]]
                for l in range(j + 1, m):
                    if not ((ai >> nb[l]) & 1) and not ((aj >> nb[l]) & 1):
                        return False
    return True


def is_connected(adj):
    return components_count(adj, (1 << len(adj)) - 1) == 1


def build_sharp_graph(k):
    p = (k - 1) // 2
    n_side = k + p
    n = 2 * n_side
    adj = [0] * n
    edges = []
    for u in range(n):
        for v in range(u + 1, n):
            same_clique = (u < n_side and v < n_side) or (u >= n_side and v >= n_side)
            match_edge = (u < k and v == u + n_side)
            if same_clique or match_edge:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
                edges.append((u, v))
    return n, n_side, adj, edges


def build_c5_k2():
    n = 10
    adj = [0] * n
    edges = []
    for i in range(5):
        u, v = 2 * i, 2 * i + 1
        adj[u] |= 1 << v
        adj[v] |= 1 << u
        edges.append((u, v))
        for a in range(2):
            for b in range(2):
                x, y = 2 * i + a, 2 * ((i + 1) % 5) + b
                if x < y:
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
                    edges.append((x, y))
                elif y < x:
                    adj[x] |= 1 << y
                    adj[y] |= 1 << x
                    edges.append((y, x))
    edges = sorted(set(edges))
    return n, adj, edges


def verify_sharp_example(k):
    n, n_side, adj, edges = build_sharp_graph(k)
    require(is_connected(adj), f"k={k} disconnected")
    require(len(edges) < n * (n - 1) // 2, f"k={k} complete")
    require(is_claw_free(adj), f"k={k} not claw-free")
    dmin = min(row.bit_count() for row in adj)
    dmax = max(row.bit_count() for row in adj)
    expected_dmin = n_side - 1
    expected_upper = (3 * k + 1) // 2 - 2
    require(dmin == expected_dmin == expected_upper, f"k={k} bad dmin {dmin}")
    require(dmax == n_side, f"k={k} bad dmax {dmax}")

    tau = exact_toughness(adj)
    require(tau == Fraction(k, 2), f"k={k} bad tau {tau}")

    hist = {}
    for u, v in edges:
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        te = exact_toughness(adj)
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        require(te is not None and te < tau, f"k={k} edge ({u},{v}) not critical: {te}")
        key = str(te)
        hist[key] = hist.get(key, 0) + 1

    return {
        "k": k,
        "t": str(Fraction(k, 2)),
        "vertices": n,
        "edges": len(edges),
        "min_deg": dmin,
        "max_deg": dmax,
        "claw_free": True,
        "toughness": str(tau),
        "critical_edges": len(edges),
        "total_edges": len(edges),
        "minimally_tough": True,
        "deletion_histogram": dict(sorted(hist.items())),
    }


def verify_arithmetic(k_max=1000):
    checked_pairs = 0
    for k in range(4, k_max + 1):
        p = (k - 1) // 2
        d = k + p
        n0 = d + 1
        require(p >= 1 and k in (2 * p + 1, 2 * p + 2), f"bad parity k={k}")
        if k % 2 == 1:
            require(p >= 2, f"odd k={k} needs p>=2")
        ceil_3t_m2 = (3 * k + 1) // 2 - 2
        require(d - 1 == ceil_3t_m2, f"bad ceil(3t)-2 k={k}")
        # Section 2 mixed split slack and nonsingleton slack
        require((d - 1) + (k - 1) > k + 2 * p, f"mixed split fail k={k}")
        require(2 * p + 2 - k in (0, 1), f"nonsingleton slack fail k={k}")
        # Section 3: a=p+1 deficits, diameter bound, L > p
        require(p > 2 * p + 2 - k, f"a=p+1 crossing fail k={k}")
        require(p + 1 > 2 * p + 2 - k, f"a=p+1 T-edge fail k={k}")
        require(2 * (p + 2) > k, f"atom threshold fail k={k}")
        require(k + 1 - 2 * p > 0, f"diam<=2 fail k={k}")
        # Section 4: a=p+2 degree bound
        require(2 * p + 1 < d, f"c=1 a=p+2 deg fail k={k}")
        # Section 5: c >= 2
        for c in range(2, p + 1):
            L = n0 - 2 * c
            R = p + 1 - c
            require(L > p, f"L<=p k={k} c={c}")
            require(2 * L - k - R == k + p + 1 - 3 * c > 0, f"two-comp fail k={k} c={c}")
            lhs = (2 * c - 2) * L - c * (k - 1)
            rhs = 2 * (p - 2) + (c - 2) * (k - 2 * p - 1 + 4 * (p - c))
            require(lhs == rhs and lhs >= 0, f"F identity fail k={k} c={c}")
            require((lhs == 0) == (p == 2 and c == 2), f"F eq fail k={k} c={c}")
            checked_pairs += 1
        # Section 6: sharpness 2*n_side < 3*k and n_side - 2 >= 1
        require(2 * (k + p) < 3 * k and k + p - 2 >= 3, f"sharpness fail k={k}")
    return {"k_range": [4, k_max], "c_pairs_checked": checked_pairs}


def verify_sharp_witnesses_large(k_max=100):
    checked = 0
    for k in range(4, k_max + 1):
        p = (k - 1) // 2
        n_side = k + p
        require(Fraction(k - 1, 2) < Fraction(k, 2), f"match fail k={k}")
        require(Fraction(n_side, 3) < Fraction(k, 2), f"clique fail k={k}")
        require(Fraction(n_side - 1, 3) < Fraction(k, 2), f"clique1 fail k={k}")
        require(Fraction(n_side - 2, 3) < Fraction(k, 2), f"clique2 fail k={k}")
        checked += 1
    return {"k_range": [4, k_max], "checked": checked}


def verify_control_c5k2():
    n, adj, edges = build_c5_k2()
    require(is_connected(adj) and is_claw_free(adj), "C5[K2] invalid")
    dmin = min(row.bit_count() for row in adj)
    dmax = max(row.bit_count() for row in adj)
    require(dmin == dmax == 5, f"C5[K2] unexpected degrees [{dmin}, {dmax}]")
    tau = exact_toughness(adj)
    require(tau == Fraction(2, 1), f"C5[K2] bad tau {tau}")
    crit = 0
    for u, v in edges:
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        te = exact_toughness(adj)
        adj[u] ^= 1 << v
        adj[v] ^= 1 << u
        if te is not None and te < tau:
            crit += 1
    require(crit == 5, f"C5[K2] expected 5 critical edges, got {crit}")
    return {
        "name": "C5[K2]",
        "vertices": n,
        "edges": len(edges),
        "degree": dmin,
        "claw_free": True,
        "toughness": str(tau),
        "critical_edges": crit,
        "minimally_tough": False,
    }


def main():
    arith = verify_arithmetic(1000)
    witnesses_large = verify_sharp_witnesses_large(100)
    examples = [verify_sharp_example(k) for k in (4, 5, 6)]
    control = verify_control_c5k2()
    report = {
        "status": "PASS",
        "theorem": "2t <= delta(G) <= ceil(3t) - 2 for noncomplete claw-free minimally t-tough G (t >= 2)",
        "arithmetic": arith,
        "sharp_witness_ratios": witnesses_large,
        "exact_examples": examples,
        "negative_control": control,
    }
    out_dir = os.path.dirname(os.path.abspath(__file__))
    out_path = os.path.join(out_dir, "report.json")
    with open(out_path, "w", encoding="utf-8") as fh:
        json.dump(report, fh, indent=2, sort_keys=True)
        fh.write("\n")
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()

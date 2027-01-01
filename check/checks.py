"""Deterministic finite tests for Graph distances and matrix rank.

Run with Python 3.10 or later. No network or packages. Use --edges to print
the separation example as a zero-based, undirected edge list, one edge per line.
"""
from collections import deque
from itertools import combinations, product
from sys import argv
from math import isqrt
from random import Random


def rank(columns, p):
    """Gaussian elimination on vectors over F_p."""
    pivots = {}
    for v in columns:
        while any(v):
            i = next(i for i, x in enumerate(v) if x)
            if i not in pivots:
                pivots[i] = [(x * pow(v[i], -1, p)) % p for x in v]
                break
            v = [(x - v[i] * y) % p for x, y in zip(v, pivots[i])]
    return len(pivots)


def exterior(n, nonedges, p):
    """Take 0 as the origin and map even monomials to odd monomials."""
    m = n - 1
    even = [i for i in range(2**m) if not i.bit_count() % 2]
    odd = {i: j for j, i in enumerate(sorted(set(range(2**m)) - set(even)))}
    ell = [[0] * m for _ in range(m)]
    for i in range(m):
        ell[i][i] = int((0, i + 1) in nonedges)
    for i, j in combinations(range(m), 2):
        ell[i][j] = ell[i][i] + ell[j][j] - int((i + 1, j + 1) in nonedges)
    operators = [[[0] * len(odd) for _ in even]]
    for i in range(m):
        cols = []
        for a in even:
            col = [0] * len(odd)
            for j in range(m):
                b = 1 << j
                coeff = ell[i][j] if (a & b) else int(i == j)
                col[odd[a ^ b]] = (-1)**((a & (b - 1)).bit_count()) * coeff % p
            cols.append(col)
        operators.append(cols)
    for i, j in combinations(range(n), 2):
        diff = [[(x - y) % p for x, y in zip(a, b)]
                for a, b in zip(operators[i], operators[j])]
        assert rank(diff, p) == 2**(n - 3) * (1 + ((i, j) in nonedges))


def joins(p):
    """Exhaust all triples of 2-by-2 matrices, using their actual image spans."""
    vectors = list(product(range(p), repeat=2))
    mats = list(product(vectors, repeat=2))
    ranks = [rank(m, p) for m in mats]
    dist = [[rank([[(x-y) % p for x, y in zip(u, v)] for u, v in zip(a,b)], p)
             for b in mats] for a in mats]
    images = [frozenset(((i*u[0]+j*v[0]) % p, (i*u[1]+j*v[1]) % p)
                        for i,j in vectors) for u,v in mats]
    index = {x: i for i, x in enumerate(mats)}
    transpose = [index[tuple(zip(*x))] for x in mats]
    dim = {1: 0, p: 1, p*p: 2}
    tight_positive = 0
    for i, k in product(range(len(mats)), repeat=2):
        span = {((a+c) % p, (b+d) % p) for a,b in images[i] for c,d in images[k]}
        rows = {((a+c) % p, (b+d) % p)
                for a,b in images[transpose[i]] for c,d in images[transpose[k]]}
        for j, image in enumerate(images):
            rho = dim[len(span)] + ranks[j] - 2*dim[len(span & image)]
            defects = (dist[i][j] + dist[j][k] - dist[i][k],
                       ranks[i] + dist[i][j] - ranks[j],
                       ranks[k] + dist[k][j] - ranks[j])
            loss = ranks[j] - dim[len(span & image)]
            dual_loss = ranks[j] - dim[len(rows & images[transpose[j]])]
            assert loss + dual_loss <= defects[0]
            assert rho <= sum(defects)
            tight_positive += (rho > 0 and rho == sum(defects))
    return len(mats)**3, tight_positive


def inverse(word):
    return word[::-1].swapcase()


def comm(u, v):
    return u + v + inverse(u) + inverse(v)


def triangles(generators, relators, w, labels=None):
    """Construct the auxiliary graph. Upper case letters stand for inverses."""
    adj = [set()]
    def assign(u, v, matrix):
        labels[u,v] = matrix
        labels[v,u] = invert(matrix)
    def path(vertices):
        result = identity(2)
        for i,j in zip(vertices, vertices[1:]):
            result = multiply(result, labels[i,j])
        return result
    faces = []
    def vertex():
        adj.append(set())
        return len(adj)-1
    def edge(u, v):
        assert u != v
        adj[u].add(v)
        adj[v].add(u)
        if labels is not None and (u,v) not in labels:
            assign(u,v,identity(2))
    def cycle(seq):
        for i, u in enumerate(seq):
            edge(seq[i-1], u)
    def cone(seq):
        assert len(seq) == len(set(seq))
        z = vertex()
        for i, u in enumerate(seq):
            assert seq[i-1] in adj[u]
            edge(u, z)
            faces.append(tuple(sorted((seq[i-1], u, z))))
            if labels is not None:
                assign(z,u,path(seq[:i+1]))
    paths = {}
    for g in generators + 't':
        loop = [0, vertex(), vertex(), vertex()]
        cycle(loop)
        if labels is not None:
            assign(0,loop[1],labels[g])
        paths[g] = loop
        paths[g.upper()] = [0] + loop[:0:-1]
    for word, special in [(r, False) for r in relators if r] + [(comm(w, 't'), True)]:
        x = [u for g in word for u in paths[g]]
        y = [vertex() for u in x]
        cycle(y)
        for u, v in zip(x, y):
            edge(u, v)
        if labels is not None:
            for i in range(len(x)):
                assign(y[i-1],y[i],labels[x[i-1],x[i]])
        for i in range(len(x)):
            cone([x[i-1], x[i], y[i], y[i-1]])
        if not special:
            cone(y)
        else:
            h = [vertex() for _ in range(3)]
            cycle(h)
            for u, v in zip(y, h):
                edge(u, v)
            if labels is not None:
                assign(h[0],h[1],labels[y[0],y[1]])
                assign(h[1],h[2],labels[y[1],y[2]])
                assign(h[2],h[0],path(y[2:]+[y[0]]))
            cone([y[0], y[1], h[1], h[0]])
            cone([y[1], y[2], h[2], h[1]])
            cone(y[2:] + [y[0], h[0], h[2]])
    edges = [(u,v) for u in range(len(adj)) for v in sorted(adj[u]) if u < v]
    cliques = {(u,v,k) for u,v in edges for k in adj[u] & adj[v] if v < k}
    assert len(faces) == len(set(faces)) and tuple(h) not in faces
    assert cliques == set(faces) | {tuple(h)}
    if labels is not None:
        for i,j,k in cliques:
            M = path([i,j,k,i])
            assert rank(subtract(M,identity(2)),prime) == (2 if (i,j,k)==tuple(h) else 0)
    return len(adj), edges, faces, h


def example(generators='as', relators=('saaSAAA',), w=comm('a', 'saS')):
    return incidence(*triangles(generators, relators, w))


def incidence(n, edges, faces, h):
    q = {e:n+i for i,e in enumerate(edges)}
    lines = [(u,v,q[u,v]) for u,v in edges]
    lines += [tuple(q[e] for e in combinations(f,2)) for f in faces]
    lines.append((q[h[0],h[1]], q[h[1],h[2]]))
    pairs = [tuple(sorted(e)) for line in lines for e in combinations(line,2)]
    assert len(pairs) == len(set(pairs))
    m = n + len(q)
    bottom, top = 0, 1 + m + len(lines)
    adj = [set() for _ in range(top+1)]
    def add(u,v):
        adj[u].add(v)
        adj[v].add(u)
    for i in range(m):
        add(bottom, i+1)
    for j, line in enumerate(lines):
        add(m+1+j, top)
        for i in line:
            add(i+1, m+1+j)
    return adj, m, (n, len(edges), len(faces))


def distances(adj, m, matrices=None):
    """Independent BFS on every source, compared with the claimed formula."""
    n = len(adj)
    level = [0] + [1]*m + [2]*(n-m-2) + [3]
    for i in range(n):
        d = [-1]*n
        d[i] = 0
        todo = deque([i])
        while todo:
            u = todo.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u] + 1
                    todo.append(v)
        for j in range(i+1,n):
            if level[i] == 0 or level[j] == 3:
                wanted = level[j] - level[i]
            elif level[i] == level[j]:
                wanted = 2
            else:
                wanted = 1 if j in adj[i] else 3
            assert d[j] == wanted
            if matrices is not None:
                assert rank(subtract(matrices[i], matrices[j]), prime) == 2*d[j]
    return n*(n-1)//2


# An independent positive test. The basis vectors here are rows.
prime = 2**31 - 1


def identity(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def transpose(a):
    return list(map(list,zip(*a)))


def multiply(a, b):
    assert len(a[0]) == len(b)
    cols = transpose(b)
    return [[sum(x*y for x,y in zip(row,col)) % prime for col in cols] for row in a]


def invert(a):
    n = len(a)
    mat = [list(u)+v for u,v in zip(a,identity(n))]
    for i in range(n):
        t = next(j for j in range(i,n) if mat[j][i])
        mat[i],mat[t] = mat[t],mat[i]
        coeff = pow(mat[i][i],-1,prime)
        mat[i] = [x*coeff % prime for x in mat[i]]
        for j in range(n):
            if i != j:
                mat[j] = [(x-mat[j][i]*y) % prime for x,y in zip(mat[j],mat[i])]
    return [row[n:] for row in mat]


def subtract(a, b):
    return [[(x-y) % prime for x,y in zip(u,v)] for u,v in zip(a,b)]


def project(rows):
    t = transpose(rows)
    return multiply(multiply(t,invert(multiply(rows,t))),rows)


def positive():
    assert all(prime % i for i in range(2,isqrt(prime)+1))
    labels = {'a':[[0,1],[1,0]], 't':[[1,0],[0,2]]}
    aux = triangles('a', ('aa',), 'a', labels)
    graph, m, _ = incidence(*aux)
    n, edges, _, _ = aux
    rng = Random(20261231)
    # Each axis has a 2-by-6 block of one common linear map.
    pts = [[[rng.randrange(prime) for _ in range(6)] for _ in range(2)]
           for _ in range(n)]
    for i,j in edges:
        pts.append(subtract(pts[i],multiply(labels[i,j],pts[j])))
    matrices = [[[0]*6 for _ in range(6)]] + [project(x) for x in pts]
    for j in range(m+1,len(graph)-1):
        a,b,*rest = [pts[i-1] for i in sorted(graph[j]) if i != len(graph)-1]
        assert rank(a+b+sum(rest,[]), prime) == 4
        matrices.append(project(a+b))
    matrices.append(identity(6))
    assert len(matrices) == len(graph)
    for x in matrices:
        assert multiply(x,x) == x and transpose(x) == x
    return len(matrices), distances(graph,m,matrices)


def obstruction():
    edges = list(combinations(range(4),2))
    h = (0,1,2)
    faces = [f for f in combinations(range(4),3) if f != h]
    graph, m, _ = incidence(4,edges,faces,h)
    assert len(graph)==22 and m==10
    assert distances(graph,m)==231
    # Verify the incidences used in the direct Desargues argument.
    q = {e:5+i for i,e in enumerate(edges)}
    A = [1,2,3]
    B = [q[i,3] for i in h]
    C = [q[tuple(t for t in h if t!=i)] for i in h]
    lines = {frozenset(graph[v] - {21}) for v in range(m+1,21)}
    for i in h:
        j,k = (i+1)%3, (i+2)%3
        assert {4,A[i],B[i]} in lines
        assert {A[j],A[k],C[i]} in lines and B[j] != C[i]
        assert {B[j],B[k],C[i]} in lines
    assert {C[0],C[2]} in lines and C[1] not in {C[0],C[2]}
    # Error coefficients in units of the relative error.
    line_to_pair = (1 + 1 + 2) // 2
    point_to_line = (1 + 1 + 2) // 2
    point_to_pair = point_to_line + line_to_pair
    collinear = 3 * point_to_line - 2  # maximum at the least line dimension
    independent = 3 + line_to_pair
    pair_intersection = 1 + 1 + 2
    image_loss = 1 + 3 * point_to_pair + 2 * pair_intersection
    excess = 2 * collinear + independent
    kernel = 3 * excess + independent
    assert (image_loss, excess, kernel) == (21, 13, 44)
    assert image_loss + kernel == 65
    # Audit the dimensional losses in the reverse construction separately.
    join = 3*3
    triple = 2*join+1
    pair_loss = 2+1
    axes_loss = 3+triple
    line_excess = 2+triple
    arrow_loss = pair_loss+line_excess+2*pair_loss
    face = line_excess+3*arrow_loss+axes_loss
    special = axes_loss+3*arrow_loss
    assert (face,special)==(133,112)


def permutations(k):
    n = 6*k
    a = [(i+1) % n for i in range(n)]
    b = []
    for i in range(n):
        v,j = divmod(i,3)
        h,u = divmod(v,k)
        b.append(3*((1-h)*k + (u+h) % k) + (-j) % 3)
    assert sorted(b) == list(range(n))
    assert sum(b[b[i]] != (i+3) % n for i in range(n)) == 6
    assert all(a[b[i]] != b[a[i]] for i in range(n))
    b[0], b[1], b[2] = b[1], b[2], b[0]
    orbit = [0]
    for _ in range(n-1):
        orbit.append(b[orbit[-1]])
    assert sorted(orbit) == list(range(n)) and b[orbit[-1]] == 0
    failures = sum(b[b[i]] != (i+3) % n for i in range(n))
    fixed = sum(a[b[i]] == b[a[i]] for i in range(n))
    assert failures <= 9 and fixed == 0
    # Rank of a permutation minus identity is n minus its cycle count.
    seen = set()
    defect = n
    for start in range(n):
        if start in seen:
            continue
        defect -= 1
        i = start
        while i not in seen:
            seen.add(i)
            i = (b[b[i]] - 3) % n
        assert i == start
    assert defect <= 7
    return failures, fixed, defect


def main():
    if not __debug__:
        raise RuntimeError("Assertions must be enabled.")
    if argv[1:] == ['--edges']:
        graph = example()[0]
        for i, nbrs in enumerate(graph):
            for j in sorted(nbrs):
                if i < j:
                    print(i, j)
        return
    assert not argv[1:] and __debug__
    for p in (2,3):
        count = 0
        for n in (3,4,5):
            pairs = list(combinations(range(n),2))
            for mask in range(1 << len(pairs)):
                exterior(n, {e for i,e in enumerate(pairs) if mask >> i & 1}, p)
                count += 1
        print(f"F_{p}: {count} two-distance assignments, 3 to 5 points.")
        triples, tight = joins(p)
        print(f"F_{p}: {triples} matrix triples, {tight} positive equalities in join bound. Transpose bound passed.")
    obstruction()
    print("22-vertex example: checked all 231 distances, the Desargues incidences and the 1/65 arithmetic.")
    count,pairs = positive()
    print(f"Cyclic order-two quotient: {count} idempotent 6-by-6 matrices over F_{prime}.")
    print(f"Every one of the {pairs} rank differences equals twice the BFS distance.")
    for data in [('', (), ''), ('a', ('', 'aA', 'aA'), 'Aa'), ('a', ('aa',), 'a')]:
        adj, m, _ = example(*data)
        distances(adj,m)
    print("Passed empty, backtracking/repeated and cyclic presentation cases.")
    adj, m, aux = example()
    print("Separation example: auxiliary vertices, edges, filled triangles =", aux)
    print(f"{m} points, {len(adj)-m-2} lines, {len(adj)} graph vertices, "
          f"{sum(map(len,adj))//2} graph edges.")
    print(f"All {distances(adj,m)} unordered distances agree with the formula.")
    vals = [permutations(k) for k in range(1,257)]
    print("k = 1 to 256: maximal relator failures, word fixed points and rank defect =",
          tuple(map(max,zip(*vals))))


if __name__ == "__main__":
    main()

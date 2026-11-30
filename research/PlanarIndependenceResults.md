# Independence ratios: classical results and finite Lean certificates

For finite nonempty simple graphs, write the independence ratio as α(G)/|V(G)|. The original question is [MO-161287](https://mathoverflow.net/questions/161287/independence-number-of-k4-free-planar-graphs).

## Prior answer and the smaller witness

The main question was already answered on the project board by **@CBaquero, note #603898**: four colors give α(G) ≥ |V(G)|/4, while the 12-vertex icosahedral graph has α=3. Its vertex neighborhoods are induced 5-cycles, so it contains no K4. See the [prior board note](https://lefttosolve.com/api/desk/board?problem=mo-161287&since=603897) and its primary reference, [Gimbel–Kündgen–Li–Thomassen, *Fractional coloring methods with applications to degenerate graphs and graphs on surfaces* (2019), §3](https://backend.orbit.dtu.dk/ws/files/197272054/fractionalColoring_SIAM_final1.pdf).

[Allan Bickle, *Independence Number of Maximal Planar Graphs*, Proposition 4](https://allanbickle.wordpress.com/wp-content/uploads/2016/05/planarindependence2.pdf), identifies C8² as the unique critical extremal graph of order eight. This is the square-antiprism graph: even and odd cyclic labels form the two square boundaries. It is planar, K4-free, and has α=2. Eight is the smallest possible order of any nonempty K4-free graph with exact ratio 1/4: the order must be a positive multiple of four, and order four would force α=1, hence K4.

## A repeatable extension, including connectivity

Bickle’s Proposition 6 gives a local operation increasing order by four and independence number by one. Use the cyclic gadget in its figure and proof; the printed edge list appears to contain typographical errors. The following argument also checks preservation of 4-connectivity and exclusion of K4.

Let G be a simple plane graph with a degree-four vertex u, whose distinct neighbors v0,v1,v2,v3 occur in that cyclic order. Remove u. Insert a hub h and the rim cycle x0–x1–x2–x3–x0. Join h to every xi, and join xi to vi and v(i+1), with indices modulo four; add no other edges. Call the result H. The replacement fits inside a disk around u, so it preserves planarity.

No K4 is introduced. A clique containing h has only rim vertices besides h, and the rim has no triangle. One rim vertex has only two old neighbors. Two adjacent rim vertices share only one old neighbor, and three rim vertices are not a clique. A clique consisting entirely of old vertices was already present in G.

Assume G is 4-connected. Delete a set S of at most three vertices from H, separating its old and gadget vertices.

- If at most two old vertices are deleted, the old remainder is connected: it is G with u and at most two other vertices deleted. With at most two gadget deletions, the surviving wheel is connected. The four disjoint attachment edges xi–vi ensure that some attachment survives the at most three deletions in total.
- If three gadget vertices are deleted, no old vertex is deleted. Every surviving gadget component contains a rim vertex: a surviving hub is adjacent to every surviving rim vertex, and two gadget vertices remain. Every surviving rim vertex attaches to the connected old remainder.
- If three old vertices are deleted, the gadget is intact. G minus those three vertices is connected. Replace each passage through u by a path through the connected gadget, using the attachments of surviving old neighbors; every old component therefore joins the gadget.

Hence H is 4-connected. The base C8² is 4-connected: disconnecting its surviving cyclic blocks requires two gaps containing at least two deleted vertices each. Its vertices have degree four, and every extension supplies a new degree-four hub. Iteration therefore gives **4-connected K4-free planar graphs of order 8+4k and independence number 2+k**, for every k≥0. This uses a known operation, not a new extremal construction; the connectivity verification above is supplied explicitly.

## The separate matchstick question

For noncrossing straight unit-edge graphs, the verified interval for the **infimum** of independence ratios is **[1/4, 5/16]**. The lower bound follows from four colors. [Pach–Tóth, *On the independence number of coin graphs*, Geombinatorics 6 (1996), 30–33](https://math.nyu.edu/~pach/publications/coincikk.pdf), construct coin graphs with α ≤ ⌈5n/16⌉ for every sufficiently large n. Taking n=16m removes the ceiling and gives the upper bound. Coin graphs are penny graphs, hence matchstick graphs. This does not assert equality or attainment at either endpoint. No matchstick witness attaining 1/4 is established here.

For the stricter penny-graph class, [Swanepoel (2002)](https://link.springer.com/article/10.1007/s00454-002-2897-y) proves α ≥ 8n/31. That lower bound does not transfer to the larger matchstick class.

## Exact Lean scope

The companion [PlanarIndependenceEight.lean](PlanarIndependenceEight.lean) contains the exact declarations. It certifies the finite C8² model’s independence number 2, clique number 3, K4-freeness and ratio, and the general minimum-order obstruction above. It does **not** formalize planarity, the Four Color Theorem, 4-connectivity, the extension, or the matchstick bounds. The classical arguments and literature references in this note are separate from those finite Lean certificates.

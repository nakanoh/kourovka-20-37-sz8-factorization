# Kourovka 20.37 | Two factorizations of Sz(8) and a larger order range

## Statement

Write $F(G)$ if every factorization $|G|=ab$ of the order of a finite group can be realized by two subsets $A,B$ with $|A|=a$, $|B|=b$ and $AB=G$. Since $|G|>0$, neither factor can be zero. This is exactly the predicate inside [the fixed source, line 47](https://github.com/google-deepmind/formal-conjectures/blob/d3dbc6f0a6e87ee69238d653b045db30ca5a6c63/FormalConjectures/Kourovka/20_37.lean#L47). The multiplication map is automatically bijective by counting.

**Main result.** The Suzuki group $Sz(8)$ admits factorizations of sizes $70$ and $416$, and of sizes $140$ and $208$. These bring the best public count we located from six to **all eight** exceptional unordered pairs. With subgroup lifts included, this covers all 28 unordered pairs including the unit case.

**Consequence.** Every finite group whose nonabelian composition factors have orders at most **58,799** has $F(G)$. In particular, every group of order at most 58,799 has this property. Equivalently, the order of a smallest counterexample, if any exists, is at least **58,800**. No counterexample at that order is asserted. The unrestricted problem remains open in this investigation.

### Numerical comparison

* [JUrban/kour1cl, September 2026](https://github.com/JUrban/kour1cl/blob/290fc829d2be01cab8a1784d006bfc0250d7f11c/reports/20.37_subset_factorizations.md) lists 70 and 140 as the two remaining smaller sizes in the row for order 29,120. Its closing paragraph describes searches of up to 300,000 random choices.
* [TRBF/kogaion, December 2026](https://github.com/TRBF/kogaion/blob/13da46433a413458e2ae723002f28a1085dd8710/problems/kourovka-20-37-hooshmand-subset-factorization/compute/report.md) already reports the bound below 29,120 and the four later $L_2$ groups through $L_2(47)$, among others. The report supplies no exceptional pair in $Sz(8)$. The other ten simple groups in our table are independent replications. The increase in the uniform ceiling from 29,119 to 58,799 comes from completing the eight pairs for $Sz(8)$.

## Two short independent witnesses

Use the generators $T,D,J$ in the order of the Suzuki model below. Words multiply from left to right as group expressions, with the rightmost letter acting first. An empty word is the identity. In each row take the lists $X,Y$ from the linked file and form
$$
A=\{h^r j^s x:0\le r<R,\ 0\le s<S,\ x\in X\},\qquad
B=\{yk^t:y\in Y,\ 0\le t<U\}.
$$

| Word file | $h$ | $j$ | $k$ | $(R,S,U)$ | List lengths | Sizes of A and B |
|---|---|---|---|---|---|---|
| [sz70.json](sz70.json) | $D$ | $J$ | $DTJDTJDTD$ | 7, 2, 13 | 5, 32 | 70, 416 |
| [sz140.json](sz140.json) | $TJD$ | $DTDTJDDTT$ | $D$ | 13, 4, 7 | 4, 20 | 208, 140 |

The [first](sz70.py) and [second](sz140.py) word checks use the same small algorithm, independent of the general permutation verifier. They reconstruct the 65-point generators with field logarithms. Enumerating the ambient group by right multiplication, the algorithm compares permutations in full whenever images of the points $64,0,8$ collide. This yields 29,120 permutations distinguished by those triples. For each row, it checks both subset sizes. Evaluating all 29,120 products of the displayed words on the three points gives exactly those 29,120 different triples. Thus $AB$ equals the whole group. Use $B^{-1}A^{-1}$ to reverse either orientation. This proof of the two pairs needs neither the small simple group list nor any earlier factorization theorem.

### How the 70 by 416 witness was found

For the exceptional size 70 the search exploited the order-three automorphism induced by squaring each coordinate over the field of eight elements. The subgroups $H=\langle D,J\rangle$ and $K=\langle DTJDTJDTD\rangle$ have orders 14 and 13 and are invariant under that automorphism. Their 160 double cosets decompose into ten fixed labels and fifty orbits of length three. Choose two fixed elements in $X$ and one three-element orbit. In $Y$ use five fixed elements and nine three-element orbits. The two by five fixed products must cover the ten fixed labels exactly. The other three rows paired with the five fixed columns use five whole orbits. The remaining nine column orbits must account for the last 45 label orbits, five per column orbit. This gives a smaller exact cover search. Only the resulting words are required to verify the result.

### Prior result and input theorems

1. [R. Bildanov, V. Goryachenko and A. Vasil’ev (2020), Theorem 3, p. 3](https://arxiv.org/pdf/2005.12003#page=3), abbreviated BGV, gives 10,000 for the nonabelian composition factor ceiling. The body of the paper uses an inclusive inequality. [Journal version](https://doi.org/10.33048/semi.2020.17.046). We use this theorem for the initial range and for the small subgroups below. We use their double coset technique to discover new certificates.
2. We use the list of small nonabelian simple groups from [M. Hall Jr. (1972), J. Algebra 20, 98–102](https://doi.org/10.1016/0021-8693(72)90090-7), cross-checked against the [table of orders under 100,000](https://en.wikipedia.org/wiki/List_of_finite_simple_groups). The next order after 9,828 is 12,180. Thus the earlier guarantee automatically extends to 12,179. There are **eleven** isomorphism types with orders strictly between 10,000 and 58,800. In particular there are two at 20,160. Both are handled. The first order outside this list is 58,800, attained by $L_2(49)$.
3. We use the standard projective groups and their orders, including [the Suzuki ovoid on 65 points in the ATLAS](https://gaetan.chenevier.perso.math.cnrs.fr/ALG1/ATLAS.pdf#page=62) and the identification of $U_4(2)$ with $PSp_4(3)$, also displayed in the table above. No table of maximal subgroups is required.

These are mathematical inputs. The verifier recomputes the groups and concrete subgroups and checks the products. It does not prove the classification, BGV's initial theorem or the identifications of the standard models.

## Reductions

Inversion gives $G=B^{-1}A^{-1}$, so it is enough to consider $a\le b$.

**Lifting a subgroup.** If a subgroup $M$ of order $d$ has $F(M)$ and $a$ divides $d$, take $M=AC$ with $|A|=a$. Choose a right transversal $T$ with $G=MT$. The distinct right cosets make $|CT|=|C||T|=b$ and $G=A(CT)$. Inversion takes care of the case where $b$ divides $d$. This is BGV Lemma 2.2. The largest subgroup order used below is 2,520, so BGV applies to every such $M$.

**Extensions.** For $N$ normal, let $m=|N|$, $c=\gcd(a,m)$ and $e=m/c$. Then $e$ divides $b$ since it is coprime to $a/c$ and $m$ divides $ab$. Given $F(N)$ and $F(G/N)$, choose $N=CD$ of sizes $c,e$, and lift a quotient factorization of sizes $a/c,b/e$ to representative sets $U,V$ in $G$. Normality gives $G=UNV=(UC)(DV)$. Each side has the required size by distinct cosets. By induction over a composition series, $F(G)$ follows from the corresponding property for the simple factors. This is BGV Lemma 2.1. A cyclic group of prime order has only trivial factor pairs.

**Exceptional pairs.** The entries H, K in each rectangle generate subgroups $H,K$ of coprime orders $h,k$. With $X,Y$ the two lists in the same record, the desired subsets are $A=HX$ and $B=YK$. For search, every double coset $HzK$ has exactly $hk$ points since $H$ intersects $zKz^{-1}$ trivially. Label each group element by its double coset. For a chosen trial list $X$, each possible column $y$ gives the labels of $xy$ for $x$ in $X$. Discard columns with collisions, then select columns covering every label once. This produces the two lists. Search choices and solver performance do not enter the conclusion. The independent checker expands $HX$ and $YK$, tests their actual cardinalities and compares the entire set of products with the entire model group.

## Coverage

The last column gives each smaller factor realized by a direct certificate. Every other pair has a lift from one of the displayed subgroup orders.

| Group | Order | Certified subgroup orders | Direct smaller factors |
|---|---:|---|---|
| $L_2(29)$ | 12,180 | 406, 30, 28, 60 | 21, 35, 42, 70, 84, 87, 105 |
| $L_2(31)$ | 14,880 | 465, 30, 32, 60, 24 | 40, 48, 62, 80, 120 |
| $A_8$ | 20,160 | 2,520 | All lift |
| $L_3(4)$ | 20,160 | 960, 360, 168 | 35, 70, 140 |
| $L_2(37)$ | 25,308 | 666, 36, 38, 12 | 57, 148 |
| $U_4(2)$ | 25,920 | 960, 648, 576 | All lift |
| $Sz(8)$ | 29,120 | 448, 14, 52, 20 | 35, 40, **70**, 80, 91, 104, **140**, 160 |
| $L_2(32)$ | 32,736 | 992, 66, 62 | 12, 24, 44, 48, 88, 93, 96, 176 |
| $L_2(41)$ | 34,440 | 820, 40, 42, 24, 60 | 28, 35, 56, 70, 105, 120, 123, 140 |
| $L_2(43)$ | 39,732 | 903, 42, 44, 12 | 28, 33, 66, 77, 84, 86, 154, 172 |
| $L_2(47)$ | 51,888 | 1,081, 46, 48 | 69, 92, 94, 138, 141, 184, 188 |

For each $n$ the verifier enumerates every divisor $a$ up to $\lfloor\sqrt n\rfloor$, including 1. It computes the complement of the liftable pairs and requires that exact inventory of direct records with no omissions. The inventory accounts for 313 unordered pairs. There are 257 lifts using 39 certified subgroups and 56 direct constructions. Direct constructions test 1,722,196 ordered products. Inversion covers both orientations. Together with the reductions and the input theorems this proves the stated claim.

## Reconstructing the standard models

Permutations in the certificate are hex strings with one byte per point, in increasing order starting at point zero. Multiplication composes the right operand first. The ambient group generators are defined independently in the checker. It closes them under multiplication starting with the identity. A finite monoid of permutations is a group since every element has a positive power equal to the identity. Each generator set sits inside the indicated permutation model and the checker obtains the full order. The usual orders for the projective groups also follow by counting bases or orthonormal bases and dividing out the scalar center. More explicitly the linear order is $\prod_{i=0}^{d-1}(q^d-q^i)/((q-1)\gcd(d,q-1))$ for $PSL_d(q)$, and $|PSU_4(2)|=2^6(2^2-1)(2^3+1)(2^4-1)=25,920$.

* In characteristic two the fields of size 4, 8 and 32 use the polynomial basis modulo $t^2+t+1$, $t^3+t+1$, $t^5+t^2+1$ respectively. The coefficient of $t^i$ occupies bit $i$. The first two polynomials have no root and the last has neither a linear nor an irreducible quadratic factor over the binary field.
* $L_2(q)$ acts on the projective line, in field order followed by infinity. The generators are translations by a prime-field basis and inversion with a minus sign. All have determinant-one representatives.
* $A_8$ uses the cycles $(0,1,i)$ for $2\le i\le7$.
* $L_3(4)$ and $U_4(2)$ use projective points sorted lexicographically after normalizing the first nonzero coordinate to 1. The former uses elementary transvections. The latter uses $u\mapsto u+h(u,v)v$ for the standard Hermitian form $h(u,v)=\sum u_i v_i^2$ and isotropic $v$. Here $h(v,v)=0$ because $v$ has even support. The cross terms cancel in characteristic two and the rank-one determinant formula gives determinant 1.
* For $Sz(8)$ use points $(1,x,y,x^6+xy+y^4)$ in lexicographic order of $(x,y)$ followed by $(0,0,0,1)$. The generators $T,D,J$ in that order are $(u,x,y,z)\mapsto(u,x+u,y+x,z+x+y+u)$, diagonal scaling by $(1,t,t^5,t^6)$ and coordinate reversal. These are invertible linear maps and the checker tests that they permute the ovoid after normalization. Their projective closure has order $8^2(8^2+1)(8-1)=29,120$.

## Audit and formalization scope

Run `python3 sz70.py` and `python3 sz140.py` for the short certificates alone, including five mutations each, then `python3 verify.py` for the full inventory. The 30 negative controls delete a subgroup in each model, delete a direct pair in each of nine models with rectangles, replace a representative by a different genuine group element in those nine models, and insert a spurious Suzuki omission. The nine representative mutations fail the complete product test despite preserving factor cardinalities. The log records the totals.

The primary formal targets are the 70 by 416 and 140 by 208 products in the explicit 65-point permutation model. One can prove the group order from a finite normal-form list closed under the generators, then check injectivity of the product triples by splitting over 70 or 208 rows. A proved finite permutation checker can compress calculations by verifying disjoint double cosets and the labels of representatives, or by enumerating products with indexed tables. For a kernel proof the latter should be chunked. The larger certificate belongs in proof-side data split among modules. Statement files can define the models, the common predicate and a short list of sizes. A general lifting lemma is a separate formal target. The universal ceiling also needs formal small-group classification and the initial BGV range, or a substitute proof. The present certificate alone is insufficient for that much larger formal target.

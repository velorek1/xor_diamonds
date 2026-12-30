# Inherited components in modular XOR arrays

**Expository note · Modular XOR Diamonds**

The theorem stated below has been formalised and checked in Lean 4. See [the final theorem](XorDiamonds/MainTheorem.lean) and [build instructions](README.md#verify-the-proof). No claim of originality or independent peer review is made.

Raúl initiated the project and explored the patterns in code. ChatGPT helped develop the argument and wrote the note and Python verifier. Claude contributed review comments and test reports. Codex developed the Lean formalisation.

**Two ways to check the argument.** The [Python verifier](verify_inheritance.py) checks template coverage for the five representative moduli, floods the local patches, and checks their occupied sites and counting corrections. The run at d = 1009 tests generated patches only. It is an extra check outside the finite reduction.

The Lean proof also covers X isolation, the binary relations, the finite reduction and global composition. It does not depend on running the Python script.

## 1. Statement

Let d be odd and at least 5. Let m be the multiplicative order of 2 modulo d and let B = 2^m. Thus B ≥ 8. Use the **least** such m throughout.

On a finite nonempty rectangle R of consecutive nonnegative integer coordinates define

    r(x,y) = (x XOR y) mod d.

Use x increasing to the right and y increasing downwards. Zeros are live. Two distinct live sites are adjacent at Chebyshev distance one (sides or corners). Discard the exterior, with no wrap. For a live component C define

* P = number of its sites.
* E = number of undirected horizontal or vertical edges with one endpoint in C and the other labelled +1 or −1 modulo d.
* D = number of unit squares, specified by their four sites in row order, labelled (0,1,1,0) or (−1,0,0,−1), with both zeros in C.

Replace each site (x,y) of R by the complete tile (Bx+u,By+v), 0 ≤ u,v < B, keeping the global coordinate origin. Evaluate the same r on the resulting rectangle.

**Theorem.** All samples (Bx,By) for (x,y) in C belong to one fine component C′, which contains no samples from other components. Its counts satisfy

    P′ = 2BP + 2E − 4D
    E′ = 4BP + 9E − 12D
    D′ =  BP +  E − D.

The claim excludes fine components without samples. It applies again to C′ on the enlarged rectangle.

## 2. Interior of one tile

The residue of a fine pixel in a tile labelled a is a + (u XOR v) modulo d, by splitting high and low bits and using B ≡ 1. Reflecting one coordinate complements the low-bit XOR, replacing it by B−1 minus its value.

For a zero tile the two diagonals form an eight-connected X with 2B sites. The diagonals are disjoint because B is even, and touch at the centre. Any neighbour of the main diagonal has coordinate difference 0, 1 or 2 in absolute value.

* At difference one the XOR is 2^k−1, where 1 ≤ k ≤ m. It vanishes modulo d only for k=m, at the central crossing on the second diagonal.
* At difference two the XOR is 2(2^k−1), with 1 ≤ k < m, by removing the common low bit. It cannot vanish because d is odd and m minimal.

Reflection handles the other diagonal. Thus no extra live pixel inside the tile touches the X.

Only difference one enters the horizontal and vertical contact count for the main diagonal. Here 2^k−1 ≡ 1 requires m to divide k−1, so k=1. The value −1 is impossible. Each diagonal site has one qualifying horizontal and one vertical contact, obtained by toggling the low bit, giving 4B in total after reflection. The difference-two expression need not avoid ±1.

Consecutive main-diagonal sites starting at an even index give exactly B/2 special squares, with B/2 more after reflection. Opposite arms cannot give a mixed diagonal pair since x+y has opposite parity on them. The isolated contribution is (2B,4B,B).

## 3. Complete list of local cases

Write a coarse square in row order as (a,b,c,e). Advancing x and y toggles masks 2^k−1 and 2^l−1 respectively. If k=l then a=e and b=c. If k<l, the low k bits of x XOR y are one followed by k−1 zeros. Flipping them changes the integer by −1. On the other row the longer mask has complemented those bits, so the change is +1. Transpose for l<k. Thus at least one relation holds modulo d.

    a=e, b=c
    b=a−1, e=c+1
    c=a−1, e=b+1

Requiring at least one zero gives ten templates with t ranging over all residues.

1. (0,t,t,0) and (t,0,0,t).
2. (a,a−1,c,c+1) with (a,c) from (0,t), (1,t), (t,0), (t,−1).
3. The four transposes of group 2.

This is an over-approximation. No converse about realisability is needed. A side containing a zero and an arbitrary label is available in every orientation by restricting group 1.

## 4. Local certificate

At each vertex of the tiling take the nearest 3 × 3 pixel corner of each incident tile, omitting absent tiles. Call their union the vertex patch. In inward offsets i,j from the corner, the label is the tile value plus σ(i XOR j), with σ = +1 in NW and SE and −1 in NE and SW. This follows by complementing exactly one coordinate in the latter quadrants.

An interior vertex meets four tiles. On a straight boundary of the rectangle it meets two tiles sharing a side, and at a corner it meets one. These are precisely the full, side and singleton cases. A rectangular crop cannot produce a three-tile vertex.

The verifier floods from all incident zero-tile corners inside the patch. It establishes these statements for singles, sides and full squares.

* A singleton contributes its three X pixels for a zero tile and nothing otherwise.
* A side gives the singleton sets plus a pair (0,1),(1,0) in the nonzero tile exactly when the labels are zero and b = −σ, with σ taken there. This is the attaching end of an eligible edge. The sign switches at the opposite end.
* A full patch gives the union of its four side floods. Each extra pair is connected to its anchor X. A patch with no zero seed contributes nothing by definition.

Count only terms wholly inside the patch, with E measured against all labels there. The following are increments above singles, followed by a correction above the sum of side increments.

| Local event | ΔP | ΔE | ΔD |
|---|---:|---:|---:|
| Ineligible side end | 0 | 0 | 0 |
| Eligible end without a pair | 0 | 1 | 0 |
| Eligible end with a pair | 2 | 8 | 1 |
| Full square correction for either D pattern | −4 | −12 | −1 |
| Any other full square correction | 0 | 0 | 0 |

At an attaching end E gains one X contact, six internal pair contacts and one contact back. At a shared vertex four attaching ends predict (8,32,4), but two distinct pairs contribute (4,20,3) including the central square. The difference is the correction above.

### Finite reduction

Each template entry is a constant from {−1,0,1} or t plus such a constant. For offsets 0 through 2 the XOR is at most 3. All label decisions therefore compare c or t+c, |c| ≤ 4, with s in {−1,0,1}. Even the two flanking labels in D are each tested against a specified sign. Coordinate equality and set operations introduce no other label tests.

For d ≥ 13 the constant tests reduce to ordinary integer equality. Variable tests ask whether t ≡ s−c, with s−c in [−5,5]. The eleven possibilities are distinct and there is a remaining generic class. Testing d=13 covers all twelve behaviours for every template. Deduplication is harmless because identical label tuples give the same decisions. Check 5,7,9,11 separately. The run at 1009 is redundant.

## 5. Composition lemma

**Partition the changes rather than partitioning the components.** Begin with the disjoint list of X sites and internal E edges and D squares from Section 2, one list per zero tile. A baseline E edge remains valid since its other endpoint has a fixed nonzero residue. Baseline D squares also persist.

For each C form U from its X sites and the pairs supplied by its eligible edges, counting each pixel once. Two facts suffice.

**A. U is exactly C′.** X sites in adjacent zero tiles touch at corners, including for diagonal neighbours. Every added pair touches its anchor X. Thus U is connected. If a pair has two anchors, they are incident to the same vertex and belong to the same coarse component.

Suppose a live path first leaves U. If the last site inside is an X pixel, Section 2 excludes a departure within the tile. To cross a seam it must be a tile corner, since those are the only X pixels on the boundary. All its neighbours are in that vertex patch. If the last site is an attachment pixel, its offsets are at most one, so again every neighbour is in that patch. In either case the local flood already includes the alleged next site. Every zero anchor in that patch belongs to C since all incident tiles are mutual eight-neighbours. The union check therefore places that site in U, a contradiction. This argument also applies to cropped side patches and singletons. A patch with no incident zero cannot acquire an attachment from another vertex since pairs lie within two layers of their own vertex and B ≥ 8. In particular no other component's sample lies in U.

**B. Each change to the baseline has a unique vertex owner.** A new population term is an attachment pixel. An added E edge or D square either contains an attachment pixel or uses only X sites as its live endpoints. In the first case its whole support is within one step of the attachment and therefore inside one vertex patch. In the second case the term must cross a tile boundary, since all internal X-only terms were already counted. Any X site participating in a crossing is on a tile edge and hence at a corner. Its whole edge or square lies within one step of that corner. This covers crossings of two seams as well.

Patches of distinct vertices are disjoint because each extends only three pixels into a tile and B ≥ 8. Thus each additional term belongs to exactly one patch. Conversely, restricting U to a patch gives precisely its certified flood by Section 4 and separation from other vertices. Subtracting the singleton counts there removes exactly its wholly internal baseline terms. Baseline terms straddling a patch rim stay in the original list and are never subtracted or re-added. This establishes additivity without any hypothesis about the topology of C or about telescoping over arbitrary crops.

For a fixed eligible side, the nonzero tile has the same label b at both ends. Moving along the side from one vertex to the other reverses exactly one local coordinate, so σ changes sign. Since b is +1 or −1 and these residues are distinct, exactly one end satisfies b = −σ. Thus the two ends contribute (2,8,1) + (0,1,0) = (2,9,1). Each special square gives exactly one corrected vertex. Adding P(2B,4B,B), E(2,9,1) and D(−4,−12,−1) proves the stated formula subject to the finite certificate.

## 6. Reproduction and limits

Run `python3 verify_inheritance.py` with Python 3.9+ and assertions enabled. The complete source is included below. The checker enumerates all four labels independently for the five required moduli and asserts that filtering by the three relations and the zero condition gives exactly the template set. Expected counts for 5, 7, 9, 11, 13 and 1009 are respectively 37, 57, 77, 97, 117 and 10,077.

**Negative control.** In a temporary copy, remove `,(t,-1)` from the generator’s list of pairs. At d = 5 this removes six of the 37 windows. One missing window, (3,2,4,0), occurs at (x,y) = (0,3). The local tests alone still pass on the remaining 31 windows. The separate coverage assertion rejects the shortened list before the flood tests begin. This checks that the verifier detects an omitted family as well as errors within a tested patch.

Reproduce the control in a POSIX shell without editing the original file. The expected result is an assertion failure labelled `coverage` at d = 5.

```sh
sed 's/,(t,-1)]/]/' verify_inheritance.py | python3 -
```

The proof is for minimal B and odd d ≥ 5. Modulo three the attachment can escape. On [0,8)² the origin component has counts (20,56,11), predicting 228 pixels at ×4 under the excluded formula, whereas the direct count is 256. No conclusion about a continuum dimension is needed here.

## Appendix · executable local certificate

```python
"""Finite vertex check for the modular XOR component law. Python 3.9+."""
from itertools import product
from functools import lru_cache

SIDES = ((0,1),(2,3),(0,2),(1,3))
SIGNS = (1,-1,-1,1)
OFF = tuple(product(range(3),repeat=2))

def windows(d, values):
    out = set()
    for t in values:
        out.update([(0,t,t,0),(t,0,0,t)])
        for a,c in [(0,t),(1,t),(t,0),(t,-1)]:
            out.add((a,a-1,c,c+1))
            out.add((a,c,a-1,c+1))
    return {tuple(v%d for v in w) for w in out}

def xy(k,i,j):
    return (i if k%2 else -1-i, j if k//2 else -1-j)

def check(d,values):
    @lru_cache(None)
    def patch(w):
        r,seed = {},set()
        for k,t in enumerate(w):
            if t is None:
                continue
            for i,j in OFF:
                r[xy(k,i,j)] = (t+SIGNS[k]*(i^j))%d
            if t==0:
                seed.add(xy(k,0,0))
        s = seed.copy()
        q = list(s)
        for x,y in q:
            for i,j in product((-1,0,1),repeat=2):
                p = x+i,y+j
                if r.get(p)==0 and p not in s:
                    q.append(p)
                    s.add(p)
        e = h = 0
        for x,y in s:
            for i,j in [(0,1),(0,-1),(1,0),(-1,0)]:
                e += r.get((x+i,y+j)) in (1,d-1)
            for i in [-1,1]:
                h += ((x+i,y+1) in s and r.get((x+i,y)) ==
                      r.get((x,y+1)) == i%d)
        return s,(len(s),e,h)

    cases = windows(d,values)
    if d <= 13:
        # Enumerate four independent entries, bypassing the templates.
        expected = set()
        for a,b,c,e in product(range(d), repeat=4):
            if 0 not in (a,b,c,e):
                continue
            if ((a==e and b==c) or
                (b==(a-1)%d and e==(c+1)%d) or
                (c==(a-1)%d and e==(b+1)%d)):
                expected.add((a,b,c,e))
        assert cases==expected, ("coverage", d, sorted(expected-cases)[:3])
    for w in cases:
        def sub(ids):
            return patch(tuple(v if k in ids else None for k,v in enumerate(w)))
        singles = [sub([k]) for k in range(4)]
        for k,(sites,_) in enumerate(singles):
            diag = {xy(k,i,i) for i in range(3)} if w[k]==0 else set()
            assert sites==diag
        pred = [sum(a[i] for s,a in singles) for i in range(3)]
        union = set()
        for a,b in SIDES:
            if w[b]==0:
                a,b=b,a
            eligible = w[a]==0 and w[b] in (1,d-1)
            active = eligible and (w[b]+SIGNS[b])%d==0
            s,obs = sub([a,b])
            want = singles[a][0] | singles[b][0]
            if active:
                want.update((xy(b,0,1),xy(b,1,0)))
            assert s==want,(w,a,b,s,want)
            union.update(s)
            for i,v in enumerate((2*active, int(eligible)+7*active, int(active))):
                assert obs[i]==singles[a][1][i]+singles[b][1][i]+v,(w,a,b,obs)
                pred[i]+=v
        shared = w in [(0,1,1,0),(d-1,0,0,d-1)]
        if shared:
            pred = [x-y for x,y in zip(pred,(4,12,1))]
        s,obs = patch(w)
        assert s==union and tuple(pred)==obs,(w,pred,obs)
    return len(cases)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    for d in (5,7,9,11,13,1009):
        print(d,check(d,range(d)),"distinct windows")
    print("All checks passed")
```

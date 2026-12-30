# Modular XOR Diamonds · local verification record

30 December 2026. The baseline is [commit 7068bc9](https://github.com/velorek1/xor_diamonds/tree/7068bc997627aa671bb5f6a4a513f25c7c6e51fa). All 48 compared project files matched the local build inputs byte for byte, including the Lean modules, Audit.lean, lakefile.toml, lean-toolchain and lake-manifest.json. The archived Pond.lean and XOR-audit.md matched the earlier local copies. This revision changes those two standalone files only. The build used the local project with its existing cache.

Revised Pond.lean SHA-256 — `053a97839940d814b3632b5c0b26b8c7842c607df78a10073998dfe9261d339c`.

## Scope

For every odd d ≥ 5, use the least power of two B > 1 congruent to 1 modulo d. Refine a finite nonempty rectangle of nonnegative lattice coordinates by B in each direction. Every eight-connected zero component of (x XOR y) mod d has exactly one descendant containing its samples and no foreign samples. The counts for that descendant obey the three equations in XorDiamonds.MainTheorem. Components without parent samples are outside the claim.

## Reproduction

Use Elan and Git with the pinned project. Copy the revised Pond.lean to the project root alongside Audit.lean. Run the following in that directory.

```sh
lean --version
lake --version
sha256sum lake-manifest.json
lake exe cache get
lake build
lake env lean -t0 Audit.lean
lake env lean -t0 Pond.lean
```

The cache command is optional. This review reused the installed dependencies and incremental Lake build. The new example was compiled separately from source.

- Lean 4.24.0, commit 797c613eb9b6d4ec95db23e3e00af9ac6657f24b
- Lake 5.0.0-src+797c613
- Mathlib v4.24.0, commit f897ebcf72cd16f89ab4577d0c826cd14afaafc7
- SHA-256 of lake-manifest.json — 3281924d4dba94d09f0eb6c1d57d88dea2bdbdb9358021c190f84c864222dda8
- Lake build completed successfully (1,168 jobs).
- The dependency reports for component_substitution, exact_substitution and the six declarations audited in the revised Pond.lean each list only propext, Classical.choice and Quot.sound.
- The following scan returned no matches in the project sources including the revised Pond.lean. It is a supplementary check, not a proof of semantic fidelity.

```sh
grep -Enw 'sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|notation|instance|infixl?|infixr|macro|syntax|ofReduceBool' *.lean XorDiamonds/*.lean
```

## Concrete test in Lean

The example uses the eight-site ring inside [25,31) × [1,7), with absolute coordinates. Lean checks the initial component, counts (8,24,4), and exact sample membership at the next three scales. The successive triples (P, E, D) are (8, 24, 4), (288, 680, 148), (9984, 22776, 5140) and (344480, 782280, 177380).

`same_crop` proves that two successive 16× enlargements give exactly the rectangle obtained at 256×. `nonminimal_fails` uses the sample of (27, 2) to identify its unique component. For the same initial counts the one-step expression evaluated at 256 gives 4,128, whereas applying the scale-16 theorem twice gives 9,984. This is a counterexample to allowing arbitrary congruent scales in the same one-step expression.

One can see the change inside a tile of label zero. The live pixel (7, 8) touches (7, 7) because 7 XOR 8 is 15, a multiple of five. In a 16×16 tile (7, 8) lies on the other diagonal. In a 256×256 tile it lies off both diagonals. The large X therefore has a live neighbour outside it even in the tile interior.

Lean checks the initial ring and its counts directly. The descendant counts use the general theorem.

## Open for review

Does the formal statement match the intended geometry? Is this exact update known, or does it follow readily from an existing result? The checks here do not establish priority, significance or expert peer review.

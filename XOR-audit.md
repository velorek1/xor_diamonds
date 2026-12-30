# Modular XOR Diamonds · local verification record

30 December 2026. This record covers the local XorDiamonds project and the standalone Pond.lean example. It does not certify the current contents of a remote repository.

## Scope

For every odd d ≥ 5, use the least power of two B > 1 congruent to 1 modulo d. Refine a finite nonempty rectangle of nonnegative lattice coordinates by B in each direction. Every eight-connected zero component of (x XOR y) mod d has exactly one descendant containing its samples and no foreign samples. The counts for that descendant obey the three equations in XorDiamonds.MainTheorem. Components without parent samples are outside the claim.

## Reproduction

Use Elan and Git with the pinned project. Copy Pond.lean to the project root alongside Audit.lean. Run the following in that directory.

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
- The dependency reports for component_substitution, exact_substitution and all four Pond theorems each list only propext, Classical.choice and Quot.sound.
- The following scan returned no matches in the original project sources. It is a supplementary check, not a proof of semantic fidelity.

```sh
grep -Enw 'sorry|sorryAx|admit|axiom|native_decide|unsafe|implemented_by|extern|notation|instance|infixl?|infixr|macro|syntax|ofReduceBool' *.lean XorDiamonds/*.lean
```

## Concrete test in Lean

The example uses the eight-site ring inside [25,31) × [1,7), with absolute coordinates. Lean checks the initial component, counts (8,24,4), and exact sample membership at the next three scales. The populations are 8, 288, 9,984 and 344,480. For the same initial counts the one-step expression evaluated at 256 gives 4,128, whereas applying the scale-16 theorem twice gives 9,984. This is a counterexample to allowing arbitrary congruent scales in the same one-step expression.

The proof of the descendant counts uses the general theorem. It is a concrete application, not an independent derivation of that theorem.

## Open for review

Does the formal statement match the intended geometry? Is this exact update known, or does it follow readily from an existing result? The checks here do not establish priority, significance or expert peer review.

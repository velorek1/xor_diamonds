# Modular XOR Diamonds

How many pixels will a shape gain when you draw the pattern at a finer scale? This Lean 4 project proves an exact counting rule for the connected shapes inherited from a coarser grid.

![A gold ring of 288 connected pixels surrounded by teal XOR diamonds](assets/diamond.png)

*The gold shape contains 288 pixels. It grew from a ring of eight. The image shows a crop of the modulus-five pattern.*
## Research preprint

📄 [Component Inheritance and Exact Counting Laws in Modular XOR Arrays](xor-diamonds.pdf)

A six-page mathematical account of the theorem, its proof,
worked examples and counterexamples, accompanied by a
Lean 4 formalisation.

This preprint has not undergone independent peer review.
Mathematical priority remains open.

[LaTeX source](paper/)
## From a line of C to a counting rule

The project began with an experiment in computer graphics. Light a pixel at column `x` and row `y` when

```c
((x ^ y) % d) == 0
```

Here `^` is bitwise XOR. Pixels that touch at a side or corner belong to the same connected component. For an example, start with the component containing (27, 2) in the 32 × 32 grid starting at (0, 0), using d = 5. Multiply the grid dimensions and the seed coordinates by 16 at each step, then apply the same rule again.

| Grid width | Pixels in the component |
|---:|---:|
| 32 | 8 |
| 512 | 288 |
| 8,192 | 9,984 |
| 131,072 | 344,480 |

The theorem explains how to predict these counts without drawing the larger grids.

## The theorem

Choose any odd divisor d ≥ 5. Let B be the smallest power of two greater than 1 that leaves remainder 1 when divided by d. For example, both 5 and 15 give B = 16.

Use any finite nonempty rectangle of nonnegative integer coordinates. The exterior is ignored. Refine each site (x, y) into a B × B tile starting at (Bx, By), keeping absolute coordinates. Each original component has a unique descendant containing all its scaled samples and no samples from other components. New components without samples are outside the claim.

Label each site with its XOR remainder. For a component, count

- **P** — its live pixels.
- **E** — its side contacts with sites labelled 1 or d − 1, counting each edge once.
- **D** — 2 × 2 windows with labels (0, 1, 1, 0) or (d − 1, 0, 0, d − 1) in row order, with both zeros in the component.

The descendant has counts

```text
P′ = 2BP + 2E −  4D
E′ = 4BP + 9E − 12D
D′ =  BP +  E −   D
```

For the eight-pixel ring, (P, E, D) = (8, 24, 4), giving 32 × 8 + 2 × 24 − 4 × 4 = 288.

The proof counts the two diagonals inside each inherited tile, then accounts for extra pixels near tile corners. A finite local check and a separate argument about connectivity establish how these contributions fit together.

## Verify the proof

Install [Elan](https://lean-lang.org/install/manual/) and Git. From the repository root, run

```sh
elan toolchain install leanprover/lean4:v4.24.0
lake exe cache get
lake build
lake env lean -t0 Audit.lean
lake env lean -t0 Pond.lean
```

Lean and Mathlib are pinned to 4.24.0. The first build needs network access and disk space for dependencies. The cache command downloads precompiled dependencies and can be skipped if building them locally.

The audit prints the theorem and its axiom dependencies. For both `XorDiamonds.component_substitution` and `XorDiamonds.exact_substitution`, the expected list is `[propext, Classical.choice, Quot.sound]`.

## Where to start reading
- [Mathematical proof](XOR-inheritance.md)
- [Standalone Python verifier](verify_inheritance.py)
- [Definitions](XorDiamonds/Definitions.lean) and [the main theorem](XorDiamonds/MainTheorem.lean)
- [Finite reduction](XorDiamonds/FiniteReduction.lean) and [local certificate](XorDiamonds/LocalCertificate.lean)
- [No mergers](XorDiamonds/NoMerger.lean) and [global counts](XorDiamonds/PhysicalBalance.lean)
- [Counterexample for d = 3](XorDiamonds/Counterexample.lean)

## Background

Raúl ([@velorek1](https://github.com/velorek1)) began the graphics experiment and directed the investigation. ChatGPT and Claude contributed to the mathematical discussion and checks. Codex developed the Lean formalisation. The related [Xenogenesis demo](https://github.com/velorek1/xenogenesis) explores the visual side of the project.

Lean checks the formal result. The question of prior work remains open. References to related results and feedback on the correspondence between the statement and the code are welcome.

import XorDiamonds.Definitions

/-! Executable counters. The only parameter needed for modular equality is
a nonzero modulus. The agreement proof is pointwise for any set of sites. -/
namespace XorDiamonds

def contactB (d : ℕ) [NeZero d] (p : Site) : Bool :=
  label d p == 1 || label d p == -1

def sideB (p q : Site) : Bool :=
  Nat.dist p.1 q.1 + Nat.dist p.2 q.2 == 1

def squareB (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) (p : Site) : Bool :=
  let b := (p.1 + 1, p.2)
  let c := (p.1, p.2 + 1)
  let e := (p.1 + 1, p.2 + 1)
  (decide (p ∈ R.sites) && decide (b ∈ R.sites) && decide (c ∈ R.sites) && decide (e ∈ R.sites)) &&
    ((decide (p ∈ C) && decide (e ∈ C) && label d b == 1 && label d c == 1) ||
     (decide (b ∈ C) && decide (c ∈ C) && label d p == -1 && label d e == -1))

def execEdges (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) :=
  (C ×ˢ R.sites).filter fun pq => sideB pq.1 pq.2 && contactB d pq.2

def execSquares (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) :=
  R.sites.filter fun p => squareB d R C p

def execCounts (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) : Counts :=
  ⟨C.card, (execEdges d R C).card, (execSquares d R C).card⟩

theorem execEdges_eq (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) :
    execEdges d R C = edges d R C := by
  ext x
  simp [execEdges, edges, sideB, Side, contactB, Contact]

theorem execSquares_eq (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) :
    execSquares d R C = squares d R C := by
  ext x
  simp [execSquares, squares, squareB, InsideSquare, Special, and_assoc]

theorem execCounts_eq (d : ℕ) [NeZero d] (R : Rect) (C : Finset Site) :
    execCounts d R C = counts d R C := by
  rw [execCounts, execEdges_eq, execSquares_eq]
  rfl

#print axioms execCounts_eq

end XorDiamonds

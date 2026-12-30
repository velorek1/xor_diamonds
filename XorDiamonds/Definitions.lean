import Mathlib.Data.Nat.Dist
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.NormNum

/-!
The domain has absolute natural coordinates. A component is a nonempty
connected, neighbour-closed set of live sites of the induced graph.
The event witnesses for E and D are respectively a (live, contact) pair
and the top-left site of a unit square. Both are counted exactly once.
-/
namespace XorDiamonds

structure Scale (d : ℕ) where
  m : ℕ
  pos : 0 < m
  period : (2 : ZMod d)^m = 1
  minimal : ∀ k : ℕ, 0 < k → k < m → (2 : ZMod d)^k ≠ 1

def Scale.B {d : ℕ} (s : Scale d) : ℕ := 2 ^ s.m

abbrev Site := ℕ × ℕ

structure Rect where
  left : ℕ
  top : ℕ
  right : ℕ
  bottom : ℕ
  width_pos : left < right
  height_pos : top < bottom

def Rect.sites (R : Rect) : Finset Site :=
  Finset.Ico R.left R.right ×ˢ Finset.Ico R.top R.bottom

def Rect.enlarge (R : Rect) (b : ℕ) (hb : 0 < b) : Rect where
  left := b * R.left
  right := b * R.right
  top := b * R.top
  bottom := b * R.bottom
  width_pos := Nat.mul_lt_mul_of_pos_left R.width_pos hb
  height_pos := Nat.mul_lt_mul_of_pos_left R.height_pos hb

def sample (b : ℕ) (p : Site) : Site := (b * p.1, b * p.2)
def label (d : ℕ) (p : Site) : ZMod d := ↑(p.1 ^^^ p.2)
def Live (d : ℕ) (R : Rect) (p : Site) : Prop := p ∈ R.sites ∧ label d p = 0

def Adj (p q : Site) : Prop :=
  p ≠ q ∧ Nat.dist p.1 q.1 ≤ 1 ∧ Nat.dist p.2 q.2 ≤ 1

def Side (p q : Site) : Prop := Nat.dist p.1 q.1 + Nat.dist p.2 q.2 = 1

/-- An induced live path inside the stated set. -/
inductive Walk (C : Finset Site) : Site → Site → Prop
  | start {p} : p ∈ C → Walk C p p
  | step {p q r} : Walk C p q → Adj q r → r ∈ C → Walk C p r

structure Component (d : ℕ) (R : Rect) (C : Finset Site) : Prop where
  nonempty : C.Nonempty
  live : ∀ p ∈ C, Live d R p
  connected : ∀ p ∈ C, ∀ q ∈ C, Walk C p q
  closed : ∀ p ∈ C, ∀ q, Adj p q → Live d R q → q ∈ C

def Contact (d : ℕ) (q : Site) : Prop := label d q = 1 ∨ label d q = -1

def Special (d : ℕ) (C : Finset Site) (p : Site) : Prop :=
  let a := p
  let b := (p.1 + 1, p.2)
  let c := (p.1, p.2 + 1)
  let e := (p.1 + 1, p.2 + 1)
  (a ∈ C ∧ e ∈ C ∧ label d b = 1 ∧ label d c = 1) ∨
  (b ∈ C ∧ c ∈ C ∧ label d a = -1 ∧ label d e = -1)

def InsideSquare (R : Rect) (p : Site) : Prop :=
  p ∈ R.sites ∧ (p.1 + 1, p.2) ∈ R.sites ∧ (p.1, p.2 + 1) ∈ R.sites ∧
    (p.1 + 1, p.2 + 1) ∈ R.sites

open scoped Classical in
noncomputable def edges (d : ℕ) (R : Rect) (C : Finset Site) : Finset (Site × Site) :=
  (C ×ˢ R.sites).filter fun pq => Side pq.1 pq.2 ∧ Contact d pq.2

open scoped Classical in
noncomputable def squares (d : ℕ) (R : Rect) (C : Finset Site) : Finset Site :=
  R.sites.filter fun p => InsideSquare R p ∧ Special d C p

structure Counts where
  P : ℤ
  E : ℤ
  D : ℤ
  deriving DecidableEq, Repr

noncomputable def counts (d : ℕ) (R : Rect) (C : Finset Site) : Counts :=
  ⟨C.card, (edges d R C).card, (squares d R C).card⟩

def update (B : ℕ) (n : Counts) : Counts :=
  ⟨2 * B * n.P + 2 * n.E - 4 * n.D,
   4 * B * n.P + 9 * n.E - 12 * n.D,
   B * n.P + n.E - n.D⟩

theorem example_update : update 8 ⟨1, 0, 0⟩ = ⟨16, 32, 8⟩ := by decide

end XorDiamonds

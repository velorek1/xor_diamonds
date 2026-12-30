import Mathlib.Data.ZMod.Basic
import XorDiamonds.BinaryMasks

/-!
The three coarse-square alternatives, and the ten template families.
We first prove the alternatives over ℕ, before reduction modulo any d.
Row order is NW, NE, SW, SE. The argument removes one low bit in both
coordinates: recursion is only needed when both increments carry.
-/

namespace XorDiamonds

variable {d : ℕ}

def HasZero (a b c e : ZMod d) : Prop :=
  a = 0 ∨ b = 0 ∨ c = 0 ∨ e = 0

def SquareRelation (a b c e : ZMod d) : Prop :=
  (a = e ∧ b = c) ∨ (b = a - 1 ∧ e = c + 1) ∨ (c = a - 1 ∧ e = b + 1)

/-- The generator `windows` in the verifier, with t ranging over all residues. -/
def FitsTemplate (a b c e : ZMod d) : Prop :=
  ∃ t : ZMod d,
    (a,b,c,e) = (0,t,t,0) ∨ (a,b,c,e) = (t,0,0,t) ∨
    (a,b,c,e) = (0,-1,t,t+1) ∨ (a,b,c,e) = (1,0,t,t+1) ∨
    (a,b,c,e) = (t,t-1,0,1) ∨ (a,b,c,e) = (t,t-1,-1,0) ∨
    (a,b,c,e) = (0,t,-1,t+1) ∨ (a,b,c,e) = (1,t,0,t+1) ∨
    (a,b,c,e) = (t,0,t-1,1) ∨ (a,b,c,e) = (t,-1,t-1,0)

/-- Exact equality with the verifier's independent coverage predicate.
This does not require the converse claim that each template occurs in the array. -/
theorem template_iff {a b c e : ZMod d} :
    FitsTemplate a b c e ↔ HasZero a b c e ∧ SquareRelation a b c e := by
  constructor
  · rintro ⟨t, h⟩
    simp only [Prod.mk.injEq] at h
    rcases h with h | h | h | h | h | h | h | h | h | h <;>
      rcases h with ⟨rfl,rfl,rfl,rfl⟩ <;> simp [HasZero, SquareRelation]
  · rintro ⟨h0, h⟩
    unfold HasZero at h0
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩ | ⟨h1,h2⟩
    · subst e c
      rcases h0 with h | h | h | h
      · exact ⟨b, Or.inl (by rw [h])⟩
      · exact ⟨a, Or.inr (Or.inl (by rw [h]))⟩
      · exact ⟨a, Or.inr (Or.inl (by rw [h]))⟩
      · exact ⟨b, Or.inl (by rw [h])⟩
    · subst b e
      simp only [sub_eq_zero, add_eq_zero_iff_eq_neg] at h0
      rcases h0 with h | h | h | h
      · exact ⟨c, by simp [h]⟩
      · exact ⟨c, by simp [h]⟩
      · exact ⟨a, by simp [h]⟩
      · exact ⟨a, by simp [h]⟩
    · subst c e
      simp only [sub_eq_zero, add_eq_zero_iff_eq_neg] at h0
      rcases h0 with h | h | h | h
      · exact ⟨b, by simp [h]⟩
      · exact ⟨a, by simp [h]⟩
      · exact ⟨b, by simp [h]⟩
      · exact ⟨a, by simp [h]⟩

private theorem xx00 (u v : Nat) : (2*u) ^^^ (2*v) = 2*(u ^^^ v) := by
  exact split_xor 1 u v 0 0 (by decide) (by decide)

private theorem xx01 (u v : Nat) : (2*u) ^^^ (2*v+1) = 2*(u ^^^ v)+1 := by
  exact split_xor 1 u v 0 1 (by decide) (by decide)

private theorem xx10 (u v : Nat) : (2*u+1) ^^^ (2*v) = 2*(u ^^^ v)+1 := by
  exact split_xor 1 u v 1 0 (by decide) (by decide)

private theorem xx11 (u v : Nat) : (2*u+1) ^^^ (2*v+1) = 2*(u ^^^ v) := by
  exact split_xor 1 u v 1 1 (by decide) (by decide)

private theorem binary_cases (x : Nat) : ∃ u, x = 2*u ∨ x = 2*u+1 :=
  ⟨x/2, by omega⟩

/-- The unreduced integer relations. Use b+1=a rather than truncated subtraction. -/
theorem xor_square (x y : Nat) :
    let a := x ^^^ y
    let b := (x+1) ^^^ y
    let c := x ^^^ (y+1)
    let e := (x+1) ^^^ (y+1)
    (a = e ∧ b = c) ∨ (b + 1 = a ∧ e = c + 1) ∨ (c + 1 = a ∧ e = b + 1) := by
  dsimp only
  induction x using Nat.strongRecOn generalizing y with
  | ind x ih =>
    obtain ⟨u, rfl | rfl⟩ := binary_cases x
    · obtain ⟨v, rfl | rfl⟩ := binary_cases y
      · rw [xx00, xx01, xx10, xx11]
        exact .inl ⟨rfl,rfl⟩
      · rw [show 2*v+1+1 = 2*(v+1) by omega]
        rw [xx00, xx01, xx10, xx11]
        exact .inr (.inl ⟨rfl,rfl⟩)
    · obtain ⟨v, rfl | rfl⟩ := binary_cases y
      · rw [show 2*u+1+1 = 2*(u+1) by omega]
        rw [xx00, xx01, xx10, xx11]
        exact .inr (.inr ⟨rfl,rfl⟩)
      · rw [show 2*u+1+1 = 2*(u+1) by omega, show 2*v+1+1 = 2*(v+1) by omega]
        rw [xx00, xx01, xx10, xx11]
        have hr := ih u (by omega) v
        omega

/-- Coarse labels of every actual 2×2 square satisfy a manuscript relation. -/
theorem coarse_relations (d x y : ℕ) :
    SquareRelation ((x ^^^ y : ℕ) : ZMod d) (((x+1) ^^^ y : ℕ) : ZMod d)
      ((x ^^^ (y+1) : ℕ) : ZMod d) (((x+1) ^^^ (y+1) : ℕ) : ZMod d) := by
  have h := xor_square x y
  rcases h with ⟨ha,hb⟩ | ⟨hb,he⟩ | ⟨hc,he⟩
  · exact .inl ⟨congrArg Nat.cast ha, congrArg Nat.cast hb⟩
  · right
    left
    rw [← hb, he, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ⟨rfl,rfl⟩
  · right
    right
    rw [← hc, he, Nat.cast_add, Nat.cast_one, Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
    exact ⟨rfl,rfl⟩

/-- Every coarse square incident to a zero belongs to the generator. -/
theorem coarse_templates (d x y : ℕ)
    (hz : HasZero ((x ^^^ y : ℕ) : ZMod d) (((x+1) ^^^ y : ℕ) : ZMod d)
      ((x ^^^ (y+1) : ℕ) : ZMod d) (((x+1) ^^^ (y+1) : ℕ) : ZMod d)) :
    FitsTemplate ((x ^^^ y : ℕ) : ZMod d) (((x+1) ^^^ y : ℕ) : ZMod d)
      ((x ^^^ (y+1) : ℕ) : ZMod d) (((x+1) ^^^ (y+1) : ℕ) : ZMod d) :=
  template_iff.mpr ⟨hz, coarse_relations d x y⟩

#print axioms xor_square
#print axioms coarse_relations
#print axioms template_iff
#print axioms coarse_templates

end XorDiamonds

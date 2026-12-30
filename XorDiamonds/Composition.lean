import XorDiamonds.Inheritance
import XorDiamonds.IsolatedComponent
import XorDiamonds.RectPatches
import XorDiamonds.PatchCounts

namespace XorDiamonds

/-- Coarse events with the two vertex incidences of each contact counted
separately. The attached-end total and shared-square total are explicit. -/
structure Events where
  eligible : ℤ
  attached : ℤ
  shared : ℤ

/-- The arithmetic in section 5 after collecting each correction by owner. -/
def balance (B : ℕ) (n f : Counts) (w : Events) : Prop :=
  f.P + 4*w.shared = 2*B*n.P + 2*w.attached ∧
  f.E + 12*w.shared = 4*B*n.P + w.eligible + 7*w.attached ∧
  f.D + w.shared = B*n.P + w.attached

theorem compose_counts {B : ℕ} {n f : Counts} {w : Events}
    (h : balance B n f w) (he : w.eligible = 2*n.E)
    (ha : w.attached = n.E) (hs : w.shared = n.D) : f = update B n := by
  obtain ⟨hp,hc,hd⟩ := h
  cases f
  simp only [update, Counts.mk.injEq] at *
  exact ⟨by omega, by omega, by omega⟩

#print axioms compose_counts
end XorDiamonds

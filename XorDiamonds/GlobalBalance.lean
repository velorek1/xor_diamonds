import XorDiamonds.Incidences
import XorDiamonds.Baseline
import XorDiamonds.ExtraBalance

/-!
Aggregate the local changes over the vertices of a single parent component.
The partition hypotheses below identify event *witnesses* with tile and
vertex pieces; the incidence multiplicities are proved by Incidences.lean.
-/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site}

/-- End and collision counts before grouping the ends by their coarse edges. -/
noncomputable def vertexEvents (d : ℕ) (R : Rect) (C : Finset Site) : Events where
  eligible := ∑ v ∈ owners R C,
    (ends (retained R v) (profile d (windowAt v)) eligibleEnd : ℤ)
  attached := ∑ v ∈ owners R C,
    (ends (retained R v) (profile d (windowAt v)) attachedEnd : ℤ)
  shared := ∑ v ∈ owners R C, if shared (retained R v) (profile d (windowAt v)) then 1 else 0

theorem incidence_totals (hd : 5 ≤ d) (hc : Component d R C) :
    let w := vertexEvents d R C
    w.eligible = 2 * (counts d R C).E ∧
    w.attached = (counts d R C).E ∧
    w.shared = (counts d R C).D :=
  ⟨eligible_sum hd hc, attached_sum hd hc, shared_sum hd hc⟩

theorem cast_total (S : Finset Site) (f : Site → ℕ) :
    ((∑ v ∈ S, f v : ℕ) : ℤ) = ∑ v ∈ S, (f v : ℤ) := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih => simp only [Finset.sum_insert ha, Nat.cast_add, ih]

/-- Add all local corrections while preserving the identities over the
integers. This accounts for a shared attachment only once. -/
private theorem correction_total (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (S : Finset Site) (hS : S ⊆ owners R C) :
    let z := fun v => profile d (windowAt v)
    let e := ∑ v ∈ S, (ends (retained R v) (z v) eligibleEnd : ℤ)
    let a := ∑ v ∈ S, (ends (retained R v) (z v) attachedEnd : ℤ)
    let h := ∑ v ∈ S, if shared (retained R v) (z v) then (1:ℤ) else 0
    (∑ v ∈ S, ((extraPixels (retained R v) (z v)).card : ℤ)) + 4*h = 2*a ∧
    (∑ v ∈ S, ((extraEdges (retained R v) (z v)).card : ℤ)) + 12*h = e + 7*a ∧
    (∑ v ∈ S, ((extraSquares (retained R v) (z v)).card : ℤ)) + h = a := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    have hv' := hS (Finset.mem_insert_self v S)
    obtain ⟨p,hp,q,rfl⟩ := (mem_owners hc).mp hv'
    have hh := extra_corrections hd ho R (vertex p q)
      ⟨q, retained_vertex (hc.live _ hp).1 q⟩
    have him := ih (Finset.Subset.trans (Finset.subset_insert _ _) hS)
    dsimp only at hh him ⊢
    rw [Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv,
      Finset.sum_insert hv, Finset.sum_insert hv, Finset.sum_insert hv]
    split_ifs at hh ⊢ <;> omega


/-- Geometric balance obtained by summing the three local cardinalities
over the precise owner set, then restoring the original tile counts. -/
theorem geometric_balance (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hP : (F.card : ℤ) = ↑(s.baseP C).card + ∑ v ∈ owners R C,
      ((extraPixels (retained R v) (profile d (windowAt v))).card : ℤ))
    (hE : ((edges d (s.fine R) F).card : ℤ) = ↑(s.baseE C).card + ∑ v ∈ owners R C,
      ((extraEdges (retained R v) (profile d (windowAt v))).card : ℤ))
    (hD : ((XorDiamonds.squares d (s.fine R) F).card : ℤ) = ↑(s.baseD C).card + ∑ v ∈ owners R C,
      ((extraSquares (retained R v) (profile d (windowAt v))).card : ℤ)) :
    balance s.B (counts d R C) (counts d (s.fine R) F) (vertexEvents d R C) := by
  have hb := s.baseline_counts hd ho hc
  rw [Counts.mk.injEq] at hb
  obtain ⟨hbP,hbE,hbD⟩ := hb
  have hw := correction_total hd ho hc (owners R C) (Finset.Subset.refl _)
  dsimp only [balance, vertexEvents, counts] at hbP hbE hbD hw ⊢
  rw [hP,hE,hD,hbP,hbE,hbD]
  omega

end XorDiamonds.Patch

namespace XorDiamonds.Scale

open Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site}

/-- Compose global balance and the three incidence identities. -/
theorem counts_by_patches (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hP : (F.card : ℤ) = ↑(s.baseP C).card + ∑ v ∈ owners R C,
      ((extraPixels (retained R v) (profile d (windowAt v))).card : ℤ))
    (hE : ((edges d (s.fine R) F).card : ℤ) = ↑(s.baseE C).card + ∑ v ∈ owners R C,
      ((extraEdges (retained R v) (profile d (windowAt v))).card : ℤ))
    (hD : ((squares d (s.fine R) F).card : ℤ) = ↑(s.baseD C).card + ∑ v ∈ owners R C,
      ((extraSquares (retained R v) (profile d (windowAt v))).card : ℤ)) :
    counts d (s.fine R) F = update s.B (counts d R C) := by
  have hw := geometric_balance s hd ho hc hP hE hD
  obtain ⟨he,ha,hs⟩ := incidence_totals hd hc
  exact compose_counts hw he ha hs

end XorDiamonds.Scale

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site}

/-- Natural-number witness partitions give the same three integer equations. -/
theorem counts_by_patches (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hP : F.card = (s.baseP C).card + ∑ v ∈ owners R C,
      (extraPixels (retained R v) (profile d (windowAt v))).card)
    (hE : (edges d (s.fine R) F).card = (s.baseE C).card + ∑ v ∈ owners R C,
      (extraEdges (retained R v) (profile d (windowAt v))).card)
    (hD : (XorDiamonds.squares d (s.fine R) F).card = (s.baseD C).card + ∑ v ∈ owners R C,
      (extraSquares (retained R v) (profile d (windowAt v))).card) :
    counts d (s.fine R) F = update s.B (counts d R C) := by
  apply s.counts_by_patches hd ho hc
  · rw [hP, Nat.cast_add, cast_total]
  · rw [hE, Nat.cast_add, cast_total]
  · rw [hD, Nat.cast_add, cast_total]

#print axioms incidence_totals
#print axioms geometric_balance
#print axioms XorDiamonds.Scale.counts_by_patches
#print axioms counts_by_patches

end XorDiamonds.Patch


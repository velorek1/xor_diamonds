import XorDiamonds.Executable
import XorDiamonds.Connectivity

namespace XorDiamonds.Three

def crop : Rect := ⟨0,3,2,5,by decide,by decide⟩
def parent : Finset Site := {(0,3)}

def scale : Scale 3 where
  m := 2
  pos := by decide
  period := by decide
  minimal := by
    intro k hk hlt
    have : k = 1 := by omega
    subst k
    decide

theorem parent_component : Component 3 crop parent := by
  have h : ∀ q ∈ crop.sites, label 3 q = 0 → q ∈ parent := by decide +kernel
  refine ⟨⟨(0,3), by simp [parent]⟩, ?_, ?_, fun _ _ q _ hq => h q hq.1 hq.2⟩
  · intro p hp
    simp [parent] at hp
    subst p
    unfold Live
    decide +kernel
  · intro p hp q hq
    have he : p = q := by simp [parent] at hp hq; exact hp.trans hq.symm
    rw [he]
    exact .start hq

theorem prediction : update scale.B (counts 3 crop parent) = ⟨12,34,6⟩ := by
  rw [← execCounts_eq]
  decide +kernel

/-- A spanning tree suffices. We need only a lower bound, so no search
procedure or assertion of the exact size of the fine component is required. -/
theorem at_least_sixteen {F : Finset Site} (hf : Component 3 (scale.fine crop) F)
    (h0 : (0,12) ∈ F) : 16 ≤ F.card := by
  have h1 : (1,13) ∈ F := hf.closed _ h0 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h2 : (1,14) ∈ F := hf.closed _ h1 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h3 : (2,13) ∈ F := hf.closed _ h1 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h4 : (2,14) ∈ F := hf.closed _ h1 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h5 : (0,15) ∈ F := hf.closed _ h2 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h6 : (3,12) ∈ F := hf.closed _ h3 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h7 : (3,15) ∈ F := hf.closed _ h4 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h8 : (4,13) ∈ F := hf.closed _ h6 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h9 : (2,16) ∈ F := hf.closed _ h7 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h10 : (5,12) ∈ F := hf.closed _ h8 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h11 : (3,17) ∈ F := hf.closed _ h9 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h12 : (4,17) ∈ F := hf.closed _ h11 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h13 : (5,16) ∈ F := hf.closed _ h12 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h14 : (6,15) ∈ F := hf.closed _ h13 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  have h15 : (7,14) ∈ F := hf.closed _ h14 _ (by unfold Adj; decide) (by unfold Live; decide +kernel)
  let S : Finset Site := {(0, 12), (1, 13), (1, 14), (2, 13), (2, 14), (0, 15), (3, 12), (3, 15), (4, 13), (2, 16), (5, 12), (3, 17), (4, 17), (5, 16), (6, 15), (7, 14)}
  have hs : S ⊆ F := by
    intro a ha
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> assumption
  exact le_trans (show 16 ≤ S.card by decide +kernel) (Finset.card_le_card hs)

theorem counterexample :
    Component 3 crop parent ∧
    ∃ F, Component 3 (scale.fine crop) F ∧ sample scale.B (0,3) ∈ F ∧
      (counts 3 (scale.fine crop) F).P ≠ (update scale.B (counts 3 crop parent)).P := by
  obtain ⟨F, hf, hh⟩ := exists_component
    (scale.sample_live_iff.mpr (parent_component.live (0,3) (by simp [parent])))
  refine ⟨parent_component, F, hf, hh, ?_⟩
  have h := at_least_sixteen hf hh
  rw [prediction]
  change (F.card : ℤ) ≠ 12
  omega

#print axioms counterexample
end XorDiamonds.Three

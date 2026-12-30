import XorDiamonds.Occupied
import XorDiamonds.EscapeCorner

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site} {p v z w u : Site}

theorem proposed_closed (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hz : Proposed s R C z) (hlz : Live d (s.fine R) z)
    (ha : Adj z w) (hl : Live d (s.fine R) w) : Proposed s R C w := by
  by_cases hb : z ∈ s.baseP C
  · obtain ⟨p,hp,hx⟩ := s.mem_baseP.mp hb
    by_cases hw : w ∈ (s.fine (pointRect p)).sites
    · obtain ⟨q,hq,rfl⟩ := (s.tile_range _ _).mp hw
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hx
      have hq' := s.mem_tileRect.mp hq
      have hr := (s.tile_residue (hc.live _ hp).2 hq).symm.trans hl.2
      have hon := s.isolated ho (s.mem_pixels.mp hu).2 hq' ((s.tile_adj _ _ _).mp ha) hr
      exact .inl ((s.mem_baseP_tile hq').mpr ⟨hp,s.mem_pixels.mpr ⟨hq',hon⟩⟩)
    · obtain ⟨q,rfl⟩ := escape_corner s hd hx hw ha
      exact proposed_step_in_patch s hd ho hc hz ha hl (corner_in_patch s hd p q 0 0)
        (inside_around_attachment s hd p q 0 0 (by decide) (by decide) ha)
  · obtain ⟨p,_,q,_,i,j,hi,hj,rfl⟩ := extra_shape s hd hc hlz.1 hz hb
    exact proposed_step_in_patch s hd ho hc hz ha hl (corner_in_patch s hd p q i j)
      (inside_around_attachment s hd p q i j hi hj ha)

theorem sample_base (s : Scale d) (hp : p ∈ C) : sample s.B p ∈ s.baseP C := by
  have ht : s.InTile (0,0) := ⟨s.positive,s.positive⟩
  have hm := (s.mem_baseP_tile (p := p) (C := C) ht).mpr
    ⟨hp,s.mem_pixels.mpr ⟨ht,Or.inl rfl⟩⟩
  simpa [Scale.tile,sample] using hm

/-- All live paths from the sampled X stay within the predicted component,
including those that meet a patch along its inner rim. -/
theorem classified (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) {z : Site} :
    z ∈ F ↔ Proposed s R C z := by
  refine ⟨fun hz => ?_,proposed_mem s hd ho hc hf hs⟩
  obtain ⟨p,hp⟩ := hc.nonempty
  have path := hf.connected _ (hs _ hp) _ hz
  clear hz
  induction path with
  | start => exact Or.inl (sample_base s hp)
  | step hw ha hm ih => exact proposed_closed s hd ho hc ih (hf.live _ hw.last) ha (hf.live _ hm)

/-- Local membership is exactly the mask on every vertex owned by C. -/
theorem patch_membership (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F)
    (hv : Seed C v) (hp : InPatch s.B v z) :
    z ∈ F ↔ Marked d R v (loc s.B v z) := by
  rw [classified s hd ho hc hf hs]
  exact ⟨fun h => (proposed_patch s hd hc h hp).2,fun h => .inr ⟨v,hv,hp,h⟩⟩

/-- A live tile touched by a seeded patch has the same parent component.
The two tiles share a coarse vertex, so closure applies even on diagonals. -/
theorem no_merger (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) (p : Site) :
    sample s.B p ∈ F ↔ p ∈ C := by
  refine ⟨fun h => ?_, hs p⟩
  have hp := s.sample_live_iff.mp (hf.live _ h)
  have ht : s.InTile (0,0) := ⟨s.positive,s.positive⟩
  have hh := (classified s hd ho hc hf hs).mp h
  have he : sample s.B p = s.tile p (0,0) := by simp [sample,Scale.tile]
  rw [he] at hh
  rcases hh with hb | ⟨v,hv,hp',_⟩
  · exact ((s.mem_baseP_tile ht).mp hb).1
  · obtain ⟨q,hq,_⟩ := decode_patch s hd ht hp'
    exact seed_close hc hv hp q hq

theorem inherited_exact (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C) :
    ∃! F, Component d (s.fine R) F ∧ ∀ p, sample s.B p ∈ F ↔ p ∈ C := by
  obtain ⟨F,⟨hf,hs⟩,hu⟩ := s.inherited_component hc
  exact ⟨F,⟨hf,no_merger s hd ho hc hf hs⟩,fun G h =>
    hu G ⟨h.1,fun p hp => (h.2 p).mpr hp⟩⟩

#print axioms classified
#print axioms no_merger
#print axioms inherited_exact
end XorDiamonds.Patch

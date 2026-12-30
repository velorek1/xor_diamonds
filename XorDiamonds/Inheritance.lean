import XorDiamonds.SingleTile

namespace XorDiamonds.Scale

variable {d : ℕ} {R : Rect} {p q : Site} {C F : Finset Site}

theorem contains_X (s : Scale d) (hf : Component d (s.fine R) F)
    (hp : Live d R p) (h : sample s.B p ∈ F) {u : Site} (hu : u ∈ s.pixels) :
    s.tile p u ∈ F := by
  apply (s.tile_walk p (s.pixels_from_origin u hu)).stay hf
  · simpa [tile, sample] using h
  · intro a ha
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha
    exact s.tile_live hp (s.mem_pixels.mp hv).1 (s.mem_pixels.mp hv).2

private def toward (b x y : ℕ) := if x < y then b-1 else 0

private theorem close_ends (b x y : ℕ) (hb : 0 < b) (h : Nat.dist x y ≤ 1) :
    Nat.dist (b*x + toward b x y) (b*y + toward b y x) ≤ 1 := by
  unfold Nat.dist at h ⊢
  rcases lt_trichotomy x y with l | e | g
  · have he : y = x+1 := by omega
    rw [he, Nat.mul_succ]
    simp [toward]; omega
  · subst y; omega
  · have he : x = y+1 := by omega
    rw [he, Nat.mul_succ]
    simp [toward]; omega

def facing (s : Scale d) (p q : Site) : Site :=
  (toward s.B p.1 q.1, toward s.B p.2 q.2)

theorem facing_pixel (s : Scale d) (p q : Site) : s.facing p q ∈ s.pixels := by
  have hb := s.positive
  rw [s.mem_pixels]
  simp only [InTile, OnX, facing, toward]
  split <;> split <;> omega

/-- A side or a corner step in the coarse graph lifts to touching live corners.
The equality alternative is included so the connectivity proof needs no
separate injectivity argument. -/
theorem facing_step (s : Scale d) (h : Adj p q) :
    s.tile p (s.facing p q) = s.tile q (s.facing q p) ∨
    Adj (s.tile p (s.facing p q)) (s.tile q (s.facing q p)) := by
  by_cases he : s.tile p (s.facing p q) = s.tile q (s.facing q p)
  · exact .inl he
  exact .inr ⟨he,close_ends _ _ _ s.positive h.2.1,close_ends _ _ _ s.positive h.2.2⟩

theorem across_seam (s : Scale d) (hf : Component d (s.fine R) F)
    (hp : Live d R p) (hq : Live d R q) (h : Adj p q) (hs : sample s.B p ∈ F) :
    sample s.B q ∈ F := by
  have ha := s.contains_X hf hp hs (s.facing_pixel p q)
  have hw := (s.pixels_from_origin _ (s.facing_pixel q p)).reverse
  have hb : s.tile q (s.facing q p) ∈ F := by
    rcases s.facing_step h with e | e
    · exact e ▸ ha
    · have hq' := s.mem_pixels.mp (s.facing_pixel q p)
      exact hf.closed _ ha _ e (s.tile_live hq hq'.1 hq'.2)
  have ht := (s.tile_walk q hw).stay hf hb (by
    intro a ha'
    obtain ⟨v,hv,rfl⟩ := Finset.mem_image.mp ha'
    exact s.tile_live hq (s.mem_pixels.mp hv).1 (s.mem_pixels.mp hv).2)
  simpa [tile,sample] using ht

theorem lift_walk (s : Scale d) (hf : Component d (s.fine R) F)
    (hc : Component d R C) (hw : Walk C p q) (hs : sample s.B p ∈ F) :
    sample s.B q ∈ F := by
  induction hw with
  | start => exact hs
  | step h ha hm ih =>
    exact s.across_seam hf (hc.live _ h.last) (hc.live _ hm) ha ih

/-- This proves existence and uniqueness of the component carrying all
parent samples, independently of any counting or non-merger claim. -/
theorem inherited_component (s : Scale d) (hc : Component d R C) :
    ∃! F, Component d (s.fine R) F ∧ ∀ p ∈ C, sample s.B p ∈ F := by
  obtain ⟨p,hp⟩ := hc.nonempty
  obtain ⟨F,hf,hp'⟩ := exists_component (s.sample_live_iff.mpr (hc.live _ hp))
  exact ⟨F, ⟨hf,fun q hq => s.lift_walk hf hc (hc.connected _ hp _ hq) hp'⟩,
    fun _ h => h.1.equal hf (h.2 _ hp) hp'⟩

#print axioms inherited_component
#print axioms contains_X
end XorDiamonds.Scale

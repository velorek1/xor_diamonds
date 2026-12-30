import XorDiamonds.Scale
import XorDiamonds.TileIsolation

namespace XorDiamonds

variable {C F : Finset Site} {p q r : Site} {R : Rect} {d : ℕ}

theorem Adj.flip (h : Adj p q) : Adj q p :=
  ⟨Ne.symm h.1, by rw [Nat.dist_comm]; exact h.2.1, by rw [Nat.dist_comm]; exact h.2.2⟩

theorem Walk.last (h : Walk C p q) : q ∈ C := by
  cases h with
  | start h => exact h
  | step _ _ h => exact h

theorem Walk.first (h : Walk C p q) : p ∈ C := by
  induction h with
  | start h => exact h
  | step _ _ _ ih => exact ih

theorem Walk.join (h : Walk C p q) (g : Walk C q r) : Walk C p r := by
  induction g with
  | start => exact h
  | step _ ha hm ih => exact .step ih ha hm

theorem Walk.reverse (h : Walk C p q) : Walk C q p := by
  induction h with
  | start h => exact .start h
  | step hw ha hm ih => exact (Walk.step (.start hm) ha.flip hw.last).join ih

theorem Walk.stay (h : Walk C p q) (hf : Component d R F)
    (hp : p ∈ F) (hl : ∀ a ∈ C, Live d R a) : q ∈ F := by
  induction h with
  | start => exact hp
  | step _ ha hm ih => exact hf.closed _ ih _ ha (hl _ hm)

theorem Component.equal (hc : Component d R C) (hf : Component d R F)
    (hp : p ∈ C) (hp' : p ∈ F) : C = F := by
  ext q
  exact ⟨fun h => (hc.connected _ hp _ h).stay hf hp' hc.live,
    fun h => (hf.connected _ hp' _ h).stay hc hp hf.live⟩

open scoped Classical in
noncomputable def liveSites (d : ℕ) (R : Rect) :=
  R.sites.filter fun p => label d p = 0

@[simp] theorem mem_liveSites : p ∈ liveSites d R ↔ Live d R p := by
  simp [liveSites, Live]

/-- Every live site lies in a genuine maximal component in the finite crop. -/
theorem exists_component (hp : Live d R p) :
    ∃ C, Component d R C ∧ p ∈ C := by
  classical
  let L := liveSites d R
  let S := L.filter (Walk L p)
  have mem : ∀ q, q ∈ S ↔ Walk L p q := fun q =>
    ⟨fun h => (Finset.mem_filter.mp h).2, fun w => Finset.mem_filter.mpr ⟨w.last,w⟩⟩
  have hh : p ∈ S := (mem _).mpr (.start (mem_liveSites.mpr hp))
  have lift : ∀ q, Walk L p q → Walk S p q := by
    intro q w
    induction w with
    | start => exact .start hh
    | step hw ha h ih => exact .step ih ha ((mem _).mpr (.step hw ha h))
  refine ⟨S, ⟨⟨p,hh⟩, fun q h => mem_liveSites.mp ((mem q).mp h).last, ?_, ?_⟩, hh⟩
  · intro a ha b hb
    exact (lift _ ((mem a).mp ha)).reverse.join (lift _ ((mem b).mp hb))
  · intro a ha b hab hb
    exact (mem b).mpr (.step ((mem a).mp ha) hab (mem_liveSites.mpr hb))

namespace Scale

def tile (s : Scale d) (p u : Site) : Site := (s.B * p.1 + u.1, s.B * p.2 + u.2)
abbrev fine (s : Scale d) (R : Rect) := R.enlarge s.B s.positive

theorem tile_inside (s : Scale d) (hp : p ∈ R.sites) (hu : s.InTile q) :
    s.tile p q ∈ (s.fine R).sites := by
  simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico] at hp ⊢
  obtain ⟨⟨a,b⟩,⟨c,e⟩⟩ := hp
  obtain ⟨f,g⟩ := hu
  have l := Nat.mul_le_mul_left s.B a
  have t := Nat.mul_le_mul_left s.B c
  have x := Nat.mul_le_mul_left s.B (show p.1+1 ≤ R.right from b)
  have y := Nat.mul_le_mul_left s.B (show p.2+1 ≤ R.bottom from e)
  rw [Nat.mul_add, Nat.mul_one] at x y
  simp only [fine, Rect.enlarge, tile]
  omega

theorem tile_live (s : Scale d) (hp : Live d R p) (hu : s.InTile q) (hx : s.OnX q) :
    Live d (s.fine R) (s.tile p q) := by
  refine ⟨s.tile_inside hp.1 hu, ?_⟩
  unfold label tile
  rw [s.tile_label _ _ _ _ hu.1 hu.2]
  exact (congrArg₂ (· + ·) hp.2 (s.live_X hu hx)).trans (zero_add _)

theorem sample_live_iff (s : Scale d) :
    Live d (s.fine R) (sample s.B p) ↔ Live d R p := by
  have he : label d (sample s.B p) = label d p := by
    simpa [label, sample] using s.tile_label p.1 p.2 0 0 s.positive s.positive
  unfold Live
  rw [he]
  simp only [Rect.sites, Finset.mem_product, Finset.mem_Ico, fine,
    Rect.enlarge, sample, Nat.mul_le_mul_left_iff s.positive, Nat.mul_lt_mul_left s.positive]

theorem main_walk (s : Scale d) {x : ℕ} (h : x < s.B) :
    Walk s.pixels (0,0) (x,x) := by
  induction x with
  | zero => exact .start (s.mem_pixels.mpr ⟨⟨h,h⟩, Or.inl rfl⟩)
  | succ x ih =>
    refine .step (ih (by omega)) ?_ (s.mem_pixels.mpr ⟨⟨h,h⟩, Or.inl rfl⟩)
    simp [Adj, Nat.dist]

theorem along_other (s : Scale d) {x y : ℕ} (hx : x < s.B) (hy : y < s.B) (h : x ≤ y) :
    Walk s.pixels (x,s.B-1-x) (y,s.B-1-y) := by
  induction y, h using Nat.le_induction with
  | base =>
    apply Walk.start
    rw [s.mem_pixels]
    simp only [InTile, OnX]
    omega
  | succ y _ ih =>
    refine .step (ih (by omega)) ?_ ?_
    · simp [Adj, Nat.dist]; omega
    · rw [s.mem_pixels]
      simp only [InTile, OnX]
      omega

/-- A side step at the centre connects the two disjoint arms. -/
theorem pixels_from_origin (s : Scale d) (p : Site) (h : p ∈ s.pixels) :
    Walk s.pixels (0,0) p := by
  obtain ⟨⟨hx,hy⟩,diag | anti⟩ := s.mem_pixels.mp h
  · rw [show p = (p.1,p.1) from Prod.ext rfl diag.symm]
    exact s.main_walk hx
  · obtain ⟨k, hk⟩ := s.even_B
    have hk' := s.positive
    have hc : Walk s.pixels (0,0) (k,s.B-1-k) := by
      refine .step (s.main_walk (x := k) (by omega)) ?_ ?_
      · simp [Adj, Nat.dist]; omega
      · rw [s.mem_pixels]; simp only [InTile, OnX]; omega
    rw [show p = (p.1,s.B-1-p.1) from Prod.ext rfl (by omega)]
    rcases le_total k p.1 with hle | hle
    · exact hc.join (s.along_other (by omega) hx hle)
    · exact hc.join (s.along_other hx (by omega) hle).reverse

theorem pixels_connected (s : Scale d) : ∀ a ∈ s.pixels, ∀ b ∈ s.pixels, Walk s.pixels a b :=
  fun a ha b hb => (s.pixels_from_origin a ha).reverse.join (s.pixels_from_origin b hb)

end Scale
end XorDiamonds

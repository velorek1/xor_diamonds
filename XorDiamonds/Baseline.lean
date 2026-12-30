import XorDiamonds.Inheritance
import XorDiamonds.IsolatedComponent

/-! Disjoint baseline witnesses, indexed by a coarse component. Every
edge retains its live endpoint and every square retains its top-left
corner, so cardinalities count geometric events rather than paths. -/
namespace XorDiamonds.Scale

variable {d : ℕ} {R : Rect} {p q u v z : Site} {C F : Finset Site}

theorem tile_unique (s : Scale d) (hu : s.InTile u) (hv : s.InTile v)
    (he : s.tile p u = s.tile q v) : p = q ∧ u = v := by
  obtain ⟨h1,h2⟩ := Prod.ext_iff.mp he
  simp only [tile] at h1 h2
  have heq : p = q := by
    have a := congrArg (· / s.B) h1
    have b := congrArg (· / s.B) h2
    dsimp only at a b
    rw [Nat.mul_add_div s.positive, Nat.mul_add_div s.positive,
      Nat.div_eq_of_lt hu.1, Nat.div_eq_of_lt hv.1] at a
    rw [Nat.mul_add_div s.positive, Nat.mul_add_div s.positive,
      Nat.div_eq_of_lt hu.2, Nat.div_eq_of_lt hv.2] at b
    exact Prod.ext (by simpa using a) (by simpa using b)
  subst q
  exact ⟨rfl,s.tile_injective p he⟩

theorem same_tile (s : Scale d)
    (hp : z ∈ (s.fine (pointRect p)).sites)
    (hq : z ∈ (s.fine (pointRect q)).sites) : p = q := by
  obtain ⟨u,hu,rfl⟩ := (s.tile_range p z).mp hp
  obtain ⟨v,hv,he⟩ := (s.tile_range q _).mp hq
  exact (s.tile_unique (s.mem_tileRect.mp hu) (s.mem_tileRect.mp hv) he.symm).1

def tileX (s : Scale d) (p : Site) : Finset Site := s.pixels.image (s.tile p)

def baseP (s : Scale d) (C : Finset Site) : Finset Site := C.biUnion s.tileX

noncomputable def baseE (s : Scale d) (C : Finset Site) : Finset (Site × Site) :=
  C.biUnion fun p => edges d (s.fine (pointRect p)) (s.tileX p)

noncomputable def baseD (s : Scale d) (C : Finset Site) : Finset Site :=
  C.biUnion fun p => squares d (s.fine (pointRect p)) (s.tileX p)

theorem mem_baseP (s : Scale d) :
    z ∈ s.baseP C ↔ ∃ p ∈ C, z ∈ s.tileX p := Finset.mem_biUnion

theorem mem_baseE (s : Scale d) {e : Site × Site} :
    e ∈ s.baseE C ↔ ∃ p ∈ C, e ∈ edges d (s.fine (pointRect p)) (s.tileX p) :=
  Finset.mem_biUnion

theorem mem_baseD (s : Scale d) :
    z ∈ s.baseD C ↔ ∃ p ∈ C, z ∈ squares d (s.fine (pointRect p)) (s.tileX p) :=
  Finset.mem_biUnion

theorem mem_baseP_tile (s : Scale d) (hu : s.InTile u) :
    s.tile p u ∈ s.baseP C ↔ p ∈ C ∧ u ∈ s.pixels := by
  rw [s.mem_baseP]
  constructor
  · rintro ⟨q,hq,h⟩
    obtain ⟨v,hv,he⟩ := Finset.mem_image.mp h
    obtain ⟨rfl,rfl⟩ := s.tile_unique (s.mem_pixels.mp hv).1 hu he
    exact ⟨hq,hv⟩
  · exact fun ⟨hp,hx⟩ => ⟨p,hp,Finset.mem_image_of_mem _ hx⟩

theorem mem_tileX_iff (s : Scale d) (hp : p ∈ C) (hz : z ∈ (s.fine (pointRect p)).sites) :
    z ∈ s.tileX p ↔ z ∈ s.baseP C := by
  constructor
  · exact fun h => s.mem_baseP.mpr ⟨p,hp,h⟩
  · intro h
    obtain ⟨q,hq,hx⟩ := s.mem_baseP.mp h
    rwa [s.same_tile hz (s.pixels_in_tile q hx)]

theorem tileX_subset (s : Scale d) (hf : Component d (s.fine R) F)
    (hp : Live d R p) (h : sample s.B p ∈ F) : s.tileX p ⊆ F := by
  intro z hz
  obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hz
  exact s.contains_X hf hp h hu

theorem baseP_subset (s : Scale d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    s.baseP C ⊆ F := by
  intro z hz
  obtain ⟨p,hp,hx⟩ := s.mem_baseP.mp hz
  exact s.tileX_subset hf (hc.live _ hp) (hs _ hp) hx

theorem baseE_subset (s : Scale d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    s.baseE C ⊆ edges d (s.fine R) F := by
  classical
  intro e he
  obtain ⟨p,hp,h⟩ := s.mem_baseE.mp he
  simp only [edges, Finset.mem_filter, Finset.mem_product] at h ⊢
  exact ⟨⟨s.tileX_subset hf (hc.live _ hp) (hs _ hp) h.1.1,
    s.tile_subset (hc.live _ hp).1 h.1.2⟩,h.2⟩

theorem baseD_subset (s : Scale d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    s.baseD C ⊆ squares d (s.fine R) F := by
  classical
  intro z hz
  obtain ⟨p,hp,h⟩ := s.mem_baseD.mp hz
  have hp' := hc.live p hp
  unfold tileX at h
  rw [← internal_squares (s.pixels_in_tile p) (s.tile_subset hp'.1)] at h
  have hsub := s.tileX_subset hf hp' (hs _ hp)
  simp only [squares, Finset.mem_filter] at h ⊢
  refine ⟨h.1,h.2.1,?_⟩
  rcases h.2.2 with ⟨ha,he,hb,hc'⟩ | ⟨hb,hc',ha,he⟩
  · exact Or.inl ⟨hsub ha,hsub he,hb,hc'⟩
  · exact Or.inr ⟨hsub hb,hsub hc',ha,he⟩


theorem baseP_card (s : Scale d) (C : Finset Site) :
    (s.baseP C).card = C.card * (2*s.B) := by
  unfold baseP
  rw [Finset.card_biUnion]
  · apply Finset.sum_const_nat
    intro p _
    rw [tileX, Finset.card_image_of_injective _ (s.tile_injective p),s.card_pixels]
  · intro p _ q _ hne
    rw [Function.onFun, Finset.disjoint_left]
    exact fun _ ha hb => hne (s.same_tile (s.pixels_in_tile p ha) (s.pixels_in_tile q hb))

theorem baseE_card (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C) :
    (s.baseE C).card = C.card * (4*s.B) := by
  unfold baseE
  rw [Finset.card_biUnion]
  · apply Finset.sum_const_nat
    intro p hp
    have em : Function.Injective (Prod.map (s.tile p) (s.tile p)) := by
      intro a b h
      exact Prod.ext (s.tile_injective p (congrArg Prod.fst h))
        (s.tile_injective p (congrArg Prod.snd h))
    rw [tileX, s.tile_edges (hc.live _ hp).2, Finset.card_image_of_injective _ em,
      s.card_edges hd ho]
  · classical
    intro p _ q _ hne
    simp only [Function.onFun, Finset.disjoint_left, edges, Finset.mem_filter, Finset.mem_product]
    exact fun _ ha hb => hne (s.same_tile ha.1.2 hb.1.2)

theorem baseD_card (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C) :
    (s.baseD C).card = C.card * s.B := by
  unfold baseD
  rw [Finset.card_biUnion]
  · apply Finset.sum_const_nat
    intro p hp
    rw [tileX, s.tile_squares (hc.live _ hp).2,
      Finset.card_image_of_injective _ (s.tile_injective p), s.card_squares hd ho]
  · classical
    intro p _ q _ hne
    simp only [Function.onFun, Finset.disjoint_left, squares, Finset.mem_filter]
    exact fun _ ha hb => hne (s.same_tile ha.1 hb.1)

/-- The three baseline counts before adding the vertex corrections. -/
theorem baseline_counts (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C) :
    (⟨(s.baseP C).card,(s.baseE C).card,(s.baseD C).card⟩ : Counts) =
      ⟨2 * s.B * (counts d R C).P, 4 * s.B * (counts d R C).P, s.B * (counts d R C).P⟩ := by
  rw [s.baseP_card, s.baseE_card hd ho hc, s.baseD_card hd ho hc]
  simp [counts, mul_comm]

#print axioms tile_unique
#print axioms baseP_subset
#print axioms baseE_subset
#print axioms baseD_subset
#print axioms baseline_counts


/-- The extra side contact must have its other endpoint outside the tile
of every baseline live endpoint. -/
theorem mem_baseE_iff (s : Scale d) {a b : Site} :
    (a,b) ∈ s.baseE C ↔
      (∃ p ∈ C, a ∈ s.tileX p ∧ b ∈ (s.fine (pointRect p)).sites) ∧
        Side a b ∧ Contact d b := by
  classical
  simp only [s.mem_baseE, edges, Finset.mem_filter, Finset.mem_product]
  constructor
  · rintro ⟨p,hp,⟨ha,hb⟩,hs,hb'⟩
    exact ⟨⟨p,hp,ha,hb⟩,hs,hb'⟩
  · rintro ⟨⟨p,hp,ha,hb⟩,hs,hb'⟩
    exact ⟨p,hp,⟨ha,hb⟩,hs,hb'⟩

theorem mem_baseE_of_edge (s : Scale d) {a b : Site}
    (h : (a,b) ∈ edges d (s.fine R) F) :
    (a,b) ∈ s.baseE C ↔
      ∃ p ∈ C, a ∈ s.tileX p ∧ b ∈ (s.fine (pointRect p)).sites := by
  classical
  rw [s.mem_baseE_iff]
  exact and_iff_left (Finset.mem_filter.mp h).2

theorem mem_baseD_iff (s : Scale d) :
    z ∈ s.baseD C ↔ ∃ p ∈ C, Special d (s.tileX p) z := by
  classical
  simp only [s.mem_baseD, squares, Finset.mem_filter]
  constructor
  · rintro ⟨p,hp,_,_,h⟩
    exact ⟨p,hp,h⟩
  · rintro ⟨p,hp,h⟩
    have hi := special_inside (s.pixels_in_tile p) h
    exact ⟨p,hp,hi.1,hi,h⟩

/-- This records the internal events occurring within each vertex
patch before applying its population, contact and square corrections. -/
theorem mem_baseD_iff_inside (s : Scale d) :
    z ∈ s.baseD C ↔ ∃ p ∈ C, InsideSquare (s.fine (pointRect p)) z ∧
      Special d (s.baseP C) z := by
  rw [s.mem_baseD_iff]
  constructor
  · rintro ⟨p,hp,h⟩
    have hi := special_inside (s.pixels_in_tile p) h
    refine ⟨p,hp,hi,?_⟩
    dsimp only [Special] at h ⊢
    rw [s.mem_tileX_iff hp hi.1, s.mem_tileX_iff hp hi.2.1, s.mem_tileX_iff hp hi.2.2.1,
      s.mem_tileX_iff hp hi.2.2.2] at h
    exact h
  · rintro ⟨p,hp,hi,h⟩
    refine ⟨p,hp,?_⟩
    dsimp only [Special] at h ⊢
    rw [s.mem_tileX_iff hp hi.1, s.mem_tileX_iff hp hi.2.1, s.mem_tileX_iff hp hi.2.2.1,
      s.mem_tileX_iff hp hi.2.2.2]
    exact h

#print axioms mem_baseP_tile
#print axioms mem_baseE_iff
#print axioms mem_baseD_iff_inside

end XorDiamonds.Scale

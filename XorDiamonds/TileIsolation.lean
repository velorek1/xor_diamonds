import XorDiamonds.BinaryMasks
import XorDiamonds.Definitions
import Mathlib.Data.Nat.Bitwise

/-! Local statements in a tile whose coarse residue is zero. -/

namespace XorDiamonds

variable {d : ℕ}

namespace Scale

/-- At the least scale the high XOR contributes precisely the coarse label. -/
theorem tile_label (s : Scale d) (x y u v : ℕ) (hu : u < s.B) (hv : v < s.B) :
    (((s.B*x+u) ^^^ (s.B*y+v) : ℕ) : ZMod d) =
      ((x ^^^ y : ℕ) : ZMod d) + ((u ^^^ v : ℕ) : ZMod d) := by
  unfold B at *
  rw [split_xor s.m x y u v hu hv, Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat, s.period, one_mul]

theorem mask_cast (k : ℕ) :
    ((2 ^ k - 1 : ℕ) : ZMod d) = (2 : ZMod d) ^ k - 1 := by
  rw [Nat.cast_sub (Nat.two_pow_pos k), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one]

/-- Every proper positive mask has nonzero residue. -/
theorem proper_mask (s : Scale d) {k : ℕ} (hk : 0 < k) (hm : k < s.m) :
    ((2 ^ k - 1 : ℕ) : ZMod d) ≠ 0 := by
  rw [mask_cast, Ne, sub_eq_zero]
  exact s.minimal k hk hm

/-- A central pair is the only consecutive live pair across the main diagonal. -/
theorem adjacent_live (s : Scale d) (u : ℕ) (hu : u+1 < s.B) :
    ((u ^^^ (u+1) : ℕ) : ZMod d) = 0 ↔ u + (u+1) = s.B - 1 := by
  unfold B at hu
  obtain ⟨k, hk, hm, he⟩ := adjacent_mask s.m u hu
  constructor
  · intro h
    have hkm : k = s.m := by
      by_contra hn
      rw [he] at h
      exact s.proper_mask hk (by omega) h
    rw [hkm] at he
    exact (xor_full_iff s.m u (u+1) (by omega) hu).mp he
  · intro h
    rw [(xor_full_iff s.m u (u+1) (by omega) hu).mpr h, mask_cast, s.period, sub_self]

/-- Two-step live neighbours are excluded by oddness and minimality. -/
theorem distance_two_dead (s : Scale d) (ho : Odd d) (u : ℕ) (hu : u+2 < s.B) :
    ((u ^^^ (u+2) : ℕ) : ZMod d) ≠ 0 := by
  obtain ⟨k, hk, hm, he⟩ := distance_two_mask s.m u hu
  rw [he, Nat.cast_mul, Nat.cast_ofNat, two_mul, Ne, ZMod.add_self_eq_zero_iff_eq_zero ho]
  exact s.proper_mask hk hm


theorem eight_le_B (s : Scale d) (hd : 5 ≤ d) : 8 ≤ s.B := by
  have hp := s.pos
  have h := s.period
  have hm : 3 ≤ s.m := by
    by_contra hn
    rcases (show s.m = 1 ∨ s.m = 2 by omega) with he | he
    · rw [he, pow_one] at h
      have h1 : (1 : ZMod d) = 0 := by
        calc
          _ = (2 : ZMod d) - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr h
      exact absurd (ZMod.one_eq_zero_iff.mp h1) (by omega)
    · have h3 : ((3 : ℕ) : ZMod d) = 0 := by
        rw [he] at h
        calc
          _ = (2 : ZMod d) ^ 2 - 1 := by norm_num
          _ = 0 := sub_eq_zero.mpr h
      have hdv := (ZMod.natCast_eq_zero_iff 3 d).mp h3
      exact absurd (Nat.le_of_dvd (by decide : 0 < 3) hdv) (by omega)
  exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ s.m from hm)

def InTile (s : Scale d) (p : Site) : Prop := p.1 < s.B ∧ p.2 < s.B

def OnX (s : Scale d) (p : Site) : Prop :=
  p.1 = p.2 ∨ p.1 + p.2 = s.B - 1

/-- All pixels on either diagonal are live. -/
theorem live_X (s : Scale d) {p : Site} (hp : s.InTile p) (hx : s.OnX p) :
    label d p = 0 := by
  unfold label
  rcases hx with he | he
  · rw [he, Nat.xor_self, Nat.cast_zero]
  · rw [(xor_full_iff s.m p.1 p.2 hp.1 hp.2).mpr he, mask_cast, s.period, sub_self]

/-- Reflection negates the residue, including for non-live pixels. -/
theorem reflected_label (s : Scale d) {u v : ℕ} (hu : u < s.B) (hv : v < s.B) :
    label d (s.B - 1 - u, v) = -label d (u, v) := by
  change (((2^s.m - 1 - u) ^^^ v : ℕ) : ZMod d) = -((u ^^^ v : ℕ) : ZMod d)
  rw [reflect_xor s.m u v hu hv, Nat.cast_sub (by
    have := Nat.xor_lt_two_pow (show u < 2^s.m from hu) (show v < 2^s.m from hv)
    omega), mask_cast, s.period, sub_self, zero_sub]

/-- A live site within two of the main diagonal is on the X. -/
theorem near_main (s : Scale d) (ho : Odd d) {u v : ℕ} (hu : u < s.B) (hv : v < s.B)
    (h₁ : u ≤ v + 2) (h₂ : v ≤ u + 2) (hl : label d (u,v) = 0) : s.OnX (u,v) := by
  change ((u ^^^ v : ℕ) : ZMod d) = 0 at hl
  change u = v ∨ u + v = s.B - 1
  rcases (show u = v ∨ v = u+1 ∨ u = v+1 ∨ v = u+2 ∨ u = v+2 by omega) with
    he | he | he | he | he
  · exact Or.inl he
  · subst v
    exact Or.inr ((s.adjacent_live u hv).mp hl)
  · subst u
    rw [Nat.xor_comm] at hl
    have := (s.adjacent_live v hu).mp hl
    omega
  · subst v
    exact (s.distance_two_dead ho u hv hl).elim
  · subst u
    rw [Nat.xor_comm] at hl
    exact (s.distance_two_dead ho v hu hl).elim

/-- No live eight-neighbour in the same tile can leave the X. -/
theorem isolated (s : Scale d) (ho : Odd d) {p q : Site}
    (hx : s.OnX p) (hq : s.InTile q) (ha : Adj p q) (hl : label d q = 0) :
    s.OnX q := by
  rcases ha with ⟨_, hxq, hyq⟩
  unfold Nat.dist at hxq hyq
  rcases hq with ⟨hu,hv⟩
  rcases hx with he | he
  · exact s.near_main ho hu hv (by omega) (by omega) hl
  · have hr := s.near_main ho (u := s.B - 1 - q.1) (v := q.2)
      (by omega) hv (by omega) (by omega) (by rw [s.reflected_label hu hv, hl, neg_zero])
    unfold OnX at hr ⊢
    simp only at hr
    omega

/-- Positive contact on the main diagonal requires a single toggled low bit.
An all-ones mask can never have residue minus one. -/
theorem mask_contact (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) {k : ℕ}
    (hk : 0 < k) (hm : k ≤ s.m) :
    (((2 ^ k - 1 : ℕ) : ZMod d) = 1 ∨ ((2 ^ k - 1 : ℕ) : ZMod d) = -1) ↔ k = 1 := by
  haveI : Nontrivial (ZMod d) := ZMod.nontrivial_iff.mpr (by omega)
  rw [mask_cast]
  constructor
  · intro h
    rcases k with _ | k
    · omega
    · rw [pow_succ, mul_two] at h
      rcases h with hp | hn
      · have he := sub_eq_iff_eq_add.mp hp
        have h0 : ((2 : ZMod d)^k - 1) + (2^k - 1) = 0 := by
          rw [sub_add_sub_comm, he, sub_self]
        have h1 := sub_eq_zero.mp ((ZMod.add_self_eq_zero_iff_eq_zero ho).mp h0)
        by_cases h : k = 0
        · omega
        · exact (s.minimal k (by omega) (by omega) h1).elim
      · have he := sub_eq_iff_eq_add.mp hn
        rw [neg_add_cancel] at he
        have hzero := (ZMod.add_self_eq_zero_iff_eq_zero ho).mp he
        have hperiod := s.period
        rw [← Nat.add_sub_of_le (show k ≤ s.m by omega), pow_add, hzero, zero_mul] at hperiod
        exact (zero_ne_one hperiod).elim
  · rintro rfl
    left
    norm_num

/-- At each step the nearest off-diagonal pixel has a contact label exactly
when the smaller coordinate is even. -/
theorem adjacent_contact (s : Scale d) (hd : 5 ≤ d) (ho : Odd d)
    (u : ℕ) (hu : u+1 < s.B) : Contact d (u,u+1) ↔ u % 2 = 0 := by
  obtain ⟨k, hk, hm, he⟩ := adjacent_mask s.m u hu
  unfold Contact label
  simp only [he]
  rw [s.mask_contact hd ho hk hm, ← adjacent_xor_one, he]
  constructor
  · rintro rfl
    decide
  · intro h
    have hu : 2^k = (2^1 : ℕ) := by omega
    exact (Nat.pow_right_injective (by decide : 1 < 2)) hu

/-- The antidiagonal swaps the two contact signs. -/
theorem reflected_contact (s : Scale d) {u v : ℕ} (hu : u < s.B) (hv : v < s.B) :
    Contact d (s.B - 1 - u, v) ↔ Contact d (u, v) := by
  unfold Contact
  rw [s.reflected_label hu hv]
  simp only [neg_eq_iff_eq_neg, neg_neg, or_comm]

theorem B_even (s : Scale d) : s.B % 2 = 0 := by
  unfold B
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero s.pos.ne'
  rw [hk, pow_succ]
  omega

/-- This finset contains both arms without any off-diagonal live pixels. -/
def pixels (s : Scale d) : Finset Site :=
  ((Finset.range s.B).image fun t => (t,t)) ∪
  ((Finset.range s.B).image fun t => (t,s.B - 1 - t))

theorem mem_pixels (s : Scale d) {p : Site} :
    p ∈ s.pixels ↔ s.InTile p ∧ s.OnX p := by
  rcases p with ⟨u,v⟩
  simp only [pixels, Finset.mem_union, Finset.mem_image, Finset.mem_range, Prod.mk.injEq,
    InTile, OnX]
  constructor
  · rintro (⟨t, ht, rfl, rfl⟩ | ⟨t, ht, rfl, rfl⟩) <;> omega
  · rintro ⟨⟨hu,hv⟩, he | he⟩
    · exact Or.inl ⟨u,hu,rfl,he⟩
    · exact Or.inr ⟨u,hu,rfl,by omega⟩

/-- Both diagonals contribute B pixels, with no central overlap. -/
theorem card_pixels (s : Scale d) : s.pixels.card = 2*s.B := by
  have he := s.B_even
  have hdis : Disjoint ((Finset.range s.B).image fun t => (t,t))
      ((Finset.range s.B).image fun t => (t,s.B - 1 - t)) := by
    rw [Finset.disjoint_left]
    intro p hp hq
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hp
    obtain ⟨j, hj, heq⟩ := Finset.mem_image.mp hq
    simp only [Finset.mem_range, Prod.mk.injEq] at hi hj heq
    omega
  unfold pixels
  rw [Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.fst h), Finset.card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.fst h), Finset.card_range, two_mul]

def tileRect (s : Scale d) : Rect where
  left := 0
  top := 0
  right := s.B
  bottom := s.B
  width_pos := Nat.two_pow_pos _
  height_pos := Nat.two_pow_pos _

theorem mem_tileRect (s : Scale d) {p : Site} :
    p ∈ s.tileRect.sites ↔ s.InTile p := by
  simp [Rect.sites, tileRect, InTile]

/-- Toggle the least significant bit. -/
def toggle (x : ℕ) := if x % 2 = 0 then x + 1 else x - 1

theorem toggle_step (x : ℕ) : Nat.dist x (toggle x) = 1 := by
  unfold toggle Nat.dist
  split <;> omega

theorem toggle_lt (s : Scale d) {x : ℕ} (hx : x < s.B) : toggle x < s.B := by
  have := s.B_even
  unfold toggle
  split <;> omega

theorem toggle_reflect (s : Scale d) {x : ℕ} (hx : x < s.B) :
    toggle (s.B - 1 - x) = s.B - 1 - toggle x := by
  have := s.B_even
  unfold toggle
  split <;> split <;> omega

theorem contact_swap (u v : ℕ) : Contact d (u,v) ↔ Contact d (v,u) := by
  unfold Contact label
  simp only [Nat.xor_comm u v]

theorem contact_step (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) {u v : ℕ}
    (hu : u < s.B) (hv : v < s.B) (h : Nat.dist u v = 1) :
    Contact d (u,v) ↔ v = toggle u := by
  unfold Nat.dist at h
  unfold toggle
  rcases (show v = u + 1 ∨ u = v + 1 by omega) with he | he
  · subst v
    rw [s.adjacent_contact hd ho u hv]
    split <;> omega
  · subst u
    rw [contact_swap, s.adjacent_contact hd ho v hu]
    split <;> omega

/-- Each main-diagonal site has just its two low-bit neighbours as contacts. -/
theorem main_contact (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) {x u v : ℕ}
    (hx : x < s.B) (hu : u < s.B) (hv : v < s.B) :
    Side (x,x) (u,v) ∧ Contact d (u,v) ↔
      (u = toggle x ∧ v = x) ∨ (u = x ∧ v = toggle x) := by
  constructor
  · rintro ⟨hs, hc⟩
    change Nat.dist x u + Nat.dist x v = 1 at hs
    have hh : (Nat.dist x u = 1 ∧ v = x) ∨ (u = x ∧ Nat.dist x v = 1) := by
      unfold Nat.dist at *
      omega
    rcases hh with ⟨h,rfl⟩ | ⟨rfl,h⟩
    · exact Or.inl ⟨(s.contact_step hd ho hx hu h).mp ((contact_swap _ _).mp hc),rfl⟩
    · exact Or.inr ⟨rfl,(s.contact_step hd ho hx hv h).mp hc⟩
  · rintro (⟨rfl,rfl⟩ | ⟨rfl,rfl⟩)
    · exact ⟨by simp [Side, toggle_step], (contact_swap _ _).mpr
        ((s.contact_step hd ho hx hu (toggle_step _)).mpr rfl)⟩
    · exact ⟨by simp [Side, toggle_step],
        (s.contact_step hd ho hx hv (toggle_step _)).mpr rfl⟩

/-- Exactly the same toggle rule holds on either arm of the X. -/
theorem pixel_contact (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) {p q : Site}
    (hp : p ∈ s.pixels) (hq : q ∈ s.tileRect.sites) :
    Side p q ∧ Contact d q ↔
      (q.1 = toggle p.1 ∧ q.2 = p.2) ∨ (q.1 = p.1 ∧ q.2 = toggle p.2) := by
  rcases p with ⟨x,y⟩
  rcases q with ⟨u,v⟩
  rw [s.mem_pixels] at hp
  rw [s.mem_tileRect] at hq
  simp only [OnX, InTile] at hp hq
  rcases hp with ⟨⟨hx,hy⟩,he | he⟩
  · subst y
    exact s.main_contact hd ho hx hq.1 hq.2
  · have hh := s.main_contact hd ho hy (u := s.B - 1 - u) (v := v) (by omega) hq.2
    rw [s.reflected_contact hq.1 hq.2] at hh
    have hr : Side (x,y) (u,v) ↔ Side (y,y) (s.B-1-u,v) := by
      simp only [Side, Nat.dist]
      omega
    rw [hr, hh]
    simp only
    rw [show x = s.B - 1 - y by omega, s.toggle_reflect hy]
    have := s.toggle_lt hy
    omega

/-- Distinguish the two contacts by the changed coordinate. -/
theorem card_edges (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) :
    (edges d s.tileRect s.pixels).card = 4*s.B := by
  let hor : Site → Site × Site := fun p => (p,(toggle p.1,p.2))
  let ver : Site → Site × Site := fun p => (p,(p.1,toggle p.2))
  have he : edges d s.tileRect s.pixels = s.pixels.image hor ∪ s.pixels.image ver := by
    ext z
    rcases z with ⟨p,q⟩
    simp only [edges, Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨⟨hp,hq⟩,hc⟩
      rcases (s.pixel_contact hd ho hp hq).mp hc with h | h
      · exact Or.inl ⟨p,hp,Prod.ext rfl (Prod.ext h.1.symm h.2.symm)⟩
      · exact Or.inr ⟨p,hp,Prod.ext rfl (Prod.ext h.1.symm h.2.symm)⟩
    · intro h
      rcases h with ⟨a,ha,heq⟩ | ⟨a,ha,heq⟩
      · change (a,(toggle a.1,a.2)) = (p,q) at heq
        injection heq with heq₁ heq₂
        subst p q
        have hb := (s.mem_pixels.mp ha).1
        have hq : (toggle a.1,a.2) ∈ s.tileRect.sites := s.mem_tileRect.mpr
          ⟨s.toggle_lt hb.1, hb.2⟩
        exact ⟨⟨ha,hq⟩,(s.pixel_contact hd ho ha hq).mpr (Or.inl ⟨rfl,rfl⟩)⟩
      · change (a,(a.1,toggle a.2)) = (p,q) at heq
        injection heq with heq₁ heq₂
        subst p q
        have hb := (s.mem_pixels.mp ha).1
        have hq : (a.1,toggle a.2) ∈ s.tileRect.sites := s.mem_tileRect.mpr
          ⟨hb.1, s.toggle_lt hb.2⟩
        exact ⟨⟨ha,hq⟩,(s.pixel_contact hd ho ha hq).mpr (Or.inr ⟨rfl,rfl⟩)⟩
  have hdis : Disjoint (s.pixels.image hor) (s.pixels.image ver) := by
    rw [Finset.disjoint_left]
    intro z hh hv
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨q, _, heq⟩ := Finset.mem_image.mp hv
    have hqp : q = p := congrArg Prod.fst heq
    subst q
    have hh' : p.1 = toggle p.1 := congrArg (fun z => z.2.1) heq
    have hstep := toggle_step p.1
    rw [← hh', Nat.dist_self] at hstep
    omega
  rw [he, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.fst h), Finset.card_image_of_injective _ (fun _ _ h =>
    congrArg Prod.fst h), s.card_pixels]
  omega

theorem adjacent_one (u : ℕ) (he : u % 2 = 0) : label d (u,u+1) = 1 := by
  change ((u ^^^ (u+1) : ℕ) : ZMod d) = 1
  rw [(adjacent_xor_one u).mpr he, Nat.cast_one]

theorem label_swap (u v : ℕ) : label d (u,v) = label d (v,u) := by
  change ((u ^^^ v : ℕ) : ZMod d) = ((v ^^^ u : ℕ) : ZMod d)
  rw [Nat.xor_comm]

/-- Every counted square is based at an even row. Its column is determined
by its diagonal, including when both diagonals run through the centre. -/
theorem mem_squares (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (x y : ℕ) :
    (x,y) ∈ squares d s.tileRect s.pixels ↔
      x+1 < s.B ∧ y+1 < s.B ∧ y % 2 = 0 ∧ (x = y ∨ x+y+1 = s.B-1) := by
  classical
  rw [squares, Finset.mem_filter]
  simp only [InsideSquare, Special, s.mem_tileRect, s.mem_pixels, InTile, OnX]
  constructor
  · rintro ⟨_, ⟨_,_,_,hx,hy⟩, h⟩
    refine ⟨hx,hy,?_⟩
    rcases h with ⟨ha, he, _, hc⟩ | ⟨hb, hc, ha, _⟩
    · have hxy : x = y := by omega
      subst x
      exact ⟨(s.adjacent_contact hd ho y hy).mp (Or.inl hc), Or.inl rfl⟩
    · have hxy : x+y+1 = s.B-1 := by omega
      have hh := s.reflected_contact (u := y+1) (v := y) hy (by omega)
      rw [show s.B-1-(y+1) = x by omega, contact_swap (y+1) y] at hh
      exact ⟨(s.adjacent_contact hd ho y hy).mp (hh.mp (Or.inr ha)), Or.inr hxy⟩
  · rintro ⟨hx,hy,he,h⟩
    refine ⟨by omega, by omega, ?_⟩
    have hc := adjacent_one (d := d) y he
    have hb : label d (y+1,y) = 1 := (label_swap _ _).trans hc
    rcases h with h | h
    · subst x
      exact Or.inl ⟨by omega,by omega,hb,hc⟩
    · have ha := s.reflected_label (u := y+1) (v := y) hy (by omega)
      have hd' := s.reflected_label (u := y) (v := y+1) (by omega) hy
      rw [show s.B-1-(y+1) = x by omega, hb] at ha
      rw [show s.B-1-y = x+1 by omega, hc] at hd'
      exact Or.inr ⟨by omega,by omega,ha,hd'⟩

/-- B/2 eligible squares on each arm, disjoint even at the crossing. -/
theorem card_squares (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) :
    (squares d s.tileRect s.pixels).card = s.B := by
  let f : ℕ → Site := fun i => (2*i,2*i)
  let g : ℕ → Site := fun i => (s.B-2-2*i,2*i)
  let r := Finset.range (s.B/2)
  have he := s.B_even
  have heq : squares d s.tileRect s.pixels = r.image f ∪ r.image g := by
    ext p
    rcases p with ⟨x,y⟩
    simp only [s.mem_squares hd ho, Finset.mem_union, Finset.mem_image, f, g, r,
      Finset.mem_range, Prod.mk.injEq]
    constructor
    · rintro ⟨hx,hy,hmod,h | h⟩
      · exact Or.inl ⟨y/2, by omega, by omega, by omega⟩
      · exact Or.inr ⟨y/2, by omega, by omega, by omega⟩
    · rintro (⟨i,hi,hx,hy⟩ | ⟨i,hi,hx,hy⟩) <;> omega
  have hdis : Disjoint (r.image f) (r.image g) := by
    rw [Finset.disjoint_left]
    intro p hf hg
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    obtain ⟨j,hj,hij⟩ := Finset.mem_image.mp hg
    simp only [r, Finset.mem_range, f, g, Prod.mk.injEq] at hi hj hij
    have hm : 2 ≤ s.m := by
      have hh := s.eight_le_B hd
      unfold B at hh
      by_contra hn
      have ht := Nat.pow_lt_pow_right (by decide : 1 < 2) (show s.m < 2 by omega)
      omega
    have hfour : 4 ∣ s.B := pow_dvd_pow 2 hm
    obtain ⟨k,hk⟩ := hfour
    omega
  have hf : Function.Injective f := by
    intro i j h
    have hh : 2*i = 2*j := congrArg Prod.snd h
    omega
  have hg : Function.Injective g := by
    intro i j h
    have hh : 2*i = 2*j := congrArg Prod.snd h
    omega
  rw [heq, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hg]
  unfold r
  rw [Finset.card_range]
  omega

/-- The three exact internal contributions of a single zero tile. -/
theorem isolated_counts (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) :
    counts d s.tileRect s.pixels = ⟨2*(s.B : ℤ),4*(s.B : ℤ),(s.B : ℤ)⟩ := by
  unfold counts
  rw [s.card_pixels, s.card_edges hd ho, s.card_squares hd ho]
  norm_num

end Scale
end XorDiamonds

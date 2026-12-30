import XorDiamonds.RectPatches
import XorDiamonds.PatchCounts

/-!
Events in a patch, represented by the same witnesses as in Definitions.
We count only terms absent from the internal X baseline. A live site on an
X still has extra contacts across the boundary of its tile.
-/
namespace XorDiamonds.Patch

def OnBoard (z : Site) : Prop :=
  1 ≤ z.1 ∧ z.1 ≤ 6 ∧ 1 ≤ z.2 ∧ z.2 ≤ 6

def SameQuad (z w : Site) : Prop :=
  (z.1 ≤ 3 ↔ w.1 ≤ 3) ∧ (z.2 ≤ 3 ↔ w.2 ≤ 3)

def baseMask (c : Crop) (p : Profile) : ℕ :=
  union4 fun q => if zeroAt c p q then layer q 0 else 0

def IsBase (c : Crop) (p : Profile) (z : Site) : Prop := site (baseMask c p) z.1 z.2

theorem site_base (c : Crop) (p : Profile) (q : Fin 4) (i j : Fin 3) :
    IsBase c p (gridX q i, gridY q j) ↔ zeroAt c p q = true ∧ i = j := by
  have hc : ∀ u v : Fin 3, (0 : Fin 4) = code u v ↔ u = v := by decide +kernel
  unfold IsBase baseMask
  rw [site_union]
  constructor
  · rintro ⟨a, ha⟩
    split at ha
    · obtain ⟨rfl, e⟩ := (site_layer a 0 q i j).mp ha
      exact ⟨by assumption, (hc i j).mp e⟩
    · simp [site] at ha
  · rintro ⟨h, rfl⟩
    exact ⟨q, by simp [h, site_layer, hc]⟩

def board : Finset Site := Finset.Icc 1 6 ×ˢ Finset.Icc 1 6

theorem mem_board (a : Site) : a ∈ board ↔ OnBoard a := by
  simp [board, OnBoard, and_assoc]

/-- Boolean implementations keep closed table entries reducible to kernel primitives. -/
def bit (m : ℕ) (a : Site) := m.testBit (8*a.2 + a.1)

def sameB (a b : Site) :=
  decide (a.1 ≤ 3) == decide (b.1 ≤ 3) &&
    decide (a.2 ≤ 3) == decide (b.2 ≤ 3)

def extraPixels (c : Crop) (p : Profile) : Finset Site :=
  board.filter fun a => bit (occupied c p) a && !bit (baseMask c p) a

def extraEdges (c : Crop) (p : Profile) : Finset (Site × Site) :=
  let u := occupied c p
  let m := baseMask c p
  let z := mask c p .plus ||| mask c p .minus
  ((board.filter fun a => bit u a) ×ˢ board).filter fun ab =>
    let a := ab.1
    let b := ab.2
    Nat.dist a.1 b.1 + Nat.dist a.2 b.2 == 1 && bit z b && !(bit m a && sameB a b)

def squareTest (u m pos neg : ℕ) (a : Site) : Bool :=
  let b := (a.1+1,a.2)
  let f := (a.1,a.2+1)
  let e := (a.1+1,a.2+1)
  (bit u a && bit u e && bit pos b && bit pos f && !(sameB a e && bit m a && bit m e)) ||
  (bit u b && bit u f && bit neg a && bit neg e && !(sameB a e && bit m b && bit m f))

def extraSquares (c : Crop) (p : Profile) : Finset Site :=
  board.filter fun a => a.1 ≤ 5 && a.2 ≤ 5 &&
    squareTest (occupied c p) (baseMask c p) (mask c p .plus) (mask c p .minus) a

private theorem sameB_iff (a b : Site) : sameB a b = true ↔ SameQuad a b := by
  simp [sameB, SameQuad, decide_eq_decide]

theorem mem_extraPixels (c : Crop) (p : Profile) (a : Site) :
    a ∈ extraPixels c p ↔ OnBoard a ∧ site (occupied c p) a.1 a.2 ∧ ¬ IsBase c p a := by
  simp [extraPixels, mem_board, site, IsBase, bit]

theorem mem_extraEdges (c : Crop) (p : Profile) (a b : Site) :
    (a,b) ∈ extraEdges c p ↔ OnBoard a ∧ OnBoard b ∧ Side a b ∧
      site (occupied c p) a.1 a.2 ∧
      (site (mask c p .plus) b.1 b.2 ∨ site (mask c p .minus) b.1 b.2) ∧
      ¬ (IsBase c p a ∧ SameQuad a b) := by
  simp only [extraEdges, Finset.mem_filter, Finset.mem_product, mem_board, Bool.and_eq_true,
    beq_iff_eq, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sameB_iff, Side, IsBase, bit, site,
    Nat.testBit_or, Bool.or_eq_true]
  tauto

theorem mem_extraSquares (c : Crop) (p : Profile) (a : Site) :
    let b := (a.1+1,a.2)
    let f := (a.1,a.2+1)
    let e := (a.1+1,a.2+1)
    a ∈ extraSquares c p ↔ OnBoard a ∧ OnBoard b ∧ OnBoard f ∧ OnBoard e ∧
      ((site (occupied c p) a.1 a.2 ∧ site (occupied c p) e.1 e.2 ∧
        site (mask c p .plus) b.1 b.2 ∧ site (mask c p .plus) f.1 f.2 ∧
        ¬(SameQuad a e ∧ IsBase c p a ∧ IsBase c p e)) ∨
       (site (occupied c p) b.1 b.2 ∧ site (occupied c p) f.1 f.2 ∧
        site (mask c p .minus) a.1 a.2 ∧ site (mask c p .minus) e.1 e.2 ∧
        ¬(SameQuad a e ∧ IsBase c p b ∧ IsBase c p f))) := by
  have h : OnBoard a ∧ a.1 ≤ 5 ∧ a.2 ≤ 5 ↔ OnBoard a ∧ OnBoard (a.1+1,a.2) ∧
      OnBoard (a.1,a.2+1) ∧ OnBoard (a.1+1,a.2+1) := by
    simp only [OnBoard]
    omega
  simp only [extraSquares, Finset.mem_filter, mem_board, Bool.and_eq_true, decide_eq_true_eq,
    squareTest, Bool.or_eq_true, Bool.not_eq_true', Bool.eq_false_iff, ne_eq, sameB_iff,
    IsBase, bit, site, and_assoc]
  rw [← @and_assoc (a.1 ≤ 5) (a.2 ≤ 5) _, ← @and_assoc (OnBoard a) _ _, h]
  simp only [and_assoc]

end XorDiamonds.Patch

import XorDiamonds.ExtraCounts
namespace XorDiamonds.Patch

def extraCheck (c : Crop) (p : Profile) : Bool :=
  let e := ends c p eligibleEnd
  let a := ends c p attachedEnd
  let h := if shared c p then 1 else 0
  (extraPixels c p).card + 4*h == 2*a &&
  (extraEdges c p).card + 12*h == e + 7*a &&
  (extraSquares c p).card + h == a

def extraAt (d : ℕ) (i : Fin 10) (t : Fin d) : Bool :=
  let p := profile d (template i t.val)
  (List.finRange 9).all fun j => extraCheck (crop j) p

def extraFamily (i : Fin 10) : Bool :=
  [5,7,9,11,13].all fun d => (List.finRange d).all fun t => extraAt d i t

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Separate kernel reductions bound peak memory during checking. -/
private theorem family0 : extraFamily 0 = true := by decide +kernel
private theorem family1 : extraFamily 1 = true := by decide +kernel
private theorem family2 : extraFamily 2 = true := by decide +kernel
private theorem family3 : extraFamily 3 = true := by decide +kernel
private theorem family4 : extraFamily 4 = true := by decide +kernel
private theorem family5 : extraFamily 5 = true := by decide +kernel
private theorem family6 : extraFamily 6 = true := by decide +kernel
private theorem family7 : extraFamily 7 = true := by decide +kernel
private theorem family8 : extraFamily 8 = true := by decide +kernel
private theorem family9 : extraFamily 9 = true := by decide +kernel

theorem extra_representatives (i : Fin 10) : extraFamily i = true := by
  fin_cases i
  exacts [family0, family1, family2, family3, family4, family5, family6, family7, family8, family9]

#print axioms extra_representatives

end XorDiamonds.Patch

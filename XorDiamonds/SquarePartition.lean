import XorDiamonds.WitnessSums
import XorDiamonds.SquareTransfer

namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site}

/-- The anchor indexes an entire square. The ownership and chart conditions
include all four sites, whichever signed diagonal is live. -/
theorem square_partition (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    (XorDiamonds.squares d (s.fine R) F).card = (s.baseD C).card + ∑ v ∈ owners R C,
      (extraSquares (retained R v) (profile d (windowAt v))).card := by
  classical
  apply witness_split _ (s.baseD C) (owners R C)
    (fun v => extraSquares (retained R v) (profile d (windowAt v)))
    (PatchSquare s.B) (loc s.B) (world s.B) (s.baseD_subset hc hf hs)
  · exact fun _ h => square_owner s hd ho hc hf hs h
  · intro v hv z hz hp
    have hm := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hz).1).2.1
    obtain ⟨ha,hb,hf',he⟩ := hp
    exact ⟨(square_local s hd ho hc hf hs ((mem_owners hc).mp hv) hm ha hb hf' he).mpr hz,
      from_loc ha⟩
  · intro v hv a ha
    have hseed := (mem_owners hc).mp hv
    obtain ⟨hm,hp,he⟩ := square_world s hd ho hc hf hs hseed ha
    refine ⟨?_,hp,he⟩
    obtain ⟨h0,h1,h2,h3⟩ := hp
    apply (square_local s hd ho hc hf hs hseed hm h0 h1 h2 h3).mp
    rwa [he]

#print axioms square_partition

end XorDiamonds.Patch

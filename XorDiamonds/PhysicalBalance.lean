import XorDiamonds.SquarePartition
import XorDiamonds.GlobalBalance

/-! Discharge the three witness partitions before invoking the incidence
identities. No event totals or balance laws are assumed of the fine crop. -/
namespace XorDiamonds.Patch

variable {d : ℕ} {R : Rect} {C F : Finset Site}

theorem inherited_balance (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    balance s.B (counts d R C) (counts d (s.fine R) F) (vertexEvents d R C) := by
  apply geometric_balance s hd ho hc
  · rw [pixel_partition s hd ho hc hf hs, Nat.cast_add, cast_total]
  · rw [edge_partition s hd ho hc hf hs, Nat.cast_add, cast_total]
  · rw [square_partition s hd ho hc hf hs, Nat.cast_add, cast_total]

/-- Every sample-carrying component has the required count vector. -/
theorem inherited_counts (s : Scale d) (hd : 5 ≤ d) (ho : Odd d) (hc : Component d R C)
    (hf : Component d (s.fine R) F) (hs : ∀ p ∈ C, sample s.B p ∈ F) :
    counts d (s.fine R) F = update s.B (counts d R C) := by
  obtain ⟨he,ha,hd'⟩ := incidence_totals hd hc
  exact compose_counts (inherited_balance s hd ho hc hf hs) he ha hd'

#print axioms inherited_balance
#print axioms inherited_counts

end XorDiamonds.Patch

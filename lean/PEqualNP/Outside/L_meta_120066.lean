import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_120066
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.not, [9]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [5, 9]⟩, ⟨GateOp.and, [12, 11]⟩, ⟨GateOp.and, [4, 13]⟩, ⟨GateOp.and, [10, 6]⟩, ⟨GateOp.or, [14, 15]⟩, ⟨GateOp.or, [17, 16]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_120066

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_120066 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18332738 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_120066.witness, PEqualNP.Outside.L_meta_120066.fit, by decide +kernel, by decide, by decide +kernel⟩

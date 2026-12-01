import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116394
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [3, 6]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [5, 11]⟩, ⟨GateOp.or, [9, 12]⟩, ⟨GateOp.or, [0, 12]⟩, ⟨GateOp.or, [8, 14]⟩, ⟨GateOp.or, [7, 4]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.and, [15, 10]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116394

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116394 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 18127042 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116394.witness, PEqualNP.Outside.L_meta_116394.fit, by decide +kernel, by decide, by decide +kernel⟩

import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116314
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [0, 1]⟩, ⟨GateOp.or, [1, 2]⟩, ⟨GateOp.or, [3, 4]⟩, ⟨GateOp.or, [5, 7]⟩, ⟨GateOp.and, [12, 10]⟩, ⟨GateOp.and, [11, 14]⟩, ⟨GateOp.and, [13, 9]⟩, ⟨GateOp.and, [2, 8]⟩, ⟨GateOp.or, [15, 16]⟩, ⟨GateOp.or, [19, 17]⟩, ⟨GateOp.or, [20, 18]⟩], 21⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116314

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116314 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 12 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17312997 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116314.witness, PEqualNP.Outside.L_meta_116314.fit, by decide +kernel, by decide, by decide +kernel⟩

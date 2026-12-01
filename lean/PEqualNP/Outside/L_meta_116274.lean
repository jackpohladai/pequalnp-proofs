import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_116274
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.not, [4]⟩, ⟨GateOp.or, [2, 3]⟩, ⟨GateOp.or, [9, 11]⟩, ⟨GateOp.or, [5, 6]⟩, ⟨GateOp.or, [7, 13]⟩, ⟨GateOp.or, [8, 4]⟩, ⟨GateOp.and, [10, 14]⟩, ⟨GateOp.and, [12, 15]⟩, ⟨GateOp.or, [16, 17]⟩], 18⟩

theorem fit : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_116274

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_116274 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 17284327 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_116274.witness, PEqualNP.Outside.L_meta_116274.fit, by decide +kernel, by decide, by decide +kernel⟩

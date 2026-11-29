import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_74365
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit := ⟨[⟨GateOp.or, [4, 5]⟩, ⟨GateOp.or, [6, 10]⟩, ⟨GateOp.or, [2, 10]⟩, ⟨GateOp.or, [8, 12]⟩, ⟨GateOp.or, [1, 0]⟩, ⟨GateOp.or, [3, 11]⟩, ⟨GateOp.or, [7, 15]⟩, ⟨GateOp.and, [14, 11]⟩, ⟨GateOp.and, [13, 16]⟩, ⟨GateOp.or, [17, 18]⟩], 19⟩

theorem fit : Monotone2 witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp

end PEqualNP.Outside.L_meta_74365

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_74365 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 32808035 (5 * i.val + j.val)) C) := by
  exact ⟨PEqualNP.Outside.L_meta_74365.witness, PEqualNP.Outside.L_meta_74365.fit, by decide +kernel, by decide, by decide +kernel⟩

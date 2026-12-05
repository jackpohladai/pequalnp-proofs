import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_158653 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446744073424269054 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.and, [6, 2]⟩, ⟨.and, [7, 1]⟩, ⟨.or, [8, 1]⟩, ⟨.or, [5, 7]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [11, 0]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

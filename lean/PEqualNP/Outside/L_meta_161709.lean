import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_161709 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446182218972659966 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 7) := by
  refine ⟨{ gates := [⟨.not, [3]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [0, 1]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.and, [11, 7]⟩], output := 12 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

import Mathlib
import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_160052 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (13889101254398137685 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 6) := by
  refine ⟨{ gates := [⟨.or, [5, 0]⟩, ⟨.not, [6]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [2, 8]⟩, ⟨.and, [9, 1]⟩, ⟨.or, [10, 7]⟩], output := 11 }, ?_, ?_, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo]
  · decide
  · decide +kernel

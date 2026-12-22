import OMAStatements.S_mo_161877
import Mathlib

-- The rotation r of D4 has order 4. In Z/2 x A5 every element with fourth power 1 already
-- has square 1 (A5 has no element of order 4), so an injective hom would force r^2 = 1.

theorem OMA.solution : type_of% @OMA.S_mo_161877.main := by
  rintro ⟨f, hf⟩
  have hA : ∀ σ : alternatingGroup (Fin 5), σ ^ 4 = 1 → σ ^ 2 = 1 := by decide +kernel
  have hZ : ∀ a : Multiplicative (ZMod 2), a ^ 2 = 1 := by decide
  have hr4 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 4 = 1 := by decide
  have hr2 : (DihedralGroup.r 1 : DihedralGroup 4) ^ 2 ≠ 1 := by decide
  have h4 : (f (DihedralGroup.r 1)) ^ 4 = 1 := by rw [← map_pow, hr4, map_one]
  have h2 : (f (DihedralGroup.r 1)) ^ 2 = 1 := by
    apply Prod.ext
    · exact hZ _
    · exact hA _ (congrArg Prod.snd h4)
  apply hr2
  apply hf
  rw [map_pow, h2, map_one]

import OMAStatements.S_mo_300337
import Mathlib
open RingHom

theorem OMA.solution : type_of% @OMA.S_mo_300337.main := by
  intro R S _ _ _ _ _ hR hS hd
  let f := algebraMap R S
  have hinj : Function.Injective f := by
    by_contra h
    obtain ⟨m, hm⟩ := Ideal.exists_maximal S
    let := hm
    let p := m.comap f
    have hk : (ker f).IsPrime := Ideal.comap_isPrime _ ⊥
    have hk0 : ker f ≠ ⊥ := by simpa [injective_iff_ker_eq_bot] using h
    have hkm := hk.isMaximal hk0
    have he : ker (f) = p := hkm.eq_of_le (Ideal.IsPrime.ne_top inferInstance) (Ideal.comap_mono bot_le)
    have hp : p.IsMaximal := he ▸ hkm
    have hz : p.map (algebraMap R (Localization.AtPrime m)) = ⊥ := by
      rw [Ideal.map_eq_bot_iff_le_ker, ← he]
      intro x hx
      change algebraMap R (Localization.AtPrime m) x = 0
      rw [IsScalarTower.algebraMap_apply R S, show f x = 0 from hx, map_zero]
    have hh := hd m
    change ringKrullDim (Localization.AtPrime m) = ringKrullDim (Localization.AtPrime p) + ringKrullDim (Localization.AtPrime m ⧸ p.map _) at hh
    rw [hz] at hh
    have eqd := (RingEquiv.quotientBot (Localization.AtPrime m)).ringKrullDim
    rw [eqd, hS m, hR p] at hh
    exact (by decide : (1 : WithBot ℕ∞) ≠ 1 + 1) hh
  letI : Module.IsTorsionFree R S := by
    constructor
    intro r hr a b hab
    have hab' : f r * a = f r * b := by
      simpa only [Algebra.smul_def] using hab
    exact mul_left_cancel₀ (fun e => hr.ne_zero (hinj (e.trans (map_zero _).symm))) hab'
  infer_instance


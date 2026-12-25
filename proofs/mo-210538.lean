import OMAStatements.S_mo_210538
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_210538.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro A G _ _ φ hsurj
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective φ hsurj⟩
  · intro K L _ _ _ _ x
    exact Algebra.norm_algebraMap x
  · intro U _ f hf N
    let ψ : Multiplicative ℤ × U →* Multiplicative (ZMod f) :=
      { toFun := fun x ↦ Multiplicative.ofAdd ((Multiplicative.toAdd x.1 : ℤ) : ZMod f)
        map_one' := by simp
        map_mul' := fun x y ↦ by
          simp only [Prod.fst_mul, toAdd_mul, Int.cast_add, ofAdd_add] }
    have hsurj : Function.Surjective ψ := fun z ↦ by
      refine ⟨(Multiplicative.ofAdd ((Multiplicative.toAdd z).val : ℤ), 1), ?_⟩
      change Multiplicative.ofAdd ((((Multiplicative.toAdd z).val : ℤ) : ZMod f)) = z
      have : NeZero f := ⟨by omega⟩
      simp [Int.cast_natCast, ZMod.natCast_zmod_val]
    have hker : ψ.ker = N := by
      ext ⟨n, u⟩
      change Multiplicative.ofAdd ((Multiplicative.toAdd n : ℤ) : ZMod f) = 1 ↔
        (f : ℤ) ∣ Multiplicative.toAdd n
      rw [← ofAdd_zero, Multiplicative.ofAdd.injective.eq_iff, ZMod.intCast_zmod_eq_zero_iff_dvd]
    rw [← hker]
    exact ⟨QuotientGroup.quotientKerEquivOfSurjective ψ hsurj⟩
  · intro U G _ _ Frob φ₁ φ₂ h1u h2u h1π h2π
    ext ⟨n, u⟩
    have hsplit : (n, u) = (Multiplicative.ofAdd 1, (1 : U)) ^ (Multiplicative.toAdd n) * (1, u) := by
      refine Prod.ext ?_ (by simp)
      change n = (Multiplicative.ofAdd (1 : ℤ)) ^ (Multiplicative.toAdd n) * 1
      rw [mul_one, ← ofAdd_zsmul, zsmul_eq_mul, mul_one]; simp
    rw [hsplit, map_mul, map_mul, map_zpow, map_zpow, h1u u, h2u u, h1π, h2π]

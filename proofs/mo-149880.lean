import OMAStatements.S_mo_149880
import Mathlib.Data.Rat.Lemmas
import Mathlib.GroupTheory.QuotientGroup.Defs
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Basic

open TensorProduct

theorem OMA.solution : type_of% @OMA.S_mo_149880.main := by
  intro Z V _ _ _ _ c K_num hle
  -- Factor c : Z →+ V through Z ⧸ c.ker
  let cBar : (Z ⧸ c.ker) →+ V := QuotientAddGroup.lift c.ker c (fun _ hx => hx)
  have hcBar_inj : Function.Injective cBar := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    induction x using QuotientAddGroup.induction_on with
    | H z =>
      exact (QuotientAddGroup.eq_zero_iff z).mpr hx
  -- Build the ℚ-linear map φ : ℚ ⊗[ℤ] (Z ⧸ c.ker) →ₗ[ℚ] V
  let φZ : TensorProduct ℤ ℚ (Z ⧸ c.ker) →ₗ[ℤ] V :=
    TensorProduct.lift
      { toFun := fun q =>
          { toFun := fun x => q • cBar x
            map_add' := fun x₁ x₂ => by rw [map_add, smul_add]
            map_smul' := fun n x => by
              change q • cBar (n • x) = n • (q • cBar x)
              rw [map_zsmul, smul_comm] }
        map_add' := fun q₁ q₂ => by
          ext x
          exact add_smul q₁ q₂ (cBar x)
        map_smul' := fun n q => by
          ext x
          change (n • q) • cBar x = n • (q • cBar x)
          exact smul_assoc n q (cBar x) }
  let φ : TensorProduct ℤ ℚ (Z ⧸ c.ker) →ₗ[ℚ] V :=
    { toFun := φZ
      map_add' := φZ.map_add
      map_smul' := fun r t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul q x =>
          change φZ ((r * q) ⊗ₜ[ℤ] x) = r • φZ (q ⊗ₜ[ℤ] x)
          change (r * q) • cBar x = r • (q • cBar x)
          rw [mul_smul]
        | add t₁ t₂ ih₁ ih₂ =>
          rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
  -- Every element of ℚ ⊗[ℤ] (Z ⧸ c.ker) is a pure tensor (m : ℚ)⁻¹ ⊗ₜ x with m > 0
  have hpure : ∀ t : TensorProduct ℤ ℚ (Z ⧸ c.ker),
      ∃ (m : ℕ) (_ : 0 < m) (x : Z ⧸ c.ker), t = ((m : ℚ)⁻¹) ⊗ₜ[ℤ] x := by
    intro t
    induction t using TensorProduct.induction_on with
    | zero =>
      exact ⟨1, Nat.one_pos, 0, by simp⟩
    | tmul q x =>
      refine ⟨q.den, q.pos, q.num • x, ?_⟩
      have hq : q = q.num • ((q.den : ℚ)⁻¹) := by
        rw [zsmul_eq_mul, ← div_eq_mul_inv]
        exact (Rat.num_div_den q).symm
      calc q ⊗ₜ[ℤ] x = (q.num • ((q.den : ℚ)⁻¹)) ⊗ₜ[ℤ] x := by conv_lhs => rw [hq]
        _ = ((q.den : ℚ)⁻¹) ⊗ₜ[ℤ] (q.num • x) := TensorProduct.smul_tmul q.num _ x
    | add t₁ t₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨m₁, hm₁, x₁, rfl⟩
      rcases ih₂ with ⟨m₂, hm₂, x₂, rfl⟩
      refine ⟨m₁ * m₂, Nat.mul_pos hm₁ hm₂, (m₂ : ℤ) • x₁ + (m₁ : ℤ) • x₂, ?_⟩
      have hm₁q : (m₁ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm₁)
      have hm₂q : (m₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm₂)
      have h1 : ((m₁ : ℚ)⁻¹) = (m₂ : ℤ) • (((m₁ * m₂ : ℕ) : ℚ)⁻¹) := by
        rw [zsmul_eq_mul]
        push_cast
        rw [mul_inv, mul_comm ((m₁ : ℚ)⁻¹), ← mul_assoc, mul_inv_cancel₀ hm₂q, one_mul]
      have h2 : ((m₂ : ℚ)⁻¹) = (m₁ : ℤ) • (((m₁ * m₂ : ℕ) : ℚ)⁻¹) := by
        rw [zsmul_eq_mul]
        push_cast
        rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ hm₁q, one_mul]
      rw [TensorProduct.tmul_add, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← h1, ← h2]
  have hφ_inj : Function.Injective φ := by
    rw [injective_iff_map_eq_zero]
    intro t ht
    rcases hpure t with ⟨m, hm, x, rfl⟩
    have hsmul : ((m : ℚ)⁻¹) • cBar x = 0 := ht
    have hmq : ((m : ℚ)⁻¹) ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm))
    have hcx : cBar x = 0 := (smul_eq_zero.mp hsmul).resolve_left hmq
    have hx : x = 0 := hcBar_inj (hcx.trans (map_zero cBar).symm)
    rw [hx, TensorProduct.tmul_zero]
  -- Build the surjective ℚ-linear map π : ℚ ⊗[ℤ] (Z ⧸ c.ker) →ₗ[ℚ] ℚ ⊗[ℤ] (Z ⧸ K_num)
  let qmap : (Z ⧸ c.ker) →ₗ[ℤ] (Z ⧸ K_num) :=
    (QuotientAddGroup.map c.ker K_num (AddMonoidHom.id Z) hle).toIntLinearMap
  have hqmap_surj : Function.Surjective qmap := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H z =>
      exact ⟨QuotientAddGroup.mk z, rfl⟩
  let πZ : TensorProduct ℤ ℚ (Z ⧸ c.ker) →ₗ[ℤ] TensorProduct ℤ ℚ (Z ⧸ K_num) :=
    LinearMap.lTensor ℚ qmap
  let π : TensorProduct ℤ ℚ (Z ⧸ c.ker) →ₗ[ℚ] TensorProduct ℤ ℚ (Z ⧸ K_num) :=
    { toFun := πZ
      map_add' := πZ.map_add
      map_smul' := fun r t => by
        induction t using TensorProduct.induction_on with
        | zero => simp
        | tmul q x =>
          change (r * q) ⊗ₜ[ℤ] qmap x = r • (q ⊗ₜ[ℤ] qmap x)
          rfl
        | add t₁ t₂ ih₁ ih₂ =>
          rw [smul_add, map_add, map_add, smul_add, ih₁, ih₂] }
  have hπ_surj : Function.Surjective π := by
    intro y
    induction y using TensorProduct.induction_on with
    | zero => exact ⟨0, map_zero π⟩
    | tmul q x =>
      rcases hqmap_surj x with ⟨x₀, rfl⟩
      exact ⟨q ⊗ₜ[ℤ] x₀, rfl⟩
    | add y₁ y₂ ih₁ ih₂ =>
      rcases ih₁ with ⟨t₁, rfl⟩
      rcases ih₂ with ⟨t₂, rfl⟩
      exact ⟨t₁ + t₂, map_add π t₁ t₂⟩
  have hfin_ker : Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ c.ker)) :=
    Module.Finite.of_injective φ hφ_inj
  have hfin_num : Module.Finite ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) :=
    Module.Finite.of_surjective π hπ_surj
  refine ⟨hfin_num, ?_⟩
  have h1 : Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ K_num)) ≤
      Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ c.ker)) := by
    have hsum := LinearMap.finrank_range_add_finrank_ker π
    rw [LinearMap.range_eq_top.mpr hπ_surj, finrank_top] at hsum
    omega
  have h2 : Module.finrank ℚ (TensorProduct ℤ ℚ (Z ⧸ c.ker)) ≤ Module.finrank ℚ V :=
    LinearMap.finrank_le_finrank_of_injective hφ_inj
  exact le_trans h1 h2

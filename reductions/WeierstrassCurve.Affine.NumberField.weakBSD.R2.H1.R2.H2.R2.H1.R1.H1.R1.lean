import OMAReductions.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.Integer

/-! Extract the characteristic-zero coefficient match from fixed-level congruences. -/
namespace OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1

lemma rational_solution_of_congruences {d : ℕ} (a : ℕ → ℤ) (b : Fin d → ℕ → ℤ)
    (h : ∀ B : ℕ, ∃ (m : ℕ) (x : Fin d → ℤ), B < m ∧
      ∀ n ≤ B, (m : ℤ) ∣ a n - ∑ i, x i * b i n) :
    ∃ x : Fin d → ℚ, ∀ n, (a n : ℚ) = ∑ i, x i * (b i n : ℚ) := by
  classical
  let V := ℚ × (Fin d → ℚ)
  let P : V →ₗ[ℚ] ℚ := LinearMap.fst ℚ ℚ (Fin d → ℚ)
  let row : ℕ → (V →ₗ[ℚ] ℚ) := fun n ↦
    ((a n : ℚ) • P) - ∑ i : Fin d,
      (b i n : ℚ) • ((LinearMap.proj i).comp (LinearMap.snd ℚ ℚ (Fin d → ℚ)))
  have row_def (n : ℕ) (v : V) : row n v = (a n : ℚ) * v.1 - ∑ i, (b i n : ℚ) * v.2 i := by
    simp [row, P, LinearMap.fst, LinearMap.snd]
  have hker : ¬ (⨅ n, LinearMap.ker (row n)) ≤ LinearMap.ker P := by
    intro hle
    obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (FiniteDimensional.mem_span_of_iInf_ker_le_ker hle)
    let C : Matrix Unit c.support ℚ := fun _ n => c n.val
    let B := max C.den (c.support.sup id)
    obtain ⟨m, x, hm, hx⟩ := h B
    let v : V := (1, fun i ↦ (x i : ℚ))
    have hc' := LinearMap.congr_fun hc v
    simp only [Finsupp.sum, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul, row_def,
      P, LinearMap.fst, LinearMap.coe_mk, AddHom.coe_mk, v, mul_one] at hc'
    rw [← Finset.sum_attach] at hc'
    let R (n : ℕ) : ℤ := a n - ∑ i, x i * b i n
    have hcR : ∑ n ∈ c.support.attach, (C () n) * (R n.val : ℚ) = 1 := by
      convert hc' using 2 with n hn
      simp [C, R, mul_comm]
    have hcZ : (∑ n ∈ c.support.attach, C.num () n * R n.val) = (C.den : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      push_cast
      calc
        _ = (C.den : ℚ) * (∑ n ∈ c.support.attach, C () n * (R n.val : ℚ)) := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          have hh := (div_eq_iff (Nat.cast_ne_zero.mpr C.den_ne_zero)).mp (C.num_div_den () n)
          rw [hh]
          ring
        _ = _ := by rw [hcR, mul_one]
    have hd : (m : ℤ) ∣ (C.den : ℤ) := by
      rw [← hcZ]
      apply Finset.dvd_sum
      intro n hn
      have hn' : n.val ≤ c.support.sup id := Finset.le_sup (f := id) n.property
      exact dvd_mul_of_dvd_right (hx n.val (hn'.trans (le_max_right _ _))) _
    have hh := Nat.le_of_dvd (Nat.pos_of_ne_zero C.den_ne_zero) (Int.ofNat_dvd.mp hd)
    omega
  have hex : ∃ v, v ∈ (⨅ n, LinearMap.ker (row n)) ∧ v ∉ LinearMap.ker P := by
    by_contra! haux
    exact hker (fun _ hv ↦ haux _ hv)
  obtain ⟨v, hv, hP⟩ := hex
  have hvn : ∀ n, row n v = 0 := by simpa [Submodule.mem_iInf] using hv
  have hv0 : v.1 ≠ 0 := hP
  refine ⟨fun i ↦ v.2 i / v.1, fun n ↦ ?_⟩
  have hn := hvn n
  rw [row_def, sub_eq_zero] at hn
  apply mul_right_cancel₀ hv0
  rw [hn, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  field_simp

/-- The integral coefficient lattice at a fixed level has finitely many generators.
    The spanning requirement is only for forms with integral coefficients. -/
def H1 : Prop := ∀ (N : ℕ),
    let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    0 < N → ∃ (d : ℕ) (f : Fin d → CuspForm Γ 2) (b : Fin d → ℕ → ℤ),
      (∀ i n, (UpperHalfPlane.qExpansion 1 (f i)).coeff (n + 1) = (b i n : ℂ)) ∧
      ∀ (g : CuspForm Γ 2) (c : ℕ → ℤ),
        (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) →
        ∃ x : Fin d → ℤ, ∀ n, c n = ∑ i, x i * b i n

/-- At one fixed level, integral cusp forms realize arbitrarily long initial
    elliptic coefficient lists modulo arbitrarily large moduli. The forms and
    moduli may both vary, and no exact match is required on a finite list. -/
def H2 : Prop := ∀ (A : WeierstrassCurve.Affine ℚ) [A.IsElliptic],
    ∃ N : ℕ, 0 < N ∧ ∀ B : ℕ, ∃ m : ℕ, B < m ∧
      ∃ (g : CuspForm ((CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2)
        (c : ℕ → ℤ),
      (∀ n, (UpperHalfPlane.qExpansion 1 g).coeff (n + 1) = (c n : ℂ)) ∧
      ∀ n ≤ B, (m : ℤ) ∣ A.LFunction (n + 1) - c n

lemma coeff_map (N n : ℕ) :
    let Γ := (CongruenceSubgroup.Gamma0 N).map (Matrix.SpecialLinearGroup.mapGL ℝ)
    ∃ F : CuspForm Γ 2 →ₗ[ℂ] ℂ, ∀ g, F g = (UpperHalfPlane.qExpansion 1 g).coeff n := by
  dsimp only
  have hp : (1 : ℝ) ∈ ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)).strictPeriods := by
    rw [CongruenceSubgroup.strictPeriods_Gamma0]
    exact AddSubgroup.mem_zmultiples _
  let F : CuspForm ((CongruenceSubgroup.Gamma0 N).map
      (Matrix.SpecialLinearGroup.mapGL ℝ)) 2 →ₗ[ℂ] ℂ := {
    toFun := fun g => (UpperHalfPlane.qExpansion 1 g).coeff n
    map_add' := fun g h => by
      change (UpperHalfPlane.qExpansion 1 (⇑g + ⇑h)).coeff n = _
      rw [ModularForm.qExpansion_add one_pos hp g h, map_add]
    map_smul' := fun t g => by
      change (UpperHalfPlane.qExpansion 1 (t • ⇑g)).coeff n = _
      rw [ModularForm.qExpansion_smul one_pos hp t g, PowerSeries.coeff_smul]
      rfl }
  exact ⟨F, fun _ => rfl⟩

theorem main : H1 → H2 → OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1.H1 := by
  classical
  intro h1 h2 A _
  obtain ⟨N, hN, hcong⟩ := h2 A
  obtain ⟨d, f, b, hf, hgen⟩ := h1 N hN
  have h : ∀ B : ℕ, ∃ (m : ℕ) (x : Fin d → ℤ), B < m ∧
      ∀ n ≤ B, (m : ℤ) ∣ A.LFunction (n + 1) - ∑ i, x i * b i n := by
    intro B
    obtain ⟨m, hm, g, c, hg, hmc⟩ := hcong B
    obtain ⟨x, hx⟩ := hgen g c hg
    exact ⟨m, x, hm, fun n hn => hx n ▸ hmc n hn⟩
  obtain ⟨x, hx⟩ := rational_solution_of_congruences _ _ h
  refine ⟨N, ⟨hN.ne'⟩, ∑ i, (x i : ℂ) • f i, fun n hn => ?_⟩
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨F, hF⟩ := coeff_map N (k + 1)
  rw [← hF, map_sum]
  simp only [map_smul]
  simp only [hF, hf, smul_eq_mul]
  exact_mod_cast (hx k).symm

end OMA.R_WeierstrassCurve_Affine_NumberField_weakBSD_R2_H1_R2_H2_R2_H1_R1_H1_R1

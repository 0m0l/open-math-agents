import OMAStatements.S_mo_361379
import Mathlib

namespace OMA.W295

open MeasureTheory

theorem vol0 (n : ℕ) (hn : 1 ≤ n) (ρ : ℝ) (hρ : 0 ≤ ρ) :
    volume {x : Fin n → ℝ | ∑ i, |x i| < ρ} = ENNReal.ofReal (ρ ^ n * 2 ^ n / n.factorial) := by
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have h := MeasureTheory.volume_sum_rpow_lt (ι := Fin n) (p := 1) le_rfl ρ
  simp only [div_one, Real.rpow_one, Fintype.card_fin, Real.Gamma_nat_eq_factorial,
    one_add_one_eq_two, Real.Gamma_two, mul_one] at h
  rw [h, ← ENNReal.ofReal_pow hρ, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

theorem pack (n : ℕ) (hn : 1 ≤ n) (c : ℝ) (hc : 0 < c) (N : Fin n → ℝ) (hN : ∀ i, c ≤ N i)
    (F : Finset (Fin n → ℝ)) (hbox : ∀ v ∈ F, ∀ i, N i < v i ∧ v i ≤ 2 * N i)
    (hsep : ∀ v ∈ F, ∀ w ∈ F, v ≠ w → c ≤ ∑ i, |v i - w i|) :
    (F.card : ℝ) * (c ^ n / n.factorial) ≤ 2 ^ n * ∏ i, N i := by
  let B : (Fin n → ℝ) → Set (Fin n → ℝ) := fun v => {x | ∑ i, |x i - v i| < c / 2}
  have hmeas : ∀ v, MeasurableSet (B v) := by
    intro v
    exact (isOpen_lt (continuous_finsetSum _ fun i _ =>
      ((continuous_apply i).sub continuous_const).abs) continuous_const).measurableSet
  have hvol : ∀ v, volume (B v) = ENNReal.ofReal (c ^ n / n.factorial) := by
    intro v
    have e : B v = (fun x => x + (-v)) ⁻¹' {x : Fin n → ℝ | ∑ i, |x i| < c / 2} := by
      ext x; simp [B, sub_eq_add_neg]
    rw [e, measure_preimage_add_right, vol0 n hn (c / 2) (by positivity)]
    congr 1
    rw [div_pow]
    field_simp
  have hdisj : (F : Set (Fin n → ℝ)).PairwiseDisjoint B := by
    intro v hv w hw hvw
    rw [Function.onFun, Set.disjoint_left]
    intro x hxv hxw
    have h1 : ∑ i, |x i - v i| < c / 2 := hxv
    have h2 : ∑ i, |x i - w i| < c / 2 := hxw
    have h3 := hsep v hv w hw hvw
    have h4 : ∑ i, |v i - w i| ≤ ∑ i, (|x i - v i| + |x i - w i|) := by
      apply Finset.sum_le_sum
      intro i _
      have := abs_sub_le (v i) (x i) (w i)
      rwa [abs_sub_comm (v i) (x i)] at this
    rw [Finset.sum_add_distrib] at h4
    linarith
  have hsub : (⋃ v ∈ F, B v) ⊆ Set.pi Set.univ (fun i => Set.Ioo (N i - c / 2) (2 * N i + c / 2)) := by
    intro x hx
    simp only [Set.mem_iUnion] at hx
    obtain ⟨v, hv, hxv⟩ := hx
    have h1 : ∑ i, |x i - v i| < c / 2 := hxv
    intro i _
    have h2 : |x i - v i| ≤ ∑ i, |x i - v i| :=
      Finset.single_le_sum (f := fun i => |x i - v i|) (fun j _ => abs_nonneg _) (Finset.mem_univ i)
    have h3 := abs_lt.mp (lt_of_le_of_lt h2 h1)
    have := hbox v hv i
    constructor <;> linarith [h3.1, h3.2]
  have hle := measure_mono (μ := volume) hsub
  rw [measure_biUnion_finset hdisj (fun v _ => hmeas v), Real.volume_pi_Ioo] at hle
  simp only [hvol, Finset.sum_const, nsmul_eq_mul] at hle
  have hpos : ∀ i, 0 ≤ 2 * N i + c / 2 - (N i - c / 2) := by
    intro i; have := hN i; linarith
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => hpos i), ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (Finset.prod_nonneg fun i _ => hpos i)] at hle
  refine hle.trans ?_
  calc ∏ i, (2 * N i + c / 2 - (N i - c / 2)) ≤ ∏ i : Fin n, (2 * N i) := by
        apply Finset.prod_le_prod
        · intro i _; exact hpos i
        · intro i _; have := hN i; linarith
    _ = 2 ^ n * ∏ i, N i := by
        rw [Finset.prod_mul_distrib]; simp

end OMA.W295

theorem OMA.solution : type_of% @OMA.S_mo_361379.main := by
  intro n M C N r A b hn hM hN hr hA hdet
  have hAne : A ≠ 0 := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    rintro rfl
    exact hdet Matrix.det_zero
  obtain ⟨i0, j0, hij⟩ : ∃ i j, A i j ≠ 0 := by
    by_contra h
    simp only [not_exists, not_not] at h
    exact hAne (by ext i j; exact h i j)
  have hC1 : 1 ≤ C := by
    have h1 : (1 : ℝ) ≤ ((|A i0 j0| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hij
    have h2 := hA i0 j0
    have h3 : ((|A i0 j0| : ℤ) : ℝ) = |(A i0 j0 : ℝ)| := by push_cast; rfl
    rw [h3] at h1
    exact h1.trans h2
  have hC0 : 0 < C := by linarith
  have hM0 : 0 < M := by linarith
  have hNpos : ∀ i, 0 < N i := fun i => lt_of_lt_of_le hM0 (hN i)
  set T : Set (Fin n → ℝ) := {v : Fin n → ℝ | (∀ i, N i < v i ∧ v i ≤ 2 * N i) ∧
        ∀ i, ∃ z : ℤ, ((A.map (Int.cast : ℤ → ℝ)).mulVec v + b) i = r i * z} with hT
  have hRHS : 0 ≤ 2 ^ n * (n.factorial : ℝ) * C ^ n * ∏ i, N i / M := by
    have : 0 ≤ ∏ i, N i / M := Finset.prod_nonneg fun i _ => (div_pos (hNpos i) hM0).le
    positivity
  by_cases hfin : T.Finite
  swap
  · rw [Set.Infinite.ncard hfin]
    simpa using hRHS
  rw [Set.ncard_eq_toFinset_card T hfin]
  have hdetR : (A.map (Int.cast : ℤ → ℝ)).det ≠ 0 := by
    have hd : (A.map (Int.cast : ℤ → ℝ)).det = ((A.det : ℤ) : ℝ) :=
      ((Int.castRingHom ℝ).map_det A).symm
    rw [hd]
    exact_mod_cast hdet
  have hsep : ∀ v ∈ hfin.toFinset, ∀ w ∈ hfin.toFinset, v ≠ w → M / C ≤ ∑ i, |v i - w i| := by
    intro v hv w hw hvw
    rw [Set.Finite.mem_toFinset] at hv hw
    have hu : v - w ≠ 0 := sub_ne_zero.mpr hvw
    have hAu : (A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) ≠ 0 :=
      fun h => hu (Matrix.eq_zero_of_mulVec_eq_zero hdetR h)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hAu
    obtain ⟨z, hz⟩ := hv.2 i
    obtain ⟨z', hz'⟩ := hw.2 i
    simp only [Pi.add_apply] at hz hz'
    have e : (A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i = r i * ((z - z' : ℤ) : ℝ) := by
      rw [Matrix.mulVec_sub, Pi.sub_apply]
      push_cast
      linarith
    have hzz : z - z' ≠ 0 := by
      intro h0
      rw [h0] at e
      apply hi
      simpa using e
    have h1 : (1 : ℝ) ≤ |((z - z' : ℤ) : ℝ)| := by
      have : (1 : ℝ) ≤ ((|z - z'| : ℤ) : ℝ) := by exact_mod_cast Int.one_le_abs hzz
      rwa [Int.cast_abs] at this
    have hri : M ≤ |(r i : ℝ)| := (hr i).trans (le_abs_self _)
    have h2 : M ≤ |(A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i| := by
      rw [e, abs_mul]
      nlinarith [abs_nonneg (r i : ℝ)]
    have h3 : |(A.map (Int.cast : ℤ → ℝ)).mulVec (v - w) i| ≤ C * ∑ j, |v j - w j| := by
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)
    rw [div_le_iff₀' hC0]
    exact h2.trans h3
  have hbox : ∀ v ∈ hfin.toFinset, ∀ i, N i < v i ∧ v i ≤ 2 * N i := by
    intro v hv
    rw [Set.Finite.mem_toFinset] at hv
    exact hv.1
  have hcN : ∀ i, M / C ≤ N i := by
    intro i
    refine le_trans ?_ (hN i)
    rw [div_le_iff₀ hC0]
    nlinarith
  have key := OMA.W295.pack n hn (M / C) (div_pos hM0 hC0) N hcN hfin.toFinset hbox hsep
  rw [div_pow] at key
  have hprod : ∏ i, N i / M = (∏ i, N i) / M ^ n := by
    rw [Finset.prod_div_distrib]; simp
  rw [hprod]
  have hfac : (0 : ℝ) < n.factorial := by exact_mod_cast n.factorial_pos
  calc (hfin.toFinset.card : ℝ)
      = (hfin.toFinset.card * (M ^ n / C ^ n / n.factorial)) * (n.factorial * C ^ n / M ^ n) := by
        field_simp
    _ ≤ (2 ^ n * ∏ i, N i) * (n.factorial * C ^ n / M ^ n) := by gcongr
    _ = 2 ^ n * (n.factorial : ℝ) * C ^ n * ((∏ i, N i) / M ^ n) := by ring

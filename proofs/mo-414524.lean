-- Credit: @zhibuzhibu
import OMAStatements.S_mo_414524

namespace OMA.Work

open Filter Topology
open scoped BigOperators

private noncomputable def radius (m : Fin 2 → ℤ) : ℝ :=
  Real.sqrt (∑ i : Fin 2, (m i : ℝ) ^ 2)

private theorem coord_le_radius (m : Fin 2 → ℤ) (i : Fin 2) :
    |(m i : ℝ)| ≤ radius m := by
  unfold radius
  apply Real.abs_le_sqrt
  exact Finset.single_le_sum
    (fun j _ => sq_nonneg (m j : ℝ)) (Finset.mem_univ i)

private theorem radius_pos {m : Fin 2 → ℤ} (hm : m ≠ 0) :
    0 < radius m := by
  have hnonneg : 0 ≤ radius m := Real.sqrt_nonneg _
  by_contra h
  have hz : radius m = 0 :=
    le_antisymm (le_of_not_gt h) hnonneg
  apply hm
  funext i
  have hi := coord_le_radius m i
  rw [hz] at hi
  have hi0 : (m i : ℝ) = 0 := abs_nonpos_iff.mp hi
  change m i = 0
  exact_mod_cast hi0

private theorem finite_ball (N : ℕ) :
    Set.Finite
      {m : Fin 2 → ℤ | m ≠ 0 ∧ radius m ≤ 2 * (N : ℝ)} := by
  refine (Set.finite_Icc
    (fun _ : Fin 2 => -(2 * (N : ℤ)))
    (fun _ : Fin 2 => 2 * (N : ℤ))).subset ?_
  intro m hm
  have hb : ∀ i : Fin 2,
      -(2 * (N : ℤ)) ≤ m i ∧ m i ≤ 2 * (N : ℤ) := by
    intro i
    have hi := abs_le.mp ((coord_le_radius m i).trans hm.2)
    constructor
    · exact_mod_cast hi.1
    · exact_mod_cast hi.2
  exact ⟨fun i => (hb i).1, fun i => (hb i).2⟩

private def grid (N : ℕ) (p : Fin N × Fin N) : Fin 2 → ℤ :=
  ![(p.1.val : ℤ) + 1, (p.2.val : ℤ) + 1]

private theorem grid_injective (N : ℕ) :
    Function.Injective (grid N) := by
  intro p q hpq
  have h₀ : (p.1.val : ℤ) + 1 = (q.1.val : ℤ) + 1 := by
    simpa [grid] using congrFun hpq (0 : Fin 2)
  have h₁ : (p.2.val : ℤ) + 1 = (q.2.val : ℤ) + 1 := by
    simpa [grid] using congrFun hpq (1 : Fin 2)
  apply Prod.ext
  · apply Fin.ext
    omega
  · apply Fin.ext
    omega

private theorem grid_mem (N : ℕ) (p : Fin N × Fin N) :
    grid N p ≠ 0 ∧ radius (grid N p) ≤ 2 * (N : ℝ) := by
  constructor
  · intro h
    have hz : (p.1.val : ℤ) + 1 = 0 := by
      simpa [grid] using congrFun h (0 : Fin 2)
    omega
  · have ha : (p.1.val : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast
        (show p.1.val + 1 ≤ N from Nat.succ_le_iff.mpr p.1.isLt)
    have hb : (p.2.val : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast
        (show p.2.val + 1 ≤ N from Nat.succ_le_iff.mpr p.2.isLt)
    have ha0 : (0 : ℝ) ≤ (p.1.val : ℝ) + 1 := by positivity
    have hb0 : (0 : ℝ) ≤ (p.2.val : ℝ) + 1 := by positivity
    have hs :
        Real.sqrt
            (((p.1.val : ℝ) + 1) ^ 2 +
              ((p.2.val : ℝ) + 1) ^ 2) ≤
          ((p.1.val : ℝ) + 1) + ((p.2.val : ℝ) + 1) := by
      apply Real.sqrt_le_iff.mpr
      constructor
      · positivity
      · nlinarith [mul_nonneg ha0 hb0]
    have htotal :
        Real.sqrt
            (((p.1.val : ℝ) + 1) ^ 2 +
              ((p.2.val : ℝ) + 1) ^ 2) ≤
          2 * (N : ℝ) := by
      linarith
    simpa [radius, grid, Fin.sum_univ_two] using htotal

private theorem real_sum (N : ℕ) :
    (OMA.S_mo_414524.S 2 (fun _ => 0) 1 (2 * (N : ℝ))).re =
      ∑ m ∈ (finite_ball N).toFinset, (radius m)⁻¹ := by
  classical
  simp only [OMA.S_mo_414524.S, mul_zero, Finset.sum_const_zero,
    Complex.ofReal_zero, Complex.exp_zero, Real.rpow_one, one_div]
  change
    (∑ᶠ m ∈
        {m : Fin 2 → ℤ | m ≠ 0 ∧ radius m ≤ 2 * (N : ℝ)},
      (radius m : ℂ)⁻¹).re =
      ∑ m ∈ (finite_ball N).toFinset, (radius m)⁻¹
  rw [finsum_mem_eq_finite_toFinset_sum _ (finite_ball N)]
  simp only [Complex.re_sum, ← Complex.ofReal_inv, Complex.ofReal_re]

private theorem lower_bound (N : ℕ) (hN : 0 < N) :
    (N : ℝ) / 2 ≤
      (OMA.S_mo_414524.S 2 (fun _ => 0) 1 (2 * (N : ℝ))).re := by
  classical
  let s : Finset (Fin 2 → ℤ) := Finset.univ.image (grid N)
  have hs : s ⊆ (finite_ball N).toFinset := by
    intro m hm
    obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hm
    exact (finite_ball N).mem_toFinset.mpr (grid_mem N p)
  have hNreal : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := ne_of_gt hNreal
  rw [real_sum N]
  calc
    (N : ℝ) / 2 =
        ∑ _p : Fin N × Fin N, (2 * (N : ℝ))⁻¹ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul]
      field_simp [hN0] <;> ring
    _ ≤ ∑ p : Fin N × Fin N, (radius (grid N p))⁻¹ := by
      apply Finset.sum_le_sum
      intro p _
      exact inv_anti₀
        (radius_pos (grid_mem N p).1) (grid_mem N p).2
    _ = ∑ m ∈ s, (radius m)⁻¹ := by
      symm
      apply Finset.sum_image
      intro p _ q _ hpq
      exact grid_injective N hpq
    _ ≤ ∑ m ∈ (finite_ball N).toFinset, (radius m)⁻¹ := by
      apply Finset.sum_le_sum_of_subset_of_nonneg hs
      intro m _ _
      exact inv_nonneg.mpr (Real.sqrt_nonneg _)

theorem no_limit (L : ℂ) :
    ¬ Tendsto
      (fun R : ℝ => OMA.S_mo_414524.S 2 (fun _ => 0) 1 R)
      atTop (𝓝 L) := by
  intro hL
  have hre :
      Tendsto
        (fun R : ℝ => (OMA.S_mo_414524.S 2 (fun _ => 0) 1 R).re)
        atTop (𝓝 L.re) :=
    (Complex.continuous_re.tendsto L).comp hL
  have hevent :
      ∀ᶠ R : ℝ in atTop,
        (OMA.S_mo_414524.S 2 (fun _ => 0) 1 R).re < L.re + 1 :=
    hre.eventually (Iio_mem_nhds (by linarith))
  obtain ⟨r, hr⟩ := Filter.eventually_atTop.1 hevent
  obtain ⟨N, hN⟩ :=
    exists_nat_gt (max (max r 1) (2 * (L.re + 1)))
  have htop : max r 1 < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) hN
  have hrN : r < (N : ℝ) :=
    lt_of_le_of_lt (le_max_left _ _) htop
  have h1N : (1 : ℝ) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) htop
  have hLN : 2 * (L.re + 1) < (N : ℝ) :=
    lt_of_le_of_lt (le_max_right _ _) hN
  have hNpos : 0 < N := by
    have : (0 : ℝ) < (N : ℝ) := by linarith
    exact_mod_cast this
  have hlower := lower_bound N hNpos
  have hupper := hr (2 * (N : ℝ)) (by linarith)
  linarith only [hlower, hupper, hLN]

end OMA.Work

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_414524.main) := by
  intro h
  obtain ⟨L, hL⟩ :=
    (h 2 (by norm_num) (fun _ => 0) 1 (by norm_num)).1 (by norm_num)
  exact OMA.Work.no_limit L hL

import OMAStatements.S_mo_347353
import Mathlib

open OMA.S_mo_347353

namespace OMA.P347353

/-! ## Group ALG: matrices -/

/-- If the derivative rows of `A` are a lower triangular recombination `T` of the rows of `B`,
the Wronskian of `A` is the product of the diagonal of `T` times `det B`. -/
theorem wronskian_eq_of_lowerTriangular {g : ℕ} (A : Fin g → ℂ → ℂ) (z : ℂ)
    (T B : Matrix (Fin g) (Fin g) ℂ) (hT : ∀ m j : Fin g, m < j → T m j = 0)
    (hA : ∀ m k : Fin g, iteratedDeriv (m : ℕ) (A k) z = ∑ j, T m j * B j k) :
    wronskian A z = (∏ m, T m m) * B.det := by
  have hW : wronskianMatrix A z = T * B := by
    ext m k
    simp only [wronskianMatrix, Matrix.mul_apply]
    exact hA m k
  have hTd : T.det = ∏ m, T m m := by
    apply Matrix.det_of_lowerTriangular
    intro i j hij
    exact hT i j hij
  unfold wronskian
  rw [hW, Matrix.det_mul, hTd]

/-- `∏_{m < g} d^(m+1) = d^(g(g+1)/2)`. -/
theorem prod_pow_succ_eq (g : ℕ) (d : ℂ) :
    ∏ m : Fin g, (d * d ^ (m : ℕ)) = d ^ (g * (g + 1) / 2) := by
  induction g with
  | zero => simp
  | succ n ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.coe_castSucc, Fin.val_last]
    rw [ih, ← pow_succ', ← pow_add]
    congr 1
    have h2 : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    rw [h2, Nat.add_mul_div_left _ _ (by norm_num : 0 < 2)]

/-! ## Group EXP: the generic derivative expansion -/

namespace EXP

/-- The expansion coefficients. -/
noncomputable def coef (c0 d : ℂ → ℂ) : ℕ → ℕ → ℂ → ℂ
  | 0, j => fun z => if j = 0 then c0 z else 0
  | m + 1, j => fun z => deriv (coef c0 d m j) z + (if j = 0 then 0 else d z * coef c0 d m (j - 1) z)

theorem coef_zero_of_lt (c0 d : ℂ → ℂ) : ∀ m j, m < j → coef c0 d m j = 0
  | 0, j, h => by
      funext z
      simp [coef, Nat.pos_iff_ne_zero.mp h]
  | m + 1, j, h => by
      have h1 : coef c0 d m j = 0 := coef_zero_of_lt c0 d m j (by omega)
      have h2 : coef c0 d m (j - 1) = 0 := coef_zero_of_lt c0 d m (j - 1) (by omega)
      funext z
      simp only [coef, h1, h2]
      simp

theorem coef_diag (c0 d : ℂ → ℂ) : ∀ m z, coef c0 d m m z = c0 z * d z ^ m
  | 0, z => by simp [coef]
  | m + 1, z => by
      have h1 : coef c0 d m (m + 1) = 0 := coef_zero_of_lt c0 d m (m + 1) (by omega)
      simp only [coef, h1, Nat.add_sub_cancel, coef_diag c0 d m z]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false]
      simp
      ring

theorem coef_analytic {U : Set ℂ} (hU : IsOpen U) (c0 d : ℂ → ℂ)
    (hc0 : AnalyticOnNhd ℂ c0 U) (hd : AnalyticOnNhd ℂ d U) :
    ∀ m j, AnalyticOnNhd ℂ (coef c0 d m j) U
  | 0, j => by
      by_cases hj : j = 0
      · simp only [coef, hj, if_true]; exact hc0
      · simp only [coef, hj, if_false]; exact analyticOnNhd_const
  | m + 1, j => by
      have ih := coef_analytic hU c0 d hc0 hd m
      by_cases hj : j = 0
      · simp only [coef, hj, if_true, add_zero]
        exact (ih 0).deriv
      · simp only [coef, hj, if_false]
        exact (ih j).deriv.add (hd.mul (ih (j - 1)))

end EXP

/-- If `F = c0 * B 0` on an open set `U` and `deriv (B j) = d * B (j+1)` on `U`, then the
`m`-th derivative of `F` is `∑_{j ≤ m} c m j * B j` with coefficients that depend only on `c0`
and `d` (not on `B`, `F`), and diagonal coefficient `c0 * d^m`. -/
theorem expansion_coeffs {U : Set ℂ} (hU : IsOpen U) (c0 d : ℂ → ℂ)
    (hc0 : AnalyticOnNhd ℂ c0 U) (hd : AnalyticOnNhd ℂ d U) :
    ∃ c : ℕ → ℕ → ℂ → ℂ, (∀ m j, AnalyticOnNhd ℂ (c m j) U) ∧
      (∀ m, ∀ z ∈ U, c m m z = c0 z * d z ^ m) ∧
      ∀ B : ℕ → ℂ → ℂ, (∀ j, AnalyticOnNhd ℂ (B j) U) →
        (∀ j, ∀ z ∈ U, deriv (B j) z = d z * B (j + 1) z) →
        ∀ F : ℂ → ℂ, (∀ z ∈ U, F z = c0 z * B 0 z) →
          ∀ m, ∀ z ∈ U, iteratedDeriv m F z = ∑ j ∈ Finset.range (m + 1), c m j z * B j z := by
  refine ⟨EXP.coef c0 d, EXP.coef_analytic hU c0 d hc0 hd, fun m z _ => EXP.coef_diag c0 d m z, ?_⟩
  intro B hB hBd F hF m
  induction m with
  | zero =>
      intro z hz
      simp [EXP.coef, hF z hz]
  | succ m ih =>
      intro z hz
      have hev : iteratedDeriv m F =ᶠ[nhds z]
          fun w => ∑ j ∈ Finset.range (m + 1), EXP.coef c0 d m j w * B j w :=
        Filter.eventually_of_mem (hU.mem_nhds hz) ih
      rw [iteratedDeriv_succ, hev.deriv_eq]
      have hder : HasDerivAt (fun w => ∑ j ∈ Finset.range (m + 1), EXP.coef c0 d m j w * B j w)
          (∑ j ∈ Finset.range (m + 1),
            (deriv (EXP.coef c0 d m j) z * B j z + EXP.coef c0 d m j z * (d z * B (j + 1) z))) z := by
        apply HasDerivAt.fun_sum
        intro j _
        have h1 := ((EXP.coef_analytic hU c0 d hc0 hd m j) z hz).differentiableAt.hasDerivAt
        have h2 := ((hB j) z hz).differentiableAt.hasDerivAt
        rw [hBd j z hz] at h2
        exact h1.mul h2
      rw [hder.deriv]
      have hz0 : EXP.coef c0 d m (m + 1) = 0 := EXP.coef_zero_of_lt c0 d m (m + 1) (by omega)
      simp only [EXP.coef, add_mul, Finset.sum_add_distrib]
      rw [Finset.sum_range_succ (fun j => deriv (EXP.coef c0 d m j) z * B j z) (m + 1), hz0,
        Finset.sum_range_succ' (fun j => (if j = 0 then 0 else d z * EXP.coef c0 d m (j - 1) z) * B j z) (m + 1)]
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, if_false, Nat.add_sub_cancel]
      rw [show deriv (0 : ℂ → ℂ) z = 0 from deriv_const z 0, zero_mul, add_zero]
      rw [Finset.sum_congr rfl (fun j (_ : j ∈ Finset.range (m + 1)) =>
        (by ring : d z * EXP.coef c0 d m j z * B (j + 1) z =
          EXP.coef c0 d m j z * (d z * B (j + 1) z)))]
      simp

/-- Packaged form: Wronskian of `c0 * B_k 0` (all `k`) is `∏_m (c0 d^m)` times `det (B_k j)`. -/
theorem wronskian_of_expansion {g : ℕ} {U : Set ℂ} (hU : IsOpen U) (c0 d : ℂ → ℂ)
    (hc0 : AnalyticOnNhd ℂ c0 U) (hd : AnalyticOnNhd ℂ d U)
    (B : Fin g → ℕ → ℂ → ℂ) (hB : ∀ k j, AnalyticOnNhd ℂ (B k j) U)
    (hBd : ∀ k j, ∀ z ∈ U, deriv (B k j) z = d z * B k (j + 1) z)
    (F : Fin g → ℂ → ℂ) (hF : ∀ k, ∀ z ∈ U, F k z = c0 z * B k 0 z) :
    ∀ z ∈ U, wronskian F z =
      (∏ m : Fin g, (c0 z * d z ^ (m : ℕ))) *
        (Matrix.of fun (j k : Fin g) => B k j z).det := by
  obtain ⟨c, _, hdiag, hexp⟩ := expansion_coeffs hU c0 d hc0 hd
  intro z hz
  have hT : ∀ m j : Fin g, m < j →
      (Matrix.of fun (m j : Fin g) => if (j : ℕ) ≤ m then c m j z else 0) m j = 0 := by
    intro m j hmj
    have : ¬ ((j : ℕ) ≤ m) := by have := Fin.lt_def.mp hmj; omega
    simp only [Matrix.of_apply]
    rw [if_neg this]
  rw [wronskian_eq_of_lowerTriangular F z
    (Matrix.of fun (m j : Fin g) => if (j : ℕ) ≤ m then c m j z else 0)
    (Matrix.of fun (j k : Fin g) => B k j z) hT]
  · congr 1
    refine Finset.prod_congr rfl fun m _ => ?_
    simp [hdiag m z hz]
  · intro m k
    rw [hexp (B k) (hB k) (hBd k) (F k) (hF k) m z hz]
    simp only [Matrix.of_apply]
    rw [Fin.sum_univ_eq_sum_range (fun j => (if j ≤ (m : ℕ) then c m j z else 0) * B k j z) g]
    have hm : (m : ℕ) + 1 ≤ g := m.isLt
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr hm)]
    · refine Finset.sum_congr rfl fun j hj => ?_
      have : j ≤ (m : ℕ) := by have := Finset.mem_range.mp hj; omega
      simp [this]
    · intro j _ hj
      have : ¬ (j ≤ (m : ℕ)) := by have := Finset.mem_range.not.mp hj; omega
      simp [this]

/-! ## Group CHAIN: change of coordinates -/

/-- The asker's transformation law in one chart change: if `f k = (h k ∘ φ) * φ'` on `U`, then
`W(f) = φ'^(g(g+1)/2) * W(h) ∘ φ` on `U`. -/
theorem wronskian_pullback {g : ℕ} {U V : Set ℂ} (hU : IsOpen U) (hV : IsOpen V)
    (φ : ℂ → ℂ) (hφ : AnalyticOnNhd ℂ φ U) (hφUV : Set.MapsTo φ U V)
    (h f : Fin g → ℂ → ℂ) (hh : ∀ k, AnalyticOnNhd ℂ (h k) V)
    (hf : ∀ k, ∀ z ∈ U, f k z = h k (φ z) * deriv φ z) :
    ∀ z ∈ U, wronskian f z = deriv φ z ^ (g * (g + 1) / 2) * wronskian h (φ z) := by
  have hit : ∀ k (j : ℕ), AnalyticOnNhd ℂ (iteratedDeriv j (h k)) V := by
    intro k j
    rw [iteratedDeriv_eq_iterate]
    exact (hh k).iterated_deriv j
  have hd : AnalyticOnNhd ℂ (deriv φ) U := hφ.deriv
  have hB : ∀ (k : Fin g) (j : ℕ),
      AnalyticOnNhd ℂ (fun w => iteratedDeriv j (h k) (φ w)) U := by
    intro k j
    exact (hit k j).comp hφ hφUV
  have hBd : ∀ (k : Fin g) (j : ℕ), ∀ z ∈ U,
      deriv (fun w => iteratedDeriv j (h k) (φ w)) z =
        deriv φ z * iteratedDeriv (j + 1) (h k) (φ z) := by
    intro k j z hz
    have h1 : DifferentiableAt ℂ (iteratedDeriv j (h k)) (φ z) :=
      ((hit k j) (φ z) (hφUV hz)).differentiableAt
    have h2 : DifferentiableAt ℂ φ z := (hφ z hz).differentiableAt
    have := deriv_comp (h₂ := iteratedDeriv j (h k)) (h := φ) z h1 h2
    rw [iteratedDeriv_succ, mul_comm]
    exact this
  have hF : ∀ (k : Fin g), ∀ z ∈ U,
      f k z = deriv φ z * (fun w => iteratedDeriv 0 (h k) (φ w)) z := by
    intro k z hz
    rw [hf k z hz, iteratedDeriv_zero, mul_comm]
  intro z hz
  rw [wronskian_of_expansion hU (deriv φ) (deriv φ) hd hd
    (fun k j w => iteratedDeriv j (h k) (φ w)) hB hBd f hF z hz, prod_pow_succ_eq]
  rfl

/-! ## Group CHART: geometry of the atlas -/

theorem overlap_isOpen {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (x y : X) :
    IsOpen (overlap x y) := by
  exact (chartAt ℂ x).isOpen_inter_preimage_symm (chartAt ℂ y).open_source

theorem transition_mem_overlap {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (x y : X) :
    ∀ z ∈ overlap x y, transition x y z ∈ overlap y x ∧ transition y x (transition x y z) = z := by
  intro z hz
  obtain ⟨hzt, hzs⟩ := hz
  have hp : (chartAt ℂ x).symm z ∈ (chartAt ℂ y).source := hzs
  have hl : (chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z)) = (chartAt ℂ x).symm z :=
    (chartAt ℂ y).left_inv hp
  refine ⟨⟨(chartAt ℂ y).map_source hp, ?_⟩, ?_⟩
  · show (chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z)) ∈ (chartAt ℂ x).source
    rw [hl]
    exact (chartAt ℂ x).map_target hzt
  · show chartAt ℂ x ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z))) = z
    rw [hl]
    exact (chartAt ℂ x).right_inv hzt

/-- Clause (a): the derivatives of the transition maps are nonzero and form a cocycle. -/
theorem clause_a {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (hX : HolomorphicAtlas X) :
    (∀ x y : X, ∀ z ∈ overlap x y, deriv (transition x y) z ≠ 0) ∧
      (∀ x y w : X, ∀ z ∈ overlap x y, transition x y z ∈ overlap y w →
        deriv (transition x w) z =
          deriv (transition y w) (transition x y z) * deriv (transition x y) z) := by
  have cocycle : ∀ x y w : X, ∀ z ∈ overlap x y, transition x y z ∈ overlap y w →
      deriv (transition x w) z =
        deriv (transition y w) (transition x y z) * deriv (transition x y) z := by
    intro x y w z hz hzw
    have hcont : ContinuousAt (transition x y) z := (hX x y z hz).continuousAt
    have hev : ∀ᶠ z' in nhds z, z' ∈ overlap x y ∧ transition x y z' ∈ overlap y w :=
      Filter.Eventually.and ((overlap_isOpen x y).mem_nhds hz)
        (hcont.preimage_mem_nhds ((overlap_isOpen y w).mem_nhds hzw))
    have heq : transition x w =ᶠ[nhds z] (transition y w ∘ transition x y) := by
      filter_upwards [hev] with z' hz'
      obtain ⟨⟨_, hs⟩, _⟩ := hz'
      have hp : (chartAt ℂ x).symm z' ∈ (chartAt ℂ y).source := hs
      show chartAt ℂ w ((chartAt ℂ x).symm z') =
        chartAt ℂ w ((chartAt ℂ y).symm (chartAt ℂ y ((chartAt ℂ x).symm z')))
      rw [(chartAt ℂ y).left_inv hp]
    rw [heq.deriv_eq]
    have h1 : DifferentiableAt ℂ (transition y w) (transition x y z) :=
      (hX y w _ hzw).differentiableAt
    have h2 : DifferentiableAt ℂ (transition x y) z := (hX x y z hz).differentiableAt
    exact (h1.hasDerivAt.comp z h2.hasDerivAt).deriv
  refine ⟨?_, cocycle⟩
  intro x y z hz hd
  have hmem := (transition_mem_overlap x y z hz).1
  have hc := cocycle x y x z hz hmem
  have hid : transition x x =ᶠ[nhds z] id := by
    filter_upwards [(chartAt ℂ x).open_target.mem_nhds hz.1] with z' hz'
    exact (chartAt ℂ x).right_inv hz'
  rw [hid.deriv_eq, hd, mul_zero] at hc
  simp at hc

/-! ## Group LOCALW: holomorphy, transformation law, basis change -/

/-- The Wronskian of functions analytic on an open set is analytic there. -/
theorem wronskian_analyticOnNhd {g : ℕ} {U : Set ℂ} (hU : IsOpen U) (h : Fin g → ℂ → ℂ)
    (hh : ∀ k, AnalyticOnNhd ℂ (h k) U) : AnalyticOnNhd ℂ (wronskian h) U := by
  intro z hz
  have he : ∀ (m : ℕ) (k : Fin g), AnalyticAt ℂ (fun w => iteratedDeriv m (h k) w) z := by
    intro m k
    rw [iteratedDeriv_eq_iterate]
    exact (hh k).iterated_deriv m z hz
  have hfun : wronskian h = fun w => ∑ σ : Equiv.Perm (Fin g),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) * ∏ i, iteratedDeriv (σ i : ℕ) (h i) w := by
    funext w
    unfold wronskian
    rw [Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [Units.smul_def, zsmul_eq_mul]
    rfl
  rw [hfun]
  refine Finset.analyticAt_fun_sum _ fun σ _ => ?_
  refine analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod _ fun i _ => he _ _

/-- Clause (c). -/
theorem clause_c {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (hX : HolomorphicAtlas X)
    {g : ℕ} (ω : Fin g → X → ℂ → ℂ) (hω : ∀ k, IsHolomorphicOneForm (ω k)) :
    ∀ x y : X, ∀ z ∈ overlap x y,
      localWronskian ω x z =
        deriv (transition x y) z ^ (g * (g + 1) / 2) * localWronskian ω y (transition x y z) := by
  intro x y z hz
  refine wronskian_pullback (overlap_isOpen x y) (chartAt ℂ y).open_target (transition x y)
    (hX x y) ?_ (fun k => ω k y) (fun k => ω k x) (fun k => (hω k).1 y)
    (fun k w hw => (hω k).2 x y w hw) z hz
  intro w hw
  exact ((transition_mem_overlap x y w hw).1).1

/-- Clause (d): basis change multiplies the Wronskian of analytic functions by `det C`. -/
theorem wronskian_basis_change {g : ℕ} {U : Set ℂ} (hU : IsOpen U) (h : Fin g → ℂ → ℂ)
    (hh : ∀ k, AnalyticOnNhd ℂ (h k) U) (C : Matrix (Fin g) (Fin g) ℂ) :
    ∀ z ∈ U, wronskian (fun j w => ∑ k, C j k * h k w) z = C.det * wronskian h z := by
  have he : ∀ (m : ℕ) (k : Fin g), AnalyticOnNhd ℂ (iteratedDeriv m (h k)) U := by
    intro m k
    rw [iteratedDeriv_eq_iterate]
    exact (hh k).iterated_deriv m
  have key : ∀ (m : ℕ) (j : Fin g), ∀ w ∈ U, iteratedDeriv m (fun w => ∑ k, C j k * h k w) w =
      ∑ k, C j k * iteratedDeriv m (h k) w := by
    intro m j
    induction m with
    | zero => intro w _; simp
    | succ m ih =>
      intro w hw
      have hev : iteratedDeriv m (fun w => ∑ k, C j k * h k w) =ᶠ[nhds w]
          fun w => ∑ k, C j k * iteratedDeriv m (h k) w :=
        Filter.eventually_of_mem (hU.mem_nhds hw) ih
      rw [iteratedDeriv_succ, hev.deriv_eq, deriv_fun_sum]
      · refine Finset.sum_congr rfl fun k _ => ?_
        rw [deriv_const_mul _ ((he m k w hw).differentiableAt), iteratedDeriv_succ]
      · intro k _
        exact ((he m k w hw).differentiableAt).const_mul _
  intro z hz
  have hM : wronskianMatrix (fun j w => ∑ k, C j k * h k w) z = wronskianMatrix h z * C.transpose := by
    ext m j
    simp only [wronskianMatrix, Matrix.mul_apply, Matrix.transpose_apply]
    rw [key m j z hz]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  unfold wronskian
  rw [hM, Matrix.det_mul, Matrix.det_transpose, mul_comm]

/-! ## Group QUOT: the Wronskian identities behind the classical independence theorem -/

/-- `W(a * u_0, ..., a * u_{g-1}) = a^g W(u)` on an open set where everything is analytic. -/
theorem wronskian_mul_left {g : ℕ} {V : Set ℂ} (hV : IsOpen V) (a : ℂ → ℂ)
    (ha : AnalyticOnNhd ℂ a V) (u f : Fin g → ℂ → ℂ) (hu : ∀ k, AnalyticOnNhd ℂ (u k) V)
    (hf : ∀ k, ∀ z ∈ V, f k z = a z * u k z) :
    ∀ z ∈ V, wronskian f z = a z ^ g * wronskian u z := by
  intro z hz
  have hB : ∀ k j, AnalyticOnNhd ℂ (iteratedDeriv j (u k)) V := by
    intro k j
    rw [iteratedDeriv_eq_iterate]
    exact (hu k).iterated_deriv j
  have hBd : ∀ k j, ∀ z ∈ V, deriv (iteratedDeriv j (u k)) z =
      (fun _ => (1 : ℂ)) z * iteratedDeriv (j + 1) (u k) z := by
    intro k j z _
    rw [iteratedDeriv_succ, one_mul]
  have h1 : AnalyticOnNhd ℂ (fun _ => (1 : ℂ)) V := fun _ _ => analyticAt_const
  have hF : ∀ k, ∀ z ∈ V, f k z = a z * iteratedDeriv 0 (u k) z := by
    intro k z hz
    rw [iteratedDeriv_zero]
    exact hf k z hz
  rw [wronskian_of_expansion hV a (fun _ => (1 : ℂ)) ha h1
    (fun k j => iteratedDeriv j (u k)) hB hBd f hF z hz]
  simp only [one_pow, mul_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rfl

/-- `W(1, u_1, ..., u_n) = W(u_1', ..., u_n')`. -/
theorem wronskian_cons_one {n : ℕ} (u : Fin n → ℂ → ℂ) (z : ℂ) :
    wronskian (Fin.cons (fun _ => (1 : ℂ)) u : Fin (n + 1) → ℂ → ℂ) z =
      wronskian (fun k => deriv (u k)) z := by
  unfold wronskian
  rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
  have h0 : ∀ i : Fin n,
      wronskianMatrix (Fin.cons (fun _ => (1 : ℂ)) u : Fin (n + 1) → ℂ → ℂ) z i.succ 0 = 0 := by
    intro i
    simp only [wronskianMatrix, Fin.cons_zero, Fin.val_succ, iteratedDeriv_const]
    simp
  have hrest : ∑ i : Fin n, (-1 : ℂ) ^ (i.succ : ℕ) *
      wronskianMatrix (Fin.cons (fun _ => (1 : ℂ)) u : Fin (n + 1) → ℂ → ℂ) z i.succ 0 *
      ((wronskianMatrix (Fin.cons (fun _ => (1 : ℂ)) u : Fin (n + 1) → ℂ → ℂ) z).submatrix
        i.succ.succAbove Fin.succ).det = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [h0 i, mul_zero, zero_mul]
  rw [hrest, add_zero]
  have h00 : wronskianMatrix (Fin.cons (fun _ => (1 : ℂ)) u : Fin (n + 1) → ℂ → ℂ) z 0 0 = 1 := by
    simp [wronskianMatrix]
  rw [h00, Fin.val_zero, pow_zero, one_mul, one_mul]
  congr 1
  ext i j
  simp only [Matrix.submatrix_apply, Fin.succAbove_zero, wronskianMatrix, Fin.cons_succ,
    Fin.val_succ, iteratedDeriv_succ']

/-- `W(h0, h_1, ..., h_n) = h0^(n+1) W((h_1/h0)', ..., (h_n/h0)')` where `h0 ≠ 0`. -/
theorem wronskian_cons_quotient {n : ℕ} {V : Set ℂ} (hV : IsOpen V) (h0 : ℂ → ℂ)
    (hs : Fin n → ℂ → ℂ) (hh0 : AnalyticOnNhd ℂ h0 V) (hhs : ∀ k, AnalyticOnNhd ℂ (hs k) V)
    (hne : ∀ z ∈ V, h0 z ≠ 0) :
    ∀ z ∈ V, wronskian (Fin.cons h0 hs : Fin (n + 1) → ℂ → ℂ) z =
      h0 z ^ (n + 1) * wronskian (fun k => deriv (fun w => hs k w / h0 w)) z := by
  intro z hz
  have hu : ∀ k, AnalyticOnNhd ℂ
      ((Fin.cons (fun _ => (1 : ℂ)) (fun k w => hs k w / h0 w) : Fin (n + 1) → ℂ → ℂ) k) V := by
    intro k
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero]
      exact fun _ _ => analyticAt_const
    · simp only [Fin.cons_succ]
      exact (hhs k).div hh0 hne
  have hf : ∀ k, ∀ z ∈ V, (Fin.cons h0 hs : Fin (n + 1) → ℂ → ℂ) k z =
      h0 z * (Fin.cons (fun _ => (1 : ℂ)) (fun k w => hs k w / h0 w) :
        Fin (n + 1) → ℂ → ℂ) k z := by
    intro k z hz
    refine Fin.cases ?_ (fun k => ?_) k
    · simp only [Fin.cons_zero, mul_one]
    · simp only [Fin.cons_succ]
      rw [mul_div_cancel₀ _ (hne z hz)]
  rw [wronskian_mul_left hV h0 hh0 _ _ hu hf z hz, wronskian_cons_one]

/-! ## Group INDEP: linearly independent analytic functions have a nonzero Wronskian -/

/-- The derived quotient family stays linearly independent on a connected open `V ⊆ U`. -/
theorem quotient_family_independent {n : ℕ} {U V : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hV : IsOpen V) (hVc : IsPreconnected V) (hVne : V.Nonempty)
    (hVU : V ⊆ U) (h0 : ℂ → ℂ) (hs : Fin n → ℂ → ℂ) (hh0 : AnalyticOnNhd ℂ h0 U)
    (hhs : ∀ k, AnalyticOnNhd ℂ (hs k) U) (hne : ∀ z ∈ V, h0 z ≠ 0)
    (hind : ∀ c : Fin (n + 1) → ℂ,
      (∀ z ∈ U, ∑ k, c k * (Fin.cons h0 hs : Fin (n + 1) → ℂ → ℂ) k z = 0) → c = 0) :
    ∀ c : Fin n → ℂ, (∀ z ∈ V, ∑ k, c k * deriv (fun w => hs k w / h0 w) z = 0) → c = 0 := by
  intro c hc
  have hq : ∀ k, AnalyticOnNhd ℂ (fun w => hs k w / h0 w) V := fun k z hz =>
    (hhs k z (hVU hz)).div (hh0 z (hVU hz)) (hne z hz)
  have hqc : ∀ k, AnalyticOnNhd ℂ (fun w => c k * (hs k w / h0 w)) V := fun k =>
    analyticOnNhd_const.mul (hq k)
  have hFa : AnalyticOnNhd ℂ (fun w => ∑ k, c k * (hs k w / h0 w)) V := by
    intro z hz
    have := (Finset.univ.analyticOnNhd_sum (f := fun k w => c k * (hs k w / h0 w))
      (s := V) (fun k _ => hqc k)) z hz
    simpa [Finset.sum_fn] using this
  obtain ⟨a, ha⟩ := hV.exists_is_const_of_deriv_eq_zero hVc hFa.differentiableOn (by
    intro z hz
    simp only [Pi.zero_apply]
    rw [deriv_fun_sum (fun k _ => (hqc k z hz).differentiableAt)]
    rw [← hc z hz]
    refine Finset.sum_congr rfl fun k _ => ?_
    exact deriv_const_mul _ ((hq k z hz).differentiableAt))
  set G : ℂ → ℂ := fun z => (-a) * h0 z + ∑ k, c k * hs k z with hGdef
  have hGa : AnalyticOnNhd ℂ G U := by
    have h1 : AnalyticOnNhd ℂ (fun z => ∑ k, c k * hs k z) U := by
      intro z hz
      have := (Finset.univ.analyticOnNhd_sum (f := fun k w => c k * hs k w)
        (s := U) (fun k _ => analyticOnNhd_const.mul (hhs k))) z hz
      simpa [Finset.sum_fn] using this
    exact (analyticOnNhd_const.mul hh0).add h1
  have hGV : ∀ z ∈ V, G z = 0 := by
    intro z hz
    have h1 := ha z hz
    have h2 : ∑ k, c k * (hs k z / h0 z) = (∑ k, c k * hs k z) / h0 z := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => (mul_div_assoc _ _ _).symm
    rw [h2, div_eq_iff (hne z hz)] at h1
    simp only [hGdef, h1]
    ring
  obtain ⟨z1, hz1⟩ := hVne
  have hGev : G =ᶠ[nhds z1] 0 :=
    Filter.eventually_of_mem (hV.mem_nhds hz1) (fun z hz => hGV z hz)
  have hGU := hGa.eqOn_zero_of_preconnected_of_eventuallyEq_zero hUc (hVU hz1) hGev
  have hc0 := hind (Fin.cons (-a) c) (fun z hz => by
    rw [Fin.sum_univ_succ]
    have := hGU hz
    simpa [hGdef] using this)
  funext k
  have := congrFun hc0 k.succ
  simpa using this

/-- Classical theorem: analytic functions linearly independent on a connected open set have a
Wronskian that is not identically zero there. -/
theorem wronskian_ne_zero_of_independent {n : ℕ} {U : Set ℂ} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hUne : U.Nonempty) (h : Fin n → ℂ → ℂ)
    (hh : ∀ k, AnalyticOnNhd ℂ (h k) U)
    (hind : ∀ c : Fin n → ℂ, (∀ z ∈ U, ∑ k, c k * h k z = 0) → c = 0) :
    ∃ z ∈ U, wronskian h z ≠ 0 := by
  induction n generalizing U with
  | zero =>
    obtain ⟨z, hz⟩ := hUne
    exact ⟨z, hz, by simp [wronskian, Matrix.det_fin_zero]⟩
  | succ n ih =>
    have hnz : ∃ z0 ∈ U, h 0 z0 ≠ 0 := by
      by_contra hcon
      push_neg at hcon
      have h1 := hind (Pi.single 0 1) (fun z hz => by
        rw [Finset.sum_eq_single (0 : Fin (n + 1))]
        · simp [hcon z hz]
        · intro b _ hb
          simp [hb]
        · simp)
      have h2 := congrFun h1 0
      simp at h2
    obtain ⟨z0, hz0U, hz0⟩ := hnz
    have hev : ∀ᶠ w in nhds z0, w ∈ U ∧ h 0 w ≠ 0 :=
      Filter.Eventually.and (hU.mem_nhds hz0U) ((hh 0 z0 hz0U).continuousAt.eventually_ne hz0)
    obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
    have hVo : IsOpen (Metric.ball z0 ε) := Metric.isOpen_ball
    have hVc : IsPreconnected (Metric.ball z0 ε) := (convex_ball z0 ε).isPreconnected
    have hVne : (Metric.ball z0 ε).Nonempty := ⟨z0, Metric.mem_ball_self hε⟩
    have hVU : Metric.ball z0 ε ⊆ U := fun w hw => (hball w hw).1
    have hne : ∀ w ∈ Metric.ball z0 ε, h 0 w ≠ 0 := fun w hw => (hball w hw).2
    have hu : ∀ k, AnalyticOnNhd ℂ (fun w => Fin.tail h k w / h 0 w) (Metric.ball z0 ε) :=
      fun k z hz => (hh k.succ z (hVU hz)).div (hh 0 z (hVU hz)) (hne z hz)
    have hud : ∀ k, AnalyticOnNhd ℂ (deriv (fun w => Fin.tail h k w / h 0 w))
        (Metric.ball z0 ε) := fun k => (hu k).deriv
    have hhind : ∀ c : Fin (n + 1) → ℂ,
        (∀ z ∈ U, ∑ k, c k * (Fin.cons (h 0) (Fin.tail h) : Fin (n + 1) → ℂ → ℂ) k z = 0) →
          c = 0 := by
      rw [Fin.cons_self_tail]
      exact hind
    have hqi := quotient_family_independent hU hUc hVo hVc hVne hVU (h 0) (Fin.tail h) (hh 0)
      (fun k => hh k.succ) hne hhind
    obtain ⟨z, hzV, hz⟩ := ih hVo hVc hVne _ hud hqi
    refine ⟨z, hVU hzV, ?_⟩
    have hW := wronskian_cons_quotient hVo (h 0) (Fin.tail h)
      (fun z hz => hh 0 z (hVU hz)) (fun k z hz => hh k.succ z (hVU hz)) hne z hzV
    rw [Fin.cons_self_tail] at hW
    rw [hW]
    exact mul_ne_zero (pow_ne_zero _ (hne z hzV)) hz

/-! ## Group GLOBAL: identity principle for 1-forms on a connected surface, and clause (e) -/

namespace GLOBAL

/-- Transfer of local vanishing of a 1-form between two charts containing the same point. -/
theorem transfer {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (hX : HolomorphicAtlas X)
    (f : X → ℂ → ℂ) (hf : IsHolomorphicOneForm f) (x y p : X)
    (hpx : p ∈ (chartAt ℂ x).source) (hpy : p ∈ (chartAt ℂ y).source)
    (hv : ∀ᶠ w in nhds (chartAt ℂ y p), f y w = 0) :
    ∀ᶠ w in nhds (chartAt ℂ x p), f x w = 0 := by
  have hz : chartAt ℂ x p ∈ overlap x y := by
    refine ⟨(chartAt ℂ x).map_source hpx, ?_⟩
    show (chartAt ℂ x).symm (chartAt ℂ x p) ∈ (chartAt ℂ y).source
    rw [(chartAt ℂ x).left_inv hpx]
    exact hpy
  have hτ : transition x y (chartAt ℂ x p) = chartAt ℂ y p := by
    simp only [transition, (chartAt ℂ x).left_inv hpx]
  have hcont : ContinuousAt (transition x y) (chartAt ℂ x p) := (hX x y _ hz).continuousAt
  have h1 : ∀ᶠ w in nhds (chartAt ℂ x p), f y (transition x y w) = 0 := by
    rw [← hτ] at hv
    exact hcont.tendsto.eventually hv
  have h2 : ∀ᶠ w in nhds (chartAt ℂ x p), w ∈ overlap x y :=
    (overlap_isOpen x y).mem_nhds hz
  filter_upwards [h1, h2] with w hw1 hw2
  rw [hf.2 x y w hw2, hw1, zero_mul]

end GLOBAL

/-- A linear combination of holomorphic 1-forms is a holomorphic 1-form. -/
theorem isHolomorphicOneForm_sum {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] {g : ℕ}
    (ω : Fin g → X → ℂ → ℂ) (hω : ∀ k, IsHolomorphicOneForm (ω k)) (c : Fin g → ℂ) :
    IsHolomorphicOneForm (fun x z => ∑ k, c k * ω k x z) := by
  refine ⟨fun x => ?_, fun x y z hz => ?_⟩
  · exact Finset.analyticOnNhd_fun_sum (𝕜 := ℂ) (f := fun k w => c k * ω k x w)
      (s := (chartAt ℂ x).target) Finset.univ
      (fun k _ => analyticOnNhd_const.mul ((hω k).1 x))
  · simp only [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [(hω k).2 x y z hz, mul_assoc]

/-- Identity principle: a holomorphic 1-form on a connected surface that vanishes near one
point of one chart vanishes on every chart. -/
theorem form_eq_zero_of_eventually {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X]
    [PreconnectedSpace X] (hX : HolomorphicAtlas X) (f : X → ℂ → ℂ)
    (hf : IsHolomorphicOneForm f) (x0 : X) (z0 : ℂ) (hz0 : z0 ∈ (chartAt ℂ x0).target)
    (hzero : ∀ᶠ w in nhds z0, f x0 w = 0) :
    ∀ x : X, ∀ z ∈ (chartAt ℂ x).target, f x z = 0 := by
  let V : X → X → Prop := fun x p => ∀ᶠ w in nhds (chartAt ℂ x p), f x w = 0
  let S : Set X := {p | V p p}
  have hT : ∀ x y p, p ∈ (chartAt ℂ x).source → p ∈ (chartAt ℂ y).source → V y p → V x p :=
    fun x y p hx hy hv => GLOBAL.transfer hX f hf x y p hx hy hv
  have hSo : IsOpen S := by
    rw [isOpen_iff_mem_nhds]
    intro p hp
    have h1 : ∀ᶠ q in nhds p, q ∈ (chartAt ℂ p).source :=
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
    have h2 : ∀ᶠ q in nhds p, V p q :=
      ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.eventually
        (Filter.Eventually.eventually_nhds hp)
    filter_upwards [h1, h2] with q hq1 hq2
    exact hT q p q (mem_chart_source ℂ q) hq1 hq2
  have hSc : IsClosed S := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro p hp
    have hp' : ¬ V p p := hp
    have han : AnalyticAt ℂ (f p) (chartAt ℂ p p) := hf.1 p _ (mem_chart_target ℂ p)
    rcases han.eventually_eq_zero_or_eventually_ne_zero with h | h
    · exact absurd h hp'
    rw [eventually_nhdsWithin_iff] at h
    have h1 : ∀ᶠ q in nhds p, q ∈ (chartAt ℂ p).source :=
      (chartAt ℂ p).open_source.mem_nhds (mem_chart_source ℂ p)
    have h2 : ∀ᶠ q in nhds p,
        chartAt ℂ p q ∈ ({chartAt ℂ p p}ᶜ : Set ℂ) → f p (chartAt ℂ p q) ≠ 0 :=
      ((chartAt ℂ p).continuousAt (mem_chart_source ℂ p)).tendsto.eventually h
    filter_upwards [h1, h2] with q hq1 hq2
    intro hqS
    by_cases hqp : q = p
    · subst hqp
      exact hp' hqS
    have hne : chartAt ℂ p q ≠ chartAt ℂ p p := fun he =>
      hqp ((chartAt ℂ p).injOn hq1 (mem_chart_source ℂ p) he)
    have hv : V p q := hT p q q hq1 (mem_chart_source ℂ q) hqS
    exact hq2 hne hv.self_of_nhds
  have hSne : S.Nonempty := by
    refine ⟨(chartAt ℂ x0).symm z0, ?_⟩
    have hq : (chartAt ℂ x0).symm z0 ∈ (chartAt ℂ x0).source := (chartAt ℂ x0).map_target hz0
    refine hT _ x0 _ (mem_chart_source ℂ _) hq ?_
    show ∀ᶠ w in nhds (chartAt ℂ x0 ((chartAt ℂ x0).symm z0)), f x0 w = 0
    rw [(chartAt ℂ x0).right_inv hz0]
    exact hzero
  have hSu : S = Set.univ := IsClopen.eq_univ ⟨hSc, hSo⟩ hSne
  intro x z hz
  have hq : (chartAt ℂ x).symm z ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hqS : (chartAt ℂ x).symm z ∈ S := hSu ▸ Set.mem_univ _
  have hv : V x ((chartAt ℂ x).symm z) := hT x _ _ hq (mem_chart_source ℂ _) hqS
  have h0 := hv.self_of_nhds
  rwa [(chartAt ℂ x).right_inv hz] at h0

/-- Clause (e). -/
theorem clause_e {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] (hX : HolomorphicAtlas X)
    {g : ℕ} (ω : Fin g → X → ℂ → ℂ) (hω : ∀ k, IsHolomorphicOneForm (ω k))
    (hconn : PreconnectedSpace X) (hind : FormsLinearIndependent ω) :
    ∀ x : X, ∀ z ∈ (chartAt ℂ x).target,
      ∀ᶠ w in nhdsWithin z {z}ᶜ, localWronskian ω x w ≠ 0 := by
  intro x z hz
  have hW : AnalyticAt ℂ (localWronskian ω x) z :=
    wronskian_analyticOnNhd (chartAt ℂ x).open_target (fun k => ω k x)
      (fun k => (hω k).1 x) z hz
  rcases hW.eventually_eq_zero_or_eventually_ne_zero with h | h
  · exfalso
    have h' : ∀ᶠ w in nhds z, localWronskian ω x w = 0 ∧ w ∈ (chartAt ℂ x).target :=
      h.and ((chartAt ℂ x).open_target.mem_nhds hz)
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp h'
    by_cases hall : ∀ c : Fin g → ℂ, (∀ w ∈ Metric.ball z r, ∑ k, c k * ω k x w = 0) → c = 0
    · obtain ⟨w, hw, hne⟩ := wronskian_ne_zero_of_independent (U := Metric.ball z r)
        Metric.isOpen_ball (convex_ball z r).isPreconnected ⟨z, Metric.mem_ball_self hr⟩
        (fun k => ω k x) (fun k => ((hω k).1 x).mono (fun w hw => (hball w hw).2)) hall
      exact hne (hball w hw).1
    · push Not at hall
      obtain ⟨c, hc, hcne⟩ := hall
      apply hcne
      apply hind
      haveI := hconn
      have hf := isHolomorphicOneForm_sum ω hω c
      exact form_eq_zero_of_eventually hX _ hf x z hz
        (Filter.eventually_of_mem (Metric.ball_mem_nhds z hr) hc)
  · exact h

end OMA.P347353

open OMA.P347353 in
theorem OMA.solution : type_of% @OMA.S_mo_347353.main := by
  intro X _ _ hX g ω hω
  refine ⟨clause_a hX, ?_, clause_c hX ω hω, ?_, ?_⟩
  · intro x
    exact wronskian_analyticOnNhd (chartAt ℂ x).open_target (fun k => ω k x)
      (fun k => (hω k).1 x)
  · intro C x z hz
    exact wronskian_basis_change (chartAt ℂ x).open_target (fun k => ω k x)
      (fun k => (hω k).1 x) C z hz
  · intro hconn hind
    exact clause_e hX ω hω hconn hind

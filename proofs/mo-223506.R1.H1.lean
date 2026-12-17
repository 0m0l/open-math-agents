import OMAReductions.R_mo_223506_R1
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno

open Set Filter InnerProductSpace
open scoped Topology Laplacian RealInnerProductSpace

private theorem second_nonpos {g : ℝ → ℝ} (hc : Continuous g) (hm : IsLocalMax g 0) :
    iteratedDeriv 2 g 0 ≤ 0 := by
  by_contra! h
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h
  have ht := eventually_nhdsWithin_sign_eq_of_deriv_pos h hm.deriv_eq_zero
  have he := deriv_pos_right_of_sign_deriv (ht.filter_mono nhdsWithin_le_nhds)
  obtain ⟨r, hr, hp⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  have hh : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ≤ g 0 := hm.filter_mono nhdsWithin_le_nhds
  obtain ⟨s, hs, hq⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hh
  clear ht
  let t := min r s / 2
  have ht : 0 < t := half_pos (lt_min hr hs)
  have htr : t < r := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_left _ _)
  have hts : t < s := lt_of_lt_of_le (half_lt_self (lt_min hr hs)) (min_le_right _ _)
  have hs' : StrictMonoOn g (Icc 0 t) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 t) hc.continuousOn
    intro x hx
    rw [interior_Icc] at hx
    exact hp ⟨hx.1, hx.2.trans htr⟩
  exact (not_lt_of_ge (hq ⟨ht, hts⟩)) (hs' ⟨le_rfl, ht.le⟩ ⟨ht.le, le_rfl⟩ ht)

private theorem escape_pos {N : ℕ} (hN : 1 ≤ N) (u : EuclideanSpace ℝ (Fin N) → ℝ)
    (hu : ∀ x, HarmonicAt u x) (M : ℝ) (x : EuclideanSpace ℝ (Fin N)) (hx : M < u x) :
    ∃ C : Set _, C ⊆ {y | M < u y} ∧ x ∈ C ∧ IsConnected C ∧
      (∀ K : Set _, IsCompact K → ∃ y ∈ C, y ∉ K) := by
  classical
  let U := {y | M < u y}
  let C := connectedComponentIn U x
  have uc : ContDiff ℝ 2 u := contDiff_iff_contDiffAt.mpr fun y => (hu y).1
  have hU : IsOpen U := isOpen_lt continuous_const uc.continuous
  have xC : x ∈ C := mem_connectedComponentIn hx
  have cU : C ⊆ U := connectedComponentIn_subset _ _
  refine ⟨C, cU, xC, isConnected_connectedComponentIn_iff.mpr hx, ?_⟩
  intro K hK
  by_contra! hf
  have hk : IsCompact (closure C) :=
    hK.of_isClosed_subset isClosed_closure (closure_minimal hf hK.isClosed)
  obtain ⟨r, hr⟩ := isBounded_iff_forall_norm_le.mp hk.isBounded
  let R := max r 0
  let e := (u x - M) / (2 * (R ^ 2 + 1))
  have he : 0 < e := div_pos (sub_pos.mpr hx) (by positivity)
  have heq : e * (2 * (R ^ 2 + 1)) = u x - M := by
    dsimp [e]; field_simp
  let g := fun y : EuclideanSpace ℝ (Fin N) => u y + e * ‖y‖ ^ 2
  have gc : Continuous g := uc.continuous.add (continuous_const.mul (continuous_norm.pow 2))
  obtain ⟨z, hz, hm⟩ := hk.exists_isMaxOn ⟨x, subset_closure xC⟩ gc.continuousOn
  have hzx : g x ≤ g z := hm (subset_closure xC)
  have hzU : z ∈ U := by
    change M < u z
    have hb : ‖z‖ ≤ R := (hr z hz).trans (le_max_left _ _)
    have hb' : e * ‖z‖ ^ 2 ≤ e * R ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2) he.le
    change u x + e * ‖x‖ ^ 2 ≤ u z + e * ‖z‖ ^ 2 at hzx
    nlinarith [mul_nonneg he.le (sq_nonneg ‖x‖), mul_nonneg he.le (sq_nonneg R)]
  have hzC : z ∈ C := by
    have zc := mem_connectedComponentIn hzU
    obtain ⟨w, hwz, hwx⟩ := mem_closure_iff.mp hz _ hU.connectedComponentIn zc
    have h := (connectedComponentIn_eq hwx).trans (connectedComponentIn_eq hwz).symm
    change z ∈ connectedComponentIn U x
    rw [h]; exact zc
  have hl : IsLocalMax g z := by
    filter_upwards [hU.connectedComponentIn.mem_nhds hzC] with y hy
    exact hm (subset_closure hy)
  let b := EuclideanSpace.basisFun (Fin N) ℝ
  have sumzero : (∑ i, iteratedFDeriv ℝ 2 u z ![b i, b i]) = 0 := by
    have h := (hu z).2.eq_of_nhds
    rw [laplacian_eq_iteratedFDeriv_orthonormalBasis u b] at h
    exact h
  have terms : ∀ i, iteratedFDeriv ℝ 2 u z ![b i, b i] ≤ -2 * e := by
    intro i
    let v := b i
    let l := fun t : ℝ => z + t • v
    have hd : ∀ t, HasDerivAt l v t := fun t => by
      have hv' : HasDerivAt (fun s : ℝ => s • v) v t := by
        simpa only [one_smul, id_eq] using ((hasDerivAt_id t).smul_const v)
      exact hv'.const_add z
    have lc : ContDiff ℝ 2 l := by dsimp [l]; fun_prop
    have l0 : l 0 = z := by simp [l]
    have hmax : IsLocalMax (g ∘ l) 0 := by
      have hl' : IsLocalMax g (l 0) := by rw [l0]; exact hl
      exact hl'.comp_continuous lc.continuous.continuousAt
    have hn := second_nonpos (gc.comp lc.continuous) hmax
    let q := fun t : ℝ => ‖z‖ ^ 2 + 2 * ⟪z, v⟫_ℝ * t + t ^ 2
    have hv : ‖v‖ = 1 := b.orthonormal.norm_eq_one i
    have hq : g ∘ l = fun t => u (l t) + e * q t := by
      funext t
      simp only [Function.comp_apply, g, q, l, norm_add_sq_real, real_inner_smul_right,
        norm_smul, hv, mul_one, Real.norm_eq_abs, sq_abs]
      ring
    have hq2 : iteratedDeriv 2 q 0 = 2 := by
      let a := 2 * ⟪z, v⟫_ℝ
      have hc : ∀ t, HasDerivAt q (a + 2 * t) t := fun t => by
        have hp : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
          change HasDerivAt ((id : ℝ → ℝ) ^ 2) (2 * t) t
          simpa [id] using ((hasDerivAt_id t).pow 2)
        have ha : HasDerivAt (fun s : ℝ => a * s) a t := by
          simpa [id] using ((hasDerivAt_id t).const_mul a)
        change HasDerivAt (((fun _ : ℝ => ‖z‖ ^ 2) + fun s : ℝ => a * s) +
          fun s : ℝ => s ^ 2) (a + 2 * t) t
        simpa only [zero_add] using ((hasDerivAt_const t (‖z‖ ^ 2)).add ha).add hp
      rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one]
      rw [show deriv q = fun t => a + 2 * t from funext fun t => (hc t).deriv]
      simpa using ((hasDerivAt_const (0 : ℝ) a).add
        ((hasDerivAt_id (0 : ℝ)).const_mul 2)).deriv
    have hdu : iteratedDeriv 2 (u ∘ l) 0 = iteratedFDeriv ℝ 2 u z ![v, v] := by
      rw [iteratedDeriv_vcomp_two (uc.contDiffAt) (lc.contDiffAt), l0, (hd 0).deriv]
      have hz' : iteratedDeriv 2 l 0 = 0 := by
        simp [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one,
          show deriv l = fun _ => v from funext fun t => (hd t).deriv]
      rw [hz', map_zero, add_zero]
      congr 1
      ext j; fin_cases j <;> rfl
    have hqc : ContDiffAt ℝ 2 (fun t => e * q t) 0 := by dsimp [q]; fun_prop
    rw [hq] at hn
    change iteratedDeriv 2 ((u ∘ l) + fun t => e * q t) 0 ≤ 0 at hn
    rw [iteratedDeriv_add (uc.comp lc).contDiffAt hqc] at hn
    rw [hdu, iteratedDeriv_const_mul_field e q, hq2] at hn
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin N))) => terms i)
  rw [sumzero] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  nlinarith [mul_pos hn he]

theorem OMA.solution : OMA.R_mo_223506_R1.H1 := by
  intro N hN u hu M hM x hx
  change M < |u x| at hx
  rcases abs_choice (u x) with h | h
  · obtain ⟨C, hC, h₁, h₂, h₃⟩ := escape_pos hN u hu M x (by simpa only [h] using hx)
    exact ⟨C, fun y hy => by
      change M < |u y|
      exact (show M < u y from hC hy).trans_le (le_abs_self _), h₁, h₂, h₃⟩
  · obtain ⟨C, hC, h₁, h₂, h₃⟩ := escape_pos hN (-u) (fun y => (hu y).neg) M x
      (by change M < -u x; simpa only [h] using hx)
    exact ⟨C, fun y hy => by
      change M < |u y|
      exact (show M < -u y from hC hy).trans_le (neg_le_abs _), h₁, h₂, h₃⟩

import OMAStatements.S_mo_409718
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.SpecificLimits.Basic

open OMA.S_mo_409718
open Filter Set
open scoped Topology

namespace OMA.P_mo_409718

abbrev H := lp (fun _ : ℕ => ℝ) 2

noncomputable def w (i : ℕ) : ℝ := (1 / 2 : ℝ) ^ i / 4

lemma w_pos (i : ℕ) : 0 < w i := by unfold w; positivity

lemma w_sum : Summable w := summable_geometric_two.div_const 4

lemma w_tsum : (∑' i, w i) = 1/2 := by
  unfold w
  rw [tsum_div_const, tsum_geometric_two]
  norm_num

lemma weighted_mem (x : H) : Memℓp (fun i => w i * x i) 1 := by
  have hm : Memℓp (fun i => w i * ‖x‖) 1 := by
    apply memℓp_gen
    simpa [Real.norm_eq_abs, abs_of_pos (w_pos _), abs_of_nonneg (norm_nonneg x)] using w_sum.mul_right ‖x‖
  apply hm.mono
  intro i
  rw [norm_mul, Real.norm_of_nonneg (w_pos i).le]
  exact mul_le_mul_of_nonneg_left (lp.norm_apply_le_norm (by norm_num) x i) (w_pos i).le

noncomputable def J : H →ₗ[ℝ] StarFree where
  toFun x := ⟨_, weighted_mem x⟩
  map_add' x y := by ext i; change w i * (x i + y i) = w i * x i + w i * y i; ring
  map_smul' a x := by ext i; change w i * (a * x i) = a * (w i * x i); ring

lemma J_apply (x : H) (i : ℕ) : J x i = w i * x i := rfl

lemma J_inj : Function.Injective J := by
  intro x y h
  ext i
  have hi := congrArg (fun z : StarFree => z i) h
  change w i * x i = w i * y i at hi
  exact mul_left_cancel₀ (w_pos i).ne' hi

noncomputable def c : StarFree := ⟨w, by
  apply memℓp_gen
  simpa [Real.norm_eq_abs, abs_of_pos (w_pos _)] using w_sum⟩

noncomputable def F (x : H) : StarFree := J x + c

lemma F_inj : Function.Injective F := fun _ _ h => J_inj (add_right_cancel h)

def K : Set StarFree := F '' {x : H | ‖x‖ = 1}

lemma K_sub : K ⊆ starWasserstein := by
  rintro _ ⟨x, hx, rfl⟩
  change ‖x‖ = 1 at hx
  have hb (i : ℕ) : |x i| ≤ 1 := by
    simpa [Real.norm_eq_abs, hx] using lp.norm_apply_le_norm (by norm_num) x i
  have hf (i : ℕ) : F x i = w i * (x i + 1) := by
    change w i * x i + w i = _; ring
  have hn (i : ℕ) : 0 ≤ F x i := by
    rw [hf]
    exact mul_nonneg (w_pos i).le (by linarith [(abs_le.mp (hb i)).1])
  refine ⟨hn, ?_⟩
  calc
    (∑' i, F x i) ≤ ∑' i, w i * 2 := by
      exact (lp.memℓp (F x)).summable_of_one.tsum_le_tsum
        (fun i => by rw [hf]; exact mul_le_mul_of_nonneg_left (by linarith [(abs_le.mp (hb i)).2]) (w_pos i).le)
        (w_sum.mul_right 2)
    _ = 1 := by rw [tsum_mul_right, w_tsum]; norm_num

lemma basis_indep : LinearIndependent ℝ (fun i : ℕ => (lp.single 2 i (1 : ℝ) : H)) := by
  classical
  apply linearIndependent_iff'.2
  intro s g h i hi
  have he := congrArg (fun z : H => z i) h
  simp only [lp.coeFn_sum, Finset.sum_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    lp.coeFn_zero, Pi.zero_apply] at he
  rw [Finset.sum_eq_single i] at he
  · simpa using he
  · intro j hj hji
    rw [lp.single_apply_ne 2 j 1 (Ne.symm hji), mul_zero]
  · exact fun hn => (hn hi).elim

lemma A_const (A : StarFree →ᵃ[ℝ] StarFree)
    [FiniteDimensional ℝ (LinearMap.range A.linear)] (hA : MapsTo A K K) :
    ∀ x ∈ K, A x = A c := by
  let B := A.linear.rangeRestrict.comp J
  have hni : ¬ Function.Injective B := by
    intro hinj
    exact Module.Finite.not_linearIndependent_of_infinite (R := ℝ) _
      ((B.linearIndependent_iff_of_injOn hinj.injOn).2 basis_indep)
  have hk : ∃ z : H, z ≠ 0 ∧ A.linear (J z) = 0 := by
    by_contra! h
    apply hni
    intro x y he
    have hz : B (x - y) = 0 := by rw [map_sub, he, sub_self]
    have hz' := congrArg Subtype.val hz
    apply sub_eq_zero.mp
    by_contra hn
    exact h _ hn hz'
  obtain ⟨z, hz, hzB⟩ := hk
  have hAf (x : H) : A (F x) = A.linear (J x) + A c := A.map_vadd c (J x)
  have hnorm : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (norm_nonneg z)), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have hc : A c ∈ K := by
    have he := hA (show F (‖z‖⁻¹ • z) ∈ K from ⟨_, hnorm, rfl⟩)
    rwa [hAf, map_smul, map_smul, hzB, smul_zero, zero_add] at he
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨u, hu, huv⟩ := hA (show F x ∈ K from ⟨x,hx,rfl⟩)
  obtain ⟨v, hv, hvv⟩ := hA (show F (-x) ∈ K from ⟨-x, by simpa using hx, rfl⟩)
  obtain ⟨m, hm, hmv⟩ := hc
  have he : F ((1/2 : ℝ) • (u + v)) = F m := by
    dsimp [F]
    have hh : F u + F v = A c + A c := by
      rw [huv, hvv, hAf, hAf, map_neg, map_neg]; abel
    have hh' : J u + J v = J m + J m := by
      apply add_right_cancel (b := c + c)
      calc
        J u + J v + (c+c) = F u + F v := by unfold F; abel
        _ = F m + F m := by rw [hh, hmv]
        _ = J m + J m + (c+c) := by unfold F; abel
    rw [map_smul, map_add, hh', ← two_smul ℝ, smul_smul]
    norm_num
  have hem := F_inj he
  have hu' : ‖u‖ = 1 := hu
  have hv' : ‖v‖ = 1 := hv
  have hm' : ‖m‖ = 1 := hm
  have huv' : u = v := by
    by_contra hn
    have ht := (norm_midpoint_lt_iff (hu'.trans hv'.symm)).2 hn
    rw [hem, hm', hu'] at ht
    exact (lt_irrefl _ ht)
  have hum : u = m := by
    rw [← huv', ← two_smul ℝ, smul_smul] at hem
    norm_num at hem
    exact hem
  rw [← huv, hum, hmv]

noncomputable def T (n : ℕ) : StarFree →L[ℝ] StarFree :=
  ∑ i ∈ Finset.range n, (lp.singleContinuousLinearMap ℝ (fun _ : ℕ => ℝ) 1 i).comp
    (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 i)

lemma T_apply (n : ℕ) (x : StarFree) : T n x = ∑ i ∈ Finset.range n, lp.single 1 i (x i) := by
  simp [T, ContinuousLinearMap.sum_apply]
  rfl

lemma T_finite (n : ℕ) : FiniteDimensional ℝ (LinearMap.range (T n).toLinearMap) := by
  classical
  let s := (Finset.range n).image (fun i => (lp.single 1 i (1 : ℝ) : StarFree))
  apply Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℝ (s : Set StarFree))
  rintro _ ⟨x, rfl⟩
  change T n x ∈ _
  rw [T_apply]
  apply Submodule.sum_mem
  intro i hi
  have hh : (lp.single 1 i (x i) : StarFree) = x i • lp.single 1 i (1 : ℝ) := by simpa only [smul_eq_mul, mul_one] using (lp.single_smul (E := fun _ : ℕ => ℝ) 1 i (x i) (1 : ℝ))
  rw [hh]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image.mpr ⟨i, hi, rfl⟩))

set_option maxHeartbeats 2000000 in
lemma T_bound (n : ℕ) : ‖T n‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro x
  rw [one_mul, T_apply]
  have hs := lp.norm_sum_single (p := 1) (by norm_num) (fun i => x i) (Finset.range n)
  have ht := lp.hasSum_norm (p := 1) (by norm_num) x
  simp only [ENNReal.toReal_one, Real.rpow_one] at hs ht
  rw [hs]
  exact ht.summable.sum_le_tsum _ (fun i _ => norm_nonneg _) |>.trans_eq ht.tsum_eq

end OMA.P_mo_409718

open OMA.P_mo_409718

theorem OMA.solution : type_of% @OMA.S_mo_409718.main := by
  refine ⟨K, K_sub, ⟨T, T_finite, T_bound, ?_⟩, ?_⟩
  · intro x
    simpa only [T_apply] using (lp.hasSum_single (p := 1) (by norm_num) x).tendsto_sum_nat
  · rintro ⟨A, hf, hm, ht⟩
    let x : H := lp.single 2 0 1
    have hx : ‖x‖ = 1 := by simp [x]
    have hy : ‖-x‖ = 1 := by simpa using hx
    have hxK : F x ∈ K := ⟨x,hx,rfl⟩
    have hyK : F (-x) ∈ K := ⟨-x,hy,rfl⟩
    have he (n : ℕ) : A n (F x) = A n (F (-x)) := by
      letI := hf n
      rw [A_const (A n) (hm n) _ hxK, A_const (A n) (hm n) _ hyK]
    have hh := tendsto_nhds_unique (ht (F x) hxK) (show Tendsto (fun n => A n (F x)) atTop (𝓝 (F (-x))) by
      simpa only [he] using ht (F (-x)) hyK)
    have hz := F_inj hh
    have hh' := congrArg (fun z : H => z 0) hz
    norm_num [x] at hh'

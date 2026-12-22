import OMAStatements.S_mo_243941

-- Problem: mo-243941 (statement written in this run, statements/mo-243941.lean)
-- Credit: @julianibarz

namespace OMA.MO243941

open S_mo_243941 WithLp Asymptotics
open scoped BigOperators Topology

variable {𝕜 : Type*} [RCLike 𝕜] {X : Type*} [Fintype X]
  {Y : Type*} [NormedAddCommGroup Y] [NormedSpace 𝕜 Y]

lemma proj_apply (f : PiLp 2 (fun _ : X => Y)) (i : X) :
    meanZeroProj 𝕜 X Y f i = f i - (Fintype.card X : 𝕜)⁻¹ • ∑ j : X, f j := by
  unfold meanZeroProj
  simp

lemma sum_proj (hf : 0 < Fintype.card X) (f : PiLp 2 (fun _ : X => Y)) :
    ∑ i : X, meanZeroProj 𝕜 X Y f i = 0 := by
  have hn : (Fintype.card X : 𝕜) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hf)
  simp_rw [proj_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, mul_inv_cancel₀ hn, one_smul, sub_self]

lemma proj_fix (f : PiLp 2 (fun _ : X => Y)) (hf : ∑ i : X, f i = 0) :
    meanZeroProj 𝕜 X Y f = f := by
  ext i
  simp [proj_apply, hf]

lemma proj_ge_one [Nontrivial Y] (hn : 2 ≤ Fintype.card X) :
    1 ≤ ‖meanZeroProj 𝕜 X Y‖ := by
  classical
  let : Nontrivial X := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne X
  obtain ⟨v, hv⟩ := exists_ne (0 : Y)
  let f : PiLp 2 (fun _ : X => Y) := toLp 2 (Pi.single i v - Pi.single j v)
  have hsum : ∑ k : X, f k = 0 := by
    simp [f, Pi.sub_apply, Finset.sum_sub_distrib]
  have hf : f ≠ 0 := by
    intro h
    have he := congrArg (fun g : PiLp 2 (fun _ : X => Y) => g i) h
    exact hv (by simpa [f, PiLp.toLp_apply, Pi.sub_apply, Pi.single_eq_of_ne hij] using he)
  have h := (meanZeroProj 𝕜 X Y).le_opNorm f
  rw [proj_fix f hsum] at h
  exact le_of_mul_le_mul_right (by simpa only [one_mul] using h) (norm_pos_iff.mpr hf)

lemma proj_two [Nontrivial Y] (hn : Fintype.card X = 2) :
    ‖meanZeroProj 𝕜 X Y‖ = 1 := by
  apply le_antisymm _ (proj_ge_one (by omega))
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  simp only [one_mul]
  let e := Fintype.equivFinOfCardEq hn
  have hsum : ∑ i : X, f i = f (e.symm 0) + f (e.symm 1) := by
    rw [← Equiv.sum_comp e.symm]
    exact Fin.sum_univ_two _
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  simp only [PiLp.norm_sq_eq_of_L2]
  rw [← Equiv.sum_comp e.symm (fun i => ‖meanZeroProj 𝕜 X Y f i‖ ^ 2),
    ← Equiv.sum_comp e.symm (fun i => ‖f i‖ ^ 2)]
  simp only [Fin.sum_univ_two, proj_apply, hsum, hn, Nat.cast_ofNat]
  let a := f (e.symm 0)
  let b := f (e.symm 1)
  change ‖a - (2 : 𝕜)⁻¹ • (a + b)‖ ^ 2 +
    ‖b - (2 : 𝕜)⁻¹ • (a + b)‖ ^ 2 ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2
  have h₁ : a - (2 : 𝕜)⁻¹ • (a + b) = (2 : 𝕜)⁻¹ • (a - b) := by
    module
  have h₂ : b - (2 : 𝕜)⁻¹ • (a + b) = (2 : 𝕜)⁻¹ • (b - a) := by
    module
  rw [h₁, h₂, norm_smul, norm_smul, norm_sub_rev b a, norm_inv, RCLike.norm_ofNat]
  have ht := norm_sub_le a b
  have hs := (sq_le_sq₀ (norm_nonneg (a - b)) (add_nonneg (norm_nonneg a) (norm_nonneg b))).2 ht
  nlinarith [sq_nonneg (‖a‖ - ‖b‖)]

lemma proj_hilbert [Nontrivial Y] (hn : 2 ≤ Fintype.card X)
    (hY : Nonempty (InnerProductSpace 𝕜 Y)) :
    ‖meanZeroProj 𝕜 X Y‖ = 1 := by
  apply le_antisymm _ (proj_ge_one hn)
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun f => ?_
  let q := meanZeroProj 𝕜 X Y f
  let c : PiLp 2 (fun _ : X => Y) :=
    toLp 2 fun _ => (Fintype.card X : 𝕜)⁻¹ • ∑ i : X, f i
  obtain ⟨ip⟩ := hY
  let : InnerProductSpace 𝕜 Y := ip
  have he : q + c = f := by
    ext i
    simp [q, c, proj_apply]
  have ho : inner 𝕜 q c = 0 := by
    rw [PiLp.inner_apply]
    change (∑ i : X, inner 𝕜 (q i) ((Fintype.card X : 𝕜)⁻¹ • ∑ i : X, f i)) = 0
    rw [← sum_inner]
    have hq : ∑ i : X, q i = 0 := sum_proj (by omega) f
    rw [hq, inner_zero_left]
  have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero q c ho
  rw [he] at h
  change ‖q‖ ≤ 1 * ‖f‖
  rw [one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]
  linarith [sq_nonneg ‖c‖]

lemma sum_sq_le_shift (hQ : ‖meanZeroProj 𝕜 X Y‖ = 1) (hn : 0 < Fintype.card X)
    (u : X → Y) (hu : ∑ i : X, u i = 0) (v : Y) :
    ∑ i : X, ‖u i‖ ^ 2 ≤ ∑ i : X, ‖u i + v‖ ^ 2 := by
  let f : PiLp 2 (fun _ : X => Y) := toLp 2 fun i => u i + v
  have hn' : (Fintype.card X : 𝕜) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hn)
  have hmean : (Fintype.card X : 𝕜)⁻¹ • ∑ i : X, f i = v := by
    simp only [f, Finset.sum_add_distrib, hu, zero_add, Finset.sum_const,
      Finset.card_univ, ← Nat.cast_smul_eq_nsmul 𝕜, smul_smul, inv_mul_cancel₀ hn', one_smul]
  have he (i : X) : meanZeroProj 𝕜 X Y f i = u i := by
    rw [proj_apply, hmean]
    exact add_sub_cancel_right (u i) v
  have h := (meanZeroProj 𝕜 X Y).le_opNorm f
  rw [hQ, one_mul, ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)] at h
  simpa only [PiLp.norm_sq_eq_of_L2, he, f, PiLp.toLp_apply] using h

lemma triple_bound (hQ : ‖meanZeroProj 𝕜 X Y‖ = 1) (m : ℕ)
    (hn : Fintype.card X = m + 3) (a b c v : Y) (h : a + b + c = 0) :
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 ≤
      ‖a + v‖ ^ 2 + ‖b + v‖ ^ 2 + ‖c + v‖ ^ 2 + (m : ℝ) * ‖v‖ ^ 2 := by
  let e := Fintype.equivFinOfCardEq hn
  let u : Fin (m + 3) → Y := Fin.cons a (Fin.cons b (Fin.cons c fun _ => 0))
  have hu : (∑ i : X, u (e i)) = 0 := by
    rw [Equiv.sum_comp e u]
    simpa [u, Fin.sum_univ_succ, add_assoc] using h
  have hh := sum_sq_le_shift hQ (by omega) (fun i => u (e i)) hu v
  rw [Equiv.sum_comp e (fun j => ‖u j‖ ^ 2),
    Equiv.sum_comp e (fun j => ‖u j + v‖ ^ 2)] at hh
  simpa [u, Fin.sum_univ_succ, nsmul_eq_mul, add_assoc] using hh

lemma constant_of_quad_bound (g : ℝ → ℝ) (C : ℝ)
    (h : ∀ t s : ℝ, g t - g s ≤ C * (t - s) ^ 2) (t s : ℝ) : g t = g s := by
  have hd (x : ℝ) : HasDerivAt g 0 x := by
    apply HasDerivAt.of_isLittleO
    simp only [smul_zero, sub_zero]
    have hb : (fun y => g y - g x) =O[𝓝 x] (fun y => ‖y - x‖ ^ 2) := by
      refine IsBigOWith.isBigO (c := C) ?_
      refine Asymptotics.IsBigOWith.of_bound (c := C) (Filter.Eventually.of_forall fun y => ?_)
      rw [Real.norm_of_nonneg (sq_nonneg ‖y - x‖), Real.norm_eq_abs (g y - g x),
        Real.norm_eq_abs (y - x), sq_abs]
      refine abs_le.mpr ⟨?_, h y x⟩
      have hr := h x y
      rw [← neg_sub y x, neg_sq] at hr
      linarith only [hr]
    exact hb.trans_isLittleO (isLittleO_pow_sub_sub x (m := 2) (by decide))
  exact is_const_of_deriv_eq_zero (fun x => (hd x).differentiableAt) (fun x => (hd x).deriv) t s

variable [NormedSpace ℝ Y]

lemma parallelogram_from_triples (m : ℕ)
    (H : ∀ a b c v : Y, a + b + c = 0 →
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 ≤
        ‖a + v‖ ^ 2 + ‖b + v‖ ^ 2 + ‖c + v‖ ^ 2 + (m : ℝ) * ‖v‖ ^ 2)
    (x y : Y) : ‖x + y‖ ^ 2 + ‖x - y‖ ^ 2 = 2 * (‖x‖ ^ 2 + ‖y‖ ^ 2) := by
  let g := fun t : ℝ => ‖x + t • y‖ ^ 2 + ‖-x + t • y‖ ^ 2 - 2 * t ^ 2 * ‖y‖ ^ 2
  have hg (t s : ℝ) : g t - g s ≤ ((m : ℝ) + 3) * ‖y‖ ^ 2 * (t - s) ^ 2 := by
    have h := H (x + t • y) (-x + t • y) ((-2 * t) • y) ((s - t) • y) (by module)
    have h₁ : x + t • y + (s - t) • y = x + s • y := by module
    have h₂ : -x + t • y + (s - t) • y = -x + s • y := by module
    have h₃ : (-2 * t) • y + (s - t) • y = (s - 3 * t) • y := by module
    rw [h₁, h₂, h₃] at h
    simp only [norm_smul, Real.norm_eq_abs, mul_pow, sq_abs] at h
    dsimp only [g]
    linear_combination h
  have he := constant_of_quad_bound g _ hg 1 0
  have hn : -x + y = -(x - y) := by abel
  simp [g, hn] at he
  rw [norm_sub_rev y x] at he
  linarith only [he]

end OMA.MO243941

open OMA.MO243941

theorem OMA.solution : type_of% @OMA.S_mo_243941.main := by
  intro 𝕜 _ X _ Y _ _ _ _
  refine ⟨proj_two, fun hn => ⟨?_, proj_hilbert (by omega)⟩⟩
  intro hQ
  let : NormedSpace ℝ Y := NormedSpace.restrictScalars ℝ 𝕜 Y
  let m := Fintype.card X - 3
  have hm : Fintype.card X = m + 3 := by dsimp [m]; omega
  refine ⟨InnerProductSpace.ofNorm 𝕜 fun x y => ?_⟩
  simpa only [pow_two] using parallelogram_from_triples m (triple_bound hQ m hm) x y

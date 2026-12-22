import OMAStatements.S_mo_345193

-- Problem: Closedness of M_tau in Douglas-Yang Theorem 7.1 (MathOverflow 345193)
-- Disproof: On H = l^2(Sigma n, Fin (n+1) -> C), let V be the block-diagonal shift with
-- block weights eps_n = 2^{-(n+1)^2}. Then spectrum(V) = {0}, finite-block truncations y_N
-- of y = sum_{n>=0} 2^{-(n+1)} e_{n, n} lie in M_tau for every tau in (0, 1), and y_N -> y,
-- yet k_y = 1 > tau along z_m = 2^{-3 m^2}, so M_tau is not closed.

namespace OMA.P_mo_345193

open OMA.S_mo_345193
open scoped ENNReal

noncomputable section Counterexample

abbrev Idx := Σ n : ℕ, Fin (n + 1)
abbrev H := lp (fun _ : Idx => ℂ) 2

def eps (n : ℕ) : ℝ := ((2 : ℝ) ^ ((n + 1) ^ 2))⁻¹

lemma eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

lemma eps_le_one (n : ℕ) : eps n ≤ 1 := by
  unfold eps; exact inv_le_one_of_one_le₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))

lemma inv_two_pow_sq (n : ℕ) : (((2 : ℝ) ^ (n + 1))⁻¹) ^ 2 = ((1 : ℝ) / 4) ^ (n + 1) := by
  rw [one_div, inv_pow, inv_pow, ← pow_mul, mul_comm (n + 1) 2, pow_mul]; norm_num

lemma lp_norm_sq (x : H) : ‖x‖ ^ 2 = ∑' i : Idx, ‖x i‖ ^ 2 := by
  have h := lp.norm_rpow_eq_tsum (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal) x
  simpa using h

lemma lp_summable_sq (x : H) : Summable (fun i : Idx => ‖x i‖ ^ 2) := by
  have h := lp.memℓp x
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)] at h
  simpa using h

lemma lp_mem_of_summable_sq {f : Idx → ℂ} (hf : Summable (fun i : Idx => ‖f i‖ ^ 2)) :
    Memℓp f 2 := by
  rw [memℓp_gen_iff (by norm_num : (0 : ℝ) < (2 : ℝ≥0∞).toReal)]
  simpa using hf

lemma lp_summable_blocks (x : H) :
    Summable (fun n : ℕ => ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2) :=
  (lp_summable_sq x).sigma.congr fun _ => tsum_fintype _

lemma lp_norm_sq_sigma (x : H) :
    ‖x‖ ^ 2 = ∑' n : ℕ, ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2 := by
  rw [lp_norm_sq, (lp_summable_sq x).tsum_sigma' (fun _ => Summable.of_finite)]
  exact tsum_congr fun _ => tsum_fintype _

lemma shift_sum_sq_le (n j : ℕ) (f : Fin (n + 1) → ℂ) :
    ∑ k : Fin (n + 1), (if h : k.1 + j < n + 1 then ‖f ⟨k.1 + j, h⟩‖ ^ 2 else 0) ≤
      ∑ k : Fin (n + 1), ‖f k‖ ^ 2 := by
  let s : Finset (Fin (n + 1)) := Finset.univ.filter fun k => k.1 + j < n + 1
  let φ : Fin (n + 1) → Fin (n + 1) := fun k => if h : k.1 + j < n + 1 then ⟨k.1 + j, h⟩ else k
  have h1 : (∑ k : Fin (n + 1), (if h : k.1 + j < n + 1 then ‖f ⟨k.1 + j, h⟩‖ ^ 2 else 0)) =
      ∑ k ∈ s, ‖f (φ k)‖ ^ 2 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    dsimp only [φ]; split_ifs <;> rfl
  rw [h1]
  have hinj : Set.InjOn φ ↑s := by
    intro a ha b hb hab
    have ha' : a.1 + j < n + 1 := (Finset.mem_filter.1 ha).2
    have hb' : b.1 + j < n + 1 := (Finset.mem_filter.1 hb).2
    dsimp only [φ] at hab; rw [dif_pos ha', dif_pos hb'] at hab
    exact Fin.ext (Nat.add_right_cancel (congrArg Fin.val hab))
  rw [← Finset.sum_image (f := fun k => ‖f k‖ ^ 2) (fun a ha b hb => hinj ha hb)]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ => sq_nonneg _

def mkBlockOp (T : (Idx → ℂ) →ₗ[ℂ] (Idx → ℂ)) (M : ℝ) (hM : 0 ≤ M)
    (hblock : ∀ (x : H) (n : ℕ),
      ∑ k : Fin (n + 1), ‖T x ⟨n, k⟩‖ ^ 2 ≤ M ^ 2 * ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2) :
    H →L[ℂ] H :=
  have hmem : ∀ x : H, Memℓp (T x) 2 := fun x => by
    apply lp_mem_of_summable_sq
    have hsum_blk : Summable (fun n : ℕ => ∑ k : Fin (n + 1), ‖T x ⟨n, k⟩‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)
        (fun n => hblock x n) ((lp_summable_blocks x).mul_left (M ^ 2))
    exact (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).2
      ⟨fun _ => Summable.of_finite, hsum_blk.congr fun _ => (tsum_fintype _).symm⟩
  let L : H →ₗ[ℂ] H :=
    { toFun := fun x => ⟨T x, hmem x⟩
      map_add' := fun x y => by
        ext i; change T (⇑(x + y)) i = T x i + T y i
        have : (⇑(x + y) : Idx → ℂ) = ⇑x + ⇑y := rfl
        rw [this, map_add]; rfl
      map_smul' := fun c x => by
        ext i; change T (⇑(c • x)) i = c • T x i
        have : (⇑(c • x) : Idx → ℂ) = c • ⇑x := rfl
        rw [this, map_smul]; rfl }
  L.mkContinuous M fun x => by
    have hsq : ‖L x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
      rw [lp_norm_sq_sigma (L x), mul_pow, lp_norm_sq_sigma x, ← tsum_mul_left]
      exact Summable.tsum_le_tsum (fun n => hblock x n)
        (lp_summable_blocks (L x)) ((lp_summable_blocks x).mul_left (M ^ 2))
    nlinarith [norm_nonneg (L x), norm_nonneg x, mul_nonneg hM (norm_nonneg x)]

def Vlin : (Idx → ℂ) →ₗ[ℂ] (Idx → ℂ) where
  toFun f i :=
    if h : i.2.1 + 1 < i.1 + 1 then (eps i.1 : ℂ) * f ⟨i.1, ⟨i.2.1 + 1, h⟩⟩ else 0
  map_add' f g := by ext ⟨n, k⟩; dsimp; split_ifs <;> ring
  map_smul' c f := by ext ⟨n, k⟩; dsimp; split_ifs <;> simp [mul_left_comm]

lemma Vlin_block_bound (x : H) (n : ℕ) :
    ∑ k : Fin (n + 1), ‖Vlin x ⟨n, k⟩‖ ^ 2 ≤
      (1 : ℝ) ^ 2 * ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2 := by
  rw [one_pow, one_mul]
  refine (Finset.sum_le_sum fun k _ => ?_).trans (shift_sum_sq_le n 1 (fun k => x ⟨n, k⟩))
  dsimp only [Vlin, LinearMap.coe_mk, AddHom.coe_mk]
  split_ifs with h
  · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (eps_pos n).le, mul_pow]
    have h1 : eps n ^ 2 ≤ 1 := by nlinarith [eps_pos n, eps_le_one n]
    nlinarith [sq_nonneg ‖x ⟨n, ⟨k.1 + 1, h⟩⟩‖]
  · simp

def Vop : H →L[ℂ] H := mkBlockOp Vlin 1 zero_le_one Vlin_block_bound

def Rlin (z : ℂ) : (Idx → ℂ) →ₗ[ℂ] (Idx → ℂ) where
  toFun f i :=
    ∑ j : Fin (i.1 + 1),
      if h : i.2.1 + j.1 < i.1 + 1 then
        ((eps i.1 : ℂ) ^ j.1 / z ^ (j.1 + 1)) * f ⟨i.1, ⟨i.2.1 + j.1, h⟩⟩
      else 0
  map_add' f g := by
    ext ⟨n, k⟩; dsimp; rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
  map_smul' c f := by
    ext ⟨n, k⟩; dsimp; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [mul_left_comm]

def blockBound (z : ℂ) (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range (n + 1), eps n ^ j / ‖z‖ ^ (j + 1)

lemma blockBound_nonneg (z : ℂ) (n : ℕ) : 0 ≤ blockBound z n :=
  Finset.sum_nonneg fun _ _ => div_nonneg (pow_nonneg (eps_pos n).le _) (pow_nonneg (norm_nonneg z) _)

lemma Rlin_block_bound (z : ℂ) (x : H) (n : ℕ) :
    ∑ k : Fin (n + 1), ‖Rlin z x ⟨n, k⟩‖ ^ 2 ≤
      blockBound z n ^ 2 * ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2 := by
  let E := PiLp 2 (fun _ : Fin (n + 1) => ℂ)
  let xblk : E := WithLp.toLp 2 (fun k : Fin (n + 1) => x ⟨n, k⟩)
  let w : Fin (n + 1) → E := fun j =>
    WithLp.toLp 2 fun k : Fin (n + 1) =>
      if h : k.1 + j.1 < n + 1 then
        ((eps n : ℂ) ^ j.1 / z ^ (j.1 + 1)) * x ⟨n, ⟨k.1 + j.1, h⟩⟩
      else 0
  have hnorm_sq : ∀ v : E, ‖v‖ ^ 2 = ∑ k : Fin (n + 1), ‖v k‖ ^ 2 := fun v => by
    have h := PiLp.norm_sq_eq_of_L2 (β := fun _ : Fin (n + 1) => ℂ) v
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hsum_eq : WithLp.toLp 2 (fun k : Fin (n + 1) => Rlin z x ⟨n, k⟩) = ∑ j : Fin (n + 1), w j := by
    ext k
    change Rlin z x ⟨n, k⟩ = (WithLp.ofLp (∑ j : Fin (n + 1), w j)) k
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have hw_le : ∀ j : Fin (n + 1), ‖w j‖ ≤ (eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) * ‖xblk‖ := fun j => by
    have hc : 0 ≤ eps n ^ j.1 / ‖z‖ ^ (j.1 + 1) :=
      div_nonneg (pow_nonneg (eps_pos n).le _) (pow_nonneg (norm_nonneg z) _)
    have hsq : ‖w j‖ ^ 2 ≤ ((eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) * ‖xblk‖) ^ 2 := by
      rw [hnorm_sq, mul_pow, hnorm_sq]
      calc ∑ k : Fin (n + 1), ‖w j k‖ ^ 2
          = ∑ k : Fin (n + 1), (eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) ^ 2 *
              (if h : k.1 + j.1 < n + 1 then ‖x ⟨n, ⟨k.1 + j.1, h⟩⟩‖ ^ 2 else 0) := by
            refine Finset.sum_congr rfl fun k _ => ?_
            dsimp only [w]
            split_ifs with h
            · rw [norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
                Real.norm_of_nonneg (eps_pos n).le, mul_pow]
            · simp
        _ = (eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) ^ 2 *
              ∑ k : Fin (n + 1), (if h : k.1 + j.1 < n + 1 then ‖x ⟨n, ⟨k.1 + j.1, h⟩⟩‖ ^ 2 else 0) := by
            rw [← Finset.mul_sum]
        _ ≤ (eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) ^ 2 * ∑ k : Fin (n + 1), ‖x ⟨n, k⟩‖ ^ 2 :=
            mul_le_mul_of_nonneg_left (shift_sum_sq_le n j.1 (fun k => x ⟨n, k⟩)) (sq_nonneg _)
    nlinarith [norm_nonneg (w j), norm_nonneg xblk, mul_nonneg hc (norm_nonneg xblk)]
  have htri : ‖∑ j : Fin (n + 1), w j‖ ≤ blockBound z n * ‖xblk‖ := by
    calc ‖∑ j : Fin (n + 1), w j‖
        ≤ ∑ j : Fin (n + 1), ‖w j‖ := norm_sum_le _ _
      _ ≤ ∑ j : Fin (n + 1), (eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) * ‖xblk‖ :=
          Finset.sum_le_sum fun j _ => hw_le j
      _ = (∑ j : Fin (n + 1), eps n ^ j.1 / ‖z‖ ^ (j.1 + 1)) * ‖xblk‖ := by rw [← Finset.sum_mul]
      _ = blockBound z n * ‖xblk‖ := by
          rw [Fin.sum_univ_eq_sum_range (fun j => eps n ^ j / ‖z‖ ^ (j + 1)) (n + 1)]; rfl
  have hfinal : ‖∑ j : Fin (n + 1), w j‖ ^ 2 ≤ (blockBound z n * ‖xblk‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [← hsum_eq, hnorm_sq, mul_pow, hnorm_sq] at hfinal
  exact hfinal

lemma geom_half_sum (n : ℕ) : ∑ j ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ j ≤ 2 := by
  rw [geom_sum_eq (by norm_num : (1 : ℝ) / 2 ≠ 1) (n + 1)]
  have h1 : (((1 : ℝ) / 2) ^ (n + 1) - 1) / (1 / 2 - 1) = 2 - 2 * ((1 : ℝ) / 2) ^ (n + 1) := by ring
  rw [h1]
  have hpos : (0 : ℝ) ≤ ((1 : ℝ) / 2) ^ (n + 1) := by positivity
  linarith

lemma blockBound_le_two_div {z : ℂ} (hz : z ≠ 0) {n : ℕ} (hle : eps n ≤ ‖z‖ / 2) :
    blockBound z n ≤ 2 / ‖z‖ := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  unfold blockBound
  have hterm : ∀ j ∈ Finset.range (n + 1),
      eps n ^ j / ‖z‖ ^ (j + 1) ≤ (1 / ‖z‖) * ((1 : ℝ) / 2) ^ j := by
    intro j _
    have hr : eps n / ‖z‖ ≤ (1 : ℝ) / 2 := by rw [div_le_iff₀ hzn]; linarith
    have hpow : (eps n / ‖z‖) ^ j ≤ ((1 : ℝ) / 2) ^ j :=
      pow_le_pow_left₀ (div_nonneg (eps_pos n).le hzn.le) hr j
    rw [div_pow] at hpow
    calc eps n ^ j / ‖z‖ ^ (j + 1)
        = (1 / ‖z‖) * (eps n ^ j / ‖z‖ ^ j) := by rw [pow_succ]; ring
      _ ≤ (1 / ‖z‖) * ((1 : ℝ) / 2) ^ j :=
          mul_le_mul_of_nonneg_left hpow (by positivity)
  calc ∑ j ∈ Finset.range (n + 1), eps n ^ j / ‖z‖ ^ (j + 1)
      ≤ ∑ j ∈ Finset.range (n + 1), (1 / ‖z‖) * ((1 : ℝ) / 2) ^ j := Finset.sum_le_sum hterm
    _ = (1 / ‖z‖) * ∑ j ∈ Finset.range (n + 1), ((1 : ℝ) / 2) ^ j := by rw [← Finset.mul_sum]
    _ ≤ (1 / ‖z‖) * 2 := mul_le_mul_of_nonneg_left (geom_half_sum n) (by positivity)
    _ = 2 / ‖z‖ := by ring

lemma exists_uniform_blockBound (z : ℂ) (hz : z ≠ 0) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, blockBound z n ≤ M := by
  have hzn : 0 < ‖z‖ := norm_pos_iff.2 hz
  obtain ⟨N, hN⟩ := exists_nat_gt (2 / ‖z‖)
  refine ⟨max (2 / ‖z‖) (∑ m ∈ Finset.range N, blockBound z m), by positivity, fun n => ?_⟩
  by_cases hn : n < N
  · exact le_trans (Finset.single_le_sum (fun m _ => blockBound_nonneg z m) (Finset.mem_range.2 hn))
      (le_max_right _ _)
  · refine le_trans (blockBound_le_two_div hz ?_) (le_max_left _ _)
    have hle1 : (N : ℝ) ≤ (2 : ℝ) ^ ((n + 1) ^ 2) := by
      have h1 : N ≤ n + 1 := by omega
      have h2 : n + 1 ≤ (n + 1) ^ 2 := Nat.le_self_pow (by omega) _
      have h3 : (n + 1) ^ 2 < 2 ^ ((n + 1) ^ 2) := Nat.lt_two_pow_self
      exact_mod_cast le_trans h1 (le_trans h2 h3.le)
    have hle2 : 2 / ‖z‖ ≤ (2 : ℝ) ^ ((n + 1) ^ 2) := le_trans hN.le hle1
    have hle3 : 2 ≤ (2 : ℝ) ^ ((n + 1) ^ 2) * ‖z‖ := (div_le_iff₀ hzn).1 hle2
    unfold eps
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    linarith

def Rop (z : ℂ) (hz : z ≠ 0) : H →L[ℂ] H :=
  let h := exists_uniform_blockBound z hz
  mkBlockOp (Rlin z) h.choose h.choose_spec.1 fun x n => by
    refine (Rlin_block_bound z x n).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (blockBound_nonneg z n) (h.choose_spec.2 n) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma left_inv_coord {z : ℂ} (hz : z ≠ 0) (f : Idx → ℂ) (i : Idx) :
    z * Rlin z f i - Vlin (Rlin z f) i = f i := by
  rcases i with ⟨n, k⟩
  dsimp only [Rlin, Vlin, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.mul_sum]
  have h1 : ∀ j : Fin (n + 1),
      z * (if h : k.1 + j.1 < n + 1 then ((eps n : ℂ) ^ j.1 / z ^ (j.1 + 1)) * f ⟨n, ⟨k.1 + j.1, h⟩⟩ else 0) =
      if h : k.1 + j.1 < n + 1 then ((eps n : ℂ) ^ j.1 / z ^ j.1) * f ⟨n, ⟨k.1 + j.1, h⟩⟩ else 0 := by
    intro j; split_ifs with h
    · rw [pow_succ']; field_simp [hz]
    · simp
  simp_rw [h1]; rw [Fin.sum_univ_succ]
  have h0 : (if h : k.1 + (0 : Fin (n + 1)).1 < n + 1 then
      ((eps n : ℂ) ^ (0 : Fin (n + 1)).1 / z ^ (0 : Fin (n + 1)).1) * f ⟨n, ⟨k.1 + (0 : Fin (n + 1)).1, h⟩⟩ else 0) =
      f ⟨n, k⟩ := by rw [dif_pos (by simp [k.2])]; simp
  rw [h0]
  suffices htail : (∑ j : Fin n,
      if h : k.1 + j.succ.1 < n + 1 then
        ((eps n : ℂ) ^ j.succ.1 / z ^ j.succ.1) * f ⟨n, ⟨k.1 + j.succ.1, h⟩⟩
      else 0) =
    if h : k.1 + 1 < n + 1 then
      (eps n : ℂ) * ∑ j : Fin (n + 1),
        if h' : k.1 + 1 + j.1 < n + 1 then
          ((eps n : ℂ) ^ j.1 / z ^ (j.1 + 1)) * f ⟨n, ⟨k.1 + 1 + j.1, h'⟩⟩
        else 0
    else 0 by rw [htail]; ring
  split_ifs with hk
  · rw [Finset.mul_sum, Fin.sum_univ_castSucc]
    have hlast : (eps n : ℂ) * (if h' : k.1 + 1 + (Fin.last n).1 < n + 1 then
        ((eps n : ℂ) ^ (Fin.last n).1 / z ^ ((Fin.last n).1 + 1)) *
          f ⟨n, ⟨k.1 + 1 + (Fin.last n).1, h'⟩⟩ else 0) = 0 := by
      rw [dif_neg (by simp), mul_zero]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2 h3
    · simp only [Fin.val_succ, Fin.val_castSucc, pow_succ']
      have hfin : (⟨k.1 + (j.1 + 1), h1⟩ : Fin (n + 1)) = ⟨k.1 + 1 + j.1, h2⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hfin]; ring
    · simp only [Fin.val_succ, Fin.val_castSucc] at h1 h2; omega
    · simp only [Fin.val_succ, Fin.val_castSucc] at h1 h3; omega
    · simp
  · refine Finset.sum_eq_zero fun j _ => by rw [dif_neg (by simp; omega)]

lemma right_inv_coord {z : ℂ} (hz : z ≠ 0) (f : Idx → ℂ) (i : Idx) :
    Rlin z (fun j => z * f j - Vlin f j) i = f i := by
  rcases i with ⟨n, k⟩
  dsimp only [Rlin, Vlin, LinearMap.coe_mk, AddHom.coe_mk]
  have hsplit : (∑ j : Fin (n + 1),
      if h : k.1 + j.1 < n + 1 then
        ((eps n : ℂ) ^ j.1 / z ^ (j.1 + 1)) *
          (z * f ⟨n, ⟨k.1 + j.1, h⟩⟩ -
            if h2 : k.1 + j.1 + 1 < n + 1 then (eps n : ℂ) * f ⟨n, ⟨k.1 + j.1 + 1, h2⟩⟩ else 0)
      else 0) =
    (∑ j : Fin (n + 1),
      if h : k.1 + j.1 < n + 1 then ((eps n : ℂ) ^ j.1 / z ^ j.1) * f ⟨n, ⟨k.1 + j.1, h⟩⟩ else 0) -
    (∑ j : Fin (n + 1),
      if h : k.1 + j.1 + 1 < n + 1 then
        ((eps n : ℂ) ^ (j.1 + 1) / z ^ (j.1 + 1)) * f ⟨n, ⟨k.1 + j.1 + 1, h⟩⟩
      else 0) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs with h1 h2
    · rw [pow_succ']; field_simp [hz]; ring
    · rw [pow_succ']; field_simp [hz]; ring
    · omega
    · simp
  rw [hsplit, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  have h0 : (if h : k.1 + (0 : Fin (n + 1)).1 < n + 1 then
      ((eps n : ℂ) ^ (0 : Fin (n + 1)).1 / z ^ (0 : Fin (n + 1)).1) *
        f ⟨n, ⟨k.1 + (0 : Fin (n + 1)).1, h⟩⟩ else 0) = f ⟨n, k⟩ := by
    rw [dif_pos (by simp [k.2])]; simp
  have hlast : (if h : k.1 + (Fin.last n).1 + 1 < n + 1 then
      ((eps n : ℂ) ^ ((Fin.last n).1 + 1) / z ^ ((Fin.last n).1 + 1)) *
        f ⟨n, ⟨k.1 + (Fin.last n).1 + 1, h⟩⟩ else 0) = 0 := by
    rw [dif_neg (by simp)]
  rw [h0, hlast, add_zero]
  have hsame : (∑ j : Fin n,
      if h : k.1 + j.succ.1 < n + 1 then
        ((eps n : ℂ) ^ j.succ.1 / z ^ j.succ.1) * f ⟨n, ⟨k.1 + j.succ.1, h⟩⟩ else 0) =
    (∑ j : Fin n,
      if h : k.1 + j.castSucc.1 + 1 < n + 1 then
        ((eps n : ℂ) ^ (j.castSucc.1 + 1) / z ^ (j.castSucc.1 + 1)) *
          f ⟨n, ⟨k.1 + j.castSucc.1 + 1, h⟩⟩ else 0) := by
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fin.val_succ, Fin.val_castSucc]
    split_ifs with h1 h2
    · rfl
    · omega
    · omega
    · rfl
  rw [hsame]; ring

lemma mul_Rop_eq_one {z : ℂ} (hz : z ≠ 0) :
    (algebraMap ℂ (H →L[ℂ] H) z - Vop) * Rop z hz = 1 := by
  ext x i; change z * Rlin z x i - Vlin (Rlin z x) i = x i; exact left_inv_coord hz x i

lemma Rop_mul_eq_one {z : ℂ} (hz : z ≠ 0) :
    Rop z hz * (algebraMap ℂ (H →L[ℂ] H) z - Vop) = 1 := by
  ext x i; change Rlin z (fun j => z * x j - Vlin x j) i = x i; exact right_inv_coord hz x i

lemma not_mem_spectrum_of_ne_zero {z : ℂ} (hz : z ≠ 0) : z ∉ spectrum ℂ Vop := by
  rw [spectrum.mem_iff, not_not]
  exact ⟨⟨algebraMap ℂ (H →L[ℂ] H) z - Vop, Rop z hz, mul_Rop_eq_one hz, Rop_mul_eq_one hz⟩, rfl⟩

lemma opResolvent_eq_Rop {z : ℂ} (hz : z ≠ 0) : opResolvent Vop z = Rop z hz := by
  unfold opResolvent
  let u : (H →L[ℂ] H)ˣ :=
    ⟨algebraMap ℂ (H →L[ℂ] H) z - Vop, Rop z hz, mul_Rop_eq_one hz, Rop_mul_eq_one hz⟩
  exact Ring.inverse_unit u

lemma zero_mem_spectrum : (0 : ℂ) ∈ spectrum ℂ Vop := by
  rw [spectrum.mem_iff]
  rintro ⟨u, hu⟩
  let e0 : H := lp.single 2 ⟨0, ⟨0, by omega⟩⟩ (1 : ℂ)
  have he0_ne : e0 ≠ 0 := by
    intro h; have h1 := congrArg (fun x : H => x ⟨0, ⟨0, by omega⟩⟩) h; simp [e0] at h1
  have hVe0 : Vop e0 = 0 := by
    ext ⟨n, k⟩
    change (if h : k.1 + 1 < n + 1 then (eps n : ℂ) * e0 ⟨n, ⟨k.1 + 1, h⟩⟩ else 0) = 0
    split_ifs with h
    · have hne : (⟨n, ⟨k.1 + 1, h⟩⟩ : Idx) ≠ ⟨0, ⟨0, by omega⟩⟩ := by
        intro heq; have h2 := congrArg (fun p : Idx => p.2.1) heq; simp at h2
      dsimp only [e0]; rw [lp.single_apply, Pi.single_eq_of_ne hne, mul_zero]
    · rfl
  have hmul : (u⁻¹ : (H →L[ℂ] H)ˣ).1 (u.1 e0) = e0 := by
    have h1 := congrArg (fun T : H →L[ℂ] H => T e0) u.inv_mul
    exact h1
  have hu0 : u.1 e0 = 0 := by rw [hu]; simp [hVe0]
  rw [hu0, map_zero] at hmul
  exact he0_ne hmul.symm

lemma opResolvent_norm_le {z : ℂ} (hz : z ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (hB : ∀ n : ℕ, blockBound z n ≤ M) : ‖opResolvent Vop z‖ ≤ M := by
  rw [opResolvent_eq_Rop hz]
  refine ContinuousLinearMap.opNorm_le_bound _ hM fun x => ?_
  have hsq : ‖Rop z hz x‖ ^ 2 ≤ (M * ‖x‖) ^ 2 := by
    rw [lp_norm_sq_sigma (Rop z hz x), mul_pow, lp_norm_sq_sigma x, ← tsum_mul_left]
    refine Summable.tsum_le_tsum (fun n => ?_)
      (lp_summable_blocks (Rop z hz x)) ((lp_summable_blocks x).mul_left (M ^ 2))
    refine (Rlin_block_bound z x n).trans ?_
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (blockBound_nonneg z n) (hB n) 2)
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  nlinarith [norm_nonneg (Rop z hz x), norm_nonneg x, mul_nonneg hM (norm_nonneg x)]

lemma opResolvent_norm_ge {z : ℂ} (hz : z ≠ 0) (M : ℕ) :
    eps M ^ M / ‖z‖ ^ (M + 1) ≤ ‖opResolvent Vop z‖ := by
  rw [opResolvent_eq_Rop hz]
  let eM : H := lp.single 2 ⟨M, ⟨M, by omega⟩⟩ (1 : ℂ)
  have heM : ‖eM‖ = 1 := by simp [eM, lp.norm_single]
  have h1 : ‖Rop z hz eM‖ ≤ ‖Rop z hz‖ := by simpa [heM] using (Rop z hz).le_opNorm eM
  have h2 : ‖Rop z hz eM ⟨M, ⟨0, by omega⟩⟩‖ ≤ ‖Rop z hz eM‖ :=
    lp.norm_apply_le_norm (by norm_num) (Rop z hz eM) ⟨M, ⟨0, by omega⟩⟩
  have hval : Rop z hz eM ⟨M, ⟨0, by omega⟩⟩ = (eps M : ℂ) ^ M / z ^ (M + 1) := by
    change ∑ j : Fin (M + 1),
      (if h : 0 + j.1 < M + 1 then
        ((eps M : ℂ) ^ j.1 / z ^ (j.1 + 1)) * eM ⟨M, ⟨0 + j.1, h⟩⟩ else 0) = _
    rw [Finset.sum_eq_single (⟨M, by omega⟩ : Fin (M + 1))]
    · rw [dif_pos (by omega)]
      have hidx : (⟨M, ⟨0 + M, by omega⟩⟩ : Idx) = ⟨M, ⟨M, by omega⟩⟩ := by simp
      rw [hidx]; simp [eM, lp.single_apply]
    · intro j _ hj
      split_ifs with h
      · have hne : (⟨M, ⟨0 + j.1, h⟩⟩ : Idx) ≠ ⟨M, ⟨M, by omega⟩⟩ := by
          intro heq; have hv := congrArg (fun p : Idx => p.2.1) heq; simp at hv
          exact hj (Fin.ext hv)
        dsimp only [eM]; rw [lp.single_apply, Pi.single_eq_of_ne hne, mul_zero]
      · rfl
    · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hval, norm_div, norm_pow, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg (eps_pos M).le] at h2
  exact h2.trans h1

def yFun : Idx → ℂ := fun i =>
  if i.2.1 = i.1 then ((((2 : ℝ) ^ (i.1 + 1))⁻¹ : ℝ) : ℂ) else 0

def yNFun (N : ℕ) : Idx → ℂ := fun i =>
  if i.1 < N then yFun i else 0

lemma yFun_mem : Memℓp yFun 2 := by
  apply lp_mem_of_summable_sq
  have hs : Summable (fun n : ℕ => ((1 : ℝ) / 4) ^ (n + 1)) :=
    (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).comp_injective
      (fun _ _ h => Nat.succ.inj h)
  refine (summable_sigma_of_nonneg (fun _ => sq_nonneg _)).2 ⟨fun _ => Summable.of_finite, ?_⟩
  refine Summable.of_nonneg_of_le (fun _ => tsum_nonneg fun _ => sq_nonneg _) (fun n => ?_) hs
  rw [tsum_fintype, Finset.sum_eq_single (⟨n, by omega⟩ : Fin (n + 1))]
  · simp only [yFun, ↓reduceIte, Complex.norm_real, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (n + 1))⁻¹)]
    exact (inv_two_pow_sq n).le
  · intro k _ hk; have hne : k.1 ≠ n := fun h => hk (Fin.ext h); simp [yFun, hne]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

def yVec : H := ⟨yFun, yFun_mem⟩

lemma yNFun_mem (N : ℕ) : Memℓp (yNFun N) 2 := by
  apply lp_mem_of_summable_sq
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun i => ?_) (lp_summable_sq yVec)
  dsimp only [yNFun, yVec]; split_ifs <;> simp

def yNVec (N : ℕ) : H := ⟨yNFun N, yNFun_mem N⟩

lemma yVec_ne_zero : yVec ≠ 0 := by
  intro h; have h0 := congrArg (fun x : H => x ⟨0, ⟨0, by omega⟩⟩) h; simp [yVec, yFun] at h0

lemma yNVec_tendsto : Filter.Tendsto yNVec Filter.atTop (nhds yVec) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (ε ^ 2))
  refine ⟨N, fun n hn => ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖yNVec n - yVec‖ ^ 2 < ε ^ 2 := by
    rw [lp_norm_sq_sigma]
    have hblk : ∀ m : ℕ,
        ∑ k : Fin (m + 1), ‖(yNVec n - yVec) ⟨m, k⟩‖ ^ 2 =
          if m < n then 0 else ((1 : ℝ) / 4) ^ (m + 1) := by
      intro m
      split_ifs with hm
      · refine Finset.sum_eq_zero fun k _ => ?_
        change ‖yNFun n ⟨m, k⟩ - yFun ⟨m, k⟩‖ ^ 2 = 0
        simp [yNFun, hm]
      · rw [Finset.sum_eq_single (⟨m, by omega⟩ : Fin (m + 1))]
        · change ‖yNFun n ⟨m, ⟨m, by omega⟩⟩ - yFun ⟨m, ⟨m, by omega⟩⟩‖ ^ 2 = _
          simp only [yNFun, yFun, hm, ↓reduceIte, zero_sub, norm_neg, Complex.norm_real,
            Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ (m + 1))⁻¹)]
          exact inv_two_pow_sq m
        · intro k _ hk
          have hne : k.1 ≠ m := fun h => hk (Fin.ext h)
          change ‖yNFun n ⟨m, k⟩ - yFun ⟨m, k⟩‖ ^ 2 = 0
          simp [yNFun, yFun, hm, hne]
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
    simp_rw [hblk]
    have hshift : (∑' m : ℕ, if m < n then (0 : ℝ) else ((1 : ℝ) / 4) ^ (m + 1)) =
        ∑' k : ℕ, ((1 : ℝ) / 4) ^ (k + n + 1) := by
      have hs : Summable (fun m : ℕ => if m < n then (0 : ℝ) else ((1 : ℝ) / 4) ^ (m + 1)) := by
        refine Summable.of_nonneg_of_le (fun m => by split_ifs <;> positivity) (fun m => ?_)
          ((summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 4) (by norm_num)).comp_injective
            (fun _ _ h => Nat.succ.inj h))
        split_ifs
        · exact pow_nonneg (by norm_num) _
        · exact le_rfl
      rw [← hs.sum_add_tsum_nat_add n]
      have hz : ∑ m ∈ Finset.range n, (if m < n then (0 : ℝ) else ((1 : ℝ) / 4) ^ (m + 1)) = 0 :=
        Finset.sum_eq_zero fun m hm => if_pos (Finset.mem_range.1 hm)
      rw [hz, zero_add]
      refine tsum_congr fun k => by rw [if_neg (by omega)]
    rw [hshift]
    have hgeo : (∑' k : ℕ, ((1 : ℝ) / 4) ^ (k + n + 1)) =
        ((1 : ℝ) / 4) ^ (n + 1) * (4 / 3) := by
      have hfactor : (fun k : ℕ => ((1 : ℝ) / 4) ^ (k + n + 1)) =
          fun k : ℕ => ((1 : ℝ) / 4) ^ (n + 1) * ((1 : ℝ) / 4) ^ k := by
        ext k; rw [← pow_add]; congr 1; omega
      rw [hfactor, tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      ring
    rw [hgeo]
    have hpow : ((1 : ℝ) / 4) ^ (n + 1) * (4 / 3) ≤ (1 : ℝ) / (n + 1) := by
      have h4 : (4 : ℝ) * (n + 1) ≤ 3 * 4 ^ (n + 1) := by
        have h1 : n + 1 ≤ 2 ^ (n + 1) := (Nat.lt_two_pow_self).le
        have h2 : (2 : ℕ) ^ (n + 1) * 2 ^ (n + 1) = 4 ^ (n + 1) := by rw [← mul_pow]; norm_num
        have h3 : 2 ≤ 2 ^ (n + 1) := by
          simpa using Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_pos n)
        exact_mod_cast (by nlinarith : 4 * (n + 1) ≤ 3 * 4 ^ (n + 1))
      have heq : ((1 : ℝ) / 4) ^ (n + 1) * (4 / 3) = 4 / (3 * 4 ^ (n + 1)) := by
        rw [one_div, inv_pow]; ring
      rw [heq, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith
    have hlt : (1 : ℝ) / (n + 1) < ε ^ 2 := by
      have hn1 : (N : ℝ) < (n : ℝ) + 1 := by exact_mod_cast (by omega : N < n + 1)
      have hgt : 1 / ε ^ 2 < (n : ℝ) + 1 := lt_trans hN hn1
      rw [div_lt_iff₀ (by positivity)] at hgt ⊢; linarith
    exact lt_of_le_of_lt hpow hlt
  nlinarith [norm_nonneg (yNVec n - yVec)]

lemma yNVec_mem_MSubspace {τ : ℝ} (hτ : 0 < τ) (N : ℕ) :
    yNVec N ∈ MSubspace Vop τ := by
  by_cases hN0 : N = 0
  · left; subst hN0; ext ⟨n, k⟩; simp [yNVec, yNFun]
  right
  have hNpos : 1 ≤ N := Nat.one_le_iff_ne_zero.2 hN0
  obtain ⟨M, hM⟩ := exists_nat_gt ((N + 1 : ℝ) / τ)
  have hMpos : 1 ≤ M := by
    have : (0 : ℝ) < M := lt_trans (by positivity) hM
    exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast this)
  have hMτ : ((N + 1 : ℝ) / M) ≤ τ := by
    rw [div_le_iff₀ (by positivity)]; linarith [(div_lt_iff₀ hτ).1 hM]
  let C1 : ℝ := max 1 (N * ‖yNVec N‖)
  let C2 : ℝ := max 1 ((M : ℝ) * ((M + 1) ^ 2 : ℝ) * Real.log 2)
  let T : ℝ := max 1 (max (Real.log C1) C2)
  let δ : ℝ := Real.exp (-T)
  refine iInf₂_le_of_le δ (Real.exp_pos _) (iSup₂_le fun z ⟨hz0, hzδ, _⟩ => ?_)
  have hzne : z ≠ 0 := norm_pos_iff.1 hz0
  have hTge1 : 1 ≤ T := le_max_left _ _
  have hz_lt1 : ‖z‖ < 1 := lt_of_lt_of_le hzδ (Real.exp_le_one_iff.2 (by linarith))
  have ht_ge : T ≤ Real.log (‖z‖⁻¹) := by
    rw [Real.log_inv]; have hlog := Real.log_lt_log hz0 hzδ; rw [Real.log_exp] at hlog; linarith
  have ht_pos : 0 < Real.log (‖z‖⁻¹) := lt_of_lt_of_le (by linarith) ht_ge
  have hnum_norm : ‖opResolvent Vop z (yNVec N)‖ ≤ (N : ℝ) * ‖z‖⁻¹ ^ N * ‖yNVec N‖ := by
    rw [opResolvent_eq_Rop hzne]
    have hsq : ‖Rop z hzne (yNVec N)‖ ^ 2 ≤ ((N : ℝ) * ‖z‖⁻¹ ^ N * ‖yNVec N‖) ^ 2 := by
      rw [lp_norm_sq_sigma (Rop z hzne (yNVec N)), mul_pow, mul_pow,
        lp_norm_sq_sigma (yNVec N), ← tsum_mul_left]
      refine Summable.tsum_le_tsum (fun n => ?_)
        (lp_summable_blocks _) ((lp_summable_blocks _).mul_left _)
      by_cases hn : n < N
      · refine (Rlin_block_bound z (yNVec N) n).trans ?_
        have hB : blockBound z n ≤ (N : ℝ) * ‖z‖⁻¹ ^ N := by
          unfold blockBound
          have h1 : ∀ j ∈ Finset.range (n + 1), eps n ^ j / ‖z‖ ^ (j + 1) ≤ ‖z‖⁻¹ ^ N := by
            intro j hj
            have hjN : j + 1 ≤ N := by have := Finset.mem_range.1 hj; omega
            have hinv1 : (1 : ℝ) ≤ ‖z‖⁻¹ := (one_le_inv₀ hz0).2 hz_lt1.le
            have hpow1 : eps n ^ j ≤ 1 := pow_le_one₀ (eps_pos n).le (eps_le_one n)
            have hpow2 : ‖z‖⁻¹ ^ (j + 1) ≤ ‖z‖⁻¹ ^ N := pow_le_pow_right₀ hinv1 hjN
            rw [div_eq_mul_inv, ← inv_pow]
            nlinarith [pow_nonneg (inv_nonneg.2 hz0.le) (j + 1)]
          calc ∑ j ∈ Finset.range (n + 1), eps n ^ j / ‖z‖ ^ (j + 1)
              ≤ ∑ _j ∈ Finset.range (n + 1), ‖z‖⁻¹ ^ N := Finset.sum_le_sum h1
            _ = (n + 1 : ℝ) * ‖z‖⁻¹ ^ N := by simp
            _ ≤ (N : ℝ) * ‖z‖⁻¹ ^ N := mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (by positivity)
        have hBsq : blockBound z n ^ 2 ≤ ((N : ℝ) ^ 2 * (‖z‖⁻¹ ^ N) ^ 2) := by
          rw [← mul_pow]; exact pow_le_pow_left₀ (blockBound_nonneg z n) hB 2
        exact mul_le_mul_of_nonneg_right hBsq (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      · have hzero : ∀ k : Fin (n + 1), Rop z hzne (yNVec N) ⟨n, k⟩ = 0 := fun k => by
          change ∑ j : Fin (n + 1), _ = 0
          refine Finset.sum_eq_zero fun j _ => by split_ifs <;> simp [yNVec, yNFun, hn]
        simp_rw [hzero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    nlinarith [norm_nonneg (Rop z hzne (yNVec N)), norm_nonneg (yNVec N),
      show (0 : ℝ) ≤ (N : ℝ) * ‖z‖⁻¹ ^ N * ‖yNVec N‖ by positivity]
  have hden_norm : eps M ^ M * ‖z‖⁻¹ ^ (M + 1) ≤ ‖opResolvent Vop z‖ := by
    have h := opResolvent_norm_ge hzne M; rwa [div_eq_mul_inv, ← inv_pow] at h
  have hden_pos : 0 < eps M ^ M * ‖z‖⁻¹ ^ (M + 1) :=
    mul_pos (pow_pos (eps_pos M) _) (pow_pos (inv_pos.2 hz0) _)
  have hlog_den : (M : ℝ) * Real.log (‖z‖⁻¹) ≤ Real.log ‖opResolvent Vop z‖ := by
    have h1 := Real.log_le_log hden_pos hden_norm
    rw [Real.log_mul (pow_pos (eps_pos M) _).ne' (pow_pos (inv_pos.2 hz0) _).ne',
      Real.log_pow, Real.log_pow] at h1
    have heps_log : Real.log (eps M) = -(((M + 1) ^ 2 : ℝ) * Real.log 2) := by
      unfold eps; rw [Real.log_inv, Real.log_pow]; push_cast; ring
    rw [heps_log] at h1
    have hC2 : (M : ℝ) * ((M + 1) ^ 2 : ℝ) * Real.log 2 ≤ Real.log (‖z‖⁻¹) :=
      le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) ht_ge))
    push_cast at h1 ⊢; nlinarith
  have hlog_den_pos : 0 < Real.log ‖opResolvent Vop z‖ :=
    lt_of_lt_of_le (mul_pos (by exact_mod_cast hMpos) ht_pos) hlog_den
  have hlog_num : Real.log ‖opResolvent Vop z (yNVec N)‖ ≤ (N + 1 : ℝ) * Real.log (‖z‖⁻¹) := by
    have hyN_ne : opResolvent Vop z (yNVec N) ≠ 0 := by
      intro h0
      have h1 := congrArg (algebraMap ℂ (H →L[ℂ] H) z - Vop) h0
      have h2 : (algebraMap ℂ (H →L[ℂ] H) z - Vop) (opResolvent Vop z (yNVec N)) = yNVec N := by
        rw [opResolvent_eq_Rop hzne]
        exact congrArg (fun T : H →L[ℂ] H => T (yNVec N)) (mul_Rop_eq_one hzne)
      rw [h2, map_zero] at h1
      have h00 := congrArg (fun x : H => x ⟨0, ⟨0, by omega⟩⟩) h1
      simp [yNVec, yNFun, yFun] at h00
      exact hN0 h00
    have hleC1 : ‖opResolvent Vop z (yNVec N)‖ ≤ C1 * ‖z‖⁻¹ ^ N := by
      calc ‖opResolvent Vop z (yNVec N)‖
          ≤ ((N : ℝ) * ‖yNVec N‖) * ‖z‖⁻¹ ^ N := by linarith [hnum_norm]
        _ ≤ C1 * ‖z‖⁻¹ ^ N := mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)
    have hC1pos : 0 < C1 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have h1 := Real.log_le_log (norm_pos_iff.2 hyN_ne) hleC1
    rw [Real.log_mul hC1pos.ne' (pow_pos (inv_pos.2 hz0) _).ne', Real.log_pow] at h1
    have hlogC1 : Real.log C1 ≤ Real.log (‖z‖⁻¹) :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) ht_ge)
    linarith
  have hratio : Real.log ‖opResolvent Vop z (yNVec N)‖ / Real.log ‖opResolvent Vop z‖ ≤ τ := by
    rw [div_le_iff₀ hlog_den_pos]
    have h1 : (N + 1 : ℝ) * Real.log (‖z‖⁻¹) ≤ τ * ((M : ℝ) * Real.log (‖z‖⁻¹)) := by
      have := (div_le_iff₀ (by exact_mod_cast hMpos : (0 : ℝ) < M)).1 hMτ; nlinarith
    exact le_trans hlog_num (le_trans h1 (mul_le_mul_of_nonneg_left hlog_den hτ.le))
  exact_mod_cast hratio

def zm (m : ℕ) : ℂ := ((((2 : ℝ) ^ (3 * m ^ 2))⁻¹ : ℝ) : ℂ)

lemma norm_zm (m : ℕ) : ‖zm m‖ = ((2 : ℝ) ^ (3 * m ^ 2))⁻¹ := by
  unfold zm
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]

lemma blockBound_zm_le (m : ℕ) (hm : 2 ≤ m) (n : ℕ) :
    blockBound (zm m) n ≤ (2 * m : ℝ) * (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) := by
  have hzn := norm_zm m
  have hzne : zm m ≠ 0 := by rw [← norm_pos_iff, hzn]; positivity
  by_cases hn : n + 1 < 2 * m
  · unfold blockBound
    have hterm : ∀ j ∈ Finset.range (n + 1),
        eps n ^ j / ‖zm m‖ ^ (j + 1) ≤ (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) := by
      intro j hj
      have hjle : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
      rw [hzn, eps, inv_pow, inv_pow, div_inv_eq_mul, inv_mul_eq_div, ← pow_mul, ← pow_mul]
      have hexp : 3 * m ^ 2 * (j + 1) ≤ (2 * m ^ 3 + 4 * m ^ 2) + (n + 1) ^ 2 * j := by
        zify
        by_cases hcmp : (n + 1 : ℤ) ^ 2 ≤ 3 * (m : ℤ) ^ 2
        · have h1 : (j : ℤ) * (3 * (m : ℤ) ^ 2 - (n + 1 : ℤ) ^ 2) ≤
              (n : ℤ) * (3 * (m : ℤ) ^ 2 - (n + 1 : ℤ) ^ 2) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hjle) (by linarith)
          have hsq : 0 ≤ ((n + 1 : ℤ) - m) ^ 2 * ((n + 1 : ℤ) + 2 * m) :=
            mul_nonneg (sq_nonneg _) (by positivity)
          have hgap : (n + 1 : ℤ) ^ 2 ≤ 4 * (m : ℤ) ^ 2 := by nlinarith
          nlinarith
        · have : (j : ℤ) * (3 * (m : ℤ) ^ 2 - (n + 1 : ℤ) ^ 2) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
          nlinarith
      rw [div_le_iff₀ (by positivity), ← pow_add]
      exact pow_le_pow_right₀ (by norm_num) hexp
    calc ∑ j ∈ Finset.range (n + 1), eps n ^ j / ‖zm m‖ ^ (j + 1)
        ≤ ∑ _j ∈ Finset.range (n + 1), (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) := Finset.sum_le_sum hterm
      _ = (n + 1 : ℝ) * (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) := by simp
      _ ≤ (2 * m : ℝ) * (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hn.le) (by positivity)
  · have hge : 2 * m ≤ n + 1 := by omega
    have hle : eps n ≤ ‖zm m‖ / 2 := by
      rw [hzn, eps, div_eq_mul_inv, ← mul_inv, ← pow_succ]
      refine inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) ?_)
      nlinarith
    refine (blockBound_le_two_div hzne hle).trans ?_
    rw [hzn, div_inv_eq_mul]
    have h1 : (2 : ℝ) ≤ 2 * m := by exact_mod_cast (by omega : 2 ≤ 2 * m)
    have h2 : (2 : ℝ) ^ (3 * m ^ 2) ≤ (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) :=
      pow_le_pow_right₀ (by norm_num) (by nlinarith)
    exact mul_le_mul h1 h2 (by positivity) (by positivity)

lemma yVec_not_mem_MSubspace {τ : ℝ} (hτ0 : 0 ≤ τ) (hτ : τ < 1) : yVec ∉ MSubspace Vop τ := by
  rintro (h0 | hle)
  · exact yVec_ne_zero h0
  have hmid_lt : (τ : EReal) < (((τ + 1) / 2 : ℝ) : EReal) := by
    exact_mod_cast (by linarith : τ < (τ + 1) / 2)
  have hmid_le : (((τ + 1) / 2 : ℝ) : EReal) ≤ kVal Vop yVec := by
    refine le_iInf₂ fun δ hδ => ?_
    obtain ⟨m1, hm1⟩ := exists_nat_gt (1 / δ)
    obtain ⟨m2, hm2⟩ := exists_nat_gt (3 / (1 - τ))
    let m : ℕ := max 2 (max m1 m2)
    have hm_ge2 : 2 ≤ m := le_max_left _ _
    have hzn := norm_zm m
    have hz0 : 0 < ‖zm m‖ := by rw [hzn]; positivity
    have hzne : zm m ≠ 0 := norm_pos_iff.1 hz0
    have hzδ : ‖zm m‖ < δ := by
      rw [hzn, inv_lt_comm₀ (by positivity) hδ]
      have h1 : (m1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) (le_max_right _ _)
      have h4 : (m : ℝ) < (2 : ℝ) ^ (3 * m ^ 2) := by
        exact_mod_cast lt_of_le_of_lt (by nlinarith : m ≤ 3 * m ^ 2) Nat.lt_two_pow_self
      rw [one_div] at hm1
      linarith
    refine le_iSup₂_of_le (zm m) ⟨hz0, hzδ, not_mem_spectrum_of_ne_zero hzne⟩ ?_
    have hnum_ge : (2 : ℝ) ^ (2 * m ^ 3 + m ^ 2 - m) ≤ ‖opResolvent Vop (zm m) yVec‖ := by
      rw [opResolvent_eq_Rop hzne]
      have hcoord := lp.norm_apply_le_norm (by norm_num) (Rop (zm m) hzne yVec) ⟨m - 1, ⟨0, by omega⟩⟩
      have hval : Rop (zm m) hzne yVec ⟨m - 1, ⟨0, by omega⟩⟩ =
          ((eps (m - 1) : ℂ) ^ (m - 1) / (zm m) ^ m) * ((((2 : ℝ) ^ m)⁻¹ : ℝ) : ℂ) := by
        change ∑ j : Fin (m - 1 + 1),
          (if h : 0 + j.1 < m - 1 + 1 then
            ((eps (m - 1) : ℂ) ^ j.1 / (zm m) ^ (j.1 + 1)) * yFun ⟨m - 1, ⟨0 + j.1, h⟩⟩ else 0) = _
        rw [Finset.sum_eq_single (⟨m - 1, by omega⟩ : Fin (m - 1 + 1))]
        · rw [dif_pos (by omega)]
          have hadd : m - 1 + 1 = m := by omega
          simp [yFun, hadd]
        · intro j _ hj
          split_ifs with h
          · have hne : j.1 ≠ m - 1 := fun heq => hj (Fin.ext heq)
            simp [yFun, hne]
          · rfl
        · intro hm'; exact (hm' (Finset.mem_univ _)).elim
      rw [hval, norm_mul, norm_div, norm_pow, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg (eps_pos _).le, Complex.norm_real,
        Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ ((2 : ℝ) ^ m)⁻¹), hzn] at hcoord
      have hsimp : eps (m - 1) ^ (m - 1) / (((2 : ℝ) ^ (3 * m ^ 2))⁻¹) ^ m * ((2 : ℝ) ^ m)⁻¹ =
          (2 : ℝ) ^ (2 * m ^ 3 + m ^ 2 - m) := by
        unfold eps
        have hm1eq : m - 1 + 1 = m := by omega
        rw [hm1eq, inv_pow, inv_pow, div_inv_eq_mul, ← pow_mul, ← pow_mul]
        have hsum : m ^ 2 * (m - 1) + m + (2 * m ^ 3 + m ^ 2 - m) = 3 * m ^ 2 * m := by
          zify [show 1 ≤ m by omega, show m ≤ 2 * m ^ 3 + m ^ 2 by nlinarith]; ring
        have hpos1 : (0 : ℝ) < (2 : ℝ) ^ (m ^ 2 * (m - 1)) := by positivity
        have hpos2 : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
        field_simp [hpos1.ne', hpos2.ne']
        rw [← pow_add, ← pow_add, hsum]
      rwa [hsimp] at hcoord
    have hden_le : ‖opResolvent Vop (zm m)‖ ≤ (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2 + 2 * m) := by
      refine (opResolvent_norm_le hzne (by positivity) (blockBound_zm_le m hm_ge2)).trans ?_
      have h2m : (2 * m : ℝ) ≤ (2 : ℝ) ^ (2 * m) := by
        exact_mod_cast (Nat.lt_two_pow_self (n := 2 * m)).le
      calc (2 * m : ℝ) * (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2)
          ≤ (2 : ℝ) ^ (2 * m) * (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2) :=
            mul_le_mul_of_nonneg_right h2m (by positivity)
        _ = (2 : ℝ) ^ (2 * m ^ 3 + 4 * m ^ 2 + 2 * m) := by rw [← pow_add]; congr 1; ring
    have hden_ge2 : (2 : ℝ) ≤ ‖opResolvent Vop (zm m)‖ := by
      have h0 := opResolvent_norm_ge hzne 0
      rw [pow_zero, one_div, pow_one, hzn, inv_inv] at h0
      have h2p : (2 : ℝ) ≤ (2 : ℝ) ^ (3 * m ^ 2) := by
        simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by nlinarith : 1 ≤ 3 * m ^ 2)
      exact le_trans h2p h0
    have hlog_num : ((2 * m ^ 3 + m ^ 2 - m : ℕ) : ℝ) * Real.log 2 ≤
        Real.log ‖opResolvent Vop (zm m) yVec‖ := by
      have h := Real.log_le_log (by positivity) hnum_ge; rwa [Real.log_pow] at h
    have hlog_den : Real.log ‖opResolvent Vop (zm m)‖ ≤
        ((2 * m ^ 3 + 4 * m ^ 2 + 2 * m : ℕ) : ℝ) * Real.log 2 := by
      have h := Real.log_le_log (by linarith) hden_le; rwa [Real.log_pow] at h
    have hlog_den_pos : 0 < Real.log ‖opResolvent Vop (zm m)‖ := Real.log_pos (by linarith)
    have hratio : (τ + 1) / 2 ≤ Real.log ‖opResolvent Vop (zm m) yVec‖ / Real.log ‖opResolvent Vop (zm m)‖ := by
      rw [le_div_iff₀ hlog_den_pos]
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hm2' : 3 / (1 - τ) < (m : ℝ) := by
        have hle2 : (m2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) (le_max_right _ _)
        linarith
      have h3m : 3 < (m : ℝ) * (1 - τ) := by
        have := (div_lt_iff₀ (by linarith : 0 < 1 - τ)).1 hm2'; linarith
      have hpoly : (τ + 1) / 2 * ((2 * m ^ 3 + 4 * m ^ 2 + 2 * m : ℕ) : ℝ) ≤
          ((2 * m ^ 3 + m ^ 2 - m : ℕ) : ℝ) := by
        have hsub : ((2 * m ^ 3 + m ^ 2 - m : ℕ) : ℝ) = 2 * (m : ℝ) ^ 3 + (m : ℝ) ^ 2 - m := by
          rw [Nat.cast_sub (by nlinarith : m ≤ 2 * m ^ 3 + m ^ 2)]; push_cast; ring
        rw [hsub]; push_cast
        have hmpos : (2 : ℝ) ≤ m := by exact_mod_cast hm_ge2
        nlinarith
      have h1 : (τ + 1) / 2 * Real.log ‖opResolvent Vop (zm m)‖ ≤
          (τ + 1) / 2 * (((2 * m ^ 3 + 4 * m ^ 2 + 2 * m : ℕ) : ℝ) * Real.log 2) :=
        mul_le_mul_of_nonneg_left hlog_den (by linarith)
      nlinarith
    exact_mod_cast hratio
  exact not_lt_of_ge (hmid_le.trans hle) hmid_lt

end Counterexample

end OMA.P_mo_345193

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_345193.main) := by
  intro h
  have hcl : IsClosed (OMA.S_mo_345193.MSubspace OMA.P_mo_345193.Vop (1 / 2)) :=
    h OMA.P_mo_345193.H OMA.P_mo_345193.Vop
      OMA.P_mo_345193.zero_mem_spectrum
      ⟨1, zero_lt_one, fun z hz _ => OMA.P_mo_345193.not_mem_spectrum_of_ne_zero (norm_pos_iff.1 hz)⟩
      (1 / 2) (by norm_num) (by norm_num)
  have hymem : OMA.P_mo_345193.yVec ∈ OMA.S_mo_345193.MSubspace OMA.P_mo_345193.Vop (1 / 2) :=
    hcl.mem_of_tendsto OMA.P_mo_345193.yNVec_tendsto
      (Filter.Eventually.of_forall fun N => OMA.P_mo_345193.yNVec_mem_MSubspace (by norm_num) N)
  exact OMA.P_mo_345193.yVec_not_mem_MSubspace (by norm_num) (by norm_num) hymem

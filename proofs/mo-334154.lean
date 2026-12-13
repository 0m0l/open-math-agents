import OMAStatements.S_mo_334154

/-!
# Proof of mo-334154: Eigenvalues of cyclic stochastic matrices lie in an ellipse
-/

namespace OMA.P_mo_334154

open Finset BigOperators Matrix

private lemma val_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (i : Fin n) :
    (i + 1 : Fin n).val = (i.val + 1) % n := by
  simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n)]

private lemma sub_one_ne_add_one {n : ℕ} [NeZero n] (hn : 3 ≤ n) (j : Fin n) : j - 1 ≠ j + 1 := by
  intro h
  have h2 : (1 + 1 : Fin n) = 0 := by
    calc (1 + 1 : Fin n) = (j + 1) - (j - 1) := by abel
      _ = 0 := by rw [h, sub_self]
  have hv := congrArg Fin.val h2
  have hlt : 1 < n := by omega
  have hlt2 : 2 < n := by omega
  simp [Fin.val_add, Nat.mod_eq_of_lt hlt, Nat.mod_eq_of_lt hlt2] at hv

private lemma cycle_forall_of_step {n : ℕ} [NeZero n] {P : Fin n → Prop}
    (k0 : Fin n) (hk0 : P k0) (hstep : ∀ j, P j → P (j + 1)) (i : Fin n) : P i := by
  have hk : ∀ m : ℕ, P ⟨(k0.val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ := fun m => by
    induction m with
    | zero => simpa [Nat.mod_eq_of_lt k0.isLt] using hk0
    | succ m ih =>
      have hst := hstep _ ih
      rwa [show (⟨(k0.val + m) % n, Nat.mod_lt _ (NeZero.pos n)⟩ + 1 : Fin n) =
        ⟨(k0.val + (m + 1)) % n, Nat.mod_lt _ (NeZero.pos n)⟩ by
        apply Fin.ext; simp [Fin.val_add, Nat.mod_add_mod, add_assoc]] at hst
  have hcast : (⟨(k0.val + (i - k0).val) % n, Nat.mod_lt _ (NeZero.pos n)⟩ : Fin n) = i :=
    (Fin.ext (Fin.val_add k0 (i - k0)).symm).trans (by abel)
  exact hcast ▸ hk (i - k0).val

private lemma exists_eigenvector {n : ℕ} [NeZero n] (hn : 3 ≤ n) (a b : Fin n → ℝ) (lam : ℂ)
    (hspec : lam ∈ spectrum ℂ ((OMA.S_mo_334154.cycMat n a b).map (algebraMap ℝ ℂ))) :
    ∃ u : Fin n → ℂ, u ≠ 0 ∧ ∀ j : Fin n,
      (a j : ℂ) * u (j - 1) + (b j : ℂ) * u (j + 1) = lam * u j := by
  set M : Matrix (Fin n) (Fin n) ℂ := (OMA.S_mo_334154.cycMat n a b).map (algebraMap ℝ ℂ)
  have hdetT : (algebraMap ℂ (Matrix (Fin n) (Fin n) ℂ) lam - M)ᵀ.det = 0 := by
    rw [Matrix.det_transpose]
    by_contra hne
    exact hspec ((Matrix.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hne))
  obtain ⟨u, hu0, humul⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdetT
  refine ⟨u, hu0, fun j => ?_⟩
  have hj := congrFun humul j
  simp only [Pi.zero_apply, Matrix.transpose_sub, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.algebraMap_eq_diagonal, Matrix.diagonal_transpose, Matrix.mulVec_diagonal,
    Pi.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply] at hj
  have hMu : (Mᵀ.mulVec u) j = lam * u j := (sub_eq_zero.1 hj).symm
  rw [← hMu, Matrix.mulVec, dotProduct]
  have h1 : ∀ i : Fin n, j.val = (i.val + 1) % n ↔ i = j - 1 := fun i => by
    rw [← val_add_one hn i, ← Fin.ext_iff]
    exact ⟨fun h => by rw [h, add_sub_cancel_right], fun h => by rw [h, sub_add_cancel]⟩
  have h2 : ∀ i : Fin n, i.val = (j.val + 1) % n ↔ i = j + 1 := fun i => by
    rw [← val_add_one hn j, ← Fin.ext_iff]
  have hM : ∀ i : Fin n, Mᵀ j i * u i =
      (if i = j - 1 then (a j : ℂ) * u i else 0) + (if i = j + 1 then (b j : ℂ) * u i else 0) := by
    intro i
    simp only [M, Matrix.transpose_apply, Matrix.map_apply, OMA.S_mo_334154.cycMat, h1 i, h2 i]
    by_cases hp : i = j - 1
    · simp [hp, sub_one_ne_add_one hn j]
    · by_cases hnx : i = j + 1 <;> simp [hp, hnx, (sub_one_ne_add_one hn j).symm]
  simp_rw [hM]
  rw [Finset.sum_add_distrib]
  simp

private lemma norm_le_one_and_strict {n : ℕ} [NeZero n] (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1)
    (lam : ℂ) (u : Fin n → ℂ) (hu0 : u ≠ 0)
    (hu : ∀ j : Fin n, (a j : ℂ) * u (j - 1) + (b j : ℂ) * u (j + 1) = lam * u j) :
    lam.re ^ 2 + lam.im ^ 2 ≤ 1 ∧ (lam.im ≠ 0 → lam.re ^ 2 + lam.im ^ 2 < 1) := by
  obtain ⟨i0, _, hi0max⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin n))
    (fun i => ‖u i‖) ⟨0, Finset.mem_univ _⟩
  have hi0pos : 0 < ‖u i0‖ := by
    by_contra hle
    exact hu0 (funext fun j => norm_eq_zero.1 <| le_antisymm
      ((hi0max j (mem_univ _)).trans (not_lt.1 hle)) (norm_nonneg _))
  have hbound : ∀ i : Fin n, ‖lam * u i‖ ≤
      a i * ‖u (i - 1)‖ + b i * ‖u (i + 1)‖ := fun i => by
    calc ‖lam * u i‖ = ‖(a i : ℂ) * u (i - 1) + (b i : ℂ) * u (i + 1)‖ := by rw [hu i]
      _ ≤ ‖(a i : ℂ) * u (i - 1)‖ + ‖(b i : ℂ) * u (i + 1)‖ := norm_add_le _ _
      _ = a i * ‖u (i - 1)‖ + b i * ‖u (i + 1)‖ := by
          simp [Complex.norm_real, Real.norm_of_nonneg (hab i).1.le,
            Real.norm_of_nonneg (hab i).2.1.le]
  have hle1 : ‖lam‖ ≤ 1 := by
    have h1 := hbound i0
    rw [norm_mul] at h1
    have h2 : a i0 * ‖u (i0 - 1)‖ + b i0 * ‖u (i0 + 1)‖ ≤ ‖u i0‖ := by
      have hp := hi0max (i0 - 1) (mem_univ _)
      have hq := hi0max (i0 + 1) (mem_univ _)
      nlinarith [(hab i0).1, (hab i0).2.1, (hab i0).2.2]
    nlinarith
  have hsqle : lam.re ^ 2 + lam.im ^ 2 ≤ 1 := by
    rw [show lam.re ^ 2 + lam.im ^ 2 = ‖lam‖ ^ 2 by rw [Complex.sq_norm, Complex.normSq_apply]; ring]
    nlinarith [norm_nonneg lam]
  refine ⟨hsqle, fun him => ?_⟩
  by_contra hnotlt
  have hnormeq : ‖lam‖ = 1 := by
    have : ‖lam‖ ^ 2 = 1 := by rw [Complex.sq_norm, Complex.normSq_apply]; nlinarith
    nlinarith [norm_nonneg lam]
  have hmax_step : ∀ i : Fin n, ‖u i‖ = ‖u i0‖ →
      ‖u (i + 1)‖ = ‖u i0‖ ∧ u (i - 1) = lam * u i ∧ u (i + 1) = lam * u i := by
    intro i hi
    have hha := (hab i).1; have hhb := (hab i).2.1; have hsum := (hab i).2.2
    have htri : ‖u i0‖ ≤ a i * ‖u (i - 1)‖ + b i * ‖u (i + 1)‖ := by
      simpa [norm_mul, hnormeq, hi] using hbound i
    have hp_le := hi0max (i - 1) (mem_univ _)
    have hn_le := hi0max (i + 1) (mem_univ _)
    have hp_eq : ‖u (i - 1)‖ = ‖u i0‖ := by nlinarith
    have hn_eq : ‖u (i + 1)‖ = ‖u i0‖ := by nlinarith
    have hid : a i * b i * ‖u (i - 1) - u (i + 1)‖ ^ 2 =
        (a i + b i) * (a i * ‖u (i - 1)‖ ^ 2 + b i * ‖u (i + 1)‖ ^ 2) -
          ‖(a i : ℂ) * u (i - 1) + (b i : ℂ) * u (i + 1)‖ ^ 2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
        Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [hsum, one_mul, hp_eq, hn_eq, hu i, norm_mul, hnormeq, hi, one_mul] at hid
    have hzero : ‖u (i - 1) - u (i + 1)‖ ^ 2 = 0 := by nlinarith [mul_pos hha hhb]
    have heq_pn : u (i - 1) = u (i + 1) := sub_eq_zero.1 (norm_eq_zero.1 (sq_eq_zero_iff.1 hzero))
    have hnx_eq : u (i + 1) = lam * u i := by
      have hui := hu i
      rw [heq_pn, ← add_mul] at hui
      have habC : (a i : ℂ) + (b i : ℂ) = 1 := by exact_mod_cast hsum
      simpa [habC] using hui
    exact ⟨hn_eq, heq_pn.trans hnx_eq, hnx_eq⟩
  obtain ⟨hjn, _, hju⟩ := hmax_step i0 rfl
  obtain ⟨_, hprevj, _⟩ := hmax_step (i0 + 1) hjn
  rw [add_sub_cancel_right, hju] at hprevj
  have hlam2 : lam ^ 2 = 1 := mul_right_cancel₀ (norm_pos_iff.1 hi0pos) <| by
    calc lam ^ 2 * u i0 = lam * (lam * u i0) := by ring
      _ = 1 * u i0 := by rw [← hprevj, one_mul]
  rcases mul_eq_zero.1 (show (lam - 1) * (lam + 1) = 0 by linear_combination hlam2) with h1 | h2
  · exact him (by simp [sub_eq_zero.1 h1])
  · exact him (by simp [eq_neg_of_add_eq_zero_left h2])

private lemma key_rpow_ineq {s x tp r : ℝ}
    (hs : 0 < s) (hsx : s ^ 2 + x ^ 2 = 1) (htp0 : 0 < tp) (htp1 : tp < 1) (hr : 0 < r) :
    let r0 := (1 + tp) / (1 - tp)
    let g := 1 + 2 * (tp ^ 2 / (s ^ 2 * (1 - tp ^ 2)))
    s ^ 2 * (r0 * r ^ g - r) ^ 2 + tp ^ 2 * x ^ 2 * (r0 * r ^ g + r) ^ 2
      ≤ tp ^ 2 * (1 + r0 * r ^ (g + 1)) ^ 2 := by
  intro r0 g
  set k : ℝ := tp ^ 2 / (s ^ 2 * (1 - tp ^ 2))
  have h1mtp : 0 < 1 - tp := by linarith
  have h1ptp : 0 < 1 + tp := by linarith
  have h1mtp2 : 0 < 1 - tp ^ 2 := by nlinarith
  have hr0 : 0 < r0 := div_pos h1ptp h1mtp
  have hk : 0 < k := div_pos (sq_pos_of_pos htp0) (mul_pos (sq_pos_of_pos hs) h1mtp2)
  have hk1 : 0 < k + 1 := by linarith
  set A : ℝ := r0 * r ^ g
  set B : ℝ := r
  have hA : 0 < A := mul_pos hr0 (Real.rpow_pos_of_pos hr g)
  have hAB : 0 < A * B := mul_pos hA hr
  have hAB_eq : r0 * r ^ (g + 1) = A * B := by
    dsimp [A, B]; rw [Real.rpow_add hr, Real.rpow_one]; ring
  rw [hAB_eq]
  have hw1 : 0 ≤ k / (k + 1) := div_nonneg hk.le hk1.le
  have hw2 : 0 ≤ 1 / (k + 1) := div_nonneg zero_le_one hk1.le
  have hwsum : k / (k + 1) + 1 / (k + 1) = 1 := by field_simp
  have hpow_pos : (A * B) ^ (k / (k + 1)) * r0 ^ (1 / (k + 1)) = A / B := by
    have hAB_pow : A * B = r0 * r ^ (2 * k + 2) := by
      rw [← hAB_eq, show g + 1 = 2 * k + 2 by dsimp [g]; ring]
    have hAdivB : A / B = r0 * r ^ (2 * k) := by
      have : A = r0 * (r * r ^ (2 * k)) := by dsimp [A, g]; rw [Real.rpow_add hr, Real.rpow_one]
      dsimp [B]; rw [this, mul_div_assoc, mul_div_cancel_left₀ _ hr.ne']
    rw [hAB_pow, hAdivB, Real.mul_rpow hr0.le (Real.rpow_pos_of_pos hr _).le, ← Real.rpow_mul hr.le,
      show (2 * k + 2) * (k / (k + 1)) = 2 * k by field_simp]
    calc r0 ^ (k / (k + 1)) * r ^ (2 * k) * r0 ^ (1 / (k + 1))
        = (r0 ^ (k / (k + 1)) * r0 ^ (1 / (k + 1))) * r ^ (2 * k) := by ring
      _ = r0 * r ^ (2 * k) := by rw [← Real.rpow_add hr0, hwsum, Real.rpow_one]
  have ham1 : A / B ≤ k / (k + 1) * (A * B) + 1 / (k + 1) * r0 := by
    rw [← hpow_pos]; exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 hAB.le hr0.le hwsum
  have ham2 : B / A ≤ k / (k + 1) * (A * B)⁻¹ + 1 / (k + 1) * r0⁻¹ := by
    rw [← show (A * B)⁻¹ ^ (k / (k + 1)) * r0⁻¹ ^ (1 / (k + 1)) = B / A by
      rw [Real.inv_rpow hAB.le, Real.inv_rpow hr0.le, ← mul_inv, hpow_pos, inv_div]]
    exact Real.geom_mean_le_arith_mean2_weighted hw1 hw2 (inv_nonneg.2 hAB.le) (inv_nonneg.2 hr0.le) hwsum
  have hsum_am : 0 ≤ k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) - (k + 1) * (A / B + B / A) := by
    have := mul_le_mul_of_nonneg_left (add_le_add ham1 ham2) hk1.le
    have hsimp : (k + 1) * (k / (k + 1) * (A * B + (A * B)⁻¹) + 1 / (k + 1) * (r0 + r0⁻¹)) =
        k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) := by field_simp
    linarith
  have hident : tp ^ 2 * (1 + A * B) ^ 2 - (s ^ 2 * (A - B) ^ 2 + tp ^ 2 * x ^ 2 * (A + B) ^ 2) =
      s ^ 2 * (1 - tp ^ 2) * (A * B) *
        (k * (A * B + (A * B)⁻¹) + (r0 + r0⁻¹) - (k + 1) * (A / B + B / A)) := by
    rw [show x ^ 2 = 1 - s ^ 2 by linarith]
    dsimp [r0, k]; field_simp [hs.ne', h1mtp.ne', h1ptp.ne', h1mtp2.ne', hA.ne', hr.ne']; ring
  linarith [mul_nonneg (mul_pos (mul_pos (sq_pos_of_pos hs) h1mtp2) hAB).le hsum_am]

private lemma pointwise_ND_bound {s x tp : ℝ} {z1 z2 : ℂ}
    (hs : 0 < s) (hsx : s ^ 2 + x ^ 2 = 1) (htp0 : 0 < tp) (htp1 : tp < 1)
    (hz1 : z1 ≠ 0) (hz2 : z2 ≠ 0)
    (hDpos : 0 < s * (-(star z1 * z2).im) + tp * x * (star z1 * z2).re - tp * ‖z2‖ ^ 2) :
    let r0 := (1 + tp) / (1 - tp)
    let g := 1 + 2 * (tp ^ 2 / (s ^ 2 * (1 - tp ^ 2)))
    r0 * (‖z2‖ / ‖z1‖) ^ (g - 1) ≤
      (tp * ‖z1‖ ^ 2 + s * (-(star z1 * z2).im) - tp * x * (star z1 * z2).re) /
      (s * (-(star z1 * z2).im) + tp * x * (star z1 * z2).re - tp * ‖z2‖ ^ 2) := by
  intro r0 g
  have hu1 : 0 < ‖z1‖ := norm_pos_iff.2 hz1
  have hu2 : 0 < ‖z2‖ := norm_pos_iff.2 hz2
  set r : ℝ := ‖z2‖ / ‖z1‖
  have hr : 0 < r := div_pos hu2 hu1
  set pv : ℝ := (star z1 * z2).re
  set qv : ℝ := -(star z1 * z2).im
  set X : ℝ := qv / (‖z1‖ * ‖z2‖)
  set Y : ℝ := pv / (‖z1‖ * ‖z2‖)
  have hXY : X ^ 2 + Y ^ 2 = 1 := by
    dsimp [X, Y]; rw [div_pow, div_pow, ← add_div, div_eq_one_iff_eq (pow_ne_zero 2 (mul_pos hu1 hu2).ne')]
    have hmul_sq : (‖z1‖ * ‖z2‖) ^ 2 = ‖z1‖ ^ 2 * ‖z2‖ ^ 2 := by ring
    rw [hmul_sq]
    simp only [pv, qv, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.mul_re, Complex.mul_im]
    ring
  set U : ℝ := s * (r0 * r ^ g - r)
  set V : ℝ := tp * x * (r0 * r ^ g + r)
  set W : ℝ := tp * (1 + r0 * r ^ (g + 1))
  have hcs : (U * X + V * Y) ^ 2 ≤ U ^ 2 + V ^ 2 := by
    have : (U * X + V * Y) ^ 2 + (U * Y - V * X) ^ 2 = (U ^ 2 + V ^ 2) * (X ^ 2 + Y ^ 2) := by ring
    rw [hXY, mul_one] at this; nlinarith [sq_nonneg (U * Y - V * X)]
  have hkey := key_rpow_ineq hs hsx htp0 htp1 hr
  have hWpos : 0 < W := mul_pos htp0 (by positivity [Real.rpow_pos_of_pos hr (g + 1), div_pos (by linarith : 0 < 1 + tp) (by linarith : 0 < 1 - tp)])
  have hlin : U * X + V * Y ≤ W := by
    have : U ^ 2 + V ^ 2 ≤ W ^ 2 := by simpa [U, V, W, mul_pow] using hkey
    nlinarith [hcs.trans this]
  have hlin' : r0 * r ^ g * (s * X + tp * x * Y - tp * r) ≤ tp + r * (s * X - tp * x * Y) := by
    have hpow1 : r ^ (g + 1) = r ^ g * r := by rw [Real.rpow_add hr, Real.rpow_one]
    have : s * (r0 * r ^ g - r) * X + tp * x * (r0 * r ^ g + r) * Y ≤ tp * (1 + r0 * (r ^ g * r)) := by
      simpa [U, V, W, hpow1] using hlin
    linarith
  have hscaled : r0 * r ^ g * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) ≤
      r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) := by
    have hD_rel : s * qv + tp * x * pv - tp * ‖z2‖ ^ 2 = (‖z1‖ * ‖z2‖) * (s * X + tp * x * Y - tp * r) := by
      dsimp [X, Y, r]; field_simp [hu1.ne', hu2.ne']
    have hN_rel : r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) = (‖z1‖ * ‖z2‖) * (tp + r * (s * X - tp * x * Y)) := by
      dsimp [X, Y, r]; field_simp [hu1.ne', hu2.ne']; ring
    rw [hD_rel, hN_rel]
    have := mul_le_mul_of_nonneg_left hlin' (mul_pos hu1 hu2).le
    linarith
  have hpow_g : r ^ g = r * r ^ (g - 1) := by
    conv_lhs => rw [show g = 1 + (g - 1) by ring, Real.rpow_add hr, Real.rpow_one]
  refine (le_div_iff₀ hDpos).2 (le_of_mul_le_mul_left ?_ hr)
  calc r * (r0 * r ^ (g - 1) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2))
      = r0 * (r * r ^ (g - 1)) * (s * qv + tp * x * pv - tp * ‖z2‖ ^ 2) := by ring
    _ ≤ r * (tp * ‖z1‖ ^ 2 + s * qv - tp * x * pv) := by rwa [← hpow_g]

private lemma pos_of_cycle_step {n : ℕ} [NeZero n] {a b D N : Fin n → ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (hprod : ∏ i, b i ≤ ∏ i, a i)
    (hrec : ∀ i, a i * D (i - 1) = b i * N i) (hDN : ∀ i, D i ≤ N i)
    (hstrict : ∃ i0, D i0 < N i0) : ∀ i, 0 < D i := by
  by_contra hnot
  obtain ⟨k0, hk0⟩ := not_forall.1 hnot
  have hD_nonpos : ∀ i, D i ≤ 0 := cycle_forall_of_step k0 (not_lt.1 hk0) fun j hj => by
    have hj' : D (j + 1 - 1) ≤ 0 := by rwa [add_sub_cancel_right]
    have h1 : b (j + 1) * N (j + 1) ≤ 0 :=
      (hrec (j + 1)).symm.trans_le (mul_nonpos_of_nonneg_of_nonpos (ha _).le hj')
    exact (hDN _).trans (nonpos_of_mul_nonpos_right h1 (hb _))
  obtain ⟨i0, hi0⟩ := hstrict
  let S : Fin n → ℝ := fun i => -D i
  have hS_step : ∀ i, a i * S (i - 1) ≤ b i * S i := fun i => by
    have h1 := mul_le_mul_of_nonneg_left (hDN i) (hb i).le
    dsimp [S]; linarith [hrec i]
  have hS0 : 0 < S i0 := by
    have h1 : b i0 * N i0 ≤ 0 := by
      rw [← hrec i0]; exact mul_nonpos_of_nonneg_of_nonpos (ha i0).le (hD_nonpos _)
    have hNi0 : N i0 ≤ 0 := nonpos_of_mul_nonpos_right h1 (hb i0)
    dsimp [S]; linarith
  have hS_pos : ∀ i, 0 < S i := cycle_forall_of_step i0 hS0 fun j hj => by
    have hst := hS_step (j + 1)
    rw [add_sub_cancel_right] at hst
    exact pos_of_mul_pos_right (lt_of_lt_of_le (mul_pos (ha (j + 1)) hj) hst) (hb _).le
  have hprod_lt : ∏ i, (a i * S (i - 1)) < ∏ i, (b i * S i) :=
    Finset.prod_lt_prod (fun i _ => mul_pos (ha i) (hS_pos _)) (fun i _ => hS_step i)
      ⟨i0, mem_univ _, by
        have h1 := mul_lt_mul_of_pos_left hi0 (hb i0)
        dsimp [S]; linarith [hrec i0]⟩
  have hSprod : ∏ i : Fin n, S (i - 1) = ∏ i : Fin n, S i :=
    Fintype.prod_equiv (Equiv.subRight (1 : Fin n)) (fun i => S (i - 1)) S fun _ => rfl
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, hSprod] at hprod_lt
  exact absurd hprod (not_le.2 (lt_of_mul_lt_mul_right hprod_lt (Finset.prod_pos fun i _ => hS_pos i).le))

private lemma core_prod_bound {n : ℕ} [NeZero n] (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1)
    (hprod : ∏ i, b i ≤ ∏ i, a i) (x y : ℝ) (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 < 1)
    (u : Fin n → ℂ) (hu0 : u ≠ 0)
    (hu : ∀ j : Fin n, (a j : ℂ) * u (j - 1) + (b j : ℂ) * u (j + 1) = (⟨x, y⟩ : ℂ) * u j) :
    ((Real.sqrt (1 - x ^ 2) + y) / (Real.sqrt (1 - x ^ 2) - y)) ^ n ≤
      (∏ i, a i) / (∏ i, b i) := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 h1mx2
  have hsx : s ^ 2 + x ^ 2 = 1 := by rw [Real.sq_sqrt h1mx2.le]; ring
  set tp : ℝ := y / s
  have htp0 : 0 < tp := div_pos hy hs
  have htp1 : tp < 1 := (div_lt_one hs).2 (by nlinarith [Real.sq_sqrt h1mx2.le])
  have hy_eq : y = tp * s := by dsimp [tp]; field_simp
  set r0 : ℝ := (1 + tp) / (1 - tp)
  have hr0_eq : (s + y) / (s - y) = r0 := by
    rw [hy_eq]; dsimp [r0]
    have : 1 - tp ≠ 0 := by linarith
    field_simp
  rw [hr0_eq]
  set g : ℝ := 1 + 2 * (tp ^ 2 / (s ^ 2 * (1 - tp ^ 2)))
  let pv : Fin n → ℝ := fun i => (star (u i) * u (i + 1)).re
  let qv : Fin n → ℝ := fun i => -(star (u i) * u (i + 1)).im
  let D : Fin n → ℝ := fun i => s * qv i + tp * x * pv i - tp * ‖u (i + 1)‖ ^ 2
  let N : Fin n → ℝ := fun i => tp * ‖u i‖ ^ 2 + s * qv i - tp * x * pv i
  have hrec : ∀ i : Fin n, a i * D (i - 1) = b i * N i := fun i => by
    have hre := congrArg Complex.re (hu i)
    have him := congrArg Complex.im (hu i)
    have hsum1 := (hab i).2.2
    simp only [D, N, pv, qv, sub_add_cancel, Complex.sq_norm, Complex.normSq_apply,
      Complex.star_def, Complex.conj_re, Complex.conj_im,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im] at hre him ⊢
    have hR : a i * ((u (i - 1)).re * (u i).re + (u (i - 1)).im * (u i).im) +
        b i * ((u i).re * (u (i + 1)).re + (u i).im * (u (i + 1)).im) =
        x * ((u i).re * (u i).re + (u i).im * (u i).im) := by
      linear_combination (u i).re * hre + (u i).im * him
    have hI : a i * ((u (i - 1)).im * (u i).re - (u (i - 1)).re * (u i).im) -
        b i * ((u i).im * (u (i + 1)).re - (u i).re * (u (i + 1)).im) =
        tp * s * ((u i).re * (u i).re + (u i).im * (u i).im) := by
      linear_combination (u i).re * him - (u i).im * hre +
        ((u i).re * (u i).re + (u i).im * (u i).im) * hy_eq
    linear_combination s * hI + tp * x * hR +
      tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsx -
      tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsum1
  have hgap : ∀ i : Fin n, N i - D i = tp * (‖u (i + 1) - (x : ℂ) * u i‖ ^ 2 + s ^ 2 * ‖u i‖ ^ 2) := fun i => by
    simp only [D, N, pv, qv, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
      Complex.conj_re, Complex.conj_im, Complex.sub_re, Complex.sub_im,
      Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    linear_combination -tp * ((u i).re * (u i).re + (u i).im * (u i).im) * hsx
  have hD_pos : ∀ i : Fin n, 0 < D i := by
    obtain ⟨i0, hi0ne⟩ : ∃ i0, u i0 ≠ 0 := not_forall.1 fun hall => hu0 (funext hall)
    have hgap0 : D i0 < N i0 := sub_pos.1 <| by
      rw [hgap i0]
      exact mul_pos htp0 (add_pos_of_nonneg_of_pos (sq_nonneg _)
        (mul_pos (sq_pos_of_pos hs) (sq_pos_of_pos (norm_pos_iff.2 hi0ne))))
    exact pos_of_cycle_step (fun i => (hab i).1) (fun i => (hab i).2.1) hprod hrec
      (fun i => by linarith [show 0 ≤ N i - D i by rw [hgap i]; positivity]) ⟨i0, hgap0⟩
  have hu_ne : ∀ i : Fin n, u i ≠ 0 := fun i hzi => by
    have hDi : D i ≤ 0 := by simp [D, pv, qv, hzi]; nlinarith [sq_nonneg ‖u (i + 1)‖]
    linarith [hD_pos i]
  let r : Fin n → ℝ := fun i => ‖u (i + 1)‖ / ‖u i‖
  have hprod_ge : ∏ i : Fin n, (r0 * (r i) ^ (g - 1)) ≤ ∏ i : Fin n, (N i / D i) :=
    Finset.prod_le_prod
      (fun i _ => mul_nonneg (div_pos (by linarith) (by linarith)).le (Real.rpow_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _)) _))
      (fun i _ => pointwise_ND_bound hs hsx htp0 htp1 (hu_ne i) (hu_ne (i + 1)) (hD_pos i))
  have hprod_r : ∏ i : Fin n, r i = 1 := by
    have hnum : ∏ i : Fin n, ‖u (i + 1)‖ = ∏ i : Fin n, ‖u i‖ :=
      Fintype.prod_equiv (Equiv.addRight (1 : Fin n)) (fun i => ‖u (i + 1)‖) (fun i => ‖u i‖) fun _ => rfl
    dsimp [r]; rw [Finset.prod_div_distrib, hnum,
      div_self (Finset.prod_pos fun i _ => norm_pos_iff.2 (hu_ne i)).ne']
  have hLHS : ∏ i : Fin n, (r0 * (r i) ^ (g - 1)) = r0 ^ n := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      Real.finsetProd_rpow Finset.univ r (fun i _ => div_nonneg (norm_nonneg _) (norm_nonneg _)) (g - 1),
      hprod_r, Real.one_rpow, mul_one]
  have hRHS : ∏ i : Fin n, (N i / D i) = (∏ i, a i) / (∏ i, b i) := by
    have hstep : ∀ i : Fin n, a i / b i = N i / D (i - 1) := fun i => by
      rw [div_eq_div_iff (hab i).2.1.ne' (hD_pos _).ne', mul_comm (N i)]; exact hrec i
    have hDprev : ∏ i : Fin n, D (i - 1) = ∏ i : Fin n, D i :=
      Fintype.prod_equiv (Equiv.subRight (1 : Fin n)) (fun i => D (i - 1)) D fun _ => rfl
    rw [Finset.prod_div_distrib, ← hDprev, ← Finset.prod_div_distrib,
      Finset.prod_congr rfl (fun i _ => (hstep i).symm), Finset.prod_div_distrib]
  rwa [hLHS, hRHS] at hprod_ge

private lemma tanh_from_prod {n : ℕ} (a b : Fin n → ℝ)
    (hab : ∀ i, 0 < a i ∧ 0 < b i ∧ a i + b i = 1) (hn : 3 ≤ n) (x y : ℝ) (hy : 0 < y) (hxy : x ^ 2 + y ^ 2 < 1)
    (hbound : ((Real.sqrt (1 - x ^ 2) + y) / (Real.sqrt (1 - x ^ 2) - y)) ^ n ≤ (∏ i, a i) / (∏ i, b i)) :
    x ^ 2 * (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 + y ^ 2 ≤
      (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 := by
  have h1mx2 : 0 < 1 - x ^ 2 := by nlinarith
  set s : ℝ := Real.sqrt (1 - x ^ 2)
  have hs : 0 < s := Real.sqrt_pos.2 h1mx2
  have hs2 : s ^ 2 = 1 - x ^ 2 := Real.sq_sqrt h1mx2.le
  set tp : ℝ := y / s
  have htp1 : tp < 1 := (div_lt_one hs).2 (by nlinarith)
  have hPa : 0 < ∏ i, a i := Finset.prod_pos fun i _ => (hab i).1
  have hPb : 0 < ∏ i, b i := Finset.prod_pos fun i _ => (hab i).2.1
  have hnR : (0 : ℝ) < n := by positivity
  set p := OMA.S_mo_334154.pPar n a b
  have hexp2p : Real.exp (2 * p) = ((∏ i, a i) / (∏ i, b i)) ^ ((1 : ℝ) / n) := by
    rw [show 2 * p = Real.log ((∏ i, a i) ^ ((1 : ℝ) / n) / (∏ i, b i) ^ ((1 : ℝ) / n)) by
      dsimp [p, OMA.S_mo_334154.pPar]; ring,
      Real.exp_log (div_pos (Real.rpow_pos_of_pos hPa _) (Real.rpow_pos_of_pos hPb _)),
      Real.div_rpow hPa.le hPb.le]
  have hr0_eq : (s + y) / (s - y) = (1 + tp) / (1 - tp) := by
    rw [show y = tp * s by dsimp [tp]; field_simp]
    have : 1 - tp ≠ 0 := by linarith
    field_simp
  rw [hr0_eq] at hbound
  have hr0pos : 0 < (1 + tp) / (1 - tp) := div_pos (by linarith [div_pos hy hs]) (by linarith)
  have hexp_ge : (1 + tp) / (1 - tp) ≤ Real.exp (2 * p) := by
    rw [hexp2p]
    have h1 := Real.rpow_le_rpow (pow_nonneg hr0pos.le n) hbound (by positivity : (0 : ℝ) ≤ 1 / n)
    rwa [← Real.rpow_natCast, ← Real.rpow_mul hr0pos.le,
      show (n : ℝ) * (1 / n) = 1 by field_simp [hnR.ne'], Real.rpow_one] at h1
  have htanh_ge : tp ≤ Real.tanh p := by
    have hep := Real.exp_pos p
    have h2p : Real.exp (2 * p) = Real.exp p ^ 2 := by rw [two_mul, Real.exp_add, sq]
    have h1 := (div_le_iff₀ (show 0 < 1 - tp by linarith)).1 hexp_ge
    rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq,
      div_div_div_cancel_right₀ two_ne_zero, le_div_iff₀ (by positivity)]
    rw [Real.exp_neg]; field_simp [hep.ne']
    rw [← h2p]; linarith
  have hsq : y ^ 2 / (1 - x ^ 2) ≤ (Real.tanh p) ^ 2 := by
    rw [show y ^ 2 / (1 - x ^ 2) = tp ^ 2 by dsimp [tp]; rw [div_pow, hs2]]
    nlinarith [div_pos hy hs]
  linarith [(div_le_iff₀ h1mx2).1 hsq]

end OMA.P_mo_334154

theorem OMA.solution : type_of% @OMA.S_mo_334154.main := by
  intro n hn a b hab lam hspec
  have : NeZero n := ⟨by omega⟩
  obtain ⟨u, hu0, hu⟩ := OMA.P_mo_334154.exists_eigenvector hn a b lam hspec
  obtain ⟨hnorm_le, hnorm_strict⟩ := OMA.P_mo_334154.norm_le_one_and_strict a b hab lam u hu0 hu
  by_cases him0 : lam.im = 0
  · rw [him0]; nlinarith [sq_nonneg (Real.tanh (OMA.S_mo_334154.pPar n a b))]
  · have hpos_im : ∀ (x y : ℝ) (v : Fin n → ℂ), 0 < y → x ^ 2 + y ^ 2 < 1 → v ≠ 0 →
        (∀ j : Fin n, (a j : ℂ) * v (j - 1) + (b j : ℂ) * v (j + 1) = (⟨x, y⟩ : ℂ) * v j) →
        x ^ 2 * (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 + y ^ 2 ≤
          (Real.tanh (OMA.S_mo_334154.pPar n a b)) ^ 2 := by
      intro x y v hy hxy hv0 hv
      by_cases hprod : ∏ i, b i ≤ ∏ i, a i
      · exact OMA.P_mo_334154.tanh_from_prod a b hab hn x y hy hxy
          (OMA.P_mo_334154.core_prod_bound a b hab hprod x y hy hxy v hv0 hv)
      · let a' : Fin n → ℝ := fun i => b (-i)
        let b' : Fin n → ℝ := fun i => a (-i)
        have hpa' : ∏ i, a' i = ∏ i, b i := Equiv.prod_comp (Equiv.neg (Fin n)) b
        have hpb' : ∏ i, b' i = ∏ i, a i := Equiv.prod_comp (Equiv.neg (Fin n)) a
        have hab' : ∀ i, 0 < a' i ∧ 0 < b' i ∧ a' i + b' i = 1 := fun i =>
          ⟨(hab _).2.1, (hab _).1, by linarith [(hab (-i)).2.2]⟩
        have hv' : ∀ j : Fin n, (a' j : ℂ) * v (-(j - 1)) + (b' j : ℂ) * v (-(j + 1)) = (⟨x, y⟩ : ℂ) * v (-j) := fun j => by
          simpa [a', b', neg_sub, neg_add, sub_eq_add_neg, add_comm] using hv (-j)
        have hres := OMA.P_mo_334154.tanh_from_prod a' b' hab' hn x y hy hxy
          (OMA.P_mo_334154.core_prod_bound a' b' hab' (by rw [hpa', hpb']; linarith) x y hy hxy
            (fun i => v (-i)) (fun h => hv0 (funext fun j => by simpa using congrFun h (-j))) hv')
        have hp_neg : OMA.S_mo_334154.pPar n a' b' = -OMA.S_mo_334154.pPar n a b := by
          dsimp [OMA.S_mo_334154.pPar]; rw [hpa', hpb', ← inv_div ((∏ i, a i) ^ ((1 : ℝ) / n)), Real.log_inv]; ring
        simpa [hp_neg, Real.tanh_neg] using hres
    rcases lt_or_gt_of_ne him0 with hneg | hpos
    · have hconj : ∀ j : Fin n, (a j : ℂ) * star (u (j - 1)) + (b j : ℂ) * star (u (j + 1)) =
          (⟨lam.re, -lam.im⟩ : ℂ) * star (u j) := fun j => by
        simpa [Complex.star_def, show (starRingEnd ℂ) lam = ⟨lam.re, -lam.im⟩ by apply Complex.ext <;> simp] using congrArg star (hu j)
      simpa using hpos_im lam.re (-lam.im) (fun i => star (u i)) (by linarith) (by nlinarith [hnorm_strict him0])
        (fun h => hu0 (funext fun j => by simpa using congrArg star (congrFun h j))) hconj
    · exact hpos_im lam.re lam.im u hpos (hnorm_strict him0) hu0 (by simpa [Complex.eta] using hu)

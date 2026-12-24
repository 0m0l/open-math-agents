import OMAStatements.S_mo_259375

open scoped Matrix BigOperators
open OMA.S_mo_259375

noncomputable section

private theorem radius_pos (x : ℝ) : 0 < radius x :=
  Real.sqrt_pos.2 (by positivity)

private theorem radius_sq (x : ℝ) : radius x ^ 2 = 1 + x ^ 2 :=
  Real.sq_sqrt (by positivity)

private theorem radius_one_le (x : ℝ) : 1 ≤ radius x := by
  by_contra! h
  have hp := radius_pos x
  have ht := mul_pos (sub_pos.mpr h) (show 0 < 1 + radius x by positivity)
  nlinarith [radius_sq x, sq_nonneg x]

private theorem abs_le_radius (x : ℝ) : |x| ≤ radius x := by
  by_contra! h
  have hp := radius_pos x
  have ht := mul_pos (sub_pos.mpr h) (show 0 < |x| + radius x by positivity)
  nlinarith [radius_sq x, sq_abs x]

private theorem continuous_radius : Continuous radius := by
  unfold radius
  fun_prop

private noncomputable def tilt (x : ℝ) : ℝ := x / radius x

private theorem tilt_mono : StrictMono tilt := by
  intro a b hab
  have h := Real.sin_arctan_strictMono hab
  dsimp only at h
  rwa [Real.sin_arctan, Real.sin_arctan] at h

private theorem continuous_tilt : Continuous tilt :=
  continuous_id.div continuous_radius (fun x => (radius_pos x).ne')

private noncomputable def centerSum {n : ℕ} (t : Fin n → ℝ) (s c : ℝ) : ℝ :=
  ∑ i, tilt (s * t i + c)

private theorem sum_strict {n : ℕ} (i : Fin n) {a b : Fin n → ℝ} (h : ∀ j, a j < b j) :
    (∑ j, a j) < ∑ j, b j :=
  Finset.sum_lt_sum (fun j _ => (h j).le) ⟨i, Finset.mem_univ _, h i⟩

private theorem centerSum_mono {n : ℕ} (i : Fin n) (t : Fin n → ℝ) (s : ℝ) :
    StrictMono (centerSum t s) := by
  intro a b hab
  exact sum_strict i (fun j => tilt_mono (by linarith))

private theorem center_exists {n : ℕ} (t : Fin n → ℝ) (M : ℝ)
    (hM : 0 ≤ M) (hbound : ∀ i, |t i| ≤ M) (s : ℝ) :
    ∃ c, centerSum t s c = 0 := by
  let B := |s| * M
  have hB : 0 ≤ B := mul_nonneg (abs_nonneg s) hM
  have hprod (i : Fin n) : |s * t i| ≤ B := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hbound i) (abs_nonneg s)
  have hcont : Continuous (centerSum t s) := by
    unfold centerSum
    exact continuous_finsetSum _ (fun i _ =>
      continuous_tilt.comp (continuous_const.add continuous_id))
  have hlo : centerSum t s (-B) ≤ 0 := by
    unfold centerSum tilt
    apply Finset.sum_nonpos
    intro i _
    have hi := (le_abs_self (s * t i)).trans (hprod i)
    exact div_nonpos_of_nonpos_of_nonneg (by linarith) (radius_pos _).le
  have hhi : 0 ≤ centerSum t s B := by
    unfold centerSum tilt
    apply Finset.sum_nonneg
    intro i _
    have hi := (neg_le_neg (hprod i)).trans (neg_abs_le (s * t i))
    exact div_nonneg (by linarith) (radius_pos _).le
  obtain ⟨c, _, hc⟩ := intermediate_value_Icc (show -B ≤ B by linarith)
    hcont.continuousOn (show (0 : ℝ) ∈ Set.Icc _ _ from ⟨hlo, hhi⟩)
  exact ⟨c, hc⟩

private theorem center_continuous {n : ℕ} (i : Fin n) (t : Fin n → ℝ) (M : NNReal)
    (hbound : ∀ j, |t j| ≤ (M : ℝ)) {center : ℝ → ℝ}
    (hcenter : ∀ s, centerSum t s (center s) = 0) : Continuous center := by
  have hone (s r : ℝ) : center s ≤ center r + (M : ℝ) * |s - r| := by
    by_contra! h
    have hangle (j : Fin n) : r * t j + center r < s * t j + center s := by
      have hb : |(r - s) * t j| ≤ (M : ℝ) * |s - r| := by
        rw [abs_mul, abs_sub_comm r s, mul_comm (M : ℝ)]
        exact mul_le_mul_of_nonneg_left (hbound j) (abs_nonneg _)
      have hi := (le_abs_self ((r - s) * t j)).trans hb
      rw [sub_mul] at hi
      linarith
    have hc : centerSum t r (center r) < centerSum t s (center s) :=
      sum_strict i (fun j => tilt_mono (hangle j))
    rw [hcenter r, hcenter s] at hc
    exact (lt_irrefl (0 : ℝ)) hc
  apply LipschitzWith.continuous (K := M)
  apply LipschitzWith.of_dist_le_mul
  intro s r
  rw [Real.dist_eq, Real.dist_eq, abs_le]
  constructor
  · have h := hone r s
    rw [abs_sub_comm r s] at h
    linarith
  · linarith [hone s r]

private noncomputable def balance (x : ℝ) : ℝ := (x ^ 2 - 1) / radius x

private theorem continuous_balance : Continuous balance := by
  unfold balance
  exact ((continuous_id.pow 2).sub continuous_const).div continuous_radius
    (fun x => (radius_pos x).ne')

private theorem radius_sub_two_le_balance (x : ℝ) : radius x - 2 ≤ balance x := by
  unfold balance
  apply (le_div_iff₀ (radius_pos x)).2
  nlinarith [radius_sq x, radius_one_le x]

private theorem scalar_certificate {n : ℕ} (t : Fin n → ℝ) {i j : Fin n}
    (hij : t i ≠ t j) :
    ∃ s c : ℝ, 0 < s ∧
      (∑ k, (s * t k + c) / radius (s * t k + c)) = 0 ∧
      (∑ k, ((s * t k + c) ^ 2 - 1) / radius (s * t k + c)) = 0 := by
  let M : NNReal := ⟨∑ k, |t k|, by positivity⟩
  have hM (k : Fin n) : |t k| ≤ (M : ℝ) :=
    Finset.single_le_sum (fun l _ => abs_nonneg (t l)) (Finset.mem_univ k)
  choose center hcenter using center_exists t (M : ℝ) M.property hM
  have hc := center_continuous i t M hM hcenter
  have hcenter0 : center 0 = 0 := by
    apply (centerSum_mono i t 0).injective
    rw [hcenter]
    simp [centerSum, tilt]
  let F := fun s : ℝ => ∑ k, balance (s * t k + center s)
  have hF : Continuous F :=
    continuous_finsetSum _ (fun k _ =>
      continuous_balance.comp ((continuous_id.mul continuous_const).add hc))
  have hF₀ : F 0 < 0 := by
    have hn : 0 < (n : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt i.isLt
    simpa [F, hcenter0, balance, radius, nsmul_eq_mul] using (neg_lt_zero.mpr hn)
  let δ := |t i - t j|
  have hδ : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hij)
  let R := (4 * (n : ℝ) + 2) / δ
  have hR : 0 < R := div_pos (by positivity) hδ
  let q := fun k => R * t k + center R
  let L := ∑ k, radius (q k)
  have hterm (k : Fin n) : |q k| ≤ L :=
    (abs_le_radius _).trans
      (Finset.single_le_sum (fun l _ => (radius_pos (q l)).le) (Finset.mem_univ k))
  have hspan : R * δ ≤ 2 * L := by
    calc
      R * δ = |q i - q j| := by
        have he : q i - q j = R * (t i - t j) := by dsimp [q]; ring
        rw [he, abs_mul, abs_of_pos hR]
      _ ≤ |q i| + |q j| := by
        simpa only [sub_eq_add_neg, abs_neg] using abs_add_le (q i) (-q j)
      _ ≤ 2 * L := by linarith [hterm i, hterm j]
  have hRδ : R * δ = 4 * (n : ℝ) + 2 := div_mul_cancel₀ _ hδ.ne'
  have hFR : 0 ≤ F R := by
    have hsum : L - 2 * (n : ℝ) ≤ F R := by
      calc
        L - 2 * (n : ℝ) = ∑ k, (radius (q k) - 2) := by
          simp [L, Finset.sum_sub_distrib, mul_comm]
        _ ≤ F R := Finset.sum_le_sum (fun k _ => radius_sub_two_le_balance (q k))
    linarith
  obtain ⟨s, hs, hroot⟩ := intermediate_value_Icc hR.le hF.continuousOn
    (show (0 : ℝ) ∈ Set.Icc (F 0) (F R) from ⟨hF₀.le, hFR⟩)
  have hs' : 0 < s := by
    rcases hs.1.eq_or_lt with he | hp
    · rw [he] at hF₀
      linarith
    · exact hp
  exact ⟨s, center s, hs', hcenter s, hroot⟩

private def total {n : ℕ} (z : Fin n → ℂ) : ℂ := ∑ i, z i

private def weighted {n : ℕ} (t : Fin n → ℝ) (z : Fin n → ℂ) : ℂ :=
  ∑ i, (t i : ℂ) * z i

private def score {n : ℕ} (t : Fin n → ℝ) (z : Fin n → ℂ) : ℝ :=
  2 * (star (total z) * weighted t z).im


private theorem norm_eq_one_of_sq {z : ℂ} (h : ‖z‖ ^ 2 = 1) : ‖z‖ = 1 :=
  (sq_eq_sq₀ (norm_nonneg z) zero_le_one).mp (by simpa using h)

private theorem norm_phase (x : ℝ) : ‖phase x‖ = 1 := by
  apply norm_eq_one_of_sq
  rw [Complex.sq_norm, Complex.normSq_apply]
  change 1 / radius x * (1 / radius x) + x / radius x * (x / radius x) = 1
  field_simp [(radius_pos x).ne']
  nlinarith [radius_sq x]

private theorem norm_coefficient (x : ℝ) : ‖1 - Complex.I * (x : ℂ)‖ = radius x := by
  apply (sq_eq_sq₀ (norm_nonneg _) (radius_pos x).le).mp
  rw [Complex.sq_norm, Complex.normSq_apply, radius_sq]
  simp [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im, pow_two]

private theorem coefficient_phase (x : ℝ) :
    (1 - Complex.I * (x : ℂ)) * phase x = (radius x : ℂ) := by
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, phase, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add]
    field_simp [(radius_pos x).ne']
    nlinarith [radius_sq x]
  · simp only [Complex.mul_re, Complex.mul_im, Complex.sub_re, Complex.sub_im,
      Complex.one_re, Complex.one_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
      Complex.ofReal_im, phase, zero_mul, mul_zero, one_mul, sub_zero, zero_sub, zero_add]
    ring

private theorem weighted_affine {n : ℕ} (t : Fin n → ℝ) (s c : ℝ) (z : Fin n → ℂ) :
    weighted (fun i => s * t i + c) z = (s : ℂ) * weighted t z + (c : ℂ) * total z := by
  simp only [weighted, total, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  push_cast
  ring

private theorem coefficient_sum {n : ℕ} (q : Fin n → ℝ) (z : Fin n → ℂ) :
    (∑ i, (1 - Complex.I * (q i : ℂ)) * z i) =
      total z - Complex.I * weighted q z := by
  simp only [total, weighted, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl (fun i _ => by ring)

private theorem score_identity {n : ℕ} (t : Fin n → ℝ) (s c : ℝ) (z : Fin n → ℂ) :
    let q := fun i => s * t i + c
    ‖total z - Complex.I * weighted q z‖ ^ 2 -
      ‖total z + Complex.I * weighted q z‖ ^ 2 = 2 * s * score t z := by
  dsimp only
  rw [weighted_affine]
  simp only [score, Complex.sq_norm, Complex.normSq_apply, Complex.star_def,
    Complex.conj_re, Complex.conj_im, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem score_le {n : ℕ} (t : Fin n → ℝ) {s : ℝ} (hs : 0 < s) (c : ℝ)
    (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ ≤ 1) :
    score t z ≤ (∑ i, radius (s * t i + c)) ^ 2 / (2 * s) := by
  let q := fun i => s * t i + c
  have hnorm : ‖total z - Complex.I * weighted q z‖ ≤ ∑ i, radius (q i) := by
    rw [← coefficient_sum]
    calc
      _ ≤ ∑ i, ‖(1 - Complex.I * (q i : ℂ)) * z i‖ := norm_sum_le _ _
      _ ≤ _ := Finset.sum_le_sum fun i _ => by
        rw [norm_mul, norm_coefficient]
        simpa using mul_le_mul_of_nonneg_left (hz i) (radius_pos (q i)).le
  apply (le_div_iff₀ (by positivity : 0 < 2 * s)).2
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hid := score_identity t s c z
  change ‖total z - Complex.I * weighted q z‖ ^ 2 -
    ‖total z + Complex.I * weighted q z‖ ^ 2 = 2 * s * score t z at hid
  nlinarith only [hsq, hid, sq_nonneg ‖total z + Complex.I * weighted q z‖]

private theorem score_phase {n : ℕ} (t : Fin n → ℝ) {s : ℝ} (hs : 0 < s) (c : ℝ)
    (hcenter : (∑ i, (s * t i + c) / radius (s * t i + c)) = 0)
    (hbalance : (∑ i, ((s * t i + c) ^ 2 - 1) / radius (s * t i + c)) = 0) :
    score t (fun i => phase (s * t i + c)) =
      (∑ i, radius (s * t i + c)) ^ 2 / (2 * s) := by
  let q := fun i => s * t i + c
  let z := fun i => phase (q i)
  have hS : (total z).im = 0 := by
    simpa only [total, Complex.im_sum, z, phase] using hcenter
  have hVre : (weighted q z).re = 0 := by
    simpa only [weighted, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      z, phase, zero_mul, sub_zero, mul_one_div] using hcenter
  have hVim : (weighted q z).im = (total z).re := by
    change (∑ i, balance (q i)) = 0 at hbalance
    simp only [balance, sub_div, Finset.sum_sub_distrib, sub_eq_zero] at hbalance
    simpa only [total, weighted, Complex.re_sum, Complex.im_sum, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, z, phase, zero_mul, add_zero,
      pow_two, div_eq_mul_inv, mul_assoc] using hbalance
  have hz : total z + Complex.I * weighted q z = 0 := by
    apply Complex.ext
    · simp [Complex.add_re, Complex.mul_re, hVim]
    · simp [Complex.add_im, Complex.mul_im, hVre, hS]
  have hnorm : ‖total z - Complex.I * weighted q z‖ = ∑ i, radius (q i) := by
    rw [← coefficient_sum]
    simp only [z, coefficient_phase, ← Complex.ofReal_sum]
    exact Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ => (radius_pos (q i)).le)
  have hid := score_identity t s c z
  change ‖total z - Complex.I * weighted q z‖ ^ 2 -
    ‖total z + Complex.I * weighted q z‖ ^ 2 = 2 * s * score t z at hid
  rw [hnorm, hz, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), sub_zero] at hid
  apply (eq_div_iff (by positivity : (2 * s : ℝ) ≠ 0)).2
  rw [mul_comm, ← hid]

private theorem score_smul {n : ℕ} (t : Fin n → ℝ) (z : Fin n → ℂ) {u : ℂ}
    (hu : ‖u‖ = 1) : score t (fun i => u * z i) = score t z := by
  have htotal : total (fun i => u * z i) = u * total z := by simp [total, Finset.mul_sum]
  have hweighted : weighted t (fun i => u * z i) = u * weighted t z := by
    simp only [weighted, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hu' : star u * u = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hu]
    norm_num
  have hprod : (star (total z) * star u) * (u * weighted t z) =
      star (total z) * weighted t z := by
    calc
      _ = star (total z) * (star u * u) * weighted t z := by ring
      _ = _ := by rw [hu', mul_one]
  unfold score
  rw [htotal, hweighted, star_mul, hprod]

private theorem unitary_right {n : ℕ} {W : Mat n}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) : W * Wᴴ = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hW

private theorem unitary_left {n : ℕ} {W : Mat n}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) : Wᴴ * W = 1 := by
  simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hW

private theorem unitary_adjoint {n : ℕ} {W : Mat n}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) : Wᴴ ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  simpa only [Matrix.star_eq_conjTranspose] using Unitary.star_mem hW

private theorem diag_norm_le {n : ℕ} {B : Mat n}
    (hB : B ∈ Matrix.unitaryGroup (Fin n) ℂ) (i : Fin n) : ‖B i i‖ ≤ 1 := by
  have hrow := congrArg (fun A : Mat n => A i i) (unitary_right hB)
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
    Complex.star_def, Complex.mul_conj] at hrow
  have hsum : (∑ j, Complex.normSq (B i j)) = 1 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.one_re] using
      congrArg Complex.re hrow
  have hi := Finset.single_le_sum (fun j (_ : j ∈ Finset.univ) =>
    Complex.normSq_nonneg (B i j)) (Finset.mem_univ i)
  rw [hsum, Complex.normSq_eq_norm_sq] at hi
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : (2 : ℕ) ≠ 0)).mp
    (by simpa using hi)

private theorem unitary_diag {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, ‖z i‖ = 1) :
    Matrix.diagonal z ∈ Matrix.unitaryGroup (Fin n) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose,
    Matrix.diagonal_mul_diagonal]
  have h : (fun i => z i * star z i) = 1 := by
    funext i
    rw [Pi.one_apply, Pi.star_apply, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, hz i]
    norm_num
  rw [h]
  exact Matrix.diagonal_one

private theorem make_special_unitary {n : ℕ} (hn : n ≠ 0) {U : Mat n}
    (hU : U ∈ Matrix.unitaryGroup (Fin n) ℂ) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u • U ∈ Matrix.specialUnitaryGroup (Fin n) ℂ := by
  have hd := Unitary.mul_star_self_of_mem (Matrix.det_of_mem_unitary hU)
  rw [Complex.star_def, Complex.mul_conj] at hd
  have hd' : ‖U.det‖ = 1 := by
    apply norm_eq_one_of_sq
    rw [Complex.sq_norm]
    simpa only [Complex.ofReal_re, Complex.one_re] using congrArg Complex.re hd
  obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff U.det).mp hd'
  let u := Complex.exp (((-θ / (n : ℝ) : ℝ) : ℂ) * Complex.I)
  have hu : ‖u‖ = 1 := Complex.norm_exp_ofReal_mul_I _
  have hu' : u ∈ unitary ℂ := by
    have h : u * star u = 1 := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hu]
      norm_num
    exact ⟨by simpa [mul_comm] using h, h⟩
  refine ⟨u, hu, Matrix.mem_specialUnitaryGroup_iff.mpr ⟨Unitary.smul_mem_of_mem hu' hU, ?_⟩⟩
  have hnc : (n : ℂ) ≠ 0 := by exact_mod_cast hn
  have ha : (n : ℂ) * (((-θ / (n : ℝ) : ℝ) : ℂ) * Complex.I) =
      -((θ : ℂ) * Complex.I) := by
    push_cast
    field_simp [hnc]
  rw [Matrix.det_smul, Fintype.card_fin]
  dsimp [u]
  rw [← Complex.exp_nat_mul, ha, ← hθ, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero]

private theorem diagonal_objective {n : ℕ} {ξ : Mat n} (hξ : ξᴴ = -ξ)
    (G U W : Mat n) (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (t : Fin n → ℝ)
    (hdiag : Complex.I • ξ = W * Matrix.diagonal (fun i => (t i : ℂ)) * Wᴴ) :
    objective ξ G U = score t (fun i => (Wᴴ * (U * Gᴴ) * W) i i) := by
  let H := Complex.I • ξ
  let V := U * Gᴴ
  let B := Wᴴ * V * W
  let D := Matrix.diagonal (fun i => (t i : ℂ))
  have hξ' : ξᴴ = Complex.I • H := by
    rw [hξ]
    change -ξ = Complex.I • (Complex.I • ξ)
    rw [smul_smul, Complex.I_mul_I, neg_one_smul]
  have hva : Vᴴ = G * Uᴴ := by simp [V, Matrix.conjTranspose_mul]
  have hs : (Gᴴ * U).trace = V.trace := Matrix.trace_mul_comm _ _
  have hsc : (Uᴴ * G).trace = star V.trace := by
    rw [← Matrix.trace_conjTranspose, hva]
    exact Matrix.trace_mul_comm _ _
  have htc : (H * Vᴴ).trace = star (H * V).trace := by
    calc
      (H * Vᴴ).trace = (Vᴴ * H).trace := Matrix.trace_mul_comm H Vᴴ
      _ = (Vᴴ * Hᴴ).trace := by rw [(hermitian hξ).eq]
      _ = (H * V)ᴴ.trace := (congrArg Matrix.trace (Matrix.conjTranspose_mul H V)).symm
      _ = star (H * V).trace := Matrix.trace_conjTranspose _
  have hS : total (fun i => B i i) = V.trace := by
    change B.trace = V.trace
    dsimp [B]
    rw [Matrix.trace_mul_cycle, unitary_right hW, one_mul]
  have hT : weighted t (fun i => B i i) = (H * V).trace := by
    calc
      _ = (D * B).trace := by
        simp only [weighted, Matrix.trace, Matrix.diag, D, Matrix.diagonal_mul]
      _ = (W * (D * (Wᴴ * V))).trace := by
        dsimp [B]
        rw [← Matrix.mul_assoc D (Wᴴ * V) W, Matrix.trace_mul_comm]
      _ = (H * V).trace := by
        change _ = ((Complex.I • ξ) * V).trace
        rw [hdiag]
        dsimp only [D]
        simp only [Matrix.mul_assoc]
  change objective ξ G U = score t (fun i => B i i)
  unfold objective score
  rw [hξ', hs, hsc, ← hva, hS, hT]
  change ((Complex.I • H * ((V.trace • Vᴴ) - (star V.trace • V))).trace).re = _
  simp only [Matrix.smul_mul, mul_sub, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_sub,
    htc, smul_eq_mul, Complex.star_def, Complex.sub_re, Complex.mul_re,
    Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.I_re, Complex.I_im]
  ring

private theorem diagonal_conjugate {n : ℕ} {W G : Mat n}
    (hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ) (hG : G ∈ Matrix.unitaryGroup (Fin n) ℂ)
    (D : Mat n) : Wᴴ * ((W * D * Wᴴ * G) * Gᴴ) * W = D := by
  calc
    _ = Wᴴ * ((W * D * Wᴴ) * (G * Gᴴ)) * W := by simp only [Matrix.mul_assoc]
    _ = Wᴴ * (W * D * Wᴴ) * W := by rw [unitary_right hG, mul_one]
    _ = (Wᴴ * W) * D * (Wᴴ * W) := by simp only [Matrix.mul_assoc]
    _ = D := by rw [unitary_left hW, one_mul, mul_one]

private theorem eigenvalues_nonconstant {n : ℕ} {ξ : Mat n} (hξ : ξᴴ = -ξ)
    (htrace : ξ.trace = 0) (hne : ξ ≠ 0) :
    ∃ i j, (hermitian hξ).eigenvalues i ≠ (hermitian hξ).eigenvalues j := by
  let t := (hermitian hξ).eigenvalues
  have hH : Complex.I • ξ ≠ 0 := smul_ne_zero Complex.I_ne_zero hne
  have ht : t ≠ 0 := mt (hermitian hξ).eigenvalues_eq_zero_iff.mp hH
  obtain ⟨i, hi⟩ := Function.ne_iff.mp ht
  change t i ≠ 0 at hi
  have hsumC := (hermitian hξ).trace_eq_sum_eigenvalues
  change (Complex.I • ξ).trace = ∑ j, (t j : ℂ) at hsumC
  rw [Matrix.trace_smul, htrace, smul_zero] at hsumC
  have hsum : (∑ j, t j) = 0 := by
    simpa only [Complex.re_sum, Complex.ofReal_re, Complex.zero_re] using
      congrArg Complex.re hsumC.symm
  by_contra! h
  have hconst (j : Fin n) : t j = t i := h j i
  simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt))
  exact hi ((mul_eq_zero.mp hsum).resolve_left hn)

theorem OMA.solution : type_of% @OMA.S_mo_259375.main := by
  intro n ξ G hξ htrace hne hG
  dsimp only
  let t := (hermitian hξ).eigenvalues
  obtain ⟨i, j, hij⟩ := eigenvalues_nonconstant hξ htrace hne
  obtain ⟨s, c, hs, hcenter, hbalance⟩ := scalar_certificate t hij
  let W : Mat n := (hermitian hξ).eigenvectorUnitary
  have hW : W ∈ Matrix.unitaryGroup (Fin n) ℂ := (hermitian hξ).eigenvectorUnitary.prop
  have hd : Complex.I • ξ = W * Matrix.diagonal (fun i => (t i : ℂ)) * Wᴴ := by
    have hst := (hermitian hξ).spectral_theorem
    simpa only [W, t, Unitary.conjStarAlgAut_apply, Unitary.coe_star, Matrix.star_eq_conjTranspose,
      Function.comp_def, RCLike.ofReal_eq_complex_ofReal] using hst
  have hG' := Matrix.specialUnitaryGroup_le_unitaryGroup hG
  refine ⟨s, c, hs, hcenter, hbalance, ?_, ?_⟩
  · let z := fun i => phase (s * t i + c)
    let D := Matrix.diagonal z
    let V := W * D * Wᴴ * G
    have hV : V ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      mul_mem (mul_mem (mul_mem hW (unitary_diag z fun k => norm_phase _))
        (unitary_adjoint hW)) hG'
    have hn : n ≠ 0 := Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)
    obtain ⟨u, hu, hU⟩ := make_special_unitary hn hV
    refine ⟨u, hu, hU, ?_⟩
    rw [diagonal_objective hξ G (u • V) W hW t hd]
    have hB : Wᴴ * ((u • V) * Gᴴ) * W = u • D := by
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      exact diagonal_conjugate hW hG' D
    rw [hB]
    change score t (fun i => u * D i i) = _
    simp only [D, Matrix.diagonal_apply_eq]
    rw [score_smul t z hu]
    exact score_phase t hs c hcenter hbalance
  · intro U hU
    have hB : Wᴴ * (U * Gᴴ) * W ∈ Matrix.unitaryGroup (Fin n) ℂ :=
      mul_mem (mul_mem (unitary_adjoint hW)
        (mul_mem (Matrix.specialUnitaryGroup_le_unitaryGroup hU) (unitary_adjoint hG'))) hW
    rw [diagonal_objective hξ G U W hW t hd]
    exact score_le t hs c _ (diag_norm_le hB)

end
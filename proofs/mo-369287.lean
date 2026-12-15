import OMAStatements.S_mo_369287

open OMA.S_mo_369287
open scoped BigOperators RealInnerProductSpace
open Matrix

namespace OMA369287

abbrev Mat (K : Type) := Matrix (Fin 4) (Fin 4) K

section Geometry

variable {K : Type} [RCLike K]

noncomputable def ip (X Y : Mat K) : ℝ :=
  ∑ i, ∑ j, RCLike.re (star (X i j) * Y i j)

lemma ip_comm (X Y : Mat K) : ip X Y = ip Y X := by
  unfold ip
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  simp [RCLike.mul_re, mul_comm]

lemma ip_add (X Y Z : Mat K) : ip (X + Y) Z = ip X Z + ip Y Z := by
  simp [ip, add_mul, Finset.sum_add_distrib]

lemma ip_smul (t : ℝ) (X Y : Mat K) : ip (t • X) Y = t * ip X Y := by
  simp [ip, star_smul, smul_mul_assoc, RCLike.smul_re, Finset.mul_sum]

lemma ip_self (X : Mat K) : ip X X = hsNormSq X := by
  unfold ip hsNormSq
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [RCLike.norm_sq_eq_def]
  simp [RCLike.mul_re]

noncomputable def hsCore (K : Type) [RCLike K] : InnerProductSpace.Core ℝ (traceless K) where
  inner X Y := ip X.val Y.val
  conj_inner_symm X Y := by simpa using ip_comm Y.val X.val
  add_left X Y Z := ip_add X.val Y.val Z.val
  smul_left X Y t := by simpa using ip_smul t X.val Y.val
  re_inner_nonneg X := by
    change 0 ≤ ip X.val X.val
    rw [ip_self]
    unfold hsNormSq
    positivity
  definite X h := by
    change ip X.val X.val = 0 at h
    rw [ip_self, hsNormSq] at h
    apply Subtype.ext
    ext i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ Finset.univ) => Finset.sum_nonneg fun b _ => sq_nonneg ‖X.val a b‖)).mp h i (by simp)
    have hj := (Finset.sum_eq_zero_iff_of_nonneg
      (fun b (_ : b ∈ Finset.univ) => sq_nonneg ‖X.val i b‖)).mp hi j (by simp)
    simpa using hj

noncomputable instance (priority := high) hsNormed : NormedAddCommGroup (traceless K) :=
  (hsCore K).toNormedAddCommGroup

noncomputable instance hsInner : InnerProductSpace ℝ (traceless K) :=
  InnerProductSpace.ofCore
    { inner := (hsCore K).inner
      conj_inner_symm := (hsCore K).conj_inner_symm
      add_left := (hsCore K).add_left
      smul_left := (hsCore K).smul_left
      re_inner_nonneg := (hsCore K).re_inner_nonneg }

lemma norm_hs (X : traceless K) : ‖X‖ ^ 2 = hsNormSq X.val := by
  rw [← real_inner_self_eq_norm_sq]
  exact ip_self X.val

noncomputable def mass (x : Fin 4 → K) : ℝ := ∑ i, ‖x i‖ ^ 2

def rankMat (x : Fin 4 → K) : Mat K := Matrix.vecMulVec x (star x)

noncomputable def eval (x : Fin 4 → K) (X : Mat K) : ℝ :=
  RCLike.re (dotProduct (star x) (X.mulVec x))

lemma eval_sum (x : Fin 4 → K) (X : Mat K) :
    eval x X = ∑ i, ∑ j, RCLike.re (star (x i) * X i j * x j) := by
  simp [eval, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]

lemma ip_rank (x : Fin 4 → K) (X : Mat K) : ip (rankMat x) X = eval x X := by
  rw [eval_sum]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  simp [rankMat, Matrix.vecMulVec_apply]
  ring

lemma ip_one (X : Mat K) : ip 1 X = RCLike.re X.trace := by
  simp [ip, Matrix.one_apply, Matrix.trace, Matrix.diag, apply_ite, mul_ite]

lemma eval_one (x : Fin 4 → K) : eval x 1 = mass x := by
  simp only [eval, Matrix.one_mulVec, mass, dotProduct, map_sum]
  simp_rw [RCLike.norm_sq_eq_def, RCLike.mul_re]
  simp

lemma rank_trace (x : Fin 4 → K) : (rankMat x).trace = (mass x : K) := by
  simp only [rankMat, mass, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  change x i * star (x i) = ((‖x i‖ ^ 2 : ℝ) : K)
  simpa only [RCLike.ofReal_pow, starRingEnd_apply] using (RCLike.mul_conj (x i))

lemma eval_rank (x : Fin 4 → K) : eval x (rankMat x) = mass x ^ 2 := by
  have hn (i : Fin 4) : star (x i) * x i = ((‖x i‖ ^ 2 : ℝ) : K) := by
    simpa only [RCLike.ofReal_pow, starRingEnd_apply] using (RCLike.conj_mul (x i))
  rw [eval_sum, mass, pow_two, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have h : star (x i) * rankMat x i j * x j =
      (star (x i) * x i) * (star (x j) * x j) := by
    simp [rankMat, Matrix.vecMulVec_apply, mul_assoc]
  rw [h, hn, hn, ← RCLike.ofReal_mul, RCLike.ofReal_re]

lemma eval_add (x : Fin 4 → K) (X Y : Mat K) :
    eval x (X + Y) = eval x X + eval x Y := by
  simp only [← ip_rank, ip_comm (rankMat x), ip_add]

lemma eval_smul (x : Fin 4 → K) (t : ℝ) (X : Mat K) :
    eval x (t • X) = t * eval x X := by
  simp only [← ip_rank, ip_comm (rankMat x), ip_smul]

lemma eval_sub (x : Fin 4 → K) (X Y : Mat K) :
    eval x (X - Y) = eval x X - eval x Y := by
  rw [sub_eq_add_neg, eval_add, sub_eq_add_neg, ← neg_one_smul ℝ Y, eval_smul, neg_one_mul]

lemma trace_center (t : ℝ) : (t • (1 : Mat K)).trace = ((4 * t : ℝ) : K) := by
  rw [Matrix.trace_smul, Matrix.trace_one, RCLike.real_smul_eq_coe_mul, RCLike.ofReal_mul]
  simp only [Fintype.card_fin, Nat.cast_ofNat, map_ofNat, mul_comm]

noncomputable def contact (x : Fin 4 → K) : traceless K :=
  ⟨rankMat x - (mass x / 4) • 1, by
    change (rankMat x - (mass x / 4) • 1).IsHermitian ∧
      (rankMat x - (mass x / 4) • (1 : Mat K)).trace = 0
    constructor
    · apply Matrix.IsHermitian.sub
      · apply Matrix.IsHermitian.ext
        intro i j
        simp [rankMat, Matrix.vecMulVec_apply, mul_comm]
      · apply Matrix.IsHermitian.ext
        intro i j
        by_cases h : i = j <;> simp [Matrix.smul_apply, star_smul, Matrix.one_apply, h, eq_comm]
    · rw [Matrix.trace_sub, rank_trace, trace_center]
      have h : 4 * (mass x / 4) = mass x := by ring
      rw [h, sub_self]⟩

lemma traceless_trace (X : traceless K) : X.val.trace = 0 := X.property.2

lemma traceless_herm (X : traceless K) : X.val.IsHermitian := X.property.1

lemma contact_inner (x : Fin 4 → K) (X : traceless K) :
    ⟪contact x, X⟫ = eval x X.val := by
  change ip (rankMat x - (mass x / 4) • 1) X.val = _
  rw [sub_eq_add_neg, ip_add, ← neg_one_smul ℝ ((mass x / 4) • (1 : Mat K)),
    ip_smul, ip_smul, ip_one, traceless_trace, map_zero, mul_zero, mul_zero, add_zero, ip_rank]

lemma contact_norm (x : Fin 4 → K) : ‖contact x‖ ^ 2 = (3 / 4) * mass x ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, contact_inner]
  change eval x (rankMat x - (mass x / 4) • 1) = _
  rw [eval_sub, eval_rank, eval_smul, eval_one]
  ring

lemma radius_pos : 0 < inradius := by unfold inradius; positivity

lemma radius_sq : inradius ^ 2 = 1 / 12 := by
  unfold inradius
  rw [inv_pow, Real.sq_sqrt (by norm_num)]
  norm_num

lemma sphere_state (X : traceless K) (hX : ‖X‖ ≤ 1) :
    IsState ((1 / 4 : ℝ) • (1 : Mat K) + (inradius • X : traceless K).val) := by
  constructor
  · apply Matrix.IsHermitian.add
    · apply Matrix.IsHermitian.ext
      intro i j
      by_cases h : i = j <;> simp [Matrix.smul_apply, star_smul, Matrix.one_apply, h, eq_comm]
    · exact traceless_herm (inradius • X)
  constructor
  · intro x
    change 0 ≤ eval x ((1 / 4 : ℝ) • (1 : Mat K) + inradius • X.val)
    rw [eval_add, eval_smul, eval_smul, eval_one, ← contact_inner]
    have hm : 0 ≤ mass x := by unfold mass; positivity
    have hc : inradius * ‖contact x‖ = mass x / 4 := by
      apply (sq_eq_sq₀ (mul_nonneg radius_pos.le (norm_nonneg _)) (div_nonneg hm (by norm_num))).mp
      rw [mul_pow, radius_sq, contact_norm]
      ring
    have hi := neg_le_of_abs_le (abs_real_inner_le_norm (contact x) X)
    have h := mul_le_mul_of_nonneg_left hX (norm_nonneg (contact x))
    have h' : -‖contact x‖ ≤ ⟪contact x, X⟫ := by linarith
    have hh := mul_le_mul_of_nonneg_left h' radius_pos.le
    rw [mul_neg, hc] at hh
    linarith
  · rw [Matrix.trace_add, traceless_trace, add_zero, trace_center]
    norm_num

end Geometry

section Frame

variable {K : Type} [RCLike K]

lemma trace_re_zero (X : traceless K) : ∑ i, RCLike.re (X.val i i) = 0 := by
  simpa [Matrix.trace, Matrix.diag] using congrArg RCLike.re (traceless_trace X)

lemma eval_axis (X : Mat K) (i : Fin 4) :
    eval (Pi.single i (1 : K)) X = RCLike.re (X i i) := by
  classical
  simp [eval_sum, Pi.single_apply, apply_ite, ite_mul, mul_ite, eq_comm]

lemma mass_axis (i : Fin 4) : mass (Pi.single i (1 : K)) = 1 := by
  classical
  simp [mass, Pi.single_apply, apply_ite]

noncomputable def pairTerm (x : Fin 4 → K) (X : Mat K) (i j : Fin 4) : ℝ :=
  RCLike.re (star (x i) * X i j * x j)

lemma pair_symm (x : Fin 4 → K) (X : traceless K) (i j : Fin 4) :
    pairTerm x X.val j i = pairTerm x X.val i j := by
  have h := (traceless_herm X).apply i j
  unfold pairTerm
  rw [← RCLike.conj_re (star (x j) * X.val j i * x i)]
  simp only [starRingEnd_apply, star_mul, star_star]
  rw [h]
  ring

lemma eval_four (x : Fin 4 → K) (X : traceless K) :
    eval x X.val = (∑ i, pairTerm x X.val i i) +
      2 * (pairTerm x X.val 0 1 + pairTerm x X.val 0 2 + pairTerm x X.val 0 3 +
        pairTerm x X.val 1 2 + pairTerm x X.val 1 3 + pairTerm x X.val 2 3) := by
  rw [eval_sum]
  change ∑ i, ∑ j, pairTerm x X.val i j = _
  simp only [Fin.sum_univ_four]
  rw [pair_symm x X 0 1, pair_symm x X 0 2, pair_symm x X 0 3,
    pair_symm x X 1 2, pair_symm x X 1 3, pair_symm x X 2 3]
  ring

lemma hs_four (X : traceless K) :
    hsNormSq X.val = (∑ i, ‖X.val i i‖ ^ 2) +
      2 * (‖X.val 0 1‖ ^ 2 + ‖X.val 0 2‖ ^ 2 + ‖X.val 0 3‖ ^ 2 +
        ‖X.val 1 2‖ ^ 2 + ‖X.val 1 3‖ ^ 2 + ‖X.val 2 3‖ ^ 2) := by
  have h (i j : Fin 4) : ‖X.val j i‖ = ‖X.val i j‖ := by
    rw [← (traceless_herm X).apply i j, norm_star]
  simp only [hsNormSq, Fin.sum_univ_four]
  rw [h 0 1, h 0 2, h 0 3, h 1 2, h 1 3, h 2 3]
  ring

lemma diag_sq (X : traceless K) (i : Fin 4) :
    ‖X.val i i‖ ^ 2 = RCLike.re (X.val i i) ^ 2 := by
  have h := congrArg RCLike.im ((traceless_herm X).apply i i)
  simp at h
  rw [RCLike.norm_sq_eq_def]
  nlinarith

abbrev Signs := Fin 2 × Fin 2 × Fin 2

def sign (i : Fin 2) : ℝ := if i = 0 then 1 else -1

noncomputable def form (s : Signs) (a b c d e f : ℝ) : ℝ :=
  (sign s.1 * a + sign s.2.1 * b + sign s.2.2 * c +
    sign s.1 * sign s.2.1 * d + sign s.1 * sign s.2.2 * e +
    sign s.2.1 * sign s.2.2 * f) / 2

lemma form_sum (a b c d e f : ℝ) : ∑ s : Signs, form s a b c d e f = 0 := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, form, sign]
  ring

lemma form_sq (a b c d e f : ℝ) :
    ∑ s : Signs, form s a b c d e f ^ 2 = 2 * (a^2 + b^2 + c^2 + d^2 + e^2 + f^2) := by
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, form, sign]
  ring

noncomputable def coeff (s : Signs) : Fin 4 → ℝ :=
  ![1 / 2, sign s.1 / 2, sign s.2.1 / 2, sign s.2.2 / 2]

lemma coeff_sq (s : Signs) (i : Fin 4) : coeff s i ^ 2 = 1 / 4 := by
  have hs (j : Fin 2) : (sign j / 2) ^ 2 = 1 / 4 := by
    unfold sign
    split <;> norm_num
  fin_cases i <;> simp [coeff, hs] <;> norm_num

noncomputable def flat (p : Fin 4 → K) (s : Signs) (i : Fin 4) : K :=
  coeff s i • p i

lemma mass_flat (p : Fin 4 → K) (hp : ∀ i, ‖p i‖ = 1) (s : Signs) :
    mass (flat p s) = 1 := by
  simp [mass, flat, norm_smul, hp, coeff_sq]

noncomputable def phaseTerm (p : Fin 4 → K) (X : Mat K) (i j : Fin 4) : ℝ :=
  pairTerm p X i j

lemma pair_flat (p : Fin 4 → K) (s : Signs) (X : Mat K) (i j : Fin 4) :
    pairTerm (flat p s) X i j = coeff s i * coeff s j * phaseTerm p X i j := by
  simp only [flat, phaseTerm, pairTerm, star_smul, star_trivial, smul_mul_assoc, mul_smul_comm,
    smul_smul, RCLike.smul_re, mul_comm (coeff s j) (coeff s i)]

lemma phase_diag (p : Fin 4 → K) (hp : ∀ i, ‖p i‖ = 1) (X : Mat K) (i : Fin 4) :
    phaseTerm p X i i = RCLike.re (X i i) := by
  have h : p i * star (p i) = 1 := by
    simpa [hp i, RCLike.norm_sq_eq_def] using (RCLike.mul_conj (p i))
  have he : star (p i) * X i i * p i = (p i * star (p i)) * X i i := by ring
  unfold phaseTerm pairTerm
  rw [he, h, one_mul]

lemma eval_flat (p : Fin 4 → K) (hp : ∀ i, ‖p i‖ = 1) (s : Signs) (X : traceless K) :
    eval (flat p s) X.val =
      form s (phaseTerm p X.val 0 1) (phaseTerm p X.val 0 2) (phaseTerm p X.val 0 3)
        (phaseTerm p X.val 1 2) (phaseTerm p X.val 1 3) (phaseTerm p X.val 2 3) := by
  rw [eval_four]
  simp only [pair_flat]
  have h : ∑ i, coeff s i * coeff s i * phaseTerm p X.val i i = 0 := by
    simp_rw [← pow_two, coeff_sq, phase_diag p hp, ← Finset.mul_sum, trace_re_zero, mul_zero]
  rw [h, zero_add]
  simp [form, coeff]
  ring

structure Frame (K : Type) [RCLike K] (ι : Type) [Fintype ι] where
  vec : ι → Fin 4 → K
  w : ι → ℝ
  pos : ∀ i, 0 < w i
  unit : ∀ i, mass (vec i) = 1
  first : ∀ X : traceless K, ∑ i, w i * eval (vec i) X.val = 0
  second : ∀ X : traceless K, ∑ i, w i * eval (vec i) X.val ^ 2 = hsNormSq X.val

noncomputable def realFrame : Frame ℝ (Fin 4 ⊕ Signs) where
  vec := Sum.elim (fun i => Pi.single i 1) (flat (fun _ => 1))
  w := fun _ => 1
  pos := fun _ => by norm_num
  unit := by
    rintro (i | s)
    · exact mass_axis i
    · exact mass_flat _ (by simp) s
  first := by
    intro X
    rw [Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, eval_axis]
    simp_rw [eval_flat (fun _ : Fin 4 => (1 : ℝ)) (fun _ => norm_one)]
    rw [form_sum, trace_re_zero, add_zero]
  second := by
    intro X
    rw [Fintype.sum_sum_type, hs_four]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, eval_axis]
    simp_rw [eval_flat (fun _ : Fin 4 => (1 : ℝ)) (fun _ => norm_one)]
    rw [form_sq]
    simp [phaseTerm, pairTerm, sq_abs]

def phase (m : Fin 4) : Fin 4 → ℂ :=
  ![![1, 1, 1, 1], ![1, 1, Complex.I, Complex.I],
    ![1, Complex.I, 1, Complex.I], ![1, Complex.I, Complex.I, 1]] m

lemma phase_unit (m i : Fin 4) : ‖phase m i‖ = 1 := by
  fin_cases m <;> fin_cases i <;> simp [phase]

set_option maxHeartbeats 2000000 in
lemma phase_sq (X : Mat ℂ) :
    (∑ m : Fin 4, 2 * (phaseTerm (phase m) X 0 1 ^ 2 + phaseTerm (phase m) X 0 2 ^ 2 +
       phaseTerm (phase m) X 0 3 ^ 2 + phaseTerm (phase m) X 1 2 ^ 2 +
       phaseTerm (phase m) X 1 3 ^ 2 + phaseTerm (phase m) X 2 3 ^ 2)) =
    4 * (‖X 0 1‖ ^ 2 + ‖X 0 2‖ ^ 2 + ‖X 0 3‖ ^ 2 +
         ‖X 1 2‖ ^ 2 + ‖X 1 3‖ ^ 2 + ‖X 2 3‖ ^ 2) := by
  simp [Fin.sum_univ_four, phaseTerm, pairTerm, phase, RCLike.norm_sq_eq_def,
    Complex.mul_re, Complex.mul_im]
  ring

noncomputable def complexFrame : Frame ℂ (Fin 4 ⊕ (Fin 4 × Signs)) where
  vec := Sum.elim (fun i => Pi.single i 1) (fun ms => flat (phase ms.1) ms.2)
  w := Sum.elim (fun _ => 1) (fun _ => 1/2)
  pos := by rintro (i | s) <;> norm_num
  unit := by
    rintro (i | ⟨m, s⟩)
    · exact mass_axis i
    · exact mass_flat _ (phase_unit m) s
  first := by
    intro X
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, eval_axis, ← Finset.mul_sum]
    simp_rw [eval_flat _ (phase_unit _), form_sum]
    simpa only [mul_zero, Finset.sum_const_zero, add_zero] using trace_re_zero X
  second := by
    intro X
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hs_four]
    simp only [Sum.elim_inl, Sum.elim_inr, one_mul, eval_axis, ← Finset.mul_sum]
    simp_rw [eval_flat _ (phase_unit _), form_sq]
    have h := phase_sq X.val
    rw [← Finset.mul_sum] at h
    rw [← Finset.mul_sum, h]
    simp_rw [diag_sq]
    ring

end Frame

section Spectral

lemma product_bound {ι : Type} [Fintype ι] (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hs : ∑ i, a i ≤ ∑ _ : ι, (1 : ℝ)) :
    (∏ i, a i) ≤ 1 ∧ ((∏ i, a i) = 1 → ∀ i, a i = 1) := by
  classical
  by_cases h : ∀ i, a i = 1
  · simp [h]
  obtain ⟨i, hi⟩ := not_forall.mp h
  suffices hh : (∏ i, a i) < 1 from ⟨hh.le, fun he => (hh.ne he).elim⟩
  by_cases hz : ∃ j, a j = 0
  · obtain ⟨j, hj⟩ := hz
    rw [Finset.prod_eq_zero (Finset.mem_univ j) hj]
    norm_num
  have hp (j) : 0 < a j := lt_of_le_of_ne (ha j) (Ne.symm (fun he => hz ⟨j, he⟩))
  have hl : ∑ i, Real.log (a i) < ∑ i, (a i - 1) := by
    apply Finset.sum_lt_sum
    · exact fun j _ => Real.log_le_sub_one_of_pos (hp j)
    · exact ⟨i, Finset.mem_univ i, Real.log_lt_sub_one_of_pos (hp i) hi⟩
  have hsum : ∑ i, (a i - 1) ≤ 0 := by
    rw [Finset.sum_sub_distrib]
    linarith
  rw [← Real.log_prod (fun j _ => (hp j).ne')] at hl
  have he := Real.exp_lt_exp.mpr (hl.trans_le hsum)
  simpa [Real.exp_log (Finset.prod_pos fun j _ => hp j)] using he

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

lemma spectral_adjoint (L : E →ₗ[ℝ] E) :
    (L.comp L.adjoint).IsSymmetric := by
  intro x y
  change ⟪L (L.adjoint x), y⟫ = ⟪x, L (L.adjoint y)⟫
  calc
    _ = ⟪L.adjoint x, L.adjoint y⟫ := (LinearMap.adjoint_inner_right L (L.adjoint x) y).symm
    _ = _ := LinearMap.adjoint_inner_left L (L.adjoint y) x

lemma adjoint_sq (L : E →ₗ[ℝ] E) (x : E) :
    ‖L.adjoint x‖ ^ 2 = ⟪x, L (L.adjoint x)⟫ := by
  rw [← LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]

lemma det_adj (L : E →ₗ[ℝ] E) {n : ℕ} (b : OrthonormalBasis (Fin n) ℝ E) :
    L.adjoint.det = L.det := by
  rw [← LinearMap.det_toMatrix b.toBasis, LinearMap.toMatrix_adjoint b b,
    Matrix.det_conjTranspose, ← LinearMap.det_toMatrix b.toBasis L]
  rfl

lemma support_bound (L : E →ₗ[ℝ] E) (v : E) (d : ℝ)
    (h : ∀ x : E, ‖x‖ ≤ 1 → 0 ≤ d + ⟪v, L x⟫) :
    ‖L.adjoint v‖ ≤ d := by
  by_cases hz : ‖L.adjoint v‖ = 0
  · rw [hz]
    simpa using h 0 (by simp)
  have hp : 0 < ‖L.adjoint v‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm (show ‖L.adjoint v‖ ≠ 0 from hz))
  let x := (-‖L.adjoint v‖⁻¹) • L.adjoint v
  have hx : ‖x‖ ≤ 1 := by
    change ‖(-‖L.adjoint v‖⁻¹) • L.adjoint v‖ ≤ 1
    rw [norm_smul, norm_neg, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hp.le),
      inv_mul_cancel₀ hz]
  have hh := h x hx
  rw [← LinearMap.adjoint_inner_left] at hh
  change 0 ≤ d + ⟪L.adjoint v, (-‖L.adjoint v‖⁻¹) • L.adjoint v⟫ at hh
  rw [real_inner_smul_right, real_inner_self_eq_norm_sq] at hh
  have he : -‖L.adjoint v‖⁻¹ * ‖L.adjoint v‖ ^ 2 = -‖L.adjoint v‖ := by
    field_simp
  rw [he] at hh
  linarith

set_option maxHeartbeats 1500000 in
lemma frame_bound {ι : Type} [Fintype ι] (u : ι → E) (w : ι → ℝ)
    (hw : ∀ i, 0 < w i) (hu : ∀ i, ‖u i‖ ^ 2 = 3 / 4)
    (hfirst : ∀ x : E, ∑ i, w i * ⟪u i, x⟫ = 0)
    (hsecond : ∀ x : E, ∑ i, w i * ⟪u i, x⟫ ^ 2 = ‖x‖ ^ 2)
    (C : E) (L : E →ₗ[ℝ] E) (hL : ∀ i, ‖L.adjoint (u i)‖ ≤ 1 / 4 + ⟪u i, C⟫) :
    |L.det| ≤ inradius ^ Module.finrank ℝ E ∧
    (|L.det| = inradius ^ Module.finrank ℝ E → C = 0 ∧ ∀ x, ‖L x‖ = inradius * ‖x‖) := by
  classical
  let n := Module.finrank ℝ E
  let A := L.comp L.adjoint
  have hA : A.IsSymmetric := spectral_adjoint L
  let b := hA.eigenvectorBasis (n := n) rfl
  let a := hA.eigenvalues (n := n) rfl
  have eig (i : Fin n) : A (b i) = a i • b i := by
    simpa [b, a] using hA.apply_eigenvectorBasis (n := n) rfl i
  have coeff (x : E) (i : Fin n) : ⟪b i, A x⟫ = a i * ⟪b i, x⟫ := by
    rw [← hA, eig, real_inner_smul_left]
  have hn (i : Fin n) : ‖b i‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, b.inner_eq_one]
  have ha (i : Fin n) : 0 ≤ a i := by
    have hh := adjoint_sq L (b i)
    change ‖L.adjoint (b i)‖ ^ 2 = ⟪b i, A (b i)⟫ at hh
    rw [eig, real_inner_smul_right, b.inner_eq_one, mul_one] at hh
    rw [← hh]
    positivity
  let s : Fin n → ℝ := fun i => Real.sqrt (a i)
  have hs (i : Fin n) : s i ^ 2 = a i := Real.sq_sqrt (ha i)
  have hsn (i : Fin n) : 0 ≤ s i := Real.sqrt_nonneg _
  have pars (x : E) : ∑ i, ⟪b i, x⟫ ^ 2 = ‖x‖ ^ 2 := b.sum_sq_inner_right x
  have formA (x : E) : ∑ i, a i * ⟪b i, x⟫ ^ 2 = ‖L.adjoint x‖ ^ 2 := by
    rw [adjoint_sq]
    change _ = ⟪x, A x⟫
    rw [← b.sum_inner_mul_inner x (A x)]
    apply Finset.sum_congr rfl
    intro i _
    rw [coeff, real_inner_comm x (b i)]
    ring
  have cross (x : E) : ∑ i, s i * ⟪b i, x⟫ ^ 2 ≤ ‖x‖ * ‖L.adjoint x‖ := by
    apply nonneg_le_nonneg_of_sq_le_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun i => ⟪b i, x⟫) (fun i => s i * ⟪b i, x⟫)
    have h₁ (i : Fin n) : ⟪b i, x⟫ * (s i * ⟪b i, x⟫) = s i * ⟪b i, x⟫ ^ 2 := by ring
    simp only [h₁, mul_pow, hs, pars, formA] at hh
    simpa only [pow_two, mul_mul_mul_comm] using hh
  have moment (i : Fin n) : ∑ j, w j * ⟪b i, u j⟫ ^ 2 = 1 := by
    calc
      _ = ∑ j, w j * ⟪u j, b i⟫ ^ 2 := by simp only [real_inner_comm (b i)]
      _ = 1 := (hsecond (b i)).trans (hn i)
  have swap (t : Fin n → ℝ) :
      ∑ j, w j * (∑ i, t i * ⟪b i, u j⟫ ^ 2) = ∑ i, t i := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    calc
      ∑ j, w j * (t i * ⟪b i, u j⟫ ^ 2) =
          ∑ j, t i * (w j * ⟪b i, u j⟫ ^ 2) := by
        apply Finset.sum_congr rfl
        intro j _
        ring
      _ = t i := by rw [← Finset.mul_sum, moment, mul_one]
  have normrad (j : ι) : ‖u j‖ * inradius = 1 / 4 := by
    apply (sq_eq_sq₀ (mul_nonneg (norm_nonneg _) radius_pos.le) (by norm_num)).mp
    rw [mul_pow, hu, radius_sq]
    norm_num
  have sum_s : ∑ i, s i ≤ ∑ _ : Fin n, inradius := by
    rw [← swap s, ← swap (fun _ => inradius)]
    simp_rw [← Finset.mul_sum, pars]
    have h₁ (j : ι) : inradius * ‖u j‖ ^ 2 = ‖u j‖ * (1 / 4) := by
      rw [← normrad j]
      ring
    simp_rw [h₁]
    have hn' (j : ι) : ‖u j‖ = Real.sqrt (3 / 4) := by
      rw [← hu j, Real.sqrt_sq (norm_nonneg _)]
    calc
      _ ≤ ∑ j, w j * (‖u j‖ * ‖L.adjoint (u j)‖) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (cross (u j)) (hw j).le
      _ ≤ ∑ j, w j * (‖u j‖ * (1 / 4 + ⟪u j, C⟫)) := by
        exact Finset.sum_le_sum fun j _ =>
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (hL j) (norm_nonneg _)) (hw j).le
      _ = _ := by
        simp_rw [hn', mul_add, Finset.sum_add_distrib]
        have h₀ : ∑ j, w j * (Real.sqrt (3 / 4) * ⟪u j, C⟫) = 0 := by
          calc
            _ = ∑ j, Real.sqrt (3 / 4) * (w j * ⟪u j, C⟫) := by
              apply Finset.sum_congr rfl
              intro j _
              ring
            _ = 0 := by rw [← Finset.mul_sum, hfirst C, mul_zero]
        rw [h₀, add_zero]
  have hd : |L.det| = ∏ i, s i := by
    apply (sq_eq_sq₀ (abs_nonneg _) (Finset.prod_nonneg fun i _ => hsn i)).mp
    rw [sq_abs, ← Finset.prod_pow]
    simp_rw [hs]
    have he : A.det = ∏ i, a i := by
      rw [← LinearMap.det_toMatrix b.toBasis]
      change (LinearMap.toMatrix _ _ A).det = _
      rw [hA.toMatrix_eigenvectorBasis (n := n) rfl, Matrix.det_diagonal]
      rfl
    rw [← he]
    change L.det ^ 2 = (L.comp L.adjoint).det
    rw [LinearMap.det_comp, det_adj L b, pow_two]
  have hss : ∑ i, s i / inradius ≤ ∑ _ : Fin n, (1 : ℝ) := by
    rw [← Finset.sum_div, div_le_iff₀ radius_pos, Finset.sum_mul]
    simpa using sum_s
  have hp := product_bound (fun i => s i / inradius)
    (fun i => div_nonneg (hsn i) radius_pos.le) hss
  have hprod : (∏ i, s i / inradius) = |L.det| / inradius ^ n := by
    rw [Finset.prod_div_distrib, hd, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [hprod] at hp
  have hr : 0 < inradius ^ n := pow_pos radius_pos _
  refine ⟨by simpa using (div_le_iff₀ hr).mp hp.1, ?_⟩
  intro he
  have hquot : |L.det| / inradius ^ n = 1 := by rw [he, div_self hr.ne']
  have hsi (i : Fin n) : s i = inradius := by
    simpa using (div_eq_iff radius_pos.ne').mp (hp.2 hquot i)
  have hai (i : Fin n) : a i = inradius ^ 2 := by rw [← hs i, hsi]
  have hAdj (x : E) : ‖L.adjoint x‖ = inradius * ‖x‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (mul_nonneg radius_pos.le (norm_nonneg _))).mp
    rw [← formA, mul_pow, ← pars x, Finset.mul_sum]
    simp_rw [hai]
  have hpos (j : ι) : 0 ≤ ⟪u j, C⟫ := by
    have h := hL j
    rw [hAdj, mul_comm inradius, normrad] at h
    linarith
  have hz (j : ι) : ⟪u j, C⟫ = 0 := by
    have h := (Finset.sum_eq_zero_iff_of_nonneg
      (fun j (_ : j ∈ Finset.univ) => mul_nonneg (hw j).le (hpos j))).mp
      (hfirst C) j (Finset.mem_univ j)
    exact (mul_eq_zero.mp h).resolve_left (hw j).ne'
  have hc : C = 0 := by
    have h := hsecond C
    simp [hz] at h
    have h₀ : ‖C‖ * ‖C‖ = 0 := by simpa only [pow_two] using h.symm
    exact norm_eq_zero.mp ((mul_eq_zero.mp h₀).elim id id)
  refine ⟨hc, ?_⟩
  have hAx (x : E) : A x = inradius ^ 2 • x := by
    apply b.repr.injective
    ext i
    simp only [b.repr_apply_apply, coeff, hai, real_inner_smul_right]
  have hsur : Function.Surjective L.adjoint := by
    apply LinearMap.injective_iff_surjective.mp
    intro x y h
    have hz' : ‖L.adjoint (x - y)‖ = 0 := by rw [map_sub, h, sub_self, norm_zero]
    rw [hAdj] at hz'
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz').resolve_left radius_pos.ne'))
  intro x
  obtain ⟨y, rfl⟩ := hsur x
  change ‖A y‖ = _
  rw [hAx, hAdj, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  ring

end Spectral

section Conclusion

variable {K : Type} [RCLike K]

lemma ellipsoid_member (C : traceless K) (L : traceless K →ₗ[ℝ] traceless K)
    (ρ : Mat K) :
    ρ ∈ ellipsoid C L ↔ ∃ X : traceless K, ‖X‖ ≤ 1 ∧
      (1 / 4 : ℝ) • (1 : Mat K) + C.val + (L X).val = ρ := by
  unfold ellipsoid
  rw [Set.mem_image]
  apply exists_congr
  intro X
  apply and_congr_left
  intro _
  change hsNormSq X.val ≤ 1 ↔ ‖X‖ ≤ 1
  rw [← norm_hs]
  constructor
  · intro h
    exact nonneg_le_nonneg_of_sq_le_sq (a := ‖X‖) (b := 1) (by norm_num)
      (by simpa only [pow_two, one_mul] using h)
  · intro h
    nlinarith [norm_nonneg X]

lemma ball_apply (X : traceless K) : ballMap K X = inradius • X := rfl

lemma ball_det : |LinearMap.det (ballMap K)| = inradius ^ Module.finrank ℝ (traceless K) := by
  simp [ballMap, abs_of_nonneg (pow_nonneg radius_pos.le _)]

lemma norm_shape_eq (L : traceless K →ₗ[ℝ] traceless K)
    (h : ∀ X, ‖L X‖ = inradius * ‖X‖) :
    ellipsoid 0 L = ellipsoid (0 : traceless K) (ballMap K) := by
  have hsur : Function.Surjective L := by
    apply LinearMap.injective_iff_surjective.mp
    intro x y he
    have hz : ‖L (x - y)‖ = 0 := by rw [map_sub, he, sub_self, norm_zero]
    rw [h] at hz
    exact sub_eq_zero.mp (norm_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left radius_pos.ne'))
  ext ρ
  rw [ellipsoid_member, ellipsoid_member]
  constructor
  · rintro ⟨X, hX, rfl⟩
    refine ⟨inradius⁻¹ • L X, ?_, ?_⟩
    · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr radius_pos), h,
        ← mul_assoc, inv_mul_cancel₀ radius_pos.ne', one_mul]
      exact hX
    · rw [ball_apply, smul_smul, mul_inv_cancel₀ radius_pos.ne', one_smul]
  · rintro ⟨X, hX, rfl⟩
    obtain ⟨Y, hY⟩ := hsur (ballMap K X)
    refine ⟨Y, ?_, by rw [hY]⟩
    have he := h Y
    rw [hY, ball_apply, norm_smul, Real.norm_eq_abs, abs_of_pos radius_pos] at he
    rwa [← (mul_left_cancel₀ radius_pos.ne' he)]

set_option maxHeartbeats 1000000 in
lemma john {ι : Type} [Fintype ι] (F : Frame K ι) : JohnEqInsphere K := by
  constructor
  · intro ρ hρ
    obtain ⟨X, hX, rfl⟩ := (ellipsoid_member _ _ _).mp hρ
    simpa only [Submodule.coe_zero, add_zero, ball_apply] using sphere_state X hX
  intro C L hL
  let u := fun i => contact (F.vec i)
  have he (i : ι) (X : traceless K) : ⟪u i, X⟫ = eval (F.vec i) X.val := contact_inner _ _
  have hn (i : ι) : ‖u i‖ ^ 2 = 3 / 4 := by
    change ‖contact (F.vec i)‖ ^ 2 = _
    rw [contact_norm, F.unit, one_pow, mul_one]
  have hw (i : ι) : ‖L.adjoint (u i)‖ ≤ 1 / 4 + ⟪u i, C⟫ := by
    apply support_bound
    intro X hX
    have h := hL _ ((ellipsoid_member C L _).mpr ⟨X, hX, rfl⟩)
    have hh := h.2.1 (F.vec i)
    change 0 ≤ eval (F.vec i) ((1 / 4 : ℝ) • (1 : Mat K) + C.val + (L X).val) at hh
    rwa [eval_add, eval_add, eval_smul, eval_one, F.unit, mul_one, ← he, ← he] at hh
  have hs₁ (X : traceless K) : ∑ i, F.w i * ⟪u i, X⟫ = 0 := by
    simpa only [he] using F.first X
  have hs₂ (X : traceless K) : ∑ i, F.w i * ⟪u i, X⟫ ^ 2 = ‖X‖ ^ 2 := by
    simpa only [he, norm_hs] using F.second X
  have hd := frame_bound u F.w F.pos hn hs₁ hs₂ C L hw
  rw [ball_det]
  refine ⟨hd.1, ?_⟩
  intro h
  obtain ⟨rfl, hnorm⟩ := hd.2 h
  exact norm_shape_eq L hnorm

end Conclusion

end OMA369287

theorem OMA.solution : type_of% @OMA.S_mo_369287.main := by
  exact ⟨OMA369287.john OMA369287.realFrame, OMA369287.john OMA369287.complexFrame⟩

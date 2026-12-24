import OMAStatements.S_mo_515160
import Mathlib

-- Credit: @pankajarm

open Filter
open scoped Topology

namespace OMA515160

open OMA.S_mo_515160

universe u

section dil

variable {K : ℕ} [NeZero K] {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

/-- The space of `H`-valued functions on a finite cyclic group. -/
abbrev Dil (K : ℕ) (H : Type u) : Type u := PiLp 2 (fun _ : ZMod K => H)

/-- Twisting a unitary by a cyclic shift. -/
noncomputable def dil (S : unitary (Operators H)) (α : ZMod K) :
    unitary (Operators (Dil K H)) :=
  Unitary.linearIsometryEquiv.symm
    ((LinearIsometryEquiv.piLpCongrRight 2 (fun _ : ZMod K => Unitary.linearIsometryEquiv S)).trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℂ H (Equiv.addRight α)))

lemma dil_apply (S : unitary (Operators H)) (α : ZMod K) (v : Dil K H) (t : ZMod K) :
    ((dil S α : unitary (Operators (Dil K H))) : Operators (Dil K H)) v t
      = (S : Operators H) (v (t - α)) := by
  unfold dil
  rw [Unitary.coe_symm_linearIsometryEquiv_apply]
  simp [LinearIsometryEquiv.piLpCongrLeft_apply, Equiv.piCongrLeft', sub_eq_add_neg]
  try rfl

lemma dil_pow_apply (S : unitary (Operators H)) (α : ZMod K) (n : ℕ) (v : Dil K H)
    (t : ZMod K) :
    (((dil S α : unitary (Operators (Dil K H))) : Operators (Dil K H)) ^ n) v t
      = ((S : Operators H) ^ n) (v (t - n * α)) := by
  induction n generalizing v t with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pow_succ, ContinuousLinearMap.mul_apply, ContinuousLinearMap.mul_apply, ih,
      dil_apply]
    have e1 : t - (n : ZMod K) * α - α = t - ((n + 1 : ℕ) : ZMod K) * α := by push_cast; ring
    rw [e1]

lemma dil_qcomm {q : ℂ} {S T : unitary (Operators H)} (h : QCommutes q S T) (α β : ZMod K) :
    QCommutes q (dil S α) (dil T β) := by
  unfold QCommutes at *
  ext v t
  have h1 := congrArg (fun L : Operators H => L (v (t - α - β))) h
  simp only [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply] at h1
  rw [ContinuousLinearMap.mul_apply, ContinuousLinearMap.smul_apply, PiLp.smul_apply,
    ContinuousLinearMap.mul_apply, dil_apply, dil_apply, dil_apply, dil_apply, h1]
  have e1 : t - α - β = t - β - α := by ring
  rw [e1]

lemma evaluate_dil_apply (S T : unitary (Operators H)) (α β : ZMod K) (p : AnalyticPolynomial)
    (v : Dil K H) (t : ZMod K) :
    evaluate (dil S α) (dil T β) p v t
      = ∑ e ∈ p.support, p e • ((S : Operators H) ^ e.1 * (T : Operators H) ^ e.2)
          (v (t - e.1 * α - e.2 * β)) := by
  unfold evaluate Finsupp.sum
  rw [ContinuousLinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [ContinuousLinearMap.smul_apply, PiLp.smul_apply, ContinuousLinearMap.mul_apply,
    dil_pow_apply, dil_pow_apply, ContinuousLinearMap.mul_apply]

/-- The key compression bound. -/
lemma compress {q : ℂ} {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B)
    (hp : UniversalNormLE.{u} q p B) {S T : unitary (Operators H)} (h : QCommutes q S T)
    (α β : ZMod K) (f g : ZMod K → ℂ) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∑ t, ‖f t‖ ^ 2 ≤ a ^ 2) (hg : ∑ t, ‖g t‖ ^ 2 ≤ b ^ 2) :
    ‖∑ e ∈ p.support, ((∑ t, g t * f (t - e.1 * α - e.2 * β)) * p e) •
        ((S : Operators H) ^ e.1 * (T : Operators H) ^ e.2)‖ ≤ a * b * B := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  set v : Dil K H := WithLp.toLp 2 (fun t => f t • x) with hv
  have hvn : ‖v‖ ≤ a * ‖x‖ := by
    rw [PiLp.norm_eq_of_L2]
    refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    have : ∀ t, ‖v t‖ ^ 2 = ‖f t‖ ^ 2 * ‖x‖ ^ 2 := fun t => by
      rw [hv]; simp only [norm_smul]; ring
    simp only [this]
    rw [← Finset.sum_mul, mul_pow]
    gcongr
  set w := evaluate (dil S α) (dil T β) p v with hw
  have hwn : ‖w‖ ≤ B * (a * ‖x‖) :=
    (ContinuousLinearMap.le_opNorm _ _).trans
      (mul_le_mul (hp _ _ _ (dil_qcomm h α β)) hvn (norm_nonneg _) hB)
  have key : (∑ e ∈ p.support, ((∑ t, g t * f (t - e.1 * α - e.2 * β)) * p e) •
        ((S : Operators H) ^ e.1 * (T : Operators H) ^ e.2)) x = ∑ t, g t • w t := by
    simp only [hw, evaluate_dil_apply, hv, ContinuousLinearMap.sum_apply,
      ContinuousLinearMap.smul_apply, map_smul, Finset.smul_sum, Finset.sum_mul, Finset.sum_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun e _ => ?_
    simp only [smul_smul]
    congr 1; ring
  rw [key]
  calc ‖∑ t, g t • w t‖ ≤ ∑ t, ‖g t‖ * ‖w t‖ :=
        (norm_sum_le _ _).trans (Finset.sum_le_sum fun t _ => (norm_smul _ _).le)
    _ ≤ √(∑ t, ‖g t‖ ^ 2) * √(∑ t, ‖w t‖ ^ 2) := Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ ≤ b * ‖w‖ := by
        rw [PiLp.norm_eq_of_L2 w]
        gcongr
        exact Real.sqrt_le_iff.mpr ⟨hb, hg⟩
    _ ≤ b * (B * (a * ‖x‖)) := by gcongr
    _ = a * b * B * ‖x‖ := by ring

end dil

/-- The trapezoidal multiplier, equal to `1` on `[0, N]` and to `0` on `[2N, ∞)`. -/
noncomputable def mu (N i : ℕ) : ℂ :=
  ∑ a ∈ Finset.range N, if a + i < 2 * N then (N : ℂ)⁻¹ else 0

lemma mu_one {N i : ℕ} (hN : 0 < N) (hi : i ≤ N) : mu N i = 1 := by
  unfold mu
  rw [Finset.sum_congr rfl (g := fun _ => (N : ℂ)⁻¹)]
  · have : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    simp [this]
  · intro a ha
    rw [if_pos]
    have := Finset.mem_range.mp ha
    omega

lemma mu_zero {N i : ℕ} (hi : 2 * N ≤ i) : mu N i = 0 := by
  unfold mu
  refine Finset.sum_eq_zero fun a _ => ?_
  rw [if_neg]; omega

lemma sum_zmod {M : Type*} [AddCommMonoid M] (K : ℕ) [NeZero K] (F : ℕ → M) :
    ∑ t : ZMod K, F t.val = ∑ a ∈ Finset.range K, F a := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne K)
  exact Fin.sum_univ_eq_sum_range F (n + 1)

lemma sum_zmod_ite {M : Type*} [AddCommMonoid M] (K N : ℕ) [NeZero K] (hN : N ≤ K) (F : ℕ → M) :
    ∑ t : ZMod K, (if t.val < N then F t.val else 0) = ∑ a ∈ Finset.range N, F a := by
  rw [sum_zmod K (fun a => if a < N then F a else 0), ← Finset.sum_filter]
  congr 1
  ext a
  simp only [Finset.mem_filter, Finset.mem_range]
  omega

lemma mu_eq {K N i : ℕ} [NeZero K] (h : N + i < K) :
    ∑ t : ZMod K, (if t.val < 2 * N then (N : ℂ)⁻¹ else 0) *
      (if (t - (i : ZMod K)).val < N then (1 : ℂ) else 0) = mu N i := by
  unfold mu
  rw [← sum_zmod_ite K N (by omega) (fun a => if a + i < 2 * N then (N : ℂ)⁻¹ else 0)]
  rw [← Equiv.sum_comp (Equiv.addRight (i : ZMod K))]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [show (Equiv.addRight (i : ZMod K)) t = t + (i : ZMod K) from rfl, add_sub_cancel_right]
  by_cases ht : t.val < N
  · have hi : ((i : ZMod K)).val = i := ZMod.val_natCast_of_lt (by omega)
    have : (t + (i : ZMod K)).val = t.val + i := by
      rw [ZMod.val_add_of_lt, hi]
      rw [hi]; omega
    simp only [this, if_pos ht, mul_one]
  · rw [if_neg ht, if_neg ht, mul_zero]

/-- Multiply coefficients by a function of the index. -/
noncomputable def cmul (m : ℕ × ℕ → ℂ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  p.sum fun e a => Finsupp.single e (m e * a)

section ev

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma evaluate_lin (S T : unitary (Operators H)) (p : AnalyticPolynomial) :
    evaluate S T p = Finsupp.linearCombination ℂ
      (fun e : ℕ × ℕ => (S : Operators H) ^ e.1 * (T : Operators H) ^ e.2) p := rfl

lemma evaluate_sum_single (S T : unitary (Operators H)) (p : AnalyticPolynomial)
    (φ : ℕ × ℕ → ℕ × ℕ) (m : ℕ × ℕ → ℂ) :
    evaluate S T (p.sum fun e a => Finsupp.single (φ e) (m e * a))
      = ∑ e ∈ p.support, (m e * p e) •
          ((S : Operators H) ^ (φ e).1 * (T : Operators H) ^ (φ e).2) := by
  rw [evaluate_lin, Finsupp.sum, map_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finsupp.linearCombination_single]

lemma evaluate_cmul (S T : unitary (Operators H)) (p : AnalyticPolynomial) (m : ℕ × ℕ → ℂ) :
    evaluate S T (cmul m p) = ∑ e ∈ p.support, (m e * p e) •
          ((S : Operators H) ^ e.1 * (T : Operators H) ^ e.2) :=
  evaluate_sum_single S T p id m

end ev

lemma cmul_apply (m : ℕ × ℕ → ℂ) (p : AnalyticPolynomial) (e : ℕ × ℕ) :
    cmul m p e = m e * p e := by
  unfold cmul
  rw [Finsupp.sum_apply, Finsupp.sum, Finset.sum_eq_single e]
  · simp
  · intro b _ hb
    simp [hb]
  · intro h
    simp [Finsupp.notMem_support_iff.mp h]

lemma norm_sums (K N : ℕ) [NeZero K] (hN : 0 < N) (hK : 2 * N ≤ K) :
    ∑ t : ZMod K, ‖(if t.val < N then (1 : ℂ) else 0)‖ ^ 2 ≤ (√N) ^ 2 ∧
    ∑ t : ZMod K, ‖(if t.val < 2 * N then (N : ℂ)⁻¹ else 0)‖ ^ 2 ≤ (2 / √N) ^ 2 := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  constructor
  · have : ∀ t : ZMod K, ‖(if t.val < N then (1 : ℂ) else 0)‖ ^ 2
        = if t.val < N then (1 : ℝ) else 0 := fun t => by split_ifs <;> simp
    simp only [this]
    rw [sum_zmod_ite K N (by omega) (fun _ => (1 : ℝ)), Real.sq_sqrt hN'.le]
    simp
  · have : ∀ t : ZMod K, ‖(if t.val < 2 * N then (N : ℂ)⁻¹ else 0)‖ ^ 2
        = if t.val < 2 * N then ((N : ℝ)⁻¹) ^ 2 else 0 := fun t => by split_ifs <;> simp
    simp only [this]
    rw [sum_zmod_ite K (2 * N) hK (fun _ => ((N : ℝ)⁻¹) ^ 2), div_pow, Real.sq_sqrt hN'.le]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    push_cast
    rw [div_eq_mul_inv]
    have : 2 * (N : ℝ) * (N : ℝ)⁻¹ ^ 2 = 2 * (N : ℝ)⁻¹ := by field_simp
    rw [this]
    have := inv_pos.mpr hN'
    linarith

lemma cmul_fst_bound {q : ℂ} {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B)
    (hp : UniversalNormLE.{u} q p B) {N : ℕ} (hN : 0 < N) :
    UniversalNormLE.{u} q (cmul (fun e => mu N e.1) p) (2 * B) := by
  intro H _ _ _ S T h
  set D := p.support.sup (fun e => e.1) with hD
  have hK : ∀ e ∈ p.support, N + e.1 < D + 2 * N + 1 := fun e he => by
    have : e.1 ≤ D := Finset.le_sup (f := fun e : ℕ × ℕ => e.1) he
    omega
  have hn := norm_sums (D + 2 * N + 1) N hN (by omega)
  have hN' : (0 : ℝ) < √N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have key := compress hB hp h (1 : ZMod (D + 2 * N + 1)) 0 _ _ (√N) (2 / √N) hN'.le
    (by positivity) hn.1 hn.2
  rw [evaluate_cmul]
  have e2 : √N * (2 / √N) * B = 2 * B := by field_simp
  rw [e2] at key
  convert key using 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← mu_eq (hK e he)]
  simp

lemma cmul_snd_bound {q : ℂ} {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B)
    (hp : UniversalNormLE.{u} q p B) {N : ℕ} (hN : 0 < N) :
    UniversalNormLE.{u} q (cmul (fun e => mu N e.2) p) (2 * B) := by
  intro H _ _ _ S T h
  set D := p.support.sup (fun e => e.2) with hD
  have hK : ∀ e ∈ p.support, N + e.2 < D + 2 * N + 1 := fun e he => by
    have : e.2 ≤ D := Finset.le_sup (f := fun e : ℕ × ℕ => e.2) he
    omega
  have hn := norm_sums (D + 2 * N + 1) N hN (by omega)
  have hN' : (0 : ℝ) < √N := Real.sqrt_pos.mpr (by exact_mod_cast hN)
  have key := compress hB hp h 0 (1 : ZMod (D + 2 * N + 1)) _ _ (√N) (2 / √N) hN'.le
    (by positivity) hn.1 hn.2
  rw [evaluate_cmul]
  have e2 : √N * (2 / √N) * B = 2 * B := by field_simp
  rw [e2] at key
  convert key using 2
  refine Finset.sum_congr rfl fun e he => ?_
  rw [← mu_eq (hK e he)]
  simp

/-- The high part in the first exponent, with the factor `U ^ N` removed. -/
noncomputable def highFst (q : ℂ) (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  p.sum fun e a => Finsupp.single (e.1 - N, e.2) (((1 - mu N e.1) * q ^ (N * e.2)) * a)

/-- The high part in the second exponent, with the factor `V ^ N` removed. -/
noncomputable def highSnd (N : ℕ) (p : AnalyticPolynomial) : AnalyticPolynomial :=
  p.sum fun e a => Finsupp.single (e.1, e.2 - N) ((1 - mu N e.2) * a)

section ev2

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma qcomm_pow_right {q : ℂ} {S T : unitary (Operators H)} (h : QCommutes q S T) (j : ℕ) :
    (S : Operators H) * (T : Operators H) ^ j
      = q ^ j • ((T : Operators H) ^ j * (S : Operators H)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    unfold QCommutes at h
    rw [pow_succ, ← mul_assoc, ih, smul_mul_assoc, mul_assoc, h, mul_smul_comm, smul_smul,
      ← mul_assoc, pow_succ]

lemma qcomm_pow {q : ℂ} {S T : unitary (Operators H)} (h : QCommutes q S T) (i j : ℕ) :
    (S : Operators H) ^ i * (T : Operators H) ^ j
      = q ^ (i * j) • ((T : Operators H) ^ j * (S : Operators H) ^ i) := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [pow_succ', mul_assoc, ih, mul_smul_comm, ← mul_assoc, qcomm_pow_right h, smul_mul_assoc,
      smul_smul, mul_assoc]
    congr 1
    rw [← pow_add]; congr 1; ring

lemma split_fst {q : ℂ} {S T : unitary (Operators H)} (h : QCommutes q S T) {N : ℕ}
    (hN : 0 < N) (p : AnalyticPolynomial) :
    evaluate S T p = evaluate S T (cmul (fun e => mu N e.1) p)
      + evaluate S T (highFst q N p) * (S : Operators H) ^ N := by
  unfold highFst
  rw [evaluate_cmul, evaluate_sum_single, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.1 ≤ N
  · simp [mu_one hN he]
  · have e1 : (S : Operators H) ^ e.1 * (T : Operators H) ^ e.2
        = q ^ (N * e.2) • ((S : Operators H) ^ (e.1 - N) * (T : Operators H) ^ e.2
            * (S : Operators H) ^ N) := by
      conv_lhs => rw [show e.1 = (e.1 - N) + N by omega]
      rw [pow_add, mul_assoc, qcomm_pow h, mul_smul_comm, mul_assoc]
    simp only [smul_mul_assoc]
    rw [e1, smul_smul, smul_smul, ← add_smul]
    congr 1; ring

lemma split_snd {S T : unitary (Operators H)} {N : ℕ}
    (hN : 0 < N) (p : AnalyticPolynomial) :
    evaluate S T p = evaluate S T (cmul (fun e => mu N e.2) p)
      + evaluate S T (highSnd N p) * (T : Operators H) ^ N := by
  unfold highSnd
  rw [evaluate_cmul, evaluate_sum_single, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : e.2 ≤ N
  · simp [mu_one hN he]
  · have e1 : (S : Operators H) ^ e.1 * (T : Operators H) ^ e.2
        = ((S : Operators H) ^ e.1 * (T : Operators H) ^ (e.2 - N)
            * (T : Operators H) ^ N) := by
      conv_lhs => rw [show e.2 = (e.2 - N) + N by omega]
      rw [pow_add, mul_assoc]
    simp only [smul_mul_assoc]
    rw [e1, ← add_smul]
    congr 1; ring

lemma norm_mul_unitary_pow (A : Operators H) (S : unitary (Operators H)) (N : ℕ) :
    ‖A * (S : Operators H) ^ N‖ = ‖A‖ := by
  rw [← SubmonoidClass.coe_pow]
  exact CStarRing.norm_mul_coe_unitary A (S ^ N)

end ev2

lemma highFst_bound {q : ℂ} {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B)
    (hp : UniversalNormLE.{u} q p B) {N : ℕ} (hN : 0 < N) :
    UniversalNormLE.{u} q (highFst q N p) (3 * B) := by
  intro H _ _ _ S T h
  have e : evaluate S T (highFst q N p) * (S : Operators H) ^ N
      = evaluate S T p - evaluate S T (cmul (fun e => mu N e.1) p) :=
    eq_sub_of_add_eq' (split_fst h hN p).symm
  rw [← norm_mul_unitary_pow _ S N, e]
  have h1 := hp H S T h
  have h2 := cmul_fst_bound hB hp hN H S T h
  linarith [norm_sub_le (evaluate S T p) (evaluate S T (cmul (fun e => mu N e.1) p))]

lemma highSnd_bound {q : ℂ} {p : AnalyticPolynomial} {B : ℝ} (hB : 0 ≤ B)
    (hp : UniversalNormLE.{u} q p B) {N : ℕ} (hN : 0 < N) :
    UniversalNormLE.{u} q (highSnd N p) (3 * B) := by
  intro H _ _ _ S T h
  have e : evaluate S T (highSnd N p) * (T : Operators H) ^ N
      = evaluate S T p - evaluate S T (cmul (fun e => mu N e.2) p) :=
    eq_sub_of_add_eq' (split_snd hN p).symm
  rw [← norm_mul_unitary_pow _ T N, e]
  have h1 := hp H S T h
  have h2 := cmul_snd_bound hB hp hN H S T h
  linarith [norm_sub_le (evaluate S T p) (evaluate S T (cmul (fun e => mu N e.2) p))]

section fin

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

lemma evaluate_smul (S T : unitary (Operators H)) (c : ℂ) (p : AnalyticPolynomial) :
    evaluate S T (c • p) = c • evaluate S T p := by
  simp only [evaluate_lin, map_smul]

lemma evaluate_sub (S T : unitary (Operators H)) (p p' : AnalyticPolynomial) :
    evaluate S T (p - p') = evaluate S T p - evaluate S T p' := by
  simp only [evaluate_lin, map_sub]

/-- The scaled form of the decay hypothesis. -/
lemma decay_scaled {q : ℂ} {U V : unitary (Operators H)} (hd : HasWeakPowerDecay q U V)
    (x y : H) {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ p : AnalyticPolynomial, UniversalNormLE.{u} q p C →
      ‖inner ℂ (evaluate U V p (((U : Operators H) ^ N) x)) y‖ < ε ∧
      ‖inner ℂ (evaluate U V p (((V : Operators H) ^ N) x)) y‖ < ε := by
  obtain ⟨N, hN⟩ := hd x y (ε / C) (by positivity)
  refine ⟨N + 1, by omega, fun p hp => ?_⟩
  have hs : UniversalNormLE.{u} q (((C : ℂ)⁻¹) • p) 1 := by
    intro K _ _ _ S T h
    rw [evaluate_smul, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le,
      inv_mul_le_iff₀ hC, mul_one]
    exact hp K S T h
  have := hN (N + 1) (by omega) _ hs
  simp only [evaluate_smul, ContinuousLinearMap.smul_apply, inner_smul_left, norm_mul,
    RCLike.norm_conj, norm_inv, Complex.norm_real, Real.norm_of_nonneg hC.le,
    inv_mul_lt_iff₀ hC] at this
  have e : C * (ε / C) = ε := by field_simp
  rwa [e] at this

/-- The low part of the calculus: a fixed finite sum. -/
noncomputable def lowSum (U V : unitary (Operators H)) (N : ℕ) (c : ℕ × ℕ → ℂ) : Operators H :=
  ∑ e ∈ Finset.range (2 * N) ×ˢ Finset.range (2 * N), (mu N e.2 * (mu N e.1 * c e)) •
    ((U : Operators H) ^ e.1 * (V : Operators H) ^ e.2)

lemma evaluate_low (U V : unitary (Operators H)) (N : ℕ) (p : AnalyticPolynomial) :
    evaluate U V (cmul (fun e => mu N e.2) (cmul (fun e => mu N e.1) p)) = lowSum U V N p := by
  unfold lowSum
  rw [evaluate, Finsupp.sum_of_support_subset (s := Finset.range (2 * N) ×ˢ Finset.range (2 * N))]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [cmul_apply, cmul_apply]
  · intro e he
    rw [Finsupp.mem_support_iff, cmul_apply, cmul_apply] at he
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range]
    constructor
    · by_contra hc
      exact he (by rw [mu_zero (not_lt.mp hc)]; ring)
    · by_contra hc
      exact he (by rw [mu_zero (not_lt.mp hc)]; ring)
  · intro e _
    simp

lemma lowSum_tendsto (U V : unitary (Operators H)) (N : ℕ) {c : ℕ → ℕ × ℕ → ℂ}
    {d : ℕ × ℕ → ℂ} (h : ∀ e, Tendsto (fun j => c j e) atTop (𝓝 (d e))) :
    Tendsto (fun j => lowSum U V N (c j)) atTop (𝓝 (lowSum U V N d)) := by
  unfold lowSum
  refine tendsto_finsetSum _ fun e _ => ?_
  exact (((h e).const_mul _).const_mul _).smul_const _

/-- The uniform splitting estimate. -/
lemma splitting {q : ℂ} {U V : unitary (Operators H)} (hq : QCommutes q U V)
    (hd : HasWeakPowerDecay q U V) {B : ℝ} (hB : 0 < B) (x y : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ p : AnalyticPolynomial, UniversalNormLE.{u} q p B →
      ‖inner ℂ (evaluate U V p x) y - inner ℂ (lowSum U V N p x) y‖ ≤ ε := by
  obtain ⟨N, hN0, hN⟩ := decay_scaled hd x y (C := 6 * B) (ε := ε / 2) (by positivity)
    (by positivity)
  refine ⟨N, fun p hp => ?_⟩
  have h1 : UniversalNormLE.{u} q (highFst q N p) (6 * B) := by
    intro K _ _ _ S T h
    exact (highFst_bound hB.le hp hN0 K S T h).trans (by linarith)
  have h2 : UniversalNormLE.{u} q (highSnd N (cmul (fun e => mu N e.1) p)) (6 * B) := by
    intro K _ _ _ S T h
    exact (highSnd_bound (by positivity) (cmul_fst_bound hB.le hp hN0) hN0 K S T h).trans
      (by linarith)
  have e1 := (hN _ h1).1
  have e2 := (hN _ h2).2
  have key : evaluate U V p x = lowSum U V N p x
      + evaluate U V (highSnd N (cmul (fun e => mu N e.1) p)) (((V : Operators H) ^ N) x)
      + evaluate U V (highFst q N p) (((U : Operators H) ^ N) x) := by
    conv_lhs => rw [split_fst hq hN0 p, split_snd hN0 (cmul (fun e => mu N e.1) p), evaluate_low]
    rfl
  rw [key, inner_add_left, inner_add_left, add_assoc, add_sub_cancel_left]
  exact (norm_add_le _ _).trans (by linarith [e1, e2])

end fin

theorem final {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (q : ℂ) (U V : unitary (Operators H)) (p : ℕ → ℕ → AnalyticPolynomial)
      (coeff : ℕ → ℕ × ℕ → ℂ)
      (hq : QCommutes q U V) (hd : HasWeakPowerDecay q U V)
      (hb : ∃ B : ℝ, 0 < B ∧ ∀ n j, UniversalNormLE.{u} q (p n j) B)
      (hc : ∀ (n : ℕ) (ε : ℝ), 0 < ε →
        ∃ N : ℕ, ∀ j ≥ N, ∀ k ≥ N, UniversalNormLE.{u} q (p n j - p n k) ε)
      (hco : ∀ n e, Tendsto (fun j => p n j e) atTop (𝓝 (coeff n e)))
      (hz : ∀ e, Tendsto (fun n => coeff n e) atTop (𝓝 0)) :
      ∃ A : ℕ → Operators H,
        (∀ n, Tendsto (fun j => evaluate U V (p n j)) atTop (𝓝 (A n))) ∧
        ∀ x y : H, Tendsto (fun n => inner ℂ (A n x) y) atTop (𝓝 0) := by
  obtain ⟨B, hB, hb⟩ := hb
  have hA : ∀ n, ∃ A : Operators H, Tendsto (fun j => evaluate U V (p n j)) atTop (𝓝 A) := by
    intro n
    refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε => ?_)
    obtain ⟨N, hN⟩ := hc n (ε / 2) (by positivity)
    refine ⟨N, fun j hj k hk => ?_⟩
    rw [dist_eq_norm, ← evaluate_sub]
    exact (hN j hj k hk H U V hq).trans_lt (by linarith)
  choose A hA using hA
  refine ⟨A, hA, fun x y => ?_⟩
  have hin : Continuous fun L : Operators H => (inner ℂ (L x) y : ℂ) := by fun_prop
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := splitting hq hd hB x y (ε := ε / 2) (by positivity)
  have h1 : ∀ n, ‖(inner ℂ (A n x) y : ℂ) - inner ℂ (lowSum U V N (coeff n) x) y‖ ≤ ε / 2 := by
    intro n
    refine le_of_tendsto (((hin.tendsto _).comp (hA n)).sub
      ((hin.tendsto _).comp (lowSum_tendsto U V N (hco n)))).norm
      (Eventually.of_forall fun j => ?_)
    exact hN (p n j) (hb n j)
  have h2 : Tendsto (fun n => (inner ℂ (lowSum U V N (coeff n) x) y : ℂ)) atTop (𝓝 0) := by
    have := (hin.tendsto _).comp (lowSum_tendsto U V N (d := fun _ => 0) hz)
    have e0 : lowSum U V N (fun _ => 0) = 0 := by simp [lowSum]
    rw [e0] at this
    simpa [Function.comp_def] using this
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp h2 (ε / 2) (by positivity)
  refine ⟨M, fun n hn => ?_⟩
  have h3 := hM n hn
  rw [dist_zero_right] at h3 ⊢
  have h4 := norm_add_le ((inner ℂ (A n x) y : ℂ) - inner ℂ (lowSum U V N (coeff n) x) y)
    (inner ℂ (lowSum U V N (coeff n) x) y)
  rw [sub_add_cancel] at h4
  linarith [h1 n]

end OMA515160

theorem OMA.solution : type_of% @OMA.S_mo_515160.main := by
  intro H _ _ _ q U V p coeff _ hq hd hb hc hco hz
  exact OMA515160.final q U V p coeff hq hd hb hc hco hz

import OMAStatements.S_mo_382934
open OMA.S_mo_382934
open Filter Topology ComplexConjugate

namespace OMA.Mo382934

abbrev Q := Quaternion ℝ

def qx (u : Q) : ℂ := ⟨u.re, u.imI⟩
def qy (u : Q) : ℂ := ⟨u.imJ, u.imK⟩
def pairQ (a b : ℂ) : Q := ⟨a.re, a.im, b.re, b.im⟩
def emb (a : ℂ) : Q := pairQ a 0
def diag (n : ℝ) : Q := pairQ 1 (n : ℂ)
def lp (u : Q) : WithLp 2 (ℂ × ℂ) := WithLp.toLp 2 (qx u, qy u)
noncomputable def mag (u : Q) : ℝ := ‖lp u‖

@[simp] lemma x_pair (a b : ℂ) : qx (pairQ a b) = a := rfl
@[simp] lemma y_pair (a b : ℂ) : qy (pairQ a b) = b := rfl
@[simp] lemma x_sub (a b : Q) : qx (a-b) = qx a-qx b := rfl
@[simp] lemma y_sub (a b : Q) : qy (a-b) = qy a-qy b := rfl
@[simp] lemma x_add (a b : Q) : qx (a+b) = qx a+qx b := rfl
@[simp] lemma y_add (a b : Q) : qy (a+b) = qy a+qy b := rfl
@[simp] lemma x_one : qx 1 = 1 := rfl
@[simp] lemma y_one : qy 1 = 0 := rfl
@[simp] lemma emb_one : emb 1 = 1 := rfl
@[simp] lemma emb_zero : emb 0 = 0 := rfl
lemma emb_neg (a : ℂ) : emb (-a) = -emb a := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_neg, Quaternion.imI_neg, Quaternion.imJ_neg, Quaternion.imK_neg] <;>
    simp [emb, pairQ]

@[simp] lemma emb_mul (a b : ℂ) : emb (a*b) = emb a * emb b := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [emb, pairQ, Complex.mul_re, Complex.mul_im]

lemma ns_coords (a : Q) : Quaternion.normSq a = ‖qx a‖^2 + ‖qy a‖^2 := by
  rw [Complex.sq_norm, Complex.sq_norm, Quaternion.normSq_def, Quaternion.re_mul]
  simp [qx, qy, Complex.normSq_apply]
  ring

lemma mag_sq (a : Q) : mag a ^ 2 = Quaternion.normSq a := by
  rw [mag, WithLp.prod_norm_eq_of_L2, Real.sq_sqrt (by positivity), ns_coords]
  rfl

lemma mag_nonneg (a : Q) : 0 ≤ mag a := norm_nonneg _
@[simp] lemma mag_zero : mag 0 = 0 := norm_zero

lemma mag_mul (a b : Q) : mag (a*b) = mag a * mag b := by
  have hh : mag (a*b)^2 = (mag a * mag b)^2 := by
    rw [mul_pow, mag_sq, mag_sq, mag_sq, map_mul]
  nlinarith [mag_nonneg (a*b), mul_nonneg (mag_nonneg a) (mag_nonneg b)]

lemma mag_emb (z : ℂ) : mag (emb z) = ‖z‖ := by
  have hh := mag_sq (emb z)
  rw [ns_coords] at hh
  simp only [emb, x_pair, y_pair, norm_zero, zero_pow (by decide : 2 ≠ 0), add_zero] at hh
  change mag (emb z) ^ 2 = ‖z‖ ^ 2 at hh
  nlinarith [mag_nonneg (emb z), norm_nonneg z]

lemma mag_add_le (a b : Q) : mag (a+b) ≤ mag a + mag b := by
  simpa only [mag, lp, x_add, y_add, ← Prod.mk_add_mk, WithLp.toLp_add] using
    (norm_add_le (lp a) (lp b))

lemma mag_sub_le (a b : Q) : mag (a-b) ≤ mag a + mag b := by
  simpa only [mag, lp, x_sub, y_sub, ← Prod.mk_sub_mk, WithLp.toLp_sub] using
    (norm_sub_le (lp a) (lp b))

lemma mag_eq_zero (a : Q) : mag a = 0 ↔ a = 0 := by
  constructor
  · intro h
    apply Quaternion.normSq_eq_zero.mp
    rw [← mag_sq, h, zero_pow (by decide)]
  · rintro rfl
    exact mag_zero

lemma mag_diag (n : ℝ) : |n| ≤ mag (diag n) := by
  have hh := mag_sq (diag n)
  rw [ns_coords] at hh
  simp only [diag, x_pair, y_pair, norm_one, one_pow, Complex.norm_real, Real.norm_eq_abs] at hh
  change mag (diag n) ^ 2 = 1 + |n| ^ 2 at hh
  nlinarith [mag_nonneg (diag n), abs_nonneg n]

lemma coord_le (a : Q) : ‖qx a‖ ≤ mag a ∧ ‖qy a‖ ≤ mag a := by
  have h := mag_sq a
  rw [ns_coords] at h
  constructor <;> nlinarith [norm_nonneg (qx a), norm_nonneg (qy a), mag_nonneg a]

lemma tail_bounds (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n)
    (lim : Tendsto t atTop (𝓝 0))
    (rec : ∀ n : ℕ, ((n : ℝ)+1)*t (n+1) ≤ t (n+2)+t n) :
    (∀ n ≥ 2, t (n+1) ≤ t n / 2) ∧ t 2 ≤ 2/3*t 1 ∧ t 1 ≤ 3*t 0 := by
  have hh (n : ℕ) (hn : 2 ≤ n) : t (n+1) ≤ t n / 2 := by
    by_contra! h
    have hp : 0 < t (n+1) := by linarith [ht n]
    have hstep (i : ℕ) (hi : 2 ≤ i) :
        t i < 2*t (i+1) → 0 < t (i+1) → t (i+1) < t (i+2) := by
      intro h₁ h₂
      have hi' : (2 : ℝ) ≤ i := by exact_mod_cast hi
      nlinarith [rec i]
    have all (k : ℕ) : t (n+1) ≤ t (n+1+k) ∧ t (n+k) < 2*t (n+1+k) := by
      induction k with
      | zero => simp only [Nat.add_zero, le_refl, true_and]; linarith
      | succ k ih =>
        have he : n+1+k = n+k+1 := by omega
        have he' : n+1+(k+1) = n+k+2 := by omega
        have hi₁ := ih.1
        have hi₂ := ih.2
        rw [he] at hi₁ hi₂
        have hs := hstep (n+k) (by omega) hi₂ (hp.trans_le hi₁)
        rw [he', show n+(k+1)=n+k+1 by omega]
        exact ⟨hi₁.trans hs.le, by linarith [ht (n+k+2)]⟩
    obtain ⟨N, hN⟩ := eventually_atTop.1 (lim.eventually (gt_mem_nhds hp))
    exact (not_lt_of_ge (all N).1) (hN (n+1+N) (by omega))
  refine ⟨hh, ?_, ?_⟩
  · have h₁ := rec 1
    norm_num at h₁
    linarith [hh 2 (by decide)]
  · have h₀ := rec 0
    have h₁ := rec 1
    norm_num at h₀ h₁
    linarith [hh 2 (by decide)]

lemma inverse_coords (p q : ℂ) (u : Q) :
    qx (-emb p * u⁻¹ * emb q) =
      -(p*q) * conj (qx u) / ((Quaternion.normSq u : ℝ) : ℂ) ∧
    qy (-emb p * u⁻¹ * emb q) =
      (p*conj q) * qy u / ((Quaternion.normSq u : ℝ) : ℂ) := by
  rw [Quaternion.inv_def, mul_smul_comm, smul_mul_assoc, ← emb_neg]
  constructor <;> apply Complex.ext <;>
    simp only [qx, qy, Quaternion.re_smul,
      Quaternion.imI_smul, Quaternion.imJ_smul, Quaternion.imK_smul,
      Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [emb, pairQ, Complex.neg_re, Complex.neg_im, div_eq_mul_inv, ← Complex.ofReal_inv, Complex.mul_re,
      Complex.mul_im, smul_eq_mul] <;> ring

lemma bad_sign (u d : ℕ → ℝ) (c : ℝ) (hc : 0 < c)
    (hd0 : ∀ n, 0 < d n) (hd : ∀ n ≥ 1, 1 ≤ d n)
    (hu : ∀ n ≥ 1, u n ≤ 1)
    (h : ∀ n, d n * d (n+1) * u n = -d (n+1)*c + u (n+2)) :
    u 0 < 0 := by
  by_contra! h0
  have h2 : c ≤ u 2 := by
    nlinarith [h 0, hd 1 (by decide), mul_nonneg (mul_nonneg (hd0 0).le (hd0 1).le) h0,
      mul_nonneg (sub_nonneg.mpr (hd 1 (by decide))) hc.le]
  have hall (k : ℕ) : ((k : ℝ)+1)*c ≤ u (2*k+2) := by
    induction k with
    | zero => simpa using h2
    | succ k ih =>
      have hn : 1 ≤ 2*k+2 := by omega
      have hn' : 1 ≤ 2*k+2+1 := by omega
      have hnon : 0 ≤ u (2*k+2) := le_trans (by positivity) ih
      have hm : 1 ≤ d (2*k+2)*d (2*k+2+1) := one_le_mul_of_one_le_of_one_le (hd _ hn) (hd _ hn')
      have hinc := mul_le_mul_of_nonneg_right hm hnon
      have hinc' := mul_le_mul_of_nonneg_right (hd _ hn') hc.le
      have hh := h (2*k+2)
      rw [show 2*(k+1)+2 = 2*k+2+2 by omega]
      push_cast
      linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (1/c)
  have hk' := (div_lt_iff₀ hc).mp hk
  nlinarith [hall k, hu (2*k+2) (by omega)]


lemma analyze (f : ℕ → Q) (p q : ℂ) (e : ℝ)
    (hp : ‖p‖ = 1) (hq : ‖q‖ = 1) (he : |e| = 1)
    (lim : Tendsto (fun n => mag (f n)) atTop (𝓝 0))
    (rec : ∀ n : ℕ, emb p * f (n+2) - emb q * f n =
      diag (e*((n : ℝ)+1)) * f (n+1)) :
    (f 0 = 0 → ∀ n, f n = 0) ∧
    (f 0 ≠ 0 → ∃ (X : ℕ → Q) (d : ℕ → ℝ),
      X 0 * f 0 = emb p * f 1 ∧
      (∀ n, 0 < d n) ∧ (∀ n ≥ 1, 1 ≤ d n) ∧
      (∀ n ≥ 1, ‖qx (X n)‖ ≤ 2/3 ∧ ‖qy (X n)‖ ≤ 2/3) ∧
      (∀ n, d n = ‖1-qx (X (n+1))‖^2 +
                         ‖(e*((n : ℝ)+1) : ℝ) - qy (X (n+1))‖^2) ∧
      (∀ n, qx (X n) = -(p*q)*conj (1-qx (X (n+1))) / (d n : ℂ) ∧
            qy (X n) = (p*conj q)*((e*((n : ℝ)+1) : ℝ) - qy (X (n+1))) / (d n : ℂ))) := by
  let t (n : ℕ) := mag (f n)
  have mp : mag (emb p) = 1 := (mag_emb p).trans hp
  have mq : mag (emb q) = 1 := (mag_emb q).trans hq
  have b := tail_bounds t (fun n => mag_nonneg _) lim (fun n => by
    have hh := mag_sub_le (emb p * f (n+2)) (emb q * f n)
    rw [rec n, mag_mul, mag_mul, mag_mul, mp, mq, one_mul, one_mul] at hh
    have hd := mag_diag (e*((n : ℝ)+1))
    rw [abs_mul, he, one_mul, abs_of_nonneg (by positivity)] at hd
    exact (mul_le_mul_of_nonneg_right hd (mag_nonneg _)).trans hh)
  have step (n : ℕ) : t (n+1) ≤ 3*t n := by
    rcases n with _ | _ | n
    · exact b.2.2
    · linarith [b.2.1, mag_nonneg (f 1)]
    · linarith [b.1 (n+2) (by omega), mag_nonneg (f (n+2))]
  have forward (n : ℕ) (hn : f n = 0) : f (n+1) = 0 := by
    apply (mag_eq_zero _).mp
    have hs := step n
    change mag (f (n+1)) ≤ 3 * mag (f n) at hs
    rw [hn, mag_zero, mul_zero] at hs
    exact le_antisymm hs (mag_nonneg _)
  refine ⟨fun h n => Nat.rec h forward n, ?_⟩
  intro h0
  have hnz (n : ℕ) : f n ≠ 0 := by
    induction n with
    | zero => exact h0
    | succ n ih =>
      intro hh
      have hh' := rec n
      rw [forward _ hh, hh, mul_zero, mul_zero, zero_sub, neg_eq_zero] at hh'
      rcases mul_eq_zero.mp hh' with hq' | hf
      · rw [hq', mag_zero] at mq
        norm_num at mq
      · exact ih hf
  let X (n : ℕ) := emb p * f (n+1) * (f n)⁻¹
  let D (n : ℕ) := diag (e*((n : ℝ)+1)) - X (n+1)
  let d (n : ℕ) : ℝ := Quaternion.normSq (D n)
  have cancel (n : ℕ) : X n * f n = emb p * f (n+1) := by
    simp [X, mul_assoc, hnz]
  have mm (n : ℕ) : mag (X n) * t n = t (n+1) := by
    change mag (X n) * mag (f n) = mag (f (n+1))
    rw [← mag_mul, cancel, mag_mul, mp, one_mul]
  have xt (n : ℕ) (hn : 1 ≤ n) : mag (X n) ≤ 2/3 := by
    have ht : 0 < t n :=
      lt_of_le_of_ne (mag_nonneg _) (Ne.symm (mt (mag_eq_zero _).mp (hnz n)))
    apply (le_of_mul_le_mul_right ?_ ht)
    rw [mm]
    rcases n with _ | _ | n
    · omega
    · exact b.2.1
    · linarith [b.1 (n+2) (by omega)]
  have eqn (n : ℕ) : D n * f (n+1) = - (emb q * f n) := by
    dsimp [D]
    rw [sub_mul, cancel]
    rw [← rec n]
    abel
  have dn (n : ℕ) : D n ≠ 0 := by
    intro hz
    have hh := eqn n
    rw [hz, zero_mul] at hh
    have hh' := neg_eq_zero.mp hh.symm
    rcases mul_eq_zero.mp hh' with hq' | hf
    · rw [hq', mag_zero] at mq
      norm_num at mq
    · exact hnz _ hf
  refine ⟨X, d, cancel 0, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    exact lt_of_le_of_ne Quaternion.normSq_nonneg (Ne.symm
      (mt Quaternion.normSq_eq_zero.mp (dn n)))
  · intro n hn
    have hh := mag_add_le (D n) (X (n+1))
    have hh' : D n + X (n+1) = diag (e*((n : ℝ)+1)) := by simp [D]
    rw [hh'] at hh
    have hd := mag_diag (e*((n : ℝ)+1))
    rw [abs_mul, he, one_mul, abs_of_nonneg (by positivity)] at hd
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hm : 1 ≤ mag (D n) := by linarith [xt (n+1) (by omega)]
    dsimp [d]
    rw [← mag_sq]
    nlinarith
  · intro n hn
    exact ⟨(coord_le _).1.trans (xt n hn), (coord_le _).2.trans (xt n hn)⟩
  · intro n
    simp [d, D, ns_coords, diag]
  · intro n
    have heq : X n = -emb p * (D n)⁻¹ * emb q := by
      have hh := congrArg (fun u : Q => (D n)⁻¹ * u) (eqn n)
      simp only [← mul_assoc, inv_mul_cancel₀ (dn n), one_mul, mul_neg] at hh
      unfold X
      rw [hh]
      simp [mul_assoc, hnz, neg_mul, mul_neg]
    rw [heq]
    simpa [D, d, diag] using inverse_coords p q (D n)

lemma x_sign (x : ℕ → ℂ) (d : ℕ → ℝ) (w : ℂ) (hw : ‖w‖ = 1)
    (hd0 : ∀ n, 0 < d n) (hd : ∀ n ≥ 1, 1 ≤ d n)
    (hx : ∀ n ≥ 1, ‖x n‖ ≤ 2/3)
    (hr : ∀ n, x n = -w * conj (1-x (n+1)) / (d n : ℂ)) :
    (0 < w.im → (x 0).im < 0) ∧ (w.im < 0 → 0 < (x 0).im) := by
  have hnorm := Complex.sq_norm w
  rw [hw, Complex.normSq_apply] at hnorm
  have hmul : w * conj w = 1 := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith
  have hc (n : ℕ) : (d n : ℂ) * x n = -w * conj (1-x (n+1)) := by
    rw [hr n, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast (hd0 n).ne')]
  have htwo (n : ℕ) : (d n : ℂ) * (d (n+1) : ℂ) * x n =
      -(d (n+1) : ℂ)*w - 1 + x (n+2) := by
    calc
      _ = (d (n+1) : ℂ) * (-w * conj (1-x (n+1))) := by rw [← hc]; ring
      _ = -(d (n+1) : ℂ)*w + w * conj ((d (n+1) : ℂ) * x (n+1)) := by
        simp; ring
      _ = _ := by
        rw [hc]
        simp only [map_mul, map_neg, map_sub, map_one, starRingEnd_self_apply]
        linear_combination -(1-x (n+2))*hmul
  have hh (n : ℕ) := congrArg Complex.im (htwo n)
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    zero_mul, zero_add, add_zero, Complex.add_im, Complex.sub_im, Complex.neg_re,
    Complex.neg_im, Complex.one_im, sub_zero, neg_zero] at hh
  have hb (n : ℕ) (hn : n ≥ 1) := (Complex.abs_im_le_norm (x n)).trans (hx n hn)
  constructor
  · intro h
    exact bad_sign (fun n => (x n).im) d w.im h hd0 hd
      (fun n hn => by linarith [(le_abs_self _).trans (hb n hn)])
      (fun n => by linarith only [hh n])
  · intro h
    have h' := bad_sign (fun n => -(x n).im) d (-w.im) (by linarith) hd0 hd
      (fun n hn => by linarith [(neg_le_abs _).trans (hb n hn)])
      (fun n => by linear_combination -hh n)
    exact neg_neg_iff_pos.mp h'


lemma pair_mul (a b c d : ℂ) :
    pairQ a b * pairQ c d = pairQ (a*c-b*conj d) (a*d+b*conj c) := by
  apply Quaternion.ext <;>
    simp only [Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul] <;>
    simp [pairQ, Complex.mul_re, Complex.mul_im] <;> ring

lemma unit_mul_conj (z : ℂ) (h : ‖z‖ = 1) : z * conj z = 1 := by
  have hh := Complex.sq_norm z
  rw [h, Complex.normSq_apply] at hh
  apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> nlinarith

lemma recQ (z : ℂ) (a b : ℤ → ℂ) (hz : ‖z‖ = 1) (hr : Recurs z a b)
    (n : ℤ) :
    emb z * pairQ (a (n+1)) (-conj (b (n+1))) -
    emb (z*z) * pairQ (a (n-1)) (-conj (b (n-1))) =
    diag n * pairQ (a n) (-conj (b n)) := by
  have h := unit_mul_conj z hz
  have eq : pairQ (a (n+1)) (-conj (b (n+1))) =
      emb z * pairQ (a (n-1)) (-conj (b (n-1))) +
      emb (conj z) * (diag n * pairQ (a n) (-conj (b n))) := by
    obtain ⟨ha,hb⟩ := hr n
    simp only [emb, diag, pair_mul, zero_mul, sub_zero, add_zero, one_mul]
    apply Quaternion.ext
    all_goals
      simp only [Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add,
        Quaternion.imK_add]
      simp only [pairQ]
    · rw [ha]
      simp only [map_neg, starRingEnd_self_apply, sub_neg_eq_add, Complex.ofReal_intCast]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im] <;> ring
    · rw [ha]
      simp only [map_neg, starRingEnd_self_apply, sub_neg_eq_add, Complex.ofReal_intCast]
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
    · rw [hb]
      simp only [map_sub, map_add, map_neg, map_mul, starRingEnd_self_apply,
        map_intCast, Complex.ofReal_intCast]
      simp [Complex.add_re, Complex.mul_re, Complex.mul_im] <;> ring
    · rw [hb]
      simp only [map_sub, map_add, map_neg, map_mul, starRingEnd_self_apply,
        map_intCast, Complex.ofReal_intCast]
      simp [Complex.add_im, Complex.mul_re, Complex.mul_im] <;> ring
  rw [eq, mul_add, ← mul_assoc, ← emb_mul, ← mul_assoc, ← emb_mul, h, emb_one, one_mul]
  abel

lemma mag_lim {ι : Type*} {l : Filter ι} {a b : ι → ℂ}
    (ha : Tendsto a l (𝓝 0)) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun n => mag (pairQ (a n) (-conj (b n)))) l (𝓝 0) := by
  have hc : Tendsto (fun n => -conj (b n)) l (𝓝 0) := by
    simpa using (Complex.continuous_conj.continuousAt.tendsto.comp hb).neg
  have hd := ha.prodMk_nhds hc
  have hh := ((WithLp.prod_continuous_toLp 2 ℂ ℂ).norm.continuousAt.tendsto).comp hd
  simpa [mag, lp, Function.comp_def] using hh

lemma div_coord_re (x y : ℂ) (d : ℝ) (hd : 0 < d) (h : x = y/(d : ℂ)) :
    d*x.re = y.re := by
  have h' : (d : ℂ)*x = y := by
    rw [h, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  simpa [Complex.mul_re] using congrArg Complex.re h'

lemma div_coord_im (x y : ℂ) (d : ℝ) (hd : 0 < d) (h : x = y/(d : ℂ)) :
    d*x.im = y.im := by
  have h' : (d : ℂ)*x = y := by
    rw [h, mul_comm, div_mul_cancel₀ _ (by exact_mod_cast hd.ne')]
  simpa [Complex.mul_im] using congrArg Complex.im h'

lemma small_real (x y : ℕ → ℂ) (d : ℕ → ℝ) (e : ℝ) (he : e = 1 ∨ e = -1)
    (hd : ∀ n, 0 < d n) (hy : ‖y 2‖ ≤ 2/3)
    (hD : d 0 = ‖1-x 1‖^2 + ‖(e : ℂ)-y 1‖^2)
    (hx : x 0 = conj (1-x 1) / (d 0 : ℂ))
    (hr : y 1 = -((2*e : ℝ) - y 2) / (d 1 : ℂ)) : (x 0).re < 1/2 := by
  have hh := div_coord_re _ _ _ (hd 1) hr
  simp only [Complex.neg_re, Complex.sub_re, Complex.ofReal_re] at hh
  have hy2 := (Complex.abs_re_le_norm (y 2)).trans hy
  have hy1 : 1 < ‖(e : ℂ)-y 1‖ := by
    have hab := Complex.abs_re_le_norm ((e : ℂ)-y 1)
    simp only [Complex.sub_re, Complex.ofReal_re] at hab
    rcases he with he | he
    · have hp : (y 1).re < 0 := by
        have hprod : d 1 * (y 1).re < 0 := by
          rw [hh, he]
          linarith [(le_abs_self _).trans hy2]
        exact neg_of_mul_neg_right hprod (hd 1).le
      linarith [(le_abs_self _).trans hab]
    · have hp : 0 < (y 1).re := by
        have hprod : 0 < d 1 * (y 1).re := by
          rw [hh, he]
          linarith [(neg_le_abs _).trans hy2]
        exact pos_of_mul_pos_right hprod (hd 1).le
      linarith [(neg_le_abs _).trans hab]
  have hxx := Complex.abs_re_le_norm (1-x 1)
  simp only [Complex.sub_re, Complex.one_re] at hxx
  have hxx' : 1-(x 1).re ≤ ‖1-x 1‖ := (le_abs_self _).trans hxx
  have hy1' : 1 < ‖(e : ℂ)-y 1‖^2 := by nlinarith
  have hbound : 2*(1-(x 1).re) < d 0 := by
    rw [hD]
    nlinarith [sq_nonneg (‖1-x 1‖-1)]
  have out := div_coord_re _ _ _ (hd 0) hx
  simp at out
  by_contra! h
  have hm := mul_le_mul_of_nonneg_left h (hd 0).le
  linarith

lemma im_first (y r : ℂ) (d e : ℝ) (hd : 0 < d) (hr : ‖r‖ = 1)
    (hy : ‖y‖ ≤ 2/3) (v : ℂ)
    (hv : v = r*((e : ℂ)-y)/(d : ℂ)) :
    (e*r.im < -2/3 → v.im < 0) ∧ (2/3 < e*r.im → 0 < v.im) := by
  have hh := div_coord_im _ _ _ hd hv
  rw [mul_sub] at hh
  simp only [Complex.sub_im, Complex.mul_im r (e : ℂ), Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, zero_add] at hh
  have hm := (Complex.abs_im_le_norm (r*y)).trans (by simpa [norm_mul, hr] using hy)
  constructor
  · intro h
    have hp : d*v.im < 0 := by linarith [(neg_le_abs _).trans hm]
    exact neg_of_mul_neg_right hp hd.le
  · intro h
    have hp : 0 < d*v.im := by linarith [(le_abs_self _).trans hm]
    exact pos_of_mul_pos_right hp hd.le

end OMA.Mo382934

open OMA.Mo382934

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_382934.main) := by
  rintro ⟨z,a,b,hz,hr,ha,hb,n,hn⟩
  let f (i : ℤ) := pairQ (a i) (-conj (b i))
  have base (i : ℤ) : emb z * f (i+1) - emb (z*z) * f (i-1) =
      diag (i : ℝ) * f i := recQ z a b hz hr i
  have en := emb_neg
  have zn : ‖z*z‖ = 1 := by rw [norm_mul, hz, mul_one]
  have lp : Tendsto (fun k : ℕ => mag (f k)) atTop (𝓝 0) :=
    (mag_lim ha.1 hb.1).comp (tendsto_natCast_atTop_atTop (R := ℤ))
  have lm : Tendsto (fun k : ℕ => mag (f (-(k : ℤ)))) atTop (𝓝 0) :=
    (mag_lim ha.2 hb.2).comp (tendsto_neg_atTop_atBot.comp
      (tendsto_natCast_atTop_atTop (R := ℤ)))
  have rp (k : ℕ) : emb z * f (↑(k+2) : ℤ) - emb (z*z) * f k =
      diag (1*((k : ℝ)+1)) * f (↑(k+1) : ℤ) := by
    have hh := base ((k : ℤ)+1)
    rw [show (k : ℤ)+1-1 = k by omega] at hh
    simpa [Nat.cast_add, add_assoc] using hh
  have rm (k : ℕ) : emb (-(z*z)) * f (-(↑(k+2) : ℤ)) - emb (-z) * f (-(k : ℤ)) =
      diag ((-1)*((k : ℝ)+1)) * f (-(↑(k+1) : ℤ)) := by
    have hh := base (-((k : ℤ)+1))
    rw [show -((k : ℤ)+1)+1 = -(k : ℤ) by omega,
      show -((k : ℤ)+1)-1 = -(↑(k+2) : ℤ) by push_cast; omega] at hh
    simpa [en, neg_mul, sub_eq_add_neg, add_comm, Nat.cast_add] using hh
  obtain ⟨zp, ap⟩ := analyze (fun k : ℕ => f k) z (z*z) 1 hz zn (by norm_num) lp rp
  obtain ⟨zm, am⟩ := analyze (fun k : ℕ => f (-(k : ℤ))) (-(z*z)) (-z) (-1)
    (by simpa using zn) (by simpa using hz) (by norm_num) lm rm
  have hf0 : f 0 ≠ 0 := by
    intro hh
    have hfn : f n = 0 := by
      cases n with
      | ofNat k => exact zp hh k
      | negSucc k =>
        have h := zm (by simpa using hh) (k+1)
        convert h using 2 <;> omega
    rcases hn with h | h
    · exact h (congrArg qx hfn)
    · apply h
      have hh' := congrArg qy hfn
      change -conj (b n) = 0 at hh'
      simpa using congrArg (starRingEnd ℂ) (neg_eq_zero.mp hh')
  obtain ⟨X,d,hX,dpos,dlarge,Xsmall,dform,Xform⟩ := ap hf0
  obtain ⟨Y,g,hY,gpos,glarge,Ysmall,gform,Yform⟩ := am (by simpa using hf0)
  have sum : X 0 + Y 0 = 1 := by
    have hh : (X 0 + Y 0) * f 0 = 1 * f 0 := by
      rw [add_mul]
      have hY' : Y 0 * f 0 = -(emb (z*z) * f (-1)) := by
        simpa [en, neg_mul] using hY
      have hX' : X 0 * f 0 = emb z * f 1 := hX
      rw [hX', hY', ← sub_eq_add_neg]
      have hd : diag 0 = 1 := rfl
      simpa [hd] using base 0
    exact mul_right_cancel₀ hf0 hh
  have sx : qx (X 0) + qx (Y 0) = 1 := by simpa using congrArg qx sum
  have sy : qy (X 0) + qy (Y 0) = 0 := by simpa using congrArg qy sum
  let w := z*z*z
  have hw : ‖w‖ = 1 := by simp [w, norm_mul, hz]
  have zx := unit_mul_conj z hz
  have px : z * conj (z*z) = conj z := by
    rw [map_mul, ← mul_assoc, zx, one_mul]
  have py : (-(z*z)) * conj (-z) = z := by
    rw [map_neg, neg_mul_neg, mul_assoc, zx, mul_one]
  have xr (k : ℕ) : qx (X k) = -w * conj (1-qx (X (k+1))) / (d k : ℂ) := by
    simpa [w, mul_assoc] using (Xform k).1
  have yr (k : ℕ) : qx (Y k) = -w * conj (1-qx (Y (k+1))) / (g k : ℂ) := by
    simpa [w] using (Yform k).1
  have xi := x_sign (fun k => qx (X k)) d w hw dpos dlarge (fun k hk => (Xsmall k hk).1) xr
  have yi := x_sign (fun k => qx (Y k)) g w hw gpos glarge (fun k hk => (Ysmall k hk).1) yr
  have si := congrArg Complex.im sx
  simp only [Complex.add_im, Complex.one_im] at si
  have wi : w.im = 0 := by
    rcases lt_trichotomy w.im 0 with h | h | h
    · linarith [xi.2 h, yi.2 h]
    · exact h
    · linarith [xi.1 h, yi.1 h]
  have root (u : ℂ) (hu : ‖u‖ = 1) (hi : u.im = 0) : u = 1 ∨ u = -1 := by
    have hs := Complex.sq_norm u
    rw [hu, Complex.normSq_apply, hi] at hs
    rcases mul_eq_zero.mp (show (u.re-1)*(u.re+1)=0 by nlinarith) with h | h
    · left
      apply Complex.ext <;> simp [hi] <;> linarith
    · right
      apply Complex.ext <;> simp [hi] <;> linarith
  have sr := congrArg Complex.re sx
  simp only [Complex.add_re, Complex.one_re] at sr
  rcases root w hw wi with h | h
  · have hx := div_coord_re _ _ _ (dpos 0) (xr 0)
    have hy := div_coord_re _ _ _ (gpos 0) (yr 0)
    norm_num [h] at hx hy
    have bx := (le_abs_self _).trans ((Complex.abs_re_le_norm (qx (X 1))).trans (Xsmall 1 (by decide)).1)
    have by' := (le_abs_self _).trans ((Complex.abs_re_le_norm (qx (Y 1))).trans (Ysmall 1 (by decide)).1)
    have hx' : (qx (X 0)).re < 0 := neg_of_mul_neg_right (by rw [hx]; linarith) (dpos 0).le
    have hy' : (qx (Y 0)).re < 0 := neg_of_mul_neg_right (by rw [hy]; linarith) (gpos 0).le
    linarith
  · by_cases hi : z.im = 0
    · have hz' : z = -1 := by
        rcases root z hz hi with z1 | z2
        · norm_num [w, z1] at h
        · exact z2
      have hx := small_real (fun n => qx (X n)) (fun n => qy (X n)) d 1 (Or.inl rfl)
        dpos (Xsmall 2 (by decide)).2
        (by simpa using dform 0)
        (by simpa [h] using xr 0)
        (by
          have hh := (Xform 1).2
          rw [px] at hh
          norm_num [hz'] at hh ⊢
          exact hh)
      have hy := small_real (fun n => qx (Y n)) (fun n => qy (Y n)) g (-1) (Or.inr rfl)
        gpos (Ysmall 2 (by decide)).2
        (by simpa using gform 0)
        (by simpa [h] using yr 0)
        (by
          have hh := (Yform 1).2
          rw [py] at hh
          norm_num [hz'] at hh ⊢
          exact hh)
      linarith
    · have heq : z.im * (3*z.re^2-z.im^2) = 0 := by
        simp only [w, Complex.mul_im, Complex.mul_re] at wi
        linear_combination wi
      have hrel := (mul_eq_zero.mp heq).resolve_left hi
      have hs := Complex.sq_norm z
      rw [hz, Complex.normSq_apply] at hs
      have hh : z.im < -(2/3) ∨ 2/3 < z.im := by
        by_contra! hn
        nlinarith [mul_nonneg (show 0 ≤ z.im+2/3 by linarith)
          (show 0 ≤ 2/3-z.im by linarith)]
      have sx' := im_first (qy (X 1)) (conj z) (d 0) 1 (dpos 0) (by simpa using hz)
        (Xsmall 1 (by decide)).2 (qy (X 0)) (by
          have hh := (Xform 0).2
          rw [px] at hh
          simpa using hh)
      have sy' := im_first (qy (Y 1)) z (g 0) (-1) (gpos 0) hz
        (Ysmall 1 (by decide)).2 (qy (Y 0)) (by
          have hh := (Yform 0).2
          rw [py] at hh
          simpa using hh)
      have si' := congrArg Complex.im sy
      simp only [Complex.add_im, Complex.zero_im] at si'
      rcases hh with hh | hh
      · linarith [sx'.2 (by simpa using neg_lt_neg hh), sy'.2 (by simpa using neg_lt_neg hh)]
      · linarith [sx'.1 (by simp only [one_mul, Complex.conj_im]; linarith), sy'.1 (by linarith)]

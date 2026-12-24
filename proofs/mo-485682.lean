import OMAStatements.S_mo_485682

noncomputable section
open Finset OMA.S_mo_485682
namespace Grid485682

variable {n N M k p : ℕ} {a h T : ℝ} {z : Fin n → ℂ}

lemma unitWave (t : ℝ) : ‖wave t‖ = 1 := by
  simp [wave, Complex.norm_exp]

lemma waveAdd (t u : ℝ) : wave (t+u) = wave t * wave u := by
  simp [wave, mul_add, Complex.exp_add]

def F (z : Fin n → ℂ) (t : ℝ) : ℂ :=
  ∑ i, wave ((z i).im * t) / z i

lemma normalizeSum (line : ∀ i, (z i).re = 1/2) (t : ℝ) :
    ‖S z (Real.exp t)‖ = Real.sqrt (Real.exp t) * ‖F z t‖ := by
  have eq : S z (Real.exp t) = (Real.sqrt (Real.exp t) : ℂ) * F z t := by
    unfold S F
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← mul_div_assoc, Complex.cpow_def_of_ne_zero (by exact_mod_cast (Real.exp_pos t).ne'),
      ← Complex.ofReal_log (Real.exp_pos t).le, Real.log_exp, ← Real.exp_half,
      Complex.ofReal_exp, wave, ← Complex.exp_add]
    congr 2
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, line] <;> ring
  rw [eq, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]

lemma mesh (z : Fin n → ℂ) (u v : ℝ) :
    ‖F z u‖ ≤ ‖F z v‖ + n * |u-v| := by
  have diff : ‖F z u - F z v‖ ≤ n * |u-v| := by
    unfold F
    rw [← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ _i : Fin n, |u-v| := by
        refine sum_le_sum fun i _ => ?_
        by_cases hi : z i = 0
        · simp [hi]
        rw [← sub_div, norm_div, div_le_iff₀ (norm_pos_iff.mpr hi)]
        have e : wave ((z i).im * u) - wave ((z i).im * v) =
            wave ((z i).im * v) * (wave ((z i).im * (u-v)) - 1) := by
          rw [mul_sub, mul_one, ← waveAdd]
          ring_nf
        rw [e, norm_mul, unitWave, one_mul]
        refine Real.norm_exp_I_mul_ofReal_sub_one_le.trans ?_
        rw [Real.norm_eq_abs, abs_mul, mul_comm]
        exact mul_le_mul_of_nonneg_left (Complex.abs_im_le_norm _) (abs_nonneg _)
      _ = _ := by simp
  linarith [(abs_le.mp (abs_norm_sub_norm_le (F z u) (F z v))).2]

lemma bucket {s : ℂ} (hs : |s.im| ≤ T) (hh : 0 < h) (ht : T * h < Real.pi)
    (hm : 0 < M) :
    bin M h s ∈ range M ∧ ‖remPhase M h s‖ ≤ step M := by
  have hd : 0 < step M := by unfold step; positivity
  have h1 := mul_le_mul_of_nonneg_right (abs_le.mp hs).1 hh.le
  have h2 := mul_le_mul_of_nonneg_right (abs_le.mp hs).2 hh.le
  have hy : 0 ≤ s.im * h + Real.pi := by linarith
  have hq := div_nonneg hy hd.le
  have lo : (bin M h s : ℝ) * step M ≤ s.im * h + Real.pi :=
    (le_div_iff₀ hd).mp (Nat.floor_le hq)
  have hi : s.im * h + Real.pi < ((bin M h s : ℝ) + 1) * step M :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  constructor
  · rw [mem_range, bin, Nat.floor_lt hq, div_lt_iff₀ hd]
    have me : (M : ℝ) * step M = 2 * Real.pi := by
      unfold step
      field_simp
    linarith
  · rw [remPhase, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr lo)]
    linarith

def base (M : ℕ) (a h : ℝ) (k : ℕ) (s : ℂ) : ℂ :=
  wave (s.im * a) / s * wave (k * (bin M h s * step M))

def poly (p : ℕ) (u : ℂ) : ℂ :=
  ∑ j ∈ range p, u ^ j / j.factorial

lemma expandEstimate (hb : ∀ i, bin M h (z i) ∈ range M) (a : ℝ) (p k : ℕ) :
    estimate z a h M p k =
    ‖∑ i, base M a h k (z i) * poly p (k * remPhase M h (z i))‖ := by
  have df (j : ℕ) : dft M (moment z a h M j) k =
      ∑ i, base M a h k (z i) * remPhase M h (z i) ^ j := by
    unfold dft moment
    refine Eq.trans ?_ (sum_fiberwise_of_maps_to
      (s := univ) (t := range M) (g := fun i => bin M h (z i)) (fun i _ => hb i)
      (fun i => base M a h k (z i) * remPhase M h (z i) ^ j))
    refine sum_congr rfl fun b _ => ?_
    rw [sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [base, (mem_filter.mp hi).2]
    ring
  unfold estimate poly
  simp_rw [df, sum_mul, mul_sum]
  rw [sum_comm]
  congr 1
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [mul_pow]
  ring

lemma expandF (z : Fin n → ℂ) (a h : ℝ) (M k : ℕ) :
    ‖F z (a + k * h)‖ =
    ‖∑ i, base M a h k (z i) * Complex.exp (k * remPhase M h (z i))‖ := by
  have eq : wave (k * Real.pi) * F z (a + k * h) =
      ∑ i, base M a h k (z i) * Complex.exp (k * remPhase M h (z i)) := by
    unfold F
    rw [mul_sum]
    refine sum_congr rfl fun i _ => ?_
    unfold base wave remPhase
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
    push_cast
    ring_nf
  rw [← eq, norm_mul, unitWave, one_mul]

lemma sample (hz : ∀ i, |(z i).im| ≤ T) (hh : 0 < h) (ht : T * h < Real.pi)
    (hm : 0 < M) (hn : (N : ℝ) * step M ≤ 1) (hp : 0 < p) (hk : k ≤ N) (a : ℝ) :
    |‖F z (a + k * h)‖ - estimate z a h M p k| ≤ err z p := by
  have hb := fun i => bucket (hz i) hh ht hm
  rw [expandF z a h M k, expandEstimate (fun i => (hb i).1)]
  refine (abs_norm_sub_norm_le _ _).trans ?_
  rw [← sum_sub_distrib, err, sum_mul]
  refine (norm_sum_le _ _).trans (sum_le_sum fun i _ => ?_)
  rw [← mul_sub, norm_mul]
  have nb : ‖base M a h k (z i)‖ = ‖z i‖⁻¹ := by
    rw [base, norm_mul, norm_div, unitWave, unitWave, one_div, mul_one]
  rw [nb]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hu : ‖(k : ℂ) * remPhase M h (z i)‖ ≤ 1 := by
    rw [norm_mul, Complex.norm_natCast]
    exact (mul_le_mul (by exact_mod_cast hk) (hb i).2 (norm_nonneg _) (Nat.cast_nonneg N)).trans hn
  refine (Complex.exp_bound hu hp).trans ?_
  exact mul_le_of_le_one_left (by positivity) (pow_le_one₀ (norm_nonneg _) hu)

lemma cover {t : ℝ} (ha : a ≤ t) (hb : t ≤ a + N * h) (hh : 0 < h) :
    ∃ k : ℕ, k ≤ N ∧ |t - (a + k * h)| ≤ h := by
  let k := ⌊(t-a)/h⌋₊
  have lo : (k : ℝ) * h ≤ t-a :=
    (le_div_iff₀ hh).mp (Nat.floor_le (div_nonneg (sub_nonneg.mpr ha) hh.le))
  have hi : t-a < ((k : ℝ)+1) * h :=
    (div_lt_iff₀ hh).mp (Nat.lt_floor_add_one _)
  have kn : (k : ℝ) ≤ N := (mul_le_mul_iff_left₀ hh).mp (by linarith)
  exact ⟨k, by exact_mod_cast kn, abs_le.mpr ⟨by linarith, by linarith⟩⟩

lemma bounds : enclosure := by
  intro T n z rh data a h N M p hh ht hm hn hp
  have hits (i : Fin n) : zerosUpTo T (z i) := (data.1 _).mpr ⟨i, rfl⟩
  have line := fun i => rh _ (hits i)
  have atGrid := fun (k : ℕ) (hk : k ≤ N) =>
    abs_le.mp (sample (fun i => (hits i).2.2) hh ht hm hn hp hk a)
  constructor
  · intro x hx hy
    have xp := (Real.exp_pos a).trans_le hx
    obtain ⟨k, hk, hd⟩ := cover (Real.le_log_iff_exp_le xp |>.mpr hx)
      (Real.log_le_iff_le_exp xp |>.mpr hy) hh
    have ub : estimate z a h M p k ≤ peak z a h N M p :=
      le_sup' (estimate z a h M p) (mem_range.mpr (Nat.lt_succ_of_le hk))
    have eq := normalizeSum line (Real.log x)
    rw [Real.exp_log xp] at eq
    rw [eq]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith [mesh z (Real.log x) (a + k * h), (atGrid k hk).2,
      mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg (α := ℝ) n)]
  · obtain ⟨k, hk, he⟩ := exists_mem_eq_sup' (s := range (N+1)) (by simp)
      (estimate z a h M p)
    have kn := Nat.le_of_lt_succ (mem_range.mp hk)
    refine ⟨Real.exp (a + k * h), Real.exp_le_exp.mpr (le_add_of_nonneg_right (by positivity)),
      Real.exp_le_exp.mpr (by gcongr), ?_⟩
    rw [normalizeSum line, peak, he]
    apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
    linarith [(atGrid k kn).1]

lemma orderError (z : Fin n → ℂ) {ε : ℝ} (he : 0 < ε) :
    2 * err z (orderP z ε) ≤ ε / 2 := by
  let W := ∑ i, ‖z i‖⁻¹
  let q := Nat.clog 2 ⌈8 * W / ε⌉₊
  let r := orderP z ε
  have hr : 1 ≤ r := by unfold r orderP; omega
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hw : 0 ≤ W := by unfold W; positivity
  have weight : ⌈8 * W / ε⌉₊ ≤ r.factorial := by
    calc
      _ ≤ 2 ^ q := Nat.le_pow_clog (by decide : 1 < 2) _
      _ ≤ 2 ^ q * q.factorial := Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)
      _ ≤ (2 * q).factorial := Nat.two_pow_mul_factorial_le_factorial_two_mul _
      _ ≤ r.factorial := Nat.factorial_le (Nat.le_succ _)
  have hw' : 8 * W ≤ (r.factorial : ℝ) * ε :=
    (div_le_iff₀ he).mp ((Nat.le_ceil _).trans (Nat.cast_le.mpr weight))
  have hfac : 0 < (r.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos r
  have hrp : 0 < (r : ℝ) := by linarith
  change 2 * (W * ((r.succ : ℝ) * ((r.factorial : ℝ) * r)⁻¹)) ≤ ε / 2
  rw [Nat.cast_succ, ← div_eq_mul_inv, ← mul_div_assoc, ← mul_div_assoc,
    div_le_iff₀ (mul_pos hfac hrp)]
  linarith only [mul_le_mul_of_nonneg_right hw' hrp.le,
    mul_le_mul_of_nonneg_left hr' hw]

lemma parameters (T : ℝ) (z : Fin n → ℂ) {L ε : ℝ} (hL : 0 < L) (he : 0 < ε) :
    let N := gridN T L ε n
    let h := L / N
    let M : ℕ := 2 ^ depth N
    let p := orderP z ε
    0 < h ∧ T * h < Real.pi ∧ 0 < M ∧ (N : ℝ) * step M ≤ 1 ∧ 0 < p ∧
    (N : ℝ) * h = L ∧ N + 1 ≤ M ∧ 2 * err z p + n * h ≤ ε := by
  let N := gridN T L ε n
  let M : ℕ := 2 ^ depth N
  have hn : 0 < N := Nat.succ_pos _
  have hn' : 0 < (N : ℝ) := by exact_mod_cast hn
  have hm : 0 < M := by unfold M; positivity
  have hm' : 0 < (M : ℝ) := by exact_mod_cast hm
  have big : 8 * N ≤ M := Nat.le_pow_clog (by decide : 1 < 2) _
  have bound : |T| * L + 2 * n * L / ε ≤ (N : ℝ) := by
    unfold N gridN
    rw [Nat.cast_add, Nat.cast_one]
    exact (Nat.le_ceil _).trans (le_add_of_nonneg_right zero_le_one)
  have freq : T * (L / N) ≤ 1 := by
    rw [← mul_div_assoc, div_le_iff₀ hn', one_mul]
    exact (mul_le_mul_of_nonneg_right (le_abs_self T) hL.le).trans
      ((le_add_of_nonneg_right (by positivity : 0 ≤ 2 * (n : ℝ) * L / ε)).trans bound)
  have meshBound : (n : ℝ) * (L / N) ≤ ε / 2 := by
    have small : 2 * n * L / ε ≤ (N : ℝ) :=
      (le_add_of_nonneg_left (by positivity : 0 ≤ |T| * L)).trans bound
    rw [← mul_div_assoc, div_le_iff₀ hn']
    linarith only [(div_le_iff₀ he).mp small]
  refine ⟨div_pos hL hn', freq.trans_lt (by linarith [Real.pi_gt_three]), hm, ?_,
    Nat.succ_pos _, ?_, ?_, (add_le_add (orderError z he) meshBound).trans (by linarith only)⟩
  · change (N : ℝ) * (2 * Real.pi / M) ≤ 1
    rw [← mul_div_assoc, div_le_iff₀ hm', one_mul]
    have big' : 8 * (N : ℝ) ≤ M := by exact_mod_cast big
    linarith only [big', mul_lt_mul_of_pos_left Real.pi_lt_four hn']
  · change (N : ℝ) * (L / N) = L
    field_simp
  · change N + 1 ≤ M
    omega


lemma pairs (f : ℕ → ℂ) (m : ℕ) :
    ∑ b ∈ range (2*m), f b =
      ∑ b ∈ range m, (f (2*b) + f (2*b+1)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.mul_succ, sum_range_succ, sum_range_succ, ih, sum_range_succ, add_assoc]

lemma period (m : ℕ) (hm : 0 < m) (v : ℕ → ℂ) (k : ℕ) :
    dft m v (k % m) = dft m v k := by
  unfold dft
  refine sum_congr rfl fun b _ => ?_
  have e : (k : ℝ) * (b * step m) =
      (k % m : ℕ) * (b * step m) + ((k / m * b : ℕ) : ℝ) * (2 * Real.pi) := by
    have eq : (k : ℝ) = (k % m : ℕ) + (m : ℝ) * (k / m : ℕ) := by
      exact_mod_cast (Nat.mod_add_div k m).symm
    conv => lhs; rw [eq]
    unfold step
    push_cast
    field_simp
  have one (l : ℕ) : wave (l * (2 * Real.pi)) = 1 := by
    unfold wave
    push_cast
    convert Complex.exp_nat_mul_two_pi_mul_I l using 2
    ring
  rw [e, waveAdd, one, mul_one]

lemma splitDFT (m : ℕ) (v : ℕ → ℂ) (k : ℕ) :
    dft (2*m) v k = dft m (fun b => v (2*b)) k +
      dft m (fun b => v (2*b+1)) k * wave (k * step (2*m)) := by
  have hs : step m = 2 * step (2*m) := by
    unfold step
    push_cast
    ring
  unfold dft
  rw [pairs, sum_mul, ← sum_add_distrib]
  refine sum_congr rfl fun b _ => ?_
  rw [mul_assoc, ← waveAdd, hs]
  push_cast
  ring_nf

lemma fftSpec (d : ℕ) (v : ℕ → ℂ) :
    (fft d v).1 = dft (2^d) v ∧ (fft d v).2 = 2 * 2^d * d := by
  induction d generalizing v with
  | zero =>
    constructor
    · funext k
      simp [fft, dft, wave]
    · simp [fft]
  | succ d ih =>
    obtain ⟨ee, ec⟩ := ih (fun b => v (2*b))
    obtain ⟨oe, oc⟩ := ih (fun b => v (2*b+1))
    simp only [fft, ee, oe, ec, oc]
    constructor
    · funext k
      rw [period _ (by positivity), period _ (by positivity), pow_succ', splitDFT]
    · rw [pow_succ]
      ring

lemma scatterEq (z : Fin n → ℂ) (a h : ℝ) (M j : ℕ) :
    scatter z a h M j = moment z a h M j := by
  have w (s : ℂ) : weight s a h M j = wave (s.im * a) / s * remPhase M h s ^ j := by
    induction j with
    | zero => simp [weight]
    | succ j ih => rw [weight, ih, pow_succ, mul_assoc]
  funext b
  rw [scatter, Finset.sum_apply, moment, sum_filter]
  refine sum_congr rfl fun i _ => ?_
  by_cases e : bin M h (z i) = b
  · simp [e, w]
  · simp [e]

lemma coeffEq (k j : ℕ) : coeff k j = (k : ℂ)^j / j.factorial := by
  induction j with
  | zero => simp [coeff]
  | succ j ih =>
    rw [coeff, ih, Nat.factorial_succ, pow_succ, Nat.cast_mul, mul_comm ((j+1 : ℕ) : ℂ),
      div_mul_eq_mul_div, div_div]

lemma batchEq (z : Fin n → ℂ) (a h : ℝ) (d j : ℕ) :
    (batch z a h d j).1 = dft (2^d) (moment z a h (2^d) j) := by
  rw [batch, (fftSpec _ _).1, scatterEq]

lemma fastEq (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) :
    fastPeak z a h N d p = peak z a h N (2^d) p := by
  unfold fastPeak peak estimate
  simp_rw [batchEq, coeffEq]

lemma workBound (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) (hn : N+1 ≤ 2^d)
    (hp : 0 < p) : work z a h N d p ≤ p * (2*n + 2^d * (2*d + 7)) := by
  simp only [work, batch, (fftSpec _ _).2, sum_const, card_univ, Fintype.card_fin,
    card_range, smul_eq_mul]
  have aux := Nat.mul_le_mul hn (show 4*p + 2 ≤ 6*p by omega)
  linarith only [aux]

lemma twiddleBound (d : ℕ) : twiddleWork d ≤ 8 * 2^d := by
  induction d with
  | zero => simp [twiddleWork]
  | succ d ih =>
    rw [twiddleWork, pow_succ]
    have pos : 0 < (2:ℕ)^d := by positivity
    omega

lemma totalBound (z : Fin n → ℂ) (a h : ℝ) (N d p : ℕ) (hn : N+1 ≤ 2^d)
    (hp : 0 < p) : totalWork z a h N d p ≤ p * (13*n + 2^d * (2*d + 15)) := by
  simp only [totalWork, sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have aux := Nat.mul_le_mul_right (8 * 2^d + 11*n) (show 1 ≤ p from hp)
  linarith only [twiddleBound d, aux, workBound z a h N d p hn hp]

end Grid485682
open Grid485682

theorem OMA.solution : type_of% @OMA.S_mo_485682.main := by
  refine ⟨bounds, ?_⟩
  intro T n z rh data a L ε hL he N h d M p U
  obtain ⟨hh, ht, hm, hn, hp, len, width, prec⟩ := parameters T z hL he
  change (N : ℝ) * h = L at len
  change 2 * err z p + n * h ≤ ε at prec
  have eq := fastEq z a h N d p
  obtain ⟨upper, lower⟩ := bounds T n z rh data a h N M p hh ht hm hn hp
  rw [len] at upper lower
  have cert : below z a L U := by
    unfold U
    rw [eq]
    exact upper
  refine ⟨hh, ht, hm, hn, hp, len, width, prec, ?_, workBound z a h N d p width hp,
    totalBound z a h N d p width hp, eq, cert, ?_, ?_⟩
  · intro j _
    exact ⟨scatterEq z a h M j, batchEq z a h d j, (fftSpec d _).2⟩
  · intro B hb
    obtain ⟨x, hx, hy, lo⟩ := lower
    have pos := Real.sqrt_pos.2 ((Real.exp_pos a).trans_le hx)
    have cmp := (mul_le_mul_iff_right₀ pos).mp (lo.trans (hb x hx hy))
    unfold U
    rw [eq]
    change peak z a h N M p + err z p + n * h ≤ B
    linarith only [cmp, prec]
  · intro B test x hx hy
    exact (cert x hx hy).trans (mul_le_mul_of_nonneg_left test (Real.sqrt_nonneg _))

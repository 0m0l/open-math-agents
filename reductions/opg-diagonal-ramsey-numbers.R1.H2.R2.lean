import OMAReductions.R_opg_diagonal_ramsey_numbers_R1

/-!
# A two-scale criterion for diagonal Ramsey growth

The two remaining estimates are upper bounds. The loss at doubling is
summable over dyadic blocks. At tripling it only has to tend to zero.

For any fixed relative accuracy, every sufficiently large ratio can be
rounded up to a product of powers of two and three with a bounded exponent
of three. Starting near the infimum of a tail, perform all doublings first.
The cost of these steps is bounded by a series tail. The bounded number
of triplings then costs arbitrarily little. Monotonicity of the unnormalized
logarithm fills the intervals between the products.
-/

namespace OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2

open Filter Topology OMA.S_opg_diagonal_ramsey_numbers

private def level (i : ℕ) := Nat.log 2 (3 ^ i)

private noncomputable def mant (i : ℕ) : ℝ := 3 ^ i / 2 ^ level i

private lemma mant_bounds (i : ℕ) : mant i ∈ Set.Icc (1 : ℝ) 2 := by
  unfold mant
  constructor
  · rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast Nat.pow_log_le_self 2 (by positivity : (3 : ℕ) ^ i ≠ 0)
  · rw [div_le_iff₀ (by positivity), mul_comm, ← pow_succ]
    exact_mod_cast (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (3 ^ i)).le

private lemma mant_ratio {i j : ℕ} (h : i < j) :
    mant j / mant i = (3 : ℝ) ^ (j - i) / 2 ^ (level j - level i) ∧
      mant j / mant i ≠ 1 := by
  have hl : level i ≤ level j :=
    Nat.log_mono_right (pow_le_pow_right₀ (by decide : 1 ≤ (3 : ℕ)) h.le)
  have he : mant j / mant i = (3 : ℝ) ^ (j - i) / 2 ^ (level j - level i) := by
    unfold mant
    rw [pow_sub₀ _ (by norm_num : (3 : ℝ) ≠ 0) h.le, pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hl]
    field_simp
  refine ⟨he, ?_⟩
  rw [he, ne_eq, div_eq_one_iff_eq (by positivity)]
  intro heq
  have heq' : (3 : ℕ) ^ (j - i) = 2 ^ (level j - level i) := by exact_mod_cast heq
  have hc := ((by decide : Nat.Coprime 3 2).pow_left (j-i)).pow_right (level j - level i)
  rw [← heq', Nat.coprime_self] at hc
  exact (one_lt_pow₀ (by decide : 1 < (3 : ℕ)) (by omega : j - i ≠ 0)).ne' hc

/-- Quotients of distinct mantissas approach one. In the descending
case, descend to just above one half and double once. -/
private lemma small_step {d : ℝ} (hd : 0 < d) :
    ∃ a b : ℕ, 1 < (3 : ℝ) ^ a / 2 ^ b ∧ (3 : ℝ) ^ a / 2 ^ b < 1 + d := by
  obtain ⟨x, hx, f, hf, ht⟩ := isCompact_Icc.tendsto_subseq mant_bounds
  have hx0 : x ≠ 0 := ne_of_gt (lt_of_lt_of_le zero_lt_one hx.1)
  have ht' : Tendsto (fun i => mant (f (i+1)) / mant (f i)) atTop (𝓝 1) := by
    have h := (ht.comp (tendsto_add_atTop_nat 1)).div ht hx0
    rw [div_self hx0] at h
    exact h
  have hlow : 1 / (1+d) < 1 := (div_lt_one (by linarith)).2 (by linarith)
  obtain ⟨i, hi, hi'⟩ := ((ht'.eventually (lt_mem_nhds hlow)).and
    (ht'.eventually (gt_mem_nhds (by linarith : 1 < 1+d)))).exists
  obtain ⟨he, hn⟩ := mant_ratio (hf (Nat.lt_succ_self i))
  rw [he] at hi hi' hn
  let a := f (i+1) - f i
  let b := level (f (i+1)) - level (f i)
  let r := (3 : ℝ) ^ a / 2 ^ b
  change r ≠ 1 at hn
  change 1 / (1+d) < r at hi
  rcases lt_or_gt_of_ne hn with hr | hr
  · have hr0 : 0 < r := by unfold r; positivity
    obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one
      (by norm_num : (0 : ℝ) < 1/2) (by norm_num) hr0 hr
    have hb : 0 < b := by
      by_contra! h
      have h' : b = 0 := by omega
      simp only [r, h', pow_zero, div_one] at hr
      exact (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3)).not_gt hr
    have hlt : (1 : ℝ)/2 < r ^ k := by
      apply lt_of_le_of_ne hk'
      intro hEq
      have hk0 : k ≠ 0 := by rintro rfl; norm_num at hEq
      rw [show r = (3 : ℝ) ^ a / 2 ^ b from rfl, div_pow, ← pow_mul, ← pow_mul,
        div_eq_div_iff (by norm_num) (by positivity), one_mul] at hEq
      have heq : (2 : ℕ) ^ (b*k) = 3 ^ (a*k) * 2 := by exact_mod_cast hEq
      have hdiv : 3 ∣ (2 : ℕ) ^ (b*k) := by
        rw [heq]
        exact dvd_mul_of_dvd_left (dvd_pow_self 3 (Nat.mul_ne_zero
          (Nat.sub_ne_zero_of_lt (hf (Nat.lt_succ_self i))) hk0)) _
      exact (by decide : ¬ 3 ∣ (2 : ℕ)) (Nat.prime_three.dvd_of_dvd_pow hdiv)
    have hk0 : 0 < k := by
      by_contra! h
      have hkz : k = 0 := by omega
      rw [hkz, zero_add, pow_one] at hk
      have hh := (mant_bounds (f (i+1))).1
      have hh' := (mant_bounds (f i)).2
      rw [← show mant (f (i+1)) / mant (f i) = r from he] at hk
      rw [div_lt_iff₀ (by linarith [(mant_bounds (f i)).1])] at hk
      linarith
    refine ⟨a*k, b*k - 1, ?_⟩
    have hbk : 1 ≤ b*k := Nat.mul_pos hb hk0
    rw [pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) hbk, pow_one, pow_mul, pow_mul,
      div_mul_eq_div_div, div_inv_eq_mul, ← div_pow]
    change 1 < r ^ k * 2 ∧ r ^ k * 2 < 1 + d
    rw [pow_succ] at hk
    have haux := (div_lt_iff₀ (by linarith : 0 < 1+d)).mp hi
    constructor
    · linarith
    · apply lt_of_mul_lt_mul_right _ hr0.le
      nlinarith
  · exact ⟨a, b, hr, hi'⟩

/-- A multiplicative net above a threshold. Only the exponent of two
needs to grow as the argument increases. -/
private lemma cover {d : ℝ} (hd : 0 < d) :
    ∃ B J : ℕ, ∀ x : ℝ, 2 ^ B ≤ x →
      ∃ u v : ℕ, v ≤ J ∧ x ≤ 2 ^ u * 3 ^ v ∧ 2 ^ u * 3 ^ v ≤ x * (1+d) := by
  obtain ⟨a, b, hr, hr'⟩ := small_step hd
  let r := (3 : ℝ) ^ a / 2 ^ b
  obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt 2 hr
  refine ⟨b*K, a*K, ?_⟩
  intro x hx
  have h2 : (1 : ℝ) < 2 := by norm_num
  obtain ⟨t, ht, ht'⟩ := exists_nat_pow_near ((one_le_pow₀ h2.le).trans hx) h2
  have htb : b*K ≤ t := by
    by_contra! h
    exact (pow_le_pow_right₀ h2.le h).not_gt (hx.trans_lt ht')
  have h0 : 0 < (2 : ℝ)^t := by positivity
  obtain ⟨l, hl, hl'⟩ := exists_nat_pow_near ((one_le_div h0).mpr ht) hr
  have hlK : l+1 ≤ K := by
    by_contra! h
    have hlt : x / 2 ^ t < 2 := by
      rw [div_lt_iff₀ h0, mul_comm, ← pow_succ]
      exact ht'
    exact hlt.not_ge (hK.le.trans ((pow_le_pow_right₀ hr.le (by omega : K ≤ l)).trans hl))
  refine ⟨t-b*(l+1), a*(l+1), Nat.mul_le_mul_left _ hlK, ?_⟩
  have he : (2 : ℝ) ^ (t-b*(l+1)) * 3 ^ (a*(l+1)) = r ^ (l+1) * 2^t := by
    rw [pow_sub₀ _ (by norm_num : (2 : ℝ) ≠ 0) ((Nat.mul_le_mul_left b hlK).trans htb)]
    unfold r
    rw [div_pow, ← pow_mul, ← pow_mul]
    field_simp
  rw [he]
  refine ⟨((div_lt_iff₀ h0).mp hl').le, ?_⟩
  rw [pow_succ, mul_right_comm]
  exact mul_le_mul ((le_div_iff₀ h0).mp hl) hr'.le (by unfold r; positivity) (h0.le.trans ht)

private noncomputable def rate (n : ℕ) : ℝ :=
  Real.log (diagonalRamsey n : ℝ) / (n : ℝ)

private lemma rate_nonneg (n : ℕ) : 0 ≤ rate n := by
  unfold rate
  apply div_nonneg _ (by positivity)
  by_cases h : diagonalRamsey n = 0
  · simp [h]
  exact Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h)

private lemma doubling (h : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ n : ℕ, 0 < n → rate (n * 2) ≤ rate n + e (Nat.log 2 n)) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n → ∀ u : ℕ, rate (n * 2^u) ≤ rate n + ε := by
  obtain ⟨e, e0, es, step⟩ := h
  let tail (i : ℕ) := ∑' k : ℕ, e (k+i)
  have split (i : ℕ) : tail i = e i + tail (i+1) := by
    have ht := ((summable_nat_add_iff i).mpr es).tsum_eq_zero_add
    simpa only [tail, zero_add, Nat.add_assoc, Nat.add_comm 1] using ht
  have iter (n : ℕ) (hn : 0 < n) (u : ℕ) :
      rate (n * 2^u) + tail (Nat.log 2 (n * 2^u)) ≤ rate n + tail (Nat.log 2 n) := by
    induction u with
    | zero => simp
    | succ u ih =>
      have hn' : 0 < n * 2^u := by positivity
      have hs : rate (n * 2^u * 2) ≤ rate (n * 2^u) + e (Nat.log 2 (n * 2^u)) :=
        step _ hn'
      rw [pow_succ, ← mul_assoc, Nat.log_mul_base (by decide) hn'.ne']
      rw [split (Nat.log 2 (n * 2^u))] at ih
      linarith
  obtain ⟨L, hL⟩ := eventually_atTop.1 ((tendsto_sum_nat_add e).eventually (gt_mem_nhds hε))
  refine ⟨2^L, by positivity, ?_⟩
  intro n hn u
  have hn0 : 0 < n := lt_of_lt_of_le (by positivity) hn
  have ht : tail (Nat.log 2 n) < ε := hL _ (Nat.le_log_of_pow_le (by decide) hn)
  have ht0 : 0 ≤ tail (Nat.log 2 (n * 2^u)) := tsum_nonneg fun _ => e0 _
  exact (le_add_of_nonneg_right ht0).trans ((iter n hn0 u).trans (by linarith))

private lemma tripling (h : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    rate (n * 3) ≤ rate n + ε) (J : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ v : ℕ, v ≤ J → rate (n * 3^v) ≤ rate n + ε := by
  let d := ε / ((J : ℝ) + 1)
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨N, hN⟩ := h d hd
  refine ⟨N, ?_⟩
  intro n hn
  have iter (v : ℕ) : rate (n * 3^v) ≤ rate n + v * d := by
    induction v with
    | zero => simp
    | succ v ih =>
      have hle : N ≤ n * 3^v := hn.trans (Nat.le_mul_of_pos_right _ (by positivity))
      have hs : rate (n * 3^v * 3) ≤ rate (n * 3^v) + d := hN _ hle
      rw [pow_succ, ← mul_assoc, Nat.cast_succ]
      linarith
  intro v hv
  apply (iter v).trans
  apply add_le_add_right
  calc
    _ ≤ ((J : ℝ) + 1) * d := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (by omega : v ≤ J + 1)) hd.le
    _ = ε := by unfold d; field_simp

private lemma ramsey_order {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) (hb : diagonalRamsey b ≠ 0) :
    diagonalRamsey a ≠ 0 ∧ diagonalRamsey a ≤ diagonalRamsey b := by
  unfold diagonalRamsey at hb ⊢
  have hs := Set.nonempty_iff_ne_empty.mpr (mt (fun he => Or.inr he) (mt Nat.sInf_eq_zero.mpr hb))
  have hcopy : (⊤ : SimpleGraph (Fin a)).IsContained (⊤ : SimpleGraph (Fin b)) :=
    (SimpleGraph.Embedding.completeGraph (Fin.castLEEmb hab)).isContained
  constructor
  · intro hz
    rcases Nat.sInf_eq_zero.mp hz with hf | he
    · rcases hf (⊥ : SimpleGraph (Fin 0)) with hc | hc <;>
        obtain ⟨f⟩ := hc <;> exact Fin.elim0 (f ⟨0, ha⟩)
    · obtain ⟨c, hc⟩ := hs
      exact Set.eq_empty_iff_forall_notMem.mp he c
        (fun G => (hc G).imp hcopy.trans hcopy.trans)
  · exact Nat.sInf_le (fun G => (Nat.sInf_mem hs G).imp hcopy.trans hcopy.trans)

private lemma compare_rate (hp : ∀ n : ℕ, 0 < n → diagonalRamsey n ≠ 0)
    {m p : ℕ} (hm : 0 < m) (hmp : m ≤ p) {d : ℝ} (hs : (p : ℝ) ≤ (m : ℝ) * (1+d)) :
    rate m ≤ rate p * (1+d) := by
  have hp0 := hm.trans_le hmp
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (hp m hm)) :
    (0 : ℝ) < diagonalRamsey m)
      (Nat.cast_le.mpr (ramsey_order hm hmp (hp p hp0)).2)
  rw [show rate m = Real.log (diagonalRamsey m : ℝ) / m from rfl, div_le_iff₀ (by positivity)]
  calc
    _ ≤ Real.log (diagonalRamsey p : ℝ) := hlog
    _ = rate p * p := by unfold rate; field_simp
    _ ≤ rate p * ((m : ℝ) * (1+d)) := mul_le_mul_of_nonneg_left hs (rate_nonneg _)
    _ = _ := by ring

/-- The first exponent may be required to exceed any prescribed threshold,
so that all the tripling steps take place far enough along the sequence. -/
private lemma scaled_cover {d : ℝ} (hd : 0 < d) (n : ℕ) (hn : 0 < n) :
    ∃ J : ℕ, ∀ T : ℕ, ∃ M : ℕ, ∀ m : ℕ, M ≤ m →
      ∃ u v : ℕ, T ≤ n * 2^u ∧ v ≤ J ∧ m ≤ n * 2^u * 3^v ∧
        ((n * 2^u * 3^v : ℕ) : ℝ) ≤ (m : ℝ) * (1+d) := by
  obtain ⟨B, J, hBJ⟩ := cover hd
  refine ⟨J, ?_⟩
  intro T
  let s := n * 2^T
  have hs : 0 < s := by unfold s; positivity
  have hs' : (0 : ℝ) < s := by exact_mod_cast hs
  refine ⟨2^B * s, ?_⟩
  intro m hm
  have hratio : (2 : ℝ)^B ≤ (m : ℝ) / s :=
    (le_div_iff₀ hs').mpr (by exact_mod_cast hm)
  obtain ⟨u, v, hv, hlo, hhi⟩ := hBJ _ hratio
  refine ⟨T+u, v, ?_, hv, ?_, ?_⟩
  · exact (Nat.lt_two_pow_self (n := T+u)).le.trans'
      (by omega : T ≤ T+u) |>.trans (Nat.le_mul_of_pos_left _ hn)
  · have h := (div_le_iff₀ hs').mp hlo
    rw [pow_add, ← mul_assoc, show n * 2^T = s from rfl, mul_assoc, mul_comm s]
    exact_mod_cast h
  · rw [pow_add, ← mul_assoc, show n * 2^T = s from rfl, mul_assoc, mul_comm s]
    push_cast
    calc
      _ ≤ (m / (s : ℝ) * (1+d)) * s := mul_le_mul_of_nonneg_right hhi hs'.le
      _ = _ := by field_simp

private lemma narrow_tail
    (h1 : ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
      ∀ n : ℕ, 0 < n → rate (n * 2) ≤ rate n + e (Nat.log 2 n))
    (h2 : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → rate (n * 3) ≤ rate n + ε)
    (hp : ∀ n : ℕ, 0 < n → diagonalRamsey n ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ j k : ℕ, M ≤ j → M ≤ k → rate j - rate k ≤ 4 * ε := by
  obtain ⟨N, hN, hd⟩ := doubling h1 hε
  let A := rate '' Set.Ici N
  have ha : A.Nonempty := ⟨rate N, N, Set.self_mem_Ici, rfl⟩
  have hb : BddBelow A := ⟨0, by
    rintro _ ⟨k, _, rfl⟩
    exact rate_nonneg k⟩
  obtain ⟨_, ⟨n, hn, rfl⟩, hnear⟩ :=
    exists_lt_of_csInf_lt ha (lt_add_of_pos_right (sInf A) hε)
  have hn0 := hN.trans_le hn
  let C := rate n + 2 * ε
  have hC : 0 < C := by unfold C; linarith [rate_nonneg n]
  let d := ε / C
  have hd0 : 0 < d := div_pos hε hC
  obtain ⟨J, hJ⟩ := scaled_cover hd0 n hn0
  obtain ⟨T, ht⟩ := tripling h2 J hε
  obtain ⟨M, hM⟩ := hJ T
  refine ⟨max M N, ?_⟩
  intro j k hj hk
  obtain ⟨u, v, hu, hv, hle, hscale⟩ := hM j (le_of_max_le_left hj)
  have hj0 := hN.trans_le (le_of_max_le_right hj)
  have hbound : rate (n * 2^u * 3^v) ≤ C := by
    unfold C
    linarith [ht _ hu v hv, hd n hn u]
  have hupper : rate j ≤ C + ε := by
    calc
      _ ≤ rate (n * 2^u * 3^v) * (1+d) := compare_rate hp hj0 hle hscale
      _ ≤ C * (1+d) := mul_le_mul_of_nonneg_right hbound (by positivity)
      _ = C + ε := by unfold d; field_simp
  have hlower : sInf A ≤ rate k := csInf_le hb ⟨k, le_of_max_le_right hk, rfl⟩
  unfold C at hupper
  linarith

/-- Summable upper errors at doubling, uniform within each dyadic block. -/
def H1 : Prop :=
  ∃ e : ℕ → ℝ, (∀ j, 0 ≤ e j) ∧ Summable e ∧
    ∀ n : ℕ, 0 < n →
      Real.log (diagonalRamsey (n * 2) : ℝ) / ((n * 2 : ℕ) : ℝ) ≤
        Real.log (diagonalRamsey n : ℝ) / (n : ℝ) + e (Nat.log 2 n)

/-- A one-sided sublinear logarithmic loss at tripling. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    Real.log (diagonalRamsey (n * 3) : ℝ) / ((n * 3 : ℕ) : ℝ) ≤
      Real.log (diagonalRamsey n : ℝ) / (n : ℝ) + ε

theorem main : H1 → H2 → OMA.R_opg_diagonal_ramsey_numbers_R1.H2 := by
  intro h1 h2 m
  have hpos : 0 < 1 / ((m : ℝ) + 1) := by positivity
  by_cases hp : ∀ n : ℕ, 0 < n → diagonalRamsey n ≠ 0
  · obtain ⟨M, hM⟩ := narrow_tail h1 h2 hp (div_pos hpos (by norm_num : (0 : ℝ) < 4))
    refine ⟨M, ?_⟩
    intro j k hj hk
    change |rate j - rate k| ≤ _
    rw [abs_le]
    constructor <;> linarith [hM j k hj hk, hM k j hk hj]
  · push Not at hp
    obtain ⟨n, hn, hz⟩ := hp
    have htail (k : ℕ) (hk : n ≤ k) : diagonalRamsey k = 0 := by
      by_contra h
      exact (ramsey_order hn hk h).1 hz
    refine ⟨n, ?_⟩
    intro j k hj hk
    simpa only [htail j hj, htail k hk, Nat.cast_zero, Real.log_zero, zero_div,
      sub_zero, abs_zero] using hpos.le

end OMA.R_opg_diagonal_ramsey_numbers_R1_H2_R2

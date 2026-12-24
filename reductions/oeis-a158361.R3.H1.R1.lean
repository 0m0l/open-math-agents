import OMAReductions.R_oeis_a158361_R3

-- Reduction oeis-a158361.R3.H1.R1 of step oeis-a158361.R3.H1
-- Credit: @0thomas
-- A signed divisor sum on (X,2X]. We prove the contribution of the
-- short logarithmic weight unconditionally, using Dirichlet series.
-- The two remaining terms are the integral of a partial Moebius sum
-- and its endpoint value. Centering at half the logarithm also gives
-- a separate identity for the original prime problem.

namespace OMA.R_oeis_a158361_R3_H1_R1

open Finset Filter ArithmeticFunction ArithmeticFunction.vonMangoldt
open scoped Topology

-- A positive logarithmically weighted residue forces positive sums on
-- arbitrarily large dyadic intervals. No uniformity in an AP modulus is used.

lemma bounded_prefix {f : ℕ → ℝ} (hf : ∀ n : ℕ, ¬ n.Prime → f n = 0)
    (M : ℕ) (h : ∀ X ≥ M, ∑ n ∈ Ioc X (2*X), f n ≤ 0) :
    ∃ C : ℝ, ∀ n, ∑ k ∈ range n, f k ≤ C := by
  let C := ∑ k ∈ range (2*M+6), |f k|
  refine ⟨C, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n ≤ 2*M+6
    · exact (sum_le_sum fun k _ => le_abs_self (f k)).trans
        (sum_le_sum_of_subset_of_nonneg (range_mono hn) fun k _ _ => abs_nonneg _)
    let X := n / 2
    have hX : M ≤ X := by dsimp [X]; omega
    have hx : 2 ≤ X := by dsimp [X]; omega
    have hs := h X hX
    rw [← Ico_add_one_add_one_eq_Ioc, sum_Ico_eq_sub _ (by omega)] at hs
    have hr := (sub_nonpos.mp hs).trans (ih (X+1) (by dsimp [X]; omega))
    rcases (show n = 2*X+1 ∨ n = 2*X by dsimp [X]; omega) with he|he
    · exact he.symm ▸ hr
    · have hp : ¬ (2*X).Prime := by
        intro hp
        have := (Nat.dvd_prime hp).mp (show 2 ∣ 2*X by simp)
        omega
      rw [sum_range_succ, hf _ hp, add_zero] at hr
      rwa [he]

lemma weighted_bound (f : ℕ → ℝ) (C : ℝ) (hc : ∀ n, ∑ k ∈ range n, f k ≤ C)
    (s : ℝ) (hs : 1 < s)
    (hsum : Summable fun n : ℕ => Real.log n / (n : ℝ)^s * f n) :
    ∑' n : ℕ, Real.log n / (n : ℝ)^s * f n ≤
      Real.log 2 / (2 : ℝ)^s * f 2 +
      Real.log 3 / (3 : ℝ)^s * (C - ∑ k ∈ range 3, f k) := by
  let w : ℕ → ℝ := fun k => Real.log k / (k : ℝ)^s
  have hw (k : ℕ) (hk : 3 ≤ k) : w (k+1) ≤ w k := by
    have hh : Real.exp s⁻¹ ≤ (k : ℝ) := calc
      _ ≤ Real.exp 1 := Real.exp_le_exp.mpr (inv_le_one_of_one_le₀ hs.le)
      _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      _ ≤ k := by exact_mod_cast hk
    have hkk : (k : ℝ) ≤ ((k+1 : ℕ) : ℝ) := by norm_cast; omega
    exact Real.log_div_self_rpow_antitoneOn (by linarith : 0 < s) hh (hh.trans hkk) hkk
  have hpart (n : ℕ) (hn : 3 ≤ n) :
      ∑ k ∈ range n, w k * f k + w n * (C - ∑ k ∈ range n, f k) ≤
      w 2 * f 2 + w 3 * (C - ∑ k ∈ range 3, f k) := by
    induction n, hn using Nat.le_induction with
    | base => simp [sum_range_succ, w]
    | succ n hn ih =>
      have he := mul_le_mul_of_nonneg_right (hw n hn) (sub_nonneg.mpr (hc (n+1)))
      rw [sum_range_succ] at he
      rw [sum_range_succ, sum_range_succ]
      linarith
  apply le_of_tendsto hsum.hasSum.tendsto_sum_nat
  filter_upwards [eventually_ge_atTop 3] with n hn
  have hw0 : 0 ≤ w n := div_nonneg
    (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega))) (by positivity)
  exact (le_add_of_nonneg_right (mul_nonneg hw0 (sub_nonneg.mpr (hc n)))).trans (hpart n hn)

lemma positive_blocks {f : ℕ → ℝ} (hf : ∀ n : ℕ, ¬ n.Prime → f n = 0)
    (hsum : ∀ s : ℝ, 1 < s → Summable fun n : ℕ => Real.log n / (n : ℝ)^s * f n)
    {c : ℝ} (hc : 0 < c)
    (ht : Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, Real.log n / (n : ℝ)^s * f n)
      (𝓝[>] 1) (𝓝 c)) (M : ℕ) :
    ∃ X ≥ M, 0 < ∑ n ∈ Ioc X (2*X), f n := by
  by_contra! h
  obtain ⟨C,hC⟩ := bounded_prefix hf M h
  let b := fun s : ℝ => (s-1) * (Real.log 2 / (2 : ℝ)^s * f 2 +
      Real.log 3 / (3 : ℝ)^s * (C - ∑ k ∈ range 3, f k))
  have hb : Tendsto b (𝓝[>] 1) (𝓝 0) := by
    have hh : Continuous b := by unfold b; fun_prop (disch := intros; positivity)
    simpa [b] using (hh.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  apply hc.not_ge
  refine le_of_tendsto_of_tendsto ht hb ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact mul_le_mul_of_nonneg_left (weighted_bound f C hC s hs (hsum s hs))
    (sub_nonneg.mpr (le_of_lt hs))

-- Extract the pole on a single reduced residue class. The prime powers
-- of exponent at least two give a bounded remainder at s = 1.

open Complex LSeries in
lemma residue_pole {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    Tendsto (fun s : ℝ => (s-1) * ∑' n, residueClass a n / (n : ℝ)^s)
      (𝓝[>] 1) (𝓝 (q.totient : ℝ)⁻¹) := by
  have hc : ContinuousOn (fun s : ℝ => (LFunctionResidueClassAux a s).re) (Set.Ici 1) :=
    continuous_re.continuousOn.comp (t := Set.univ) (continuousOn_LFunctionResidueClassAux a)
      (fun _ _ => trivial) |>.comp continuous_ofReal.continuousOn fun _ hs => hs
  have ht := (hc 1 Set.self_mem_Ici).mono (Set.Ioi_subset_Ici_self (a := 1))
  have hz : Tendsto (fun s : ℝ => s-1) (𝓝[>] 1) (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_of_tendsto_nhds (s := Set.Ioi (1 : ℝ))
      (tendsto_id.sub_const (1 : ℝ)) (a := 1))
  have hl := (hz.mul ht.tendsto).add_const (q.totient : ℝ)⁻¹
  rw [zero_mul, zero_add] at hl
  refine hl.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  change 1 < x at hx
  have h : ∑' n, residueClass a n / (n : ℝ)^x =
      (LFunctionResidueClassAux a x).re + (q.totient : ℝ)⁻¹ / (x-1) := by
    refine ofReal_injective ?_
    simp only [ofReal_tsum, ofReal_div, ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast,
      ofReal_add, ofReal_inv, ofReal_sub, ofReal_one]
    simp_rw [← LFunctionResidueClassAux_real ha hx,
      eqOn_LFunctionResidueClassAux ha (show 1 < (x : ℂ).re from hx),
      sub_add_cancel, LSeries, term]
    refine tsum_congr fun n => ?_
    split_ifs with hn
    · simp [hn]
    · rfl
  change (x-1) * (LFunctionResidueClassAux a x).re + _ = _
  rw [h, mul_add, mul_div_cancel₀ _ (sub_ne_zero.mpr hx.ne')]

lemma prime_pole {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then 1 else 0
    (∀ s : ℝ, 1 < s → Summable fun n : ℕ => Real.log n / (n : ℝ)^s * f n) ∧
    Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, Real.log n / (n : ℝ)^s * f n)
      (𝓝[>] 1) (𝓝 (q.totient : ℝ)⁻¹) := by
  intro f
  let R := fun (s : ℝ) (n : ℕ) => (if n.Prime then 0 else residueClass a n) / (n : ℝ)^s
  have hdom (s : ℝ) (hs : 1 < s) (n : ℕ) :
      0 ≤ R s n ∧ R s n ≤ (if n.Prime then 0 else residueClass a n) / n := by
    have hu := residueClass_nonneg a n
    constructor
    · dsimp [R]; positivity
    rcases n.eq_zero_or_pos with rfl|hn
    · simp [R]
    refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
    simpa using Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ (n : ℝ) by exact_mod_cast hn) hs.le
  have hR (s : ℝ) (hs : 1 < s) : Summable (R s) :=
    (summable_residueClass_non_primes_div a).of_nonneg_of_le
      (fun n => (hdom s hs n).1) (fun n => (hdom s hs n).2)
  have hF (s : ℝ) (hs : 1 < s) : Summable fun n => residueClass a n / (n : ℝ)^s :=
    LSeries.summable_real_of_abscissaOfAbsConv_lt
      ((abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hs))
  have he (s : ℝ) : (fun n : ℕ => Real.log n / (n : ℝ)^s * f n) =
      fun n => residueClass a n / (n : ℝ)^s - R s n := by
    funext n
    by_cases hn : n.Prime
    · by_cases hm : (n : ZMod q) = a <;>
        simp [f, R, hn, residueClass, Set.indicator, hm, vonMangoldt_apply_prime hn]
    · simp [f, R, hn]
  constructor
  · intro s hs
    rw [he]
    exact (hF s hs).sub (hR s hs)
  let C := ∑' n : ℕ, (if n.Prime then 0 else residueClass a n) / n
  have hz : Tendsto (fun s : ℝ => (s-1) * C) (𝓝[>] 1) (𝓝 0) := by
    have ht : Continuous (fun s : ℝ => (s-1) * C) := by fun_prop
    simpa using (ht.continuousWithinAt (x := 1) (s := Set.Ioi 1)).tendsto
  have hr : Tendsto (fun s : ℝ => (s-1) * ∑' n, R s n) (𝓝[>] 1) (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_nonneg (sub_nonneg.mpr (le_of_lt hs)) (tsum_nonneg fun n => (hdom s hs n).1)
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_le_mul_of_nonneg_left
        ((hR s hs).tsum_le_tsum (fun n => (hdom s hs n).2) (summable_residueClass_non_primes_div a))
        (sub_nonneg.mpr (le_of_lt hs))
  have ht := (residue_pole ha).sub hr
  rw [sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  rw [he, (hF s hs).tsum_sub (hR s hs), mul_sub]

-- Package just the linear operations required for finite local tests.
lemma density_rules :
    ∃ D : (ℕ → ℝ) → ℝ → Prop,
      (∀ {q : ℕ} [NeZero q] {a : ZMod q}, IsUnit a →
        D (fun n => if n.Prime ∧ (n : ZMod q) = a then 1 else 0) (q.totient : ℝ)⁻¹) ∧
      (∀ {f g c d}, D f c → D g d → D (fun n => f n - g n) (c-d)) ∧
      (∀ r : ℝ, ∀ {f c}, D f c → D (fun n => r * f n) (r*c)) ∧
      (∀ {ι : Type} (t : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ),
        (∀ i ∈ t, D (f i) (c i)) → D (fun n => ∑ i ∈ t, f i n) (∑ i ∈ t, c i)) ∧
      (∀ {f c}, D f c → (∀ n : ℕ, ¬ n.Prime → f n = 0) → 0 < c →
        ∀ M : ℕ, ∃ X ≥ M, 0 < ∑ n ∈ Ioc X (2*X), f n) := by
  let w := fun (s : ℝ) (n : ℕ) => Real.log n / (n : ℝ)^s
  let D := fun (f : ℕ → ℝ) (c : ℝ) =>
    (∀ s : ℝ, 1 < s → Summable fun n : ℕ => w s n * f n) ∧
    Tendsto (fun s : ℝ => (s-1) * ∑' n : ℕ, w s n * f n) (𝓝[>] 1) (𝓝 c)
  refine ⟨D, fun ha => prime_pole ha, ?_, ?_, ?_, ?_⟩
  · rintro f g c d ⟨hf,tf⟩ ⟨hg,tg⟩
    constructor
    · intro s hs
      simp only [mul_sub]
      exact (hf s hs).sub (hg s hs)
    · refine (tf.sub tg).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [mul_sub, (hf s hs).tsum_sub (hg s hs)]
  · rintro r f c ⟨hf,tf⟩
    have he (s : ℝ) : (fun n => w s n * (r * f n)) = fun n => r * (w s n * f n) :=
      funext fun _ => mul_left_comm _ _ _
    constructor
    · intro s hs
      rw [he]
      exact (hf s hs).mul_left r
    · apply (tf.const_mul r).congr'
      filter_upwards with s
      rw [he, tsum_mul_left, mul_left_comm]
  · intro ι t f c h
    constructor
    · intro s hs
      simp only [mul_sum]
      exact summable_sum fun i hi => (h i hi).1 s hs
    · refine (tendsto_finsetSum t fun i hi => (h i hi).2).congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s hs
      simp only [mul_sum]
      rw [Summable.tsum_finsetSum (fun i hi => (h i hi).1 s hs), mul_sum]
  · exact fun h hf hc => positive_blocks hf h.1 hc h.2

-- Every odd prime divisor splits completely in the eighth cyclotomic field.
lemma divisor_class {p q : ℕ} (hp : Odd p) (hq : q.Prime) (hd : q ∣ p^4+16) :
    q % 8 = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hn : q ≠ 2 := by
    rintro rfl
    have hu : Odd (p^4+16) := hp.pow.add_even (by decide)
    exact (Nat.not_even_iff_odd.mpr hu) (even_iff_two_dvd.mpr hd)
  have ht : (2 : ZMod q) ≠ 0 := by
    have h : ¬ q ∣ 2 := fun h => hn ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp h)
    simpa using mt (ZMod.natCast_eq_zero_iff 2 q).mp h
  let a := (p : ZMod q) / 2
  have ha : a ^ (2^2 : ℕ) = -1 := by
    have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    push_cast at he
    change ((p : ZMod q) / 2) ^ 4 = -1
    rw [div_pow, div_eq_iff (pow_ne_zero _ ht)]
    linear_combination he
  have ha0 : a ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide)] at ha
    exact one_ne_zero (neg_eq_zero.mp ha.symm)
  have ho : orderOf a = 2^(2+1) := by
    apply orderOf_eq_prime_pow
    · rw [ha]
      intro h
      exact ht (by linear_combination -h)
    · rw [pow_succ, pow_mul, ha, neg_one_sq]
  have hdiv := ZMod.orderOf_dvd_card_sub_one ha0
  rw [ho] at hdiv
  have := hq.two_le
  norm_num at hdiv
  omega

lemma small_factor {p q : ℕ} (hp : Odd p) (hq : q.Prime) (hd : q ∣ p^4+16) :
    q = 17 ∨ 41 ≤ q := by
  have h := divisor_class hp hq hd
  have hq1 := hq.one_lt
  have h9 : q ≠ 9 := by rintro rfl; norm_num at hq
  have h25 : q ≠ 25 := by rintro rfl; norm_num at hq
  have h33 : q ≠ 33 := by rintro rfl; norm_num at hq
  omega

lemma short_squarefree {p d : ℕ} (hp : Odd p) (hd : d ∣ p^4+16)
    (h1 : 1 < d) (hu : d < 697) (hs : Squarefree d) : d.Prime := by
  by_contra hn
  obtain ⟨a,ha,had⟩ := Nat.exists_prime_and_dvd h1.ne'
  obtain ⟨b,hb⟩ := had
  have hb1 : b ≠ 1 := by
    rintro rfl
    exact hn (by simpa [hb] using ha)
  obtain ⟨c,hc,hcb⟩ := Nat.exists_prime_and_dvd hb1
  have hac : a*c ∣ d := by rw [hb]; exact Nat.mul_dvd_mul_left _ hcb
  have hv := Nat.le_of_dvd (by omega : 0 < d) hac
  have ha' := small_factor hp ha (dvd_trans (dvd_mul_right a c) (dvd_trans hac hd))
  have hc' := small_factor hp hc (dvd_trans (dvd_mul_left c a) (dvd_trans hac hd))
  have h17 : 17 ≤ a := by omega
  have hc17 : 17 ≤ c := by omega
  have he : a = 17 := by
    rcases ha' with he|he
    · exact he
    · have := Nat.mul_le_mul he hc17
      omega
  have he' : c = 17 := by
    rcases hc' with he'|he'
    · exact he'
    · have := Nat.mul_le_mul h17 he'
      omega
  exact Nat.squarefree_iff_prime_squarefree.mp hs a ha (by rwa [show c = a by omega] at hac)

-- A finite certificate for the total loss to the small primes.
-- w(q) rounds 16 log(697/q)/log(41) upwards. All checks on the
-- certificate are integer inequalities, including those for the logarithms.
set_option maxHeartbeats 2400000 in
set_option maxRecDepth 8000 in
lemma local_budget :
    ∃ Q : Finset ℕ, (∀ q : ℕ, q ∈ Q ↔ q.Prime ∧ q % 8 = 1 ∧ q < 697) ∧
      ∑ q ∈ Q, (Real.log 697 - Real.log q) * (4 / (q.totient : ℝ)) <
        Real.log 41 / 2 := by
  let Q : Finset ℕ := {17,41,73,89,97,113,137,193,233,241,257,281,313,337,
    353,401,409,433,449,457,521,569,577,593,601,617,641,673}
  let w : ℕ → ℕ := fun q =>
    if q ≤ 17 then 16 else if q ≤ 41 then 13 else if q ≤ 73 then 10 else
    if q ≤ 97 then 9 else if q ≤ 137 then 8 else if q ≤ 193 then 6 else
    if q ≤ 257 then 5 else if q ≤ 337 then 4 else if q ≤ 433 then 3 else
    if q ≤ 521 then 2 else 1
  let b : ℕ → ℕ := fun q => (40000 * w q + (q - 2)) / (q - 1)
  have hq : ∀ q ∈ Q, Nat.Prime q ∧ q % 8 = 1 ∧ q < 697 := by decide
  have hc : ∀ j : Fin 87, Nat.Prime (8 * j.val + 1) → 8 * j.val + 1 ∈ Q := by decide
  have hw : ∀ q ∈ Q, 697^16 ≤ q^16 * 41^(w q) ∧
      40000 * w q ≤ b q * (q - 1) := by decide
  have hb : ∑ q ∈ Q, b q < 80000 := by decide
  refine ⟨Q, ?_, ?_⟩
  · intro q
    refine ⟨hq q, ?_⟩
    rintro ⟨h,h8,hb'⟩
    have hrep : 8*(q/8)+1 = q := by omega
    simpa only [hrep] using hc ⟨q/8,by omega⟩ (by simpa only [hrep] using h)
  have hlog := Real.log_pos (by norm_num : (1 : ℝ) < 41)
  calc
    _ ≤ ∑ q ∈ Q, (b q : ℝ) * (Real.log 41 / 160000) := by
      refine sum_le_sum fun q h => ?_
      have hprime := (hq q h).1
      have hqpos : (0 : ℝ) < q := by exact_mod_cast hprime.pos
      have hq1 : (0 : ℝ) < (↑(q-1 : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hprime.one_lt
      have hw1 : (697 : ℝ)^16 ≤ (q : ℝ)^16 * 41^(w q) := by exact_mod_cast (hw q h).1
      have hlog1 := Real.log_le_log (by positivity) hw1
      rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
        Real.log_pow] at hlog1
      have hw2 : 40000 * (w q : ℝ) ≤ (b q : ℝ) * (↑(q-1 : ℕ) : ℝ) := by
        exact_mod_cast (hw q h).2
      rw [Nat.totient_prime hprime, ← mul_div_assoc, div_le_iff₀ hq1]
      push_cast at hlog1
      linarith only [hlog1, mul_le_mul_of_nonneg_right hw2 hlog.le]
    _ < Real.log 41 / 2 := by
      rw [← sum_mul, ← Nat.cast_sum]
      have h : (↑(∑ q ∈ Q, b q) : ℝ) < 80000 := by exact_mod_cast hb
      linarith only [mul_lt_mul_of_pos_right h hlog]

lemma root_density
    (D : (ℕ → ℝ) → ℝ → Prop)
    (hap : ∀ {q : ℕ} [NeZero q] {a : ZMod q}, IsUnit a →
        D (fun n => if n.Prime ∧ (n : ZMod q) = a then 1 else 0) (q.totient : ℝ)⁻¹)
    (hsum : ∀ {ι : Type} (t : Finset ι) (f : ι → ℕ → ℝ) (c : ι → ℝ),
        (∀ i ∈ t, D (f i) (c i)) → D (fun n => ∑ i ∈ t, f i n) (∑ i ∈ t, c i))
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) :
    ∃ c : ℝ, c ≤ 4 / q.totient ∧
      D (fun n => if n.Prime ∧ q ∣ n^4+16 then 1 else 0) c := by
  have : Fact q.Prime := ⟨hq⟩
  let R := Polynomial.nthRootsFinset 4 (-16 : ZMod q)
  have hc : R.card ≤ 4 := by
    dsimp [R]
    rw [Polynomial.nthRootsFinset_def]
    exact (Multiset.toFinset_card_le _).trans (Polynomial.card_nthRoots _ _)
  have hu : ∀ a ∈ R, IsUnit a := by
    intro a ha
    apply isUnit_iff_ne_zero.mpr
    intro hz
    have h := (Polynomial.mem_nthRootsFinset (by decide : 0 < 4) _).mp ha
    rw [hz, zero_pow (by decide)] at h
    have he : (16 : ZMod q) = 0 := neg_eq_zero.mp h.symm
    have hd : q ∣ 2^4 := (ZMod.natCast_eq_zero_iff _ _).mp (by norm_num; exact he)
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp (hq.dvd_of_dvd_pow hd))
  have hd := hsum R (fun a n => if n.Prime ∧ (n : ZMod q) = a then 1 else 0)
    (fun _ => (q.totient : ℝ)⁻¹) (fun a ha => hap (hu a ha))
  have he (n : ℕ) : (∑ a ∈ R, if n.Prime ∧ (n : ZMod q) = a then (1:ℝ) else 0) =
      if n.Prime ∧ q ∣ n^4+16 then 1 else 0 := by
    by_cases hn : n.Prime
    · have hiff : (n : ZMod q) ∈ R ↔ q ∣ n^4+16 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_pow]
        norm_num [R, eq_neg_iff_add_eq_zero]
      simp [hn, hiff]
    · simp [hn]
  simp_rw [he] at hd
  refine ⟨_, ?_, hd⟩
  rw [sum_const, nsmul_eq_mul, div_eq_mul_inv]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

lemma local_blocks (Q : Finset ℕ)
    (hq : ∀ q ∈ Q, Nat.Prime q ∧ q % 8 = 1 ∧ q < 697)
    (hb : ∑ q ∈ Q, (Real.log 697 - Real.log q) * (4 / (q.totient : ℝ)) <
      Real.log 41 / 2) (M : ℕ) :
    ∃ X ≥ M, 0 < ∑ n ∈ (Ioc X (2*X)).filter Nat.Prime,
      (Real.log 41 / 2 - ∑ q ∈ Q, if q ∣ n^4+16 then Real.log 697 - Real.log q else 0) := by
  obtain ⟨D,hap,hsub,hmul,hsum,hpos⟩ := density_rules
  have hall : D (fun n => if n.Prime then 1 else 0) 1 := by
    have he (n : ℕ) : (n : ZMod 1) = 1 := Subsingleton.elim _ _
    simpa only [he, and_true, Nat.totient_one, Nat.cast_one, inv_one] using
      hap (q := 1) (a := 1) isUnit_one
  have hd (q : ℕ) (h : q ∈ Q) : ∃ c : ℝ, c ≤ 4 / q.totient ∧
      D (fun n => if n.Prime ∧ q ∣ n^4+16 then 1 else 0) c := by
    obtain ⟨h1,h2,_⟩ := hq q h
    exact root_density D hap hsum h1 (by omega)
  choose! c hc hd' using hd
  let b := fun q : ℕ => Real.log 697 - Real.log q
  let f := fun (q n : ℕ) => b q * (if n.Prime ∧ q ∣ n^4+16 then 1 else 0)
  have hsum' := hsum Q f (fun q => b q * c q) (fun q h => hmul (b q) (hd' q h))
  have htest := hsub (hmul (Real.log 41 / 2) hall) hsum'
  have ht : 0 < Real.log 41 / 2 * 1 - ∑ q ∈ Q, b q * c q := by
    rw [mul_one]
    apply sub_pos.mpr
    refine lt_of_le_of_lt (sum_le_sum fun q h => mul_le_mul_of_nonneg_left (hc q h) ?_) hb
    have hq0 := (hq q h).1.pos
    exact sub_nonneg.mpr (Real.log_le_log (by positivity)
      (by exact_mod_cast (hq q h).2.2.le))
  obtain ⟨X,hX,hS⟩ := hpos htest (fun n hn => by simp [hn, f]) ht M
  refine ⟨X,hX,?_⟩
  rw [sum_filter]
  refine lt_of_lt_of_eq hS (sum_congr rfl fun n _ => ?_)
  by_cases hn : n.Prime <;> simp [hn, f, b]

lemma short_identity {p : ℕ} (hp : Odd p) (Q : Finset ℕ)
    (hQ : ∀ q, q ∈ Q ↔ Nat.Prime q ∧ q % 8 = 1 ∧ q < 697) :
    (∑ d ∈ (p^4+16).divisors with d < 697, (moebius d : ℝ) * (Real.log 697 - Real.log d)) =
      Real.log 697 - ∑ q ∈ Q, if q ∣ p^4+16 then Real.log 697 - Real.log q else 0 := by
  let T := (p^4+16).divisors.filter (fun d => d < 697)
  let U := Q.filter (fun q => q ∣ p^4+16)
  have hN : p^4+16 ≠ 0 := by omega
  have h1 : 1 ∈ T := mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd _, hN⟩, by decide⟩
  have hsub : U ⊆ T.erase 1 := by
    intro q hq
    obtain ⟨h,h'⟩ := mem_filter.mp hq
    obtain ⟨hpr,_,hlt⟩ := (hQ q).mp h
    exact mem_erase.mpr ⟨hpr.ne_one, mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨h',hN⟩, hlt⟩⟩
  rw [← sum_filter, ← add_sum_erase T _ h1, moebius_apply_one, Int.cast_one, one_mul,
    Nat.cast_one, Real.log_one, sub_zero, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  have he : (∑ d ∈ U, (moebius d : ℝ) * (Real.log 697 - Real.log d)) =
      ∑ d ∈ T.erase 1, (moebius d : ℝ) * (Real.log 697 - Real.log d) := by
    apply sum_subset hsub
    intro d hd hu
    obtain ⟨hne,hd⟩ := mem_erase.mp hd
    obtain ⟨hd,hlt⟩ := mem_filter.mp hd
    have hpos := Nat.pos_of_mem_divisors hd
    have hdvd := (Nat.mem_divisors.mp hd).1
    have hns : ¬ Squarefree d := by
      intro hs
      have hpr := short_squarefree hp hdvd (by omega) hlt hs
      exact hu (mem_filter.mpr ⟨(hQ d).mpr ⟨hpr, divisor_class hp hpr hdvd, hlt⟩,hdvd⟩)
    simp [moebius_eq_zero_of_not_squarefree hns]
  rw [← he]
  refine sum_congr rfl fun q h => ?_
  have hpr := ((hQ q).mp (mem_filter.mp h).1).1
  simp [moebius_apply_prime hpr]

lemma short_blocks (M : ℕ) :
    ∃ X ≥ M, let P := (Ioc X (2*X)).filter Nat.Prime
      (P.card : ℝ) * (Real.log 17 + Real.log 41 / 2) <
        ∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d < 697,
          (moebius d : ℝ) * (Real.log 697 - Real.log d) := by
  obtain ⟨Q,hQ,hb⟩ := local_budget
  obtain ⟨X,hX,h⟩ := local_blocks Q (fun q => (hQ q).mp) hb (max 2 M)
  refine ⟨X, by omega, ?_⟩
  intro P
  rw [← sub_pos, ← nsmul_eq_mul, ← sum_const, ← sum_sub_distrib]
  refine lt_of_lt_of_eq h (sum_congr rfl fun p hp => ?_)
  obtain ⟨hx,hp'⟩ := mem_filter.mp hp
  have hx' := (mem_Ioc.mp hx).1
  have ho : Odd p := hp'.odd_of_ne_two (by omega)
  rw [short_identity ho Q hQ]
  have hl : Real.log 697 = Real.log 17 + Real.log 41 := by
    rw [← Real.log_mul (by norm_num) (by norm_num)]
    norm_num
  rw [hl]
  ring

-- The integral from 697 to sqrt(N) is a finite sum. Its d-th
-- coefficient is log(sqrt(N)/max(697,d)), for d at most p squared.

lemma log_quotient {n d : ℕ} (hd : d ∈ n.divisors) :
    Real.log (n/d : ℕ) = Real.log n - Real.log d := by
  obtain ⟨h,h0⟩ := Nat.mem_divisors.mp hd
  have hd0 := Nat.pos_of_dvd_of_pos h (Nat.pos_of_ne_zero h0)
  rw [Nat.cast_div h (by positivity : (d : ℝ) ≠ 0), Real.log_div (by positivity) (by positivity)]

lemma split_center {p : ℕ} (hp : 27 ≤ p) :
    let N : ℕ := p^4+16
    let T := N.divisors.filter (fun d => d ≤ p^2)
    (∑ d ∈ T, (moebius d : ℝ) * (Real.log N / 2 - Real.log d)) =
      (∑ d ∈ N.divisors with d < 697, (moebius d : ℝ) * (Real.log 697 - Real.log d)) +
      (∑ d ∈ T, (moebius d : ℝ) * (Real.log N / 2 - Real.log (max 697 d : ℕ))) := by
  intro N T
  have hp2 : 697 ≤ p^2 := by nlinarith
  have he : T.filter (fun d => d < 697) = N.divisors.filter (fun d => d < 697) := by
    ext d
    simp only [T, mem_filter]
    exact ⟨fun h => ⟨h.1.1,h.2⟩, fun h => ⟨⟨h.1,h.2.le.trans hp2⟩,h.2⟩⟩
  rw [← he, sum_filter (fun d : ℕ => d < 697), ← sum_add_distrib]
  refine sum_congr rfl fun d _ => ?_
  by_cases h : d < 697
  · rw [if_pos h, max_eq_left h.le]
    simp only [Nat.cast_ofNat]
    ring
  · rw [if_neg h, max_eq_right (not_lt.mp h), zero_add]

lemma split_block (X : ℕ) (hX : 27 ≤ X) :
    let P := (Ioc X (2*X)).filter Nat.Prime
    (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * Real.log ((p^4+16)/d : ℕ)) =
    (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d < 697,
        (moebius d : ℝ) * (Real.log 697 - Real.log d)) +
    (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * (Real.log (p^4+16 : ℕ) / 2 - Real.log (max 697 d : ℕ))) +
    (∑ p ∈ P, Real.log (p^4+16 : ℕ) / 2 *
        ∑ d ∈ (p^4+16).divisors with d ≤ p^2, (moebius d : ℝ)) := by
  intro P
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_congr rfl fun p hp => ?_
  have hpx := (mem_Ioc.mp (mem_filter.mp hp).1).1
  have he := split_center (p := p) (by omega)
  dsimp only at he
  rw [← he, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun d hd => ?_
  rw [log_quotient (mem_filter.mp hd).1]
  ring

-- The two estimates have different cutoffs and weights. The endpoint
-- term uses only an unweighted integer sum on each prime input.
def H1 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2*X)).filter Nat.Prime
    (-((P.card : ℝ) * (Real.log 41 / 4))) ≤
      ∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * (Real.log (p^4+16 : ℕ) / 2 - Real.log (max 697 d : ℕ))

def H2 : Prop :=
  ∃ M : ℕ, ∀ X : ℕ, M ≤ X →
    let P := (Ioc X (2*X)).filter Nat.Prime
    (-((P.card : ℝ) * (Real.log 41 / 4))) ≤
      ∑ p ∈ P, Real.log (p^4+16 : ℕ) / 2 *
        ∑ d ∈ (p^4+16).divisors with d ≤ p^2, (moebius d : ℝ)

theorem main : H1 → H2 → OMA.R_oeis_a158361_R3.H1 := by
  rintro ⟨m,hm⟩ ⟨n,hn⟩ K
  obtain ⟨X,hX,hS⟩ := short_blocks (max (max K 27) (max m n))
  refine ⟨X, by omega, ?_⟩
  have hI := hm X (by omega)
  have hD := hn X (by omega)
  have he := split_block X (by omega)
  dsimp only at hS hI hD he ⊢
  linarith only [hS,hI,hD,he]

end OMA.R_oeis_a158361_R3_H1_R1
-- A direct route to the root. The endpoint term cancels, leaving
-- only logarithmically weighted sums in the two different directions.
namespace OMA.R_oeis_a158361_R3_H1_R1

open Finset ArithmeticFunction
open OMA.R_oeis_a158361_R3

lemma centered_identity {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) :
    let N : ℕ := p^4+16
    let T := N.divisors.filter (fun d => d ≤ p^2)
    (∑ d ∈ T, (moebius d : ℝ) * (Real.log N / 2 - Real.log d)) -
    (∑ d ∈ T, (moebius (N/d) : ℝ) * (Real.log N / 2 - Real.log d)) =
      if N.Prime then Real.log N else 0 := by
  intro N T
  have hn : N ≠ 1 := by dsimp [N]; omega
  have hz : (∑ d ∈ N.divisors, (moebius d : ℝ)) = 0 := by
    have hu : ∑ d ∈ N.divisors, moebius d = 0 := by
      rw [← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hn]
    exact_mod_cast hu
  have he : (∑ d ∈ N.divisors, (moebius d : ℝ) * (Real.log N / 2 - Real.log d)) =
      vonMangoldt N := by
    simp_rw [mul_sub]
    have hlog := sum_moebius_mul_log_eq (n := N)
    simp only [ArithmeticFunction.log_apply] at hlog
    rw [sum_sub_distrib, ← sum_mul, hz, zero_mul, hlog, zero_sub, neg_neg]
  obtain ⟨hl,hu⟩ := quartic_window hp3
  have hr := reflect_sum (n := N) hl hu
    (fun d _ => (moebius d : ℝ) * (Real.log N / 2 - Real.log d))
  rw [hr] at he
  have hprime : vonMangoldt N = if N.Prime then Real.log N else 0 := by
    by_cases h : N.Prime
    · exact (vonMangoldt_apply_prime h).trans (if_pos h).symm
    · rw [if_neg h]
      exact vonMangoldt_eq_zero_iff.mpr (mt (prime_power_iff_prime hp hp3).mp h)
  rw [← hprime, ← he, sub_eq_add_neg, ← sum_neg_distrib]
  congr 1
  refine sum_congr rfl fun d hd => ?_
  rw [log_quotient (mem_filter.mp hd).1]
  ring

theorem smooth_sufficient (hI : OMA.R_oeis_a158361_R3_H1_R1.H1)
    (hV : ∃ M : ℕ, ∀ X ≥ M,
      let P := (Ioc X (2*X)).filter Nat.Prime
      (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius ((p^4+16)/d) : ℝ) * (Real.log (p^4+16 : ℕ) / 2 - Real.log d)) ≤
        (P.card : ℝ) * (Real.log 17 + Real.log 41 / 4)) :
    {p : ℕ | p.Prime ∧ (p^4+2^4).Prime}.Infinite := by
  obtain ⟨m,hm⟩ := hI
  obtain ⟨n,hn⟩ := hV
  apply Set.infinite_iff_exists_gt.mpr
  intro K
  obtain ⟨X,hX,hS⟩ := short_blocks (max (max K 27) (max m n))
  let P := (Ioc X (2*X)).filter Nat.Prime
  have hJ := hm X (by omega)
  have hB := hn X (by omega)
  by_contra! h
  have he :
      (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d < 697,
        (moebius d : ℝ) * (Real.log 697 - Real.log d)) +
      (∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius d : ℝ) * (Real.log (p^4+16 : ℕ) / 2 - Real.log (max 697 d : ℕ))) =
      ∑ p ∈ P, ∑ d ∈ (p^4+16).divisors with d ≤ p^2,
        (moebius ((p^4+16)/d) : ℝ) * (Real.log (p^4+16 : ℕ) / 2 - Real.log d) := by
    rw [← sum_add_distrib]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hx,hp'⟩ := mem_filter.mp hp
    have hpx := (mem_Ioc.mp hx).1
    have hnp : ¬ (p^4+16).Prime := by
      intro hq
      have hh := h p (show p ∈ {p : ℕ | p.Prime ∧ (p^4+2^4).Prime} from ⟨hp',hq⟩)
      omega
    have ht := centered_identity hp' (by omega)
    have hs := split_center (p := p) (by omega)
    dsimp only at ht hs
    rw [if_neg hnp, hs] at ht
    exact sub_eq_zero.mp ht
  dsimp only [P] at he hS hJ hB
  linarith only [hS,hJ,hB,he]

end OMA.R_oeis_a158361_R3_H1_R1

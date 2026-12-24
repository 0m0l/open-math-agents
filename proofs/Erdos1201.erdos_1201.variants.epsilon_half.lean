import FormalConjectures.ErdosProblems.«1201»
import Mathlib.NumberTheory.Chebyshev

namespace OMA.E1201
open Finset Filter
open scoped Classical

def hits (N p i : ℕ) : Finset ℕ := (range N).filter fun n => p ∣ n + i
def indicator (p i n : ℕ) : ℝ := if p ∣ n + i then 1 else 0
noncomputable def centered (p i n : ℕ) : ℝ := indicator p i n - (p : ℝ)⁻¹
noncomputable def signal (K : ℕ) (P : Finset ℕ) (n : ℕ) : ℝ := ∑ x ∈ range K ×ˢ P, Real.log x.2 * centered x.2 x.1 n
def squareHits (N K T : ℕ) : Finset ℕ := (range K).biUnion fun i => (Icc T (N + K)).biUnion fun a => (range N).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n + i
def mediumPrimes (N K : ℕ) : Finset ℕ := (Nat.primesLE N.sqrt).filter (K ≤ ·)
noncomputable def highSignal (N K : ℕ) : Finset ℕ := (range N).filter fun n => (K : ℝ) * Real.log N / 4 ≤ signal K (mediumPrimes N K) n

lemma quotient_card {N m : ℕ} {A : Finset ℕ} (hA : A ⊆ range N) (hr : ∀ a ∈ A, ∀ b ∈ A, a ≡ b [MOD m]) :
    A.card ≤ N / m + 1 := by
  have hi : (A : Set ℕ).InjOn (· / m) := fun a ha b hb hab => by
    have h₁ := Nat.div_add_mod a m; have h₂ := Nat.div_add_mod b m
    have hab' : a / m = b / m := hab
    rw [hab', show a % m = b % m from hr a ha b hb] at h₁; omega
  have hsub : A.image (· / m) ⊆ range (N / m + 1) := fun q hq => by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hq
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.div_le_div_right (mem_range.1 (hA ha)).le))
  rw [← card_range (N / m + 1), ← card_image_of_injOn hi]; exact card_le_card hsub

lemma shifted_modEq {p n m i : ℕ} (hn : p ∣ n + i) (hm : p ∣ m + i) : n ≡ m [MOD p] :=
  Nat.ModEq.add_right_cancel' i ((Nat.modEq_zero_iff_dvd.2 hn).trans (Nat.modEq_zero_iff_dvd.2 hm).symm)

lemma cast_div_le (N p : ℕ) (hp : 0 < p) : ((N / p : ℕ) : ℝ) ≤ (N : ℝ) / p :=
  (le_div_iff₀ (by exact_mod_cast hp)).2 (by exact_mod_cast Nat.div_mul_le_self N p)

lemma le_cast_div_succ (N p : ℕ) (hp : 0 < p) : (N : ℝ) / p ≤ ((N / p : ℕ) : ℝ) + 1 :=
  (div_le_iff₀ (by exact_mod_cast hp)).2 (by rw [mul_comm]; exact_mod_cast (Nat.lt_mul_div_succ N hp).le)

lemma hits_lower (N p i : ℕ) (hp : 0 < p) : (N : ℝ) / p - 1 ≤ (hits N p i).card := by
  let _ : NeZero p := ⟨hp.ne'⟩
  let r := (-(i : ZMod p)).val
  have hsub : (range (N / p)).image (fun u => p * u + r) ⊆ hits N p i := fun n hn => by
    obtain ⟨u, hu, rfl⟩ := mem_image.1 hn; have hu' := mem_range.1 hu
    refine mem_filter.2 ⟨mem_range.2 ?_, (ZMod.natCast_eq_zero_iff ..).1 ?_⟩
    · calc p * u + r < p * u + p := Nat.add_lt_add_left (ZMod.val_lt _) _
        _ = (u + 1) * p := by ring
        _ ≤ (N / p) * p := Nat.mul_le_mul_right p (by omega)
        _ ≤ N := Nat.div_mul_le_self _ _
    · push_cast; rw [ZMod.natCast_self, zero_mul, zero_add, ZMod.natCast_zmod_val, neg_add_cancel]
  have hc := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_left hp (Nat.add_right_cancel h)), card_range] at hc
  linarith [le_cast_div_succ N p hp, (by exact_mod_cast hc : ((N / p : ℕ) : ℝ) ≤ (hits N p i).card)]

lemma log_factors {n : ℕ} (hn : 0 < n) : Real.log n = ∑ p ∈ n.primeFactors, (n.factorization p : ℝ) * Real.log p := by
  have hprod : ∏ p ∈ n.primeFactors, p ^ (n.factorization p) = n := Nat.prod_factorization_pow_eq_self hn.ne'
  calc Real.log n = Real.log ((∏ p ∈ n.primeFactors, p ^ (n.factorization p) : ℕ) : ℝ) := by rw [hprod]
    _ = _ := by
      push_cast; rw [Real.log_prod fun p hp => pow_ne_zero _ (by exact_mod_cast (Nat.mem_primeFactors.1 hp).1.ne_zero)]
      simp only [Real.log_pow]

lemma prime_log_sum (Y : ℕ) : ∑ p ∈ Nat.primesLE Y, Real.log p ≤ Real.log 4 * Y := by
  rw [← Chebyshev.theta_eq_sum_primesLE_log]; exact Chebyshev.theta_le_log4_mul_x (by positivity)

lemma medium_harmonic (N K : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ mediumPrimes N K, Real.log p / p ≤ Real.log N / 2 + Real.log 4 := by
  let Y := N.sqrt; have hY : 0 < Y := Nat.le_sqrt'.2 (by simpa using hN)
  have hY' : (0 : ℝ) < Y := by exact_mod_cast hY
  have hsq : Real.log Y ≤ Real.log N / 2 := by
    rw [← Real.log_sqrt (by positivity : (0 : ℝ) ≤ N)]
    exact Real.log_le_log hY' ((Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' N))
  have hhar : ∑ p ∈ Nat.primesLE Y, Real.log p / p ≤ Real.log Y + Real.log 4 := by
    have hmul : (Y : ℝ) * ∑ p ∈ Nat.primesLE Y, Real.log p / p ≤ Real.log Y.factorial + ∑ p ∈ Nat.primesLE Y, Real.log p := by
      rw [mul_sum, log_factors (Nat.factorial_pos Y)]
      calc _ ≤ ∑ p ∈ Nat.primesLE Y, ((Y.factorial.factorization p : ℝ) + 1) * Real.log p := sum_le_sum fun p hp => by
            have hq := (Nat.mem_primesLE.1 hp).2
            have hfac : Y / p ≤ Y.factorial.factorization p := by
              rw [Nat.factorization_factorial hq (by omega : Nat.log p Y < Nat.log p Y + 2)]
              simpa only [pow_one] using single_le_sum (f := fun i => Y / p ^ i) (fun _ _ => Nat.zero_le _) (mem_Ico.2 (show 1 ≤ (1 : ℕ) ∧ 1 < Nat.log p Y + 2 by omega))
            rw [show (Y : ℝ) * (Real.log p / p) = ((Y : ℝ) / p) * Real.log p by ring]
            exact mul_le_mul_of_nonneg_right ((le_cast_div_succ Y p hq.pos).trans (add_le_add_left (by exact_mod_cast hfac) 1)) (Real.log_natCast_nonneg p)
        _ = (∑ p ∈ Nat.primesLE Y, (Y.factorial.factorization p : ℝ) * Real.log p) + ∑ p ∈ Nat.primesLE Y, Real.log p := by
            simp only [add_mul, one_mul, sum_add_distrib]
        _ ≤ _ := add_le_add_left (sum_le_sum_of_subset_of_nonneg (fun p hp =>
            Nat.mem_primeFactors.2 ⟨(Nat.mem_primesLE.1 hp).2, (Nat.mem_primesLE.1 hp).2.dvd_factorial.2 (Nat.mem_primesLE.1 hp).1, Nat.factorial_ne_zero _⟩)
            fun p _ _ => mul_nonneg (by positivity) (Real.log_natCast_nonneg p)) _
    have hlog : Real.log Y.factorial ≤ (Y : ℝ) * Real.log Y := by
      rw [← Real.log_pow]; exact Real.log_le_log (by exact_mod_cast Nat.factorial_pos Y) (by exact_mod_cast Nat.factorial_le_pow Y)
    exact (mul_le_mul_iff_of_pos_left hY').1 (by linarith [prime_log_sum Y])
  exact ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun p _ _ => div_nonneg (Real.log_natCast_nonneg p) (by positivity)).trans hhar).trans (by linarith)

lemma medium_moment (N K : ℕ) (hN : 1 ≤ N) (hlog : 2 * Real.log 4 ≤ Real.log N) :
    ∑ n ∈ range N, signal K (mediumPrimes N K) n ^ 2 ≤
      3 * ((K : ℝ) * Real.log 4) ^ 2 * N + (N : ℝ) * K * Real.log N ^ 2 := by
  let P := mediumPrimes N K; let S := range K ×ˢ P
  have hP (p : ℕ) (hp : p ∈ P) : p.Prime ∧ K ≤ p := ⟨(Nat.mem_primesLE.1 (mem_filter.1 hp).1).2, (mem_filter.1 hp).2⟩
  have hcov (p q i j : ℕ) (hp : p.Prime) (hq : q.Prime) (hKp : K ≤ p) (hi : i < K) (hj : j < K) :
      ∑ n ∈ range N, centered p i n * centered q j n ≤ 3 + if p = q ∧ i = j then (N : ℝ) / p else 0 := by
    have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have hq₀ : (0 : ℝ) < q := by exact_mod_cast hq.pos
    have hp₁ : (p : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hp₀).2 (by exact_mod_cast hp.one_lt.le)
    have hq₁ : (q : ℝ)⁻¹ ≤ 1 := (inv_le_one₀ hq₀).2 (by exact_mod_cast hq.one_lt.le)
    have h₁ := mul_le_mul_of_nonneg_right (hits_lower N p i hp.pos) (inv_nonneg.2 hq₀.le)
    have h₂ := mul_le_mul_of_nonneg_left (hits_lower N q j hq.pos) (inv_nonneg.2 hp₀.le)
    have h₃ : ((hits N p i ∩ hits N q j).card : ℝ) ≤ (N : ℝ) / p / q + 1 + if p = q ∧ i = j then (N : ℝ) / p else 0 := by
      by_cases he : p = q
      · subst q; by_cases hij : i = j
        · subst j; simp only [inter_self, and_self, if_true]
          have hu : ((hits N p i).card : ℝ) ≤ (N : ℝ) / p + 1 :=
            (by exact_mod_cast quotient_card (filter_subset ..) fun _ ha _ hb => shifted_modEq (mem_filter.1 ha).2 (mem_filter.1 hb).2 : _ ≤ ((N / p : ℕ) : ℝ) + 1).trans (by linarith [cast_div_le N p hp.pos])
          linarith [show (0 : ℝ) ≤ N / p / p by positivity]
        · have hE : Disjoint (hits N p i) (hits N p j) := disjoint_left.2 fun n hn hm =>
            hij ((Nat.ModEq.add_left_cancel' n ((Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hn).2).trans (Nat.modEq_zero_iff_dvd.2 (mem_filter.1 hm).2).symm)).eq_of_lt_of_lt (hi.trans_le hKp) (hj.trans_le hKp))
          rw [disjoint_iff_inter_eq_empty.1 hE, card_empty, Nat.cast_zero]; split <;> positivity
      · have hco := (Nat.coprime_primes hp hq).2 he
        have hc := quotient_card (m := p * q) (A := hits N p i ∩ hits N q j) (inter_subset_left.trans (filter_subset ..)) fun _ ha _ hb =>
          (Nat.modEq_and_modEq_iff_modEq_mul hco).1 ⟨shifted_modEq (mem_filter.1 (mem_inter.1 ha).1).2 (mem_filter.1 (mem_inter.1 hb).1).2,
            shifted_modEq (mem_filter.1 (mem_inter.1 ha).2).2 (mem_filter.1 (mem_inter.1 hb).2).2⟩
        simp only [he, false_and, if_false, add_zero]
        have hd := cast_div_le N (p * q) (mul_pos hp.pos hq.pos); push_cast at hd; rw [← div_div] at hd
        linarith [(by exact_mod_cast hc : ((hits N p i ∩ hits N q j).card : ℝ) ≤ ((N / (p * q) : ℕ) : ℝ) + 1)]
    have hsi (a b : ℕ) : ∑ n ∈ range N, indicator a b n = (hits N a b).card := by rw [hits, card_eq_sum_ones, Nat.cast_sum, sum_filter]; simp [indicator]
    have hsj : ∑ n ∈ range N, indicator p i n * indicator q j n = (hits N p i ∩ hits N q j).card := by
      have hf : hits N p i ∩ hits N q j = (range N).filter fun n => p ∣ n + i ∧ q ∣ n + j := by ext n; simp only [hits, mem_filter, mem_inter]; tauto
      rw [hf, card_eq_sum_ones, Nat.cast_sum, sum_filter]
      exact sum_congr rfl fun n _ => by by_cases hp' : p ∣ n + i <;> by_cases hq' : q ∣ n + j <;> simp [indicator, hp', hq']
    have he : ∑ n ∈ range N, centered p i n * centered q j n = ((hits N p i ∩ hits N q j).card : ℝ) -
        (hits N p i).card * (q : ℝ)⁻¹ - ((p : ℝ)⁻¹ * (hits N q j).card - N * ((p : ℝ)⁻¹ * (q : ℝ)⁻¹)) := by
      simp only [centered, sub_mul, mul_sub, sum_sub_distrib, ← sum_mul, ← mul_sum, hsi, hsj, sum_const, card_range, nsmul_eq_mul]; ring
    rw [he]; simp only [div_eq_mul_inv] at h₁ h₂ h₃; ring_nf at h₁ h₂ h₃ ⊢; linarith
  have hmom : ∑ n ∈ range N, signal K P n ^ 2 ≤ 3 * ((K : ℝ) * ∑ p ∈ P, Real.log p) ^ 2 + (N : ℝ) * K * ∑ p ∈ P, Real.log p ^ 2 / p := by
    let w (x : ℕ × ℕ) := Real.log x.2; let z (x : ℕ × ℕ) (n : ℕ) := centered x.2 x.1 n
    have hw (x : ℕ × ℕ) : 0 ≤ w x := Real.log_natCast_nonneg _
    have huv (x y : ℕ × ℕ) (hx : x ∈ S) (hy : y ∈ S) : ∑ n ∈ range N, z x n * z y n ≤ 3 + if x = y then (N : ℝ) / x.2 else 0 := by
      obtain ⟨hx₁, hx₂⟩ := mem_product.1 hx; obtain ⟨hy₁, hy₂⟩ := mem_product.1 hy
      simpa only [z, Prod.ext_iff, and_comm] using hcov x.2 y.2 x.1 y.1 (hP _ hx₂).1 (hP _ hy₂).1 (hP _ hx₂).2 (mem_range.1 hx₁) (mem_range.1 hy₁)
    have he (x : ℕ × ℕ) (hx : x ∈ S) : ∑ y ∈ S, w x * w y * (if x = y then (N : ℝ) / x.2 else 0) = (N : ℝ) * (w x ^ 2 / x.2) := by
      rw [sum_eq_single_of_mem x hx (fun _ _ hne => by simp [hne.symm])]; simp; ring
    calc _ = ∑ n ∈ range N, ∑ x ∈ S, ∑ y ∈ S, w x * w y * (z x n * z y n) := sum_congr rfl fun n _ => by
            change (∑ x ∈ S, w x * z x n) ^ 2 = _; rw [sq, sum_mul]; simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = ∑ x ∈ S, ∑ y ∈ S, w x * w y * ∑ n ∈ range N, z x n * z y n := by
            rw [sum_comm]; exact sum_congr rfl fun _ _ => by rw [sum_comm]; simp_rw [mul_sum]
      _ ≤ ∑ x ∈ S, ∑ y ∈ S, w x * w y * (3 + if x = y then (N : ℝ) / x.2 else 0) :=
            sum_le_sum fun x hx => sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (huv x y hx hy) (mul_nonneg (hw x) (hw y))
      _ = 3 * (∑ x ∈ S, w x) ^ 2 + (N : ℝ) * ∑ x ∈ S, w x ^ 2 / x.2 := by
            simp_rw [mul_add, sum_add_distrib]; rw [sum_congr rfl he, ← mul_sum]; congr 1
            rw [sq, sum_mul]; simp_rw [mul_sum]; exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
      _ = _ := by rw [show ∑ x ∈ S, w x = K * ∑ p ∈ P, Real.log p by rw [sum_product]; simp [w],
                      show ∑ x ∈ S, w x ^ 2 / x.2 = K * ∑ p ∈ P, Real.log p ^ 2 / p by rw [sum_product]; simp [w]]; ring
  have hsqN : (N.sqrt : ℝ) ≤ Real.sqrt N := (Real.le_sqrt (by positivity) (by positivity)).2 (by exact_mod_cast Nat.sqrt_le' N)
  have hθ : ∑ p ∈ P, Real.log p ≤ Real.log 4 * Real.sqrt N :=
    ((sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun p _ _ => Real.log_natCast_nonneg p).trans (prime_log_sum N.sqrt)).trans
      (mul_le_mul_of_nonneg_left hsqN (Real.log_natCast_nonneg 4))
  have hsqL : Real.log N.sqrt ≤ Real.log N / 2 := by
    rw [← Real.log_sqrt (by positivity : (0 : ℝ) ≤ N)]
    exact Real.log_le_log (by exact_mod_cast Nat.le_sqrt'.2 (by simpa using hN)) hsqN
  have h₂ : ∑ p ∈ P, Real.log p ^ 2 / p ≤ Real.log N ^ 2 := by
    have hL : 0 ≤ Real.log N := Real.log_natCast_nonneg N
    calc _ ≤ (Real.log N / 2) * ∑ p ∈ P, Real.log p / p := by
          rw [mul_sum]; refine sum_le_sum fun p hp => ?_
          rw [show Real.log p ^ 2 / p = Real.log p * (Real.log p / p) by ring]
          have hℓ : Real.log p ≤ Real.log N / 2 := (Real.log_le_log (by exact_mod_cast (hP p hp).1.pos) (by exact_mod_cast (Nat.mem_primesLE.1 (mem_filter.1 hp).1).1)).trans hsqL
          exact mul_le_mul_of_nonneg_right hℓ (div_nonneg (Real.log_natCast_nonneg p) (by positivity))
      _ ≤ (Real.log N / 2) * (Real.log N / 2 + Real.log 4) := mul_le_mul_of_nonneg_left (medium_harmonic N K hN) (by positivity)
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left hlog hL]
  have hθ₂ : ((K : ℝ) * ∑ p ∈ P, Real.log p) ^ 2 ≤ ((K : ℝ) * Real.log 4) ^ 2 * N := by
    have hθ₁ : 0 ≤ (K : ℝ) * ∑ p ∈ P, Real.log p := mul_nonneg (by positivity) (sum_nonneg fun p _ => Real.log_natCast_nonneg p)
    calc _ ≤ ((K : ℝ) * (Real.log 4 * Real.sqrt N)) ^ 2 := pow_le_pow_left₀ hθ₁ (mul_le_mul_of_nonneg_left hθ (by positivity)) _
      _ = ((K : ℝ) * Real.log 4) ^ 2 * (Real.sqrt N) ^ 2 := by ring
      _ = _ := by rw [Real.sq_sqrt (by positivity)]
  exact hmom.trans (add_le_add (by linarith [mul_le_mul_of_nonneg_left hθ₂ (by norm_num : (0 : ℝ) ≤ 3)])
    (mul_le_mul_of_nonneg_left h₂ (by positivity)))

lemma square_hits_bound {K : ℕ} (hK : 0 < K) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : ℕ, 1 ≤ T ∧ ∀ N ≥ K, ((squareHits N K T).card : ℝ) ≤ ε * N := by
  let w (a : ℕ) : ℝ := ((a : ℝ) ^ 2)⁻¹
  have hs : Summable w := by
    convert Real.summable_nat_rpow.2 (by norm_num : (-2 : ℝ) < -1) using 1
    funext a; rw [Real.rpow_neg (Nat.cast_nonneg a)]; norm_num [w, Real.rpow_natCast]
  obtain ⟨S, hS⟩ := hs.vanishing (Iio_mem_nhds (by positivity : 0 < ε / (2 * K)))
  obtain ⟨T₀, hT₀⟩ := exists_nat_subset_range S
  let T := max T₀ 1
  refine ⟨T, le_max_right _ _, fun N hN => ?_⟩
  have hsmall := Set.mem_Iio.1 (hS (Icc T (N + K)) (disjoint_left.2 fun a ha hb => by
    have := (mem_Icc.1 ha).1; have := mem_range.1 (hT₀ hb); dsimp [T] at *; omega))
  have hcnt (i : ℕ) (hi : i ∈ range K) : (((Icc T (N + K)).biUnion fun a => (range N).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n + i).card : ℝ) ≤ ε / K * N := by
    have hi' : (i : ℝ) ≤ N := by exact_mod_cast (mem_range.1 hi).le.trans hN
    calc _ ≤ ∑ a ∈ Icc T (N + K), (((range N).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n + i).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ ∑ a ∈ Icc T (N + K), 2 * (N : ℝ) * w a := sum_le_sum fun a ha => by
            have ha₀ : 0 < a := (le_max_right T₀ 1).trans (mem_Icc.1 ha).1
            have hsub : ((range N).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n + i).image (· + i) ⊆ (range (N + i + 1)).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n := fun m hm => by
              obtain ⟨n, hn, rfl⟩ := mem_image.1 hm; obtain ⟨hnN, hn0, hnD⟩ := mem_filter.1 hn
              exact mem_filter.2 ⟨mem_range.2 (by have := mem_range.1 hnN; omega), by omega, hnD⟩
            have hc := card_le_card hsub; rw [card_image_of_injective _ (fun _ _ => Nat.add_right_cancel), Nat.card_multiples'] at hc
            refine (by exact_mod_cast hc : _ ≤ (((N + i) / a ^ 2 : ℕ) : ℝ)).trans ((cast_div_le _ _ (pow_pos ha₀ _)).trans ?_)
            push_cast; rw [div_eq_mul_inv]; exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ = 2 * (N : ℝ) * ∑ a ∈ Icc T (N + K), w a := (mul_sum ..).symm
      _ ≤ 2 * (N : ℝ) * (ε / (2 * K)) := mul_le_mul_of_nonneg_left hsmall.le (by positivity)
      _ = _ := by ring
  calc ((squareHits N K T).card : ℝ) ≤ ∑ i ∈ range K, (((Icc T (N + K)).biUnion fun a => (range N).filter fun n => n ≠ 0 ∧ a ^ 2 ∣ n + i).card : ℝ) := by exact_mod_cast card_biUnion_le
    _ ≤ ∑ _ ∈ range K, ε / K * N := sum_le_sum hcnt
    _ = _ := by
      simp only [sum_const, card_range, nsmul_eq_mul]
      have : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
      field_simp

lemma signal_of_bad {N k n T M : ℕ} (hM : 0 < M) (hn : n < N) (hcut : N ≤ M * n)
    (hSq : n ∉ squareHits N (k + 1) T) (hbad : n ∉ Erdos1201.Erdos1201Set (1 / 2 : ℝ) k)
    (hbig : 4 * (2 * Real.log T + Real.log 4 * ((k + 1 : ℕ) : ℝ) + Real.log M + Real.log 4) ≤ Real.log N) :
    n ∈ highSignal N (k + 1) := by
  have hN : 1 ≤ N := by omega
  have hn₀ : 0 < n := by
    by_contra! h
    have : n = 0 := by omega
    simp [this] at hcut; omega
  have hlogn : Real.log N ≤ Real.log M + Real.log n := by
    rw [← Real.log_mul (by positivity) (by positivity)]; exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hcut)
  let K := k + 1; let P := mediumPrimes N K; let μ := ∑ p ∈ P, Real.log p / p
  have hμ := medium_harmonic N K hN
  have hsignal : signal K P n = ∑ i ∈ range K, ((∑ p ∈ P, Real.log p * indicator p i n) - μ) := by
    rw [signal, sum_product]; exact sum_congr rfl fun _ _ => by simp [centered, mul_sub, sum_sub_distrib, μ, div_eq_mul_inv]
  refine mem_filter.2 ⟨mem_range.2 hn, ?_⟩
  change (K : ℝ) * Real.log N / 4 ≤ signal K P n
  rw [hsignal, show (K : ℝ) * Real.log N / 4 = ∑ _ ∈ range K, Real.log N / 4 by simp; ring]
  refine sum_le_sum fun i hi => ?_
  have hi' : i < k + 1 := mem_range.1 hi; have hni : 0 < n + i := by omega
  obtain ⟨b, a, hb, ha, hab, hbSq⟩ := Nat.sq_mul_squarefree_of_pos hni
  have haN : a ≤ N + K := (Nat.le_of_dvd hni (hab ▸ dvd_mul_of_dvd_left (dvd_pow_self _ (by decide : 2 ≠ 0)) _)).trans (by omega)
  have haT : a < T := by by_contra! hTa; exact hSq (mem_biUnion.2 ⟨i, mem_range.2 hi', mem_biUnion.2 ⟨a, mem_Icc.2 ⟨hTa, haN⟩, mem_filter.2 ⟨mem_range.2 hn, hn₀.ne', ⟨b, hab.symm⟩⟩⟩⟩)
  have hbD : b ∣ n + i := ⟨a ^ 2, by rw [← hab, mul_comm]⟩
  have hp_le (p : ℕ) (hp : p ∈ (n + i).primeFactors) : p ≤ N.sqrt := by
    let m := ∏ j ∈ range K, (n + j); have hm : 0 < m := prod_pos fun _ _ => by omega
    have hp' := Nat.mem_primeFactors.1 hp
    have hsup : p ≤ sSup {q : ℕ | q.Prime ∧ q ∣ m} := le_csSup ⟨m, fun _ hq => Nat.le_of_dvd hm hq.2⟩ ⟨hp'.1, hp'.2.1.trans (dvd_prod_of_mem _ (mem_range.2 hi'))⟩
    have hle : ((sSup {q : ℕ | q.Prime ∧ q ∣ m} : ℕ) : ℝ) ≤ (n : ℝ) ^ (1 - (1 / 2 : ℝ)) := le_of_not_gt hbad
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← Real.sqrt_eq_rpow] at hle
    have hpow : (p : ℝ) ^ 2 ≤ n := (Real.le_sqrt (by positivity) (by positivity)).1 ((by exact_mod_cast hsup : (p : ℝ) ≤ _).trans hle)
    exact Nat.le_sqrt'.2 ((by exact_mod_cast hpow : p ^ 2 ≤ n).trans hn.le)
  have hbp (p : ℕ) (hp' : p ∈ b.primeFactors) : p.Prime ∧ p ∣ n + i ∧ p ≤ N.sqrt := by
    obtain ⟨hpr, hdiv, _⟩ := Nat.mem_primeFactors.1 hp'
    exact ⟨hpr, hdiv.trans hbD, hp_le p (Nat.mem_primeFactors.2 ⟨hpr, hdiv.trans hbD, hni.ne'⟩)⟩
  have hlb : Real.log b = ∑ p ∈ b.primeFactors, Real.log p := by
    rw [log_factors hb]; refine sum_congr rfl fun p hp => ?_
    obtain ⟨hp₁, hp₂, _⟩ := Nat.mem_primeFactors.1 hp
    rw [Nat.factorization_eq_one_of_squarefree hbSq hp₁ hp₂, Nat.cast_one, one_mul]
  have hsm : ∑ p ∈ b.primeFactors.filter (¬ K ≤ ·), Real.log p ≤ Real.log 4 * K :=
    (sum_le_sum_of_subset_of_nonneg (fun p hp => by obtain ⟨hpb, hpK⟩ := mem_filter.1 hp; exact Nat.mem_primesLE.2 ⟨Nat.le_of_lt (Nat.lt_of_not_ge hpK), (hbp p hpb).1⟩)
      fun p _ _ => Real.log_natCast_nonneg p).trans (prime_log_sum K)
  have hlg : ∑ p ∈ b.primeFactors.filter (K ≤ ·), Real.log p ≤ ∑ p ∈ P, Real.log p * indicator p i n := by
    have hsub : b.primeFactors.filter (K ≤ ·) ⊆ P.filter (· ∣ n + i) := fun p hp => by
      obtain ⟨hpb, hpK⟩ := mem_filter.1 hp; obtain ⟨h1, h2, h3⟩ := hbp p hpb
      exact mem_filter.2 ⟨mem_filter.2 ⟨Nat.mem_primesLE.2 ⟨h3, h1⟩, hpK⟩, h2⟩
    have h1 := sum_le_sum_of_subset_of_nonneg (f := fun p : ℕ => Real.log p) hsub fun p _ _ => Real.log_natCast_nonneg p
    refine h1.trans_eq ?_; rw [sum_filter]; exact sum_congr rfl fun p _ => by by_cases hp₁ : p ∣ n + i <;> simp [indicator, hp₁]
  rw [← sum_filter_add_sum_filter_not b.primeFactors (K ≤ ·)] at hlb
  have hla : Real.log a ≤ Real.log T := Real.log_le_log (by exact_mod_cast ha) (by exact_mod_cast haT.le)
  have hlogni : Real.log (n + i : ℕ) = 2 * Real.log a + Real.log b := by
    rw [← hab]; push_cast; rw [Real.log_mul (by positivity) (by positivity), Real.log_pow]; norm_num
  have hmono : Real.log n ≤ Real.log (n + i : ℕ) := Real.log_le_log (by exact_mod_cast hn₀) (by exact_mod_cast Nat.le_add_right n i)
  dsimp [P, K] at *; linarith

end OMA.E1201

open OMA.E1201 Finset Filter
open scoped Classical

theorem OMA.solution : type_of% @Erdos1201.erdos_1201.variants.epsilon_half := fun η hη => by
  by_cases ht : η = ⊤
  · subst η; exact ⟨0, by simp [EReal.sub_top]⟩
  lift η to ℝ using ⟨ht, ne_bot_of_gt hη⟩
  have hη' : 0 < η := by exact_mod_cast hη
  let ε := η / 4; have hε : 0 < ε := by dsimp [ε]; positivity
  obtain ⟨k, hk⟩ := exists_nat_gt (32 / ε); let K := k + 1; have hK : 0 < K := by dsimp [K]; omega
  have hK' : 1 ≤ ε / 32 * K := by
    have := (div_lt_iff₀ hε).1 hk; have := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ k : (k : ℝ) ≤ K) hε.le; linarith
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε); let M := m + 1; have hM : 0 < M := by dsimp [M]; omega
  have hM' : 2 ≤ ε * M := by
    have := (div_lt_iff₀ hε).1 hm; have := mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.le_succ m : (m : ℝ) ≤ M) hε.le; linarith
  obtain ⟨T, _, hSq⟩ := square_hits_bound hK hε
  let C := 2 * Real.log T + Real.log 4 * K + Real.log M + Real.log 4
  let L := max 1 (max (2 * Real.log 4) (max (4 * C) (96 * Real.log 4 ^ 2 / ε)))
  refine ⟨k, le_liminf_of_le (h := ?_)⟩
  filter_upwards [eventually_ge_atTop K, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop L,
    tendsto_natCast_atTop_atTop.eventually_ge_atTop (2 / ε)] with N hN hlog hnε
  refine EReal.coe_le_coe ?_
  have hN₁ : 1 ≤ N := hK.trans_le hN; have hN' : (0 : ℝ) < N := by exact_mod_cast hN₁
  have hlog₁ : 1 ≤ Real.log N := (le_max_left ..).trans hlog
  have hlog₂ : 2 * Real.log 4 ≤ Real.log N := (le_max_left ..).trans ((le_max_right ..).trans hlog)
  have hlog₃ : 4 * C ≤ Real.log N := (le_max_left ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hlog))
  have hlog₄ : 96 * Real.log 4 ^ 2 / ε ≤ Real.log N := (le_max_right ..).trans ((le_max_right ..).trans ((le_max_right ..).trans hlog))
  let bad := (range N).filter (· ∉ Erdos1201.Erdos1201Set (1 / 2 : ℝ) k)
  let small := (range N).filter fun n => ¬ N ≤ M * n
  have hsmall : (small.card : ℝ) ≤ ε * N := by
    have hsub : small ⊆ range (N / M + 1) := fun n hn => mem_range.2 (Nat.lt_succ_of_le ((Nat.le_div_iff_mul_le hM).2 (by have := (mem_filter.1 hn).2; rw [mul_comm]; omega)))
    have hn₁ := (div_le_iff₀ hε).1 hnε
    have hdiv : (N : ℝ) / M ≤ (ε / 2) * N := (div_le_iff₀ (by exact_mod_cast hM)).2 (by linarith [mul_le_mul_of_nonneg_right hM' (by positivity : (0 : ℝ) ≤ N / 2)])
    have hcard : (small.card : ℝ) ≤ ((N / M : ℕ) : ℝ) + 1 := by exact_mod_cast (card_le_card hsub).trans_eq (card_range _)
    linarith [cast_div_le N M hM]
  have hhigh : ((highSignal N K).card : ℝ) ≤ ε * N := by
    let t := (K : ℝ) * Real.log N / 4; have ht : 0 < t := by dsimp [t]; positivity
    have hlo : ((highSignal N K).card : ℝ) * t ^ 2 ≤ ∑ n ∈ range N, signal K (mediumPrimes N K) n ^ 2 := by
      calc _ = ∑ _ ∈ highSignal N K, t ^ 2 := by simp
        _ ≤ ∑ n ∈ highSignal N K, signal K (mediumPrimes N K) n ^ 2 := sum_le_sum fun n hn => pow_le_pow_left₀ ht.le (mem_filter.1 hn).2 _
        _ ≤ _ := sum_le_sum_of_subset_of_nonneg (filter_subset ..) fun _ _ _ => sq_nonneg _
    have hE : 3 * Real.log 4 ^ 2 ≤ ε / 32 * Real.log N ^ 2 := by
      have := (div_le_iff₀ hε).1 hlog₄; have := mul_le_mul_of_nonneg_left (by nlinarith : Real.log N ≤ Real.log N ^ 2) hε.le; linarith
    have hhi : ∑ n ∈ range N, signal K (mediumPrimes N K) n ^ 2 ≤ (ε * N) * t ^ 2 := by
      have h₁ := mul_le_mul_of_nonneg_left hE (by positivity : (0 : ℝ) ≤ K ^ 2 * N)
      have h₂ := mul_le_mul_of_nonneg_left hK' (by positivity : (0 : ℝ) ≤ N * K * Real.log N ^ 2)
      refine (medium_moment N K hN₁ hlog₂).trans ?_; dsimp [t]; ring_nf at h₁ h₂ ⊢; linarith
    exact (mul_le_mul_iff_of_pos_right (pow_pos ht _)).1 (hlo.trans hhi)
  have hcover : bad ⊆ small ∪ (squareHits N K T ∪ highSignal N K) := fun n hn => by
    obtain ⟨hnN, hbad⟩ := mem_filter.1 hn
    by_cases hcut : N ≤ M * n
    · by_cases hhit : n ∈ squareHits N K T
      · exact mem_union_right _ (mem_union_left _ hhit)
      · exact mem_union_right _ (mem_union_right _ (signal_of_bad hM (mem_range.1 hnN) hcut hhit hbad hlog₃))
    · exact mem_union_left _ (mem_filter.2 ⟨hnN, hcut⟩)
  have hb : (bad.card : ℝ) ≤ small.card + (squareHits N K T).card + (highSignal N K).card := by
    exact_mod_cast (by have := (card_le_card hcover).trans (card_union_le ..); have := card_union_le (squareHits N K T) (highSignal N K); omega : bad.card ≤ small.card + (squareHits N K T).card + (highSignal N K).card)
  have hs := hSq N hN; dsimp [ε] at hsmall hhigh hs
  change 1 - η ≤ (Nat.count (· ∈ Erdos1201.Erdos1201Set (1 / 2 : ℝ) k) N : ℝ) / N
  rw [Nat.count_eq_card_filter_range, le_div_iff₀ hN']
  have hcard : (((range N).filter (· ∈ Erdos1201.Erdos1201Set (1 / 2 : ℝ) k)).card : ℝ) + bad.card = N := by
    exact_mod_cast (card_filter_add_card_filter_not (s := range N) (· ∈ Erdos1201.Erdos1201Set (1 / 2 : ℝ) k)).trans (card_range _)
  nlinarith

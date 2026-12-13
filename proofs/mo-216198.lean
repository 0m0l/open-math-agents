import OMAStatements.S_mo_216198

namespace MO216198

open OMA.S_mo_216198

section MertensAP

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev


/-! ### Part 0: Local mirrors of statement definitions (stripped in Submission.lean) -/


/-! ### Part 1.1: Clause 3 (`k = 1, t = 0`) -/

theorem clause3 (n : ℕ) :
    classCount n 1 0 = primeCount n - (if 2 ∈ n.primeFactors then 1 else 0) := by
  classical
  unfold classCount primeCount
  have hpart :
      (n.primeFactors.filter fun p => p % 2 = 1) = n.primeFactors.erase 2 := by
    ext p
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hmod⟩
      exact ⟨by omega, hp⟩
    · rintro ⟨hne, hp⟩
      refine ⟨hp, ?_⟩
      have hpr : p.Prime := Nat.prime_of_mem_primeFactors hp
      rcases hpr.eq_two_or_odd with rfl | hodd
      · exact absurd rfl hne
      · exact hodd
  simp only [pow_one, mul_zero, zero_add, hpart]
  by_cases h2 : 2 ∈ n.primeFactors
  · rw [if_pos h2, Finset.card_erase_of_mem h2]
  · rw [if_neg h2, Finset.erase_eq_of_notMem h2, Nat.sub_zero]

/-! ### Part 1.2: Discrete Summation by Parts and Mertens' 1st Theorem -/

/-- Discrete summation by parts on `Icc a b` for `a ≤ b`. -/
lemma sum_smul_eq_sub_sum_diff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (u : ℕ → E) (w : ℕ → ℝ) (a b : ℕ) (hab : a ≤ b) :
    ∑ n ∈ Icc a b, w n • u n =
      w b • (∑ k ∈ Icc a b, u k) -
      ∑ n ∈ Ico a b, (w (n + 1) - w n) • (∑ k ∈ Icc a n, u k) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hIcc : Icc a (m + 1) = insert (m + 1) (Icc a m) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnot : m + 1 ∉ Icc a m := by simp
    have hIco : Ico a (m + 1) = insert m (Ico a m) := by
      ext k; simp only [mem_Ico, mem_insert]; omega
    have hnot_ico : m ∉ Ico a m := by simp
    rw [hIcc, sum_insert hnot, ih, hIco, sum_insert hnot_ico, sum_insert hnot]
    simp only [smul_add, sub_smul]
    abel

/-- Elementary bounds `X log X - X ≤ ∑_{n=1}^X log n ≤ X log X`. -/
lemma sum_log_Icc_bounds (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log X - (X : ℝ) ≤ ∑ n ∈ Icc 1 X, Real.log n ∧
    ∑ n ∈ Icc 1 X, Real.log n ≤ (X : ℝ) * Real.log X := by
  constructor
  · have hstep : ∀ k : ℕ, 1 ≤ k →
        ((k + 1 : ℕ) : ℝ) * Real.log (k + 1 : ℕ) - (k : ℝ) * Real.log k - 1 ≤ Real.log (k + 1 : ℕ) := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := by positivity
      have hk1_pos : (0 : ℝ) < (k + 1 : ℕ) := by positivity
      have hlog : Real.log ((k + 1 : ℕ) : ℝ) - Real.log k = Real.log (((k + 1 : ℕ) : ℝ) / k) :=
        (Real.log_div hk1_pos.ne' hk_pos.ne').symm
      have hle : Real.log (((k + 1 : ℕ) : ℝ) / k) ≤ ((k + 1 : ℕ) : ℝ) / k - 1 :=
        Real.log_le_sub_one_of_pos (by positivity)
      have hdiv : ((k + 1 : ℕ) : ℝ) / k - 1 = 1 / k := by push_cast; field_simp; ring
      rw [hdiv] at hle
      have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log k) ≤ 1 := by
        rw [hlog]
        calc (k : ℝ) * Real.log (((k + 1 : ℕ) : ℝ) / k)
            ≤ (k : ℝ) * (1 / k) := mul_le_mul_of_nonneg_left hle hk_pos.le
          _ = 1 := by field_simp
      push_cast at hmul ⊢; linarith
    induction X, hX using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by ext k; simp; omega
      rw [hIcc, sum_insert (by simp)]
      have hs := hstep m hm
      push_cast at hs ⊢
      linarith
  · calc ∑ n ∈ Icc 1 X, Real.log n
        ≤ ∑ _n ∈ Icc 1 X, Real.log X := by
          refine sum_le_sum fun n hn => Real.log_le_log (by exact_mod_cast (mem_Icc.mp hn).1) ?_
          exact_mod_cast (mem_Icc.mp hn).2
      _ = (X : ℝ) * Real.log X := by simp

/-- Exact divisor-swap identity `∑_{n=1}^X f(n) g(n)` for `g(n) = ∑_{d | n} h(d)` with `f` completely multiplicative. -/
lemma sum_mul_divisor_sum {E : Type*} [AddCommMonoid E]
    (f : ℕ → E → E) (h : ℕ → ℕ → E) (X : ℕ)
    (hcompat : ∀ d m, f (d * m) (h d m) = h d m) :
    ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m := by
  let S := (Icc 1 X).sigma fun n => n.divisors
  let T := (Icc 1 X).sigma fun d => Icc 1 (X / d)
  have hLHS : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, f n (h d (n / d)) =
      ∑ p ∈ S, f p.1 (h p.2 (p.1 / p.2)) :=
    Finset.sum_sigma' (Icc 1 X) (fun n => n.divisors) (fun n d => f n (h d (n / d)))
  have hRHS : ∑ d ∈ Icc 1 X, ∑ m ∈ Icc 1 (X / d), h d m = ∑ p ∈ T, h p.1 p.2 :=
    Finset.sum_sigma' (Icc 1 X) (fun d => Icc 1 (X / d)) (fun d m => h d m)
  rw [hLHS, hRHS]
  refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 / p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hn1, hnX⟩, ⟨hdn, _⟩⟩ := hp
    have hd1 : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hdX : d ≤ X := le_trans (Nat.le_of_dvd (by omega) hdn) hnX
    exact ⟨⟨hd1, hdX⟩, Nat.div_pos (Nat.le_of_dvd (by omega) hdn) (by omega), Nat.div_le_div_right hnX⟩
  · rintro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    rcases heq with ⟨rfl, hdiv⟩
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp₁ hp₂
    have h1 := Nat.mul_div_cancel' hp₁.2.1
    have h2 := Nat.mul_div_cancel' hp₂.2.1
    ext
    · dsimp only; rw [← h1, ← h2, hdiv]
    · rfl
  · rintro ⟨d, m⟩ hq
    simp only [S, T, mem_sigma, mem_Icc, Nat.mem_divisors] at hq ⊢
    obtain ⟨⟨hd1, hdX⟩, ⟨hm1, hmd⟩⟩ := hq
    refine ⟨⟨d * m, d⟩, ⟨⟨Nat.mul_pos hd1 hm1, ?_⟩, dvd_mul_right d m, (Nat.mul_pos hd1 hm1).ne'⟩, ?_⟩
    · have := (Nat.le_div_iff_mul_le hd1).mp hmd; linarith [mul_comm d m]
    · simp [Nat.mul_div_cancel_left m hd1]
  · rintro ⟨n, d⟩ hp
    simp only [S, mem_sigma, mem_Icc, Nat.mem_divisors] at hp
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hp.2.1
    dsimp only
    conv_lhs => rw [← hmul]
    rw [Nat.mul_div_cancel_left _ (Nat.pos_of_dvd_of_pos hp.2.1 (by omega))]
    exact hcompat d (n / d)

/-- Exact identity `∑_{n=1}^X log n = ∑_{d=1}^X Λ(d) * ⌊X / d⌋`. -/
lemma sum_log_eq_sum_vonMangoldt_mul_floor (X : ℕ) :
    ∑ n ∈ Icc 1 X, Real.log n = ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
  have h1 : ∀ n ∈ Icc 1 X, Real.log n = ∑ d ∈ n.divisors, Λ d := fun n _ =>
    (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
  rw [sum_congr rfl h1]
  have h2 := sum_mul_divisor_sum (f := fun _ x => x) (h := fun d _ => Λ d) X (fun _ _ => rfl)
  rw [h2]
  refine sum_congr rfl fun d _ => by simp [mul_comm]

/-- Chebyshev upper bound on `Icc 1 X`: `∑_{d=1}^X Λ(d) ≤ (log 4 + 4) * X`. -/
lemma sum_vonMangoldt_Icc_le (X : ℕ) :
    ∑ d ∈ Icc 1 X, Λ d ≤ (Real.log 4 + 4) * X := by
  have h1 := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) (by positivity)
  rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast] at h1
  have h0 : ∑ n ∈ Icc 0 X, Λ n = ∑ n ∈ Icc 1 X, Λ n := by
    have : Icc 0 X = insert 0 (Icc 1 X) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rwa [h0] at h1

/-- Mertens' first theorem for von Mangoldt: `|∑_{d=1}^X Λ(d)/d - log X| ≤ log 4 + 5`. -/
lemma abs_sum_vonMangoldt_div_sub_log_le (X : ℕ) (hX : 1 ≤ X) :
    |(∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - Real.log X| ≤ Real.log 4 + 5 := by
  have hXpos : (0 : ℝ) < X := by positivity
  have hlog := sum_log_Icc_bounds X hX
  have hid := sum_log_eq_sum_vonMangoldt_mul_floor X
  have hpsi := sum_vonMangoldt_Icc_le X
  have hdiff_nonneg : 0 ≤ (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_nonneg fun d hd => ?_
    have hfl : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / d := Nat.cast_div_le
    have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc 0 ≤ Λ d * ((X : ℝ) / d - ((X / d : ℕ) : ℝ)) := mul_nonneg hL (sub_nonneg.mpr hfl)
      _ = (X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ) := by ring
  have hdiff_le : (X : ℝ) * (∑ d ∈ Icc 1 X, Λ d / (d : ℝ)) - ∑ d ∈ Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) ≤
      (Real.log 4 + 4) * X := by
    rw [mul_sum, ← sum_sub_distrib]
    calc ∑ d ∈ Icc 1 X, ((X : ℝ) * (Λ d / d) - Λ d * ((X / d : ℕ) : ℝ))
        ≤ ∑ d ∈ Icc 1 X, Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hdpos : (0 : ℝ) < d := by exact_mod_cast (mem_Icc.mp hd).1
          have hfl : (X : ℝ) / d - 1 < ((X / d : ℕ) : ℝ) := by
            have hlt : X < (X / d + 1) * d := by
              have := Nat.lt_div_mul_add (a := X) (b := d) (by exact_mod_cast (mem_Icc.mp hd).1)
              linarith
            have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * d := by exact_mod_cast hlt
            have hdiv : (X : ℝ) / d < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hdpos).mpr hltR
            linarith
          have hL : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
          nlinarith [show (X : ℝ) * (Λ d / d) = Λ d * ((X : ℝ) / d) by ring]
      _ ≤ (Real.log 4 + 4) * X := hpsi
  rw [← hid] at hdiff_nonneg hdiff_le
  rw [abs_le]
  constructor
  · have : -((X : ℝ) * 1) ≤ (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) := by linarith [hlog.1]
    have hmul : -1 ≤ (∑ d ∈ Icc 1 X, Λ d / d) - Real.log X := by nlinarith
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    linarith
  · have : (X : ℝ) * ((∑ d ∈ Icc 1 X, Λ d / d) - Real.log X) ≤ (Real.log 4 + 4) * X := by linarith [hlog.2]
    nlinarith

/-- Non-prime prime-power sum `∑_{n} (if n.Prime then 0 else Λ n) / n` is summable. -/
lemma summable_vonMangoldt_nonprime_div :
    Summable fun n : ℕ => (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ) := by
  have h := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div (q := 1) (a := 0)
  refine h.congr fun n => ?_
  have hrc : ArithmeticFunction.vonMangoldt.residueClass (0 : ZMod 1) n = Λ n := by
    simp [ArithmeticFunction.vonMangoldt.residueClass, Subsingleton.elim (n : ZMod 1) 0]
  rw [hrc]

/-- Uniform bound on non-prime von Mangoldt reciprocal sums. -/
lemma exists_bound_vonMangoldt_nonprime_div :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ,
      ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) ≤ C := by
  refine ⟨∑' n : ℕ, (if n.Prime then (0 : ℝ) else Λ n) / (n : ℝ),
    tsum_nonneg fun n => by split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)],
    fun X => ?_⟩
  have heq : ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) =
      ∑ d ∈ Icc 1 X, (if d.Prime then (0 : ℝ) else Λ d) / (d : ℝ) := by
    rw [sum_filter]; refine sum_congr rfl fun d _ => by split_ifs <;> simp
  rw [heq]
  exact summable_vonMangoldt_nonprime_div.sum_le_tsum (Icc 1 X) fun n _ => by
    split_ifs <;> positivity [ArithmeticFunction.vonMangoldt_nonneg (n := n)]

/-- Mertens' first theorem for all primes: `|∑_{p ≤ X} (log p) / p - log X| ≤ C`. -/
lemma mertens_first_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X| ≤ C := by
  obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
  refine ⟨Real.log 4 + 5 + C₀, by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)], fun X hX => ?_⟩
  have hsplit : ∑ d ∈ Icc 1 X, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) +
      (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := abs_sum_vonMangoldt_div_sub_log_le X hX
  have h2 := hnp X
  have h2nn : 0 ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

/-! ### Part 1.3: Nontrivial Dirichlet Characters and Mertens' Theorem in APs -/

/-- Partial sums of a nontrivial Dirichlet character mod `q` are bounded by `q`. -/
lemma norm_sum_char_Icc_le {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) :
    ‖∑ n ∈ Icc 1 N, χ n‖ ≤ q := by
  have hq : 0 < q := NeZero.pos q
  have hfull : ∀ m : ℕ, ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = 0 := by
    intro m
    have hbij : ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) = ∑ x : ZMod q, χ x := by
      refine Finset.sum_bij (fun j _ => ((m * q + 1 + j : ℕ) : ZMod q)) ?_ ?_ ?_ ?_
      · intro _ _; exact mem_univ _
      · intro j₁ hj₁ j₂ hj₂ heq
        simp only [mem_range] at hj₁ hj₂
        have heq' : ((m * q + 1 + j₁ : ℕ) : ZMod q) = ((m * q + 1 + j₂ : ℕ) : ZMod q) := heq
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add] at heq'
        have h12 : (j₁ : ZMod q) = (j₂ : ZMod q) := add_left_cancel heq'
        have hv := congr_arg ZMod.val h12
        rw [ZMod.val_natCast_of_lt hj₁, ZMod.val_natCast_of_lt hj₂] at hv
        exact hv
      · intro x _
        let r : ℕ := (x - 1).val
        refine ⟨r, mem_range.mpr (ZMod.val_lt _), ?_⟩
        simp only [Nat.cast_add, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_add,
          Nat.cast_one, r, ZMod.natCast_zmod_val, add_sub_cancel]
      · intro _ _; rfl
    rw [hbij]
    exact MulChar.sum_eq_zero_of_ne_one hχ
  have hper : ∀ k : ℕ, ∑ n ∈ Icc 1 (k * q), χ n = 0 := by
    intro k
    induction k with
    | zero => simp
    | succ m ih =>
      have hmul : (m + 1) * q = m * q + q := by ring
      have hsplit : Icc 1 ((m + 1) * q) = Icc 1 (m * q) ∪ Icc (m * q + 1) ((m + 1) * q) := by
        ext n; simp only [mem_Icc, mem_union]; omega
      have hdisj : Disjoint (Icc 1 (m * q)) (Icc (m * q + 1) ((m + 1) * q)) := by
        rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
      rw [hsplit, sum_union hdisj, ih, zero_add]
      have hshift : ∑ n ∈ Icc (m * q + 1) ((m + 1) * q), χ n = ∑ j ∈ range q, χ (m * q + 1 + j : ℕ) := by
        refine Finset.sum_bij (fun n _ => n - (m * q + 1)) ?_ ?_ ?_ ?_
        · intro n hn; simp only [mem_Icc, mem_range] at hn ⊢; omega
        · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_Icc] at hn₁ hn₂; omega
        · intro j hj; simp only [mem_range] at hj
          refine ⟨m * q + 1 + j, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro n hn; simp only [mem_Icc] at hn
          have hsub : m * q + 1 + (n - (m * q + 1)) = n := by omega
          rw [hsub]
      rw [hshift, hfull m]
  set k := N / q
  set r := N % q
  have hN : N = k * q + r := by rw [mul_comm]; exact (Nat.div_add_mod N q).symm
  have hr : r < q := Nat.mod_lt N hq
  have hsplit : Icc 1 N = Icc 1 (k * q) ∪ Icc (k * q + 1) N := by
    ext n; simp only [mem_Icc, mem_union]; omega
  have hdisj : Disjoint (Icc 1 (k * q)) (Icc (k * q + 1) N) := by
    rw [disjoint_left]; intro n h1 h2; simp only [mem_Icc] at h1 h2; omega
  rw [hsplit, sum_union hdisj, hper k, zero_add]
  calc ‖∑ n ∈ Icc (k * q + 1) N, χ n‖
      ≤ ∑ n ∈ Icc (k * q + 1) N, ‖χ n‖ := norm_sum_le _ _
    _ ≤ ∑ _n ∈ Icc (k * q + 1) N, (1 : ℝ) := sum_le_sum fun n _ => χ.norm_le_one n
    _ = ((Icc (k * q + 1) N).card : ℝ) := by simp
    _ ≤ q := by
      have hcard : (Icc (k * q + 1) N).card = r := by rw [Nat.card_Icc]; omega
      rw [hcard]; exact_mod_cast hr.le

/-- Quantitative convergence `∑_{n=1}^N χ(n)/n → LFunction χ 1` with error `≤ 2q/N`. -/
lemma norm_sum_char_div_sub_LFunction_one_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (N : ℕ) (hN : 1 ≤ N) :
    ‖(∑ n ∈ Icc 1 N, χ n / (n : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤ 2 * (q : ℝ) / N := by
  let S : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, χ k
  have hS : ∀ n, ‖S n‖ ≤ q := fun n => norm_sum_char_Icc_le χ hχ n
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- For every real σ ≥ 1, the series ∑' n, S(n) * (n^(-σ) - (n+1)^(-σ)) converges uniformly on [1, 2]
  let term : ℝ → ℕ → ℂ := fun σ n =>
    if n = 0 then 0 else S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)
  have hdiff_bound : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, 1 ≤ n →
      0 ≤ (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ∧
      (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ 2 / ((n : ℝ) ^ 2) := by
    intro σ hσ n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hmono : ((n + 1 : ℕ) : ℝ) ^ (-σ) ≤ (n : ℝ) ^ (-σ) := by
      rw [Real.rpow_neg hn1_pos.le, Real.rpow_neg hn_pos.le]
      exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos σ)
        (Real.rpow_le_rpow hn_pos.le (by exact_mod_cast Nat.le_succ n) (by linarith [hσ.1]))
    refine ⟨sub_nonneg.mpr hmono, ?_⟩
    have hf : ∀ x ∈ Set.Icc (n : ℝ) (n + 1),
        HasDerivAt (fun t : ℝ => t ^ (-σ)) ((-σ) * x ^ (-σ - 1)) x := by
      intro x hx
      have hxpos : 0 < x := lt_of_lt_of_le hn_pos hx.1
      exact Real.hasDerivAt_rpow_const (Or.inl hxpos.ne')
    have hcont : ContinuousOn (fun t : ℝ => t ^ (-σ)) (Set.Icc (n : ℝ) (n + 1)) := fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt
    obtain ⟨ξ, hξ, hmvt⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ (-σ))
      (fun x => (-σ) * x ^ (-σ - 1)) (by linarith : (n : ℝ) < n + 1) hcont
      (fun x hx => hf x ⟨hx.1.le, hx.2.le⟩)
    have hsub : (n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) = σ * ξ ^ (-σ - 1) := by
      have hmvt' : ((n + 1 : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) / 1 = (-σ) * ξ ^ (-σ - 1) := by
        simpa [add_sub_cancel_left] using hmvt.symm
      push_cast; linarith
    rw [hsub]
    have hξ_pos : 0 < ξ := lt_trans hn_pos hξ.1
    have hpow_le : ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-2 : ℝ) := by
      calc ξ ^ (-σ - 1) ≤ (n : ℝ) ^ (-σ - 1) := by
            rw [show -σ - 1 = -(σ + 1) by ring, Real.rpow_neg hξ_pos.le, Real.rpow_neg hn_pos.le]
            exact inv_anti₀ (Real.rpow_pos_of_pos hn_pos _)
              (Real.rpow_le_rpow hn_pos.le hξ.1.le (by linarith [hσ.1]))
        _ ≤ (n : ℝ) ^ (-2 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) (by linarith [hσ.1])
    have hn_sq : (n : ℝ) ^ (-2 : ℝ) = 1 / ((n : ℝ) ^ 2) := by
      rw [show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hn_pos.le,
        Real.rpow_natCast, one_div]
    rw [hn_sq] at hpow_le
    calc σ * ξ ^ (-σ - 1) ≤ σ * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_left hpow_le (by linarith [hσ.1])
      _ ≤ 2 * (1 / (n : ℝ) ^ 2) :=
          mul_le_mul_of_nonneg_right hσ.2 (by positivity)
      _ = 2 / (n : ℝ) ^ 2 := by ring
  let bound : ℕ → ℝ := fun n => if n = 0 then 0 else (q : ℝ) * (2 / (n : ℝ) ^ 2)
  have hbound_sum : Summable bound := by
    have hsq : Summable (fun n : ℕ => (2 * (q : ℝ)) * (1 / (n : ℝ) ^ 2)) :=
      (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left (2 * (q : ℝ))
    refine Summable.of_nonneg_of_le (fun n => by dsimp [bound]; split_ifs <;> positivity) (fun n => ?_) hsq
    dsimp [bound]
    split_ifs with h0
    · positivity
    · ring_nf; exact le_rfl
  have hterm_norm : ∀ σ ∈ Set.Icc (1 : ℝ) 2, ∀ n : ℕ, ‖term σ n‖ ≤ bound n := by
    intro σ hσ n
    dsimp [term, bound]
    split_ifs with h0
    · simp
    · have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr h0
      have hb := hdiff_bound σ hσ n hn
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hb.1]
      exact mul_le_mul (hS n) hb.2 hb.1 hq0
  have hterm_summable : ∀ σ ∈ Set.Icc (1 : ℝ) 2, Summable (term σ) := fun σ hσ =>
    Summable.of_norm_bounded hbound_sum (hterm_norm σ hσ)
  -- Step 1: For σ ∈ (1, 2], LFunction χ σ = ∑' n, term σ n
  have hL_eq : ∀ σ ∈ Set.Ioc (1 : ℝ) 2, DirichletCharacter.LFunction χ (σ : ℂ) = ∑' n, term σ n := by
    intro σ hσ
    have hσ1 : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ.1
    rw [DirichletCharacter.LFunction_eq_LSeries χ hσ1]
    have hLsumm : LSeriesSummable (fun k => χ k) (σ : ℂ) :=
      LSeriesSummable_of_bounded_of_one_lt_real (m := 1) (fun n _ => χ.norm_le_one n) hσ.1
    have h1 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (LSeries (fun k => χ k) (σ : ℂ))) := by
      exact (hLsumm.hasSum.tendsto_sum_nat).comp (tendsto_add_atTop_nat 1)
    have h2 : Tendsto (fun M : ℕ => ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n)
        atTop (𝓝 (∑' n, term σ n)) := by
      have heq_sum : ∀ M : ℕ, 1 ≤ M →
          ∑ n ∈ range (M + 1), LSeries.term (fun k => χ k) (σ : ℂ) n =
            ((M : ℝ) ^ (-σ) : ℝ) • S M + ∑ n ∈ range M, term σ n := by
        intro M hM
        have hrange : range (M + 1) = insert 0 (Icc 1 M) := by ext k; simp; omega
        rw [hrange, sum_insert (by simp), LSeries.term_zero, zero_add]
        have hcongr : ∑ n ∈ Icc 1 M, LSeries.term (fun k => χ k) (σ : ℂ) n =
            ∑ n ∈ Icc 1 M, ((n : ℝ) ^ (-σ)) • χ n := by
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Icc.mp hn).1; omega
          rw [LSeries.term_of_ne_zero hn0, Complex.real_smul]
          have hcpow : ((n : ℂ) ^ (σ : ℂ))⁻¹ = (((n : ℝ) ^ (-σ) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n),
              ← Complex.ofReal_inv, Real.rpow_neg (Nat.cast_nonneg n)]
          rw [div_eq_mul_inv, hcpow, mul_comm]
        rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-σ)) 1 M hM]
        have hIco_eq : -∑ n ∈ Ico 1 M, (((n + 1 : ℕ) : ℝ) ^ (-σ) - (n : ℝ) ^ (-σ)) • S n =
            ∑ n ∈ range M, term σ n := by
          rw [← sum_neg_distrib]
          have hrM : range M = insert 0 (Ico 1 M) := by ext k; simp; omega
          rw [hrM, sum_insert (by simp)]
          simp only [term, ↓reduceIte, zero_add]
          refine sum_congr rfl fun n hn => ?_
          have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
          simp only [hn0, ↓reduceIte, Complex.real_smul]
          push_cast; ring
        rw [sub_eq_add_neg, hIco_eq]
      have htail : Tendsto (fun M : ℕ => ((M : ℝ) ^ (-σ) : ℝ) • S M) atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero (g := fun M : ℕ => (M : ℝ) ^ (-σ) * (q : ℝ)) (fun _ => norm_nonneg _) (fun M => ?_) ?_
        · rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg M) _)]
          exact mul_le_mul_of_nonneg_left (hS M) (Real.rpow_nonneg (Nat.cast_nonneg M) _)
        · have hrp : Tendsto (fun M : ℕ => (M : ℝ) ^ (-σ)) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith [hσ.1])).comp tendsto_natCast_atTop_atTop
          simpa using hrp.mul_const (q : ℝ)
      have hts : Tendsto (fun M : ℕ => ∑ n ∈ range M, term σ n) atTop (𝓝 (∑' n, term σ n)) :=
        (hterm_summable σ ⟨hσ.1.le, hσ.2⟩).hasSum.tendsto_sum_nat
      have hsum := htail.add hts
      rw [zero_add] at hsum
      exact hsum.congr' ((eventually_ge_atTop 1).mono fun M hM => (heq_sum M hM).symm)
    exact tendsto_nhds_unique h1 h2
  -- Step 2: Take σ → 1+ using continuity of LFunction χ and dominated convergence
  have hL_one : DirichletCharacter.LFunction χ 1 = ∑' n, term 1 n := by
    have hLHS : Tendsto (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ))
        (𝓝[>] (1 : ℝ)) (𝓝 (DirichletCharacter.LFunction χ 1)) := by
      have hcont : Continuous (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) :=
        (DirichletCharacter.differentiable_LFunction hχ).continuous.comp Complex.continuous_ofReal
      have h1 := (hcont.continuousAt (x := (1 : ℝ))).tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
      rwa [Complex.ofReal_one] at h1
    have hRHS : Tendsto (fun σ : ℝ => ∑' n, term σ n) (𝓝[>] (1 : ℝ)) (𝓝 (∑' n, term 1 n)) := by
      refine tendsto_tsum_of_dominated_convergence hbound_sum (fun n => ?_) ?_
      · dsimp [term]
        split_ifs with h0
        · exact tendsto_const_nhds
        · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero h0)
          have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          have hc1 : Continuous (fun σ : ℝ => (n : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn_pos.ne')
          have hc2 : Continuous (fun σ : ℝ => ((n + 1 : ℕ) : ℝ) ^ (-σ)) :=
            continuous_const.rpow continuous_neg (fun _ => Or.inl hn1_pos.ne')
          have hc : Continuous (fun σ : ℝ =>
              S n * (((n : ℝ) ^ (-σ) - ((n + 1 : ℕ) : ℝ) ^ (-σ) : ℝ) : ℂ)) :=
            continuous_const.mul (Complex.continuous_ofReal.comp (hc1.sub hc2))
          exact hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      · have hmem : Set.Ioc (1 : ℝ) 2 ∈ 𝓝[>] (1 : ℝ) := Ioc_mem_nhdsGT one_lt_two
        exact Filter.mem_of_superset hmem fun σ hσ n => hterm_norm σ ⟨hσ.1.le, hσ.2⟩ n
    have hev : (fun σ : ℝ => DirichletCharacter.LFunction χ (σ : ℂ)) =ᶠ[𝓝[>] (1 : ℝ)]
        (fun σ : ℝ => ∑' n, term σ n) :=
      Filter.mem_of_superset (Ioc_mem_nhdsGT one_lt_two) hL_eq
    exact tendsto_nhds_unique (hLHS.congr' hev) hRHS
  -- Step 3: Compare partial sum ∑_{n=1}^N χ(n)/n with ∑' n, term 1 n
  have hpartial : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n := by
    have hcongr : ∑ n ∈ Icc 1 N, χ n / (n : ℂ) = ∑ n ∈ Icc 1 N, ((n : ℝ) ^ (-1 : ℝ)) • χ n := by
      refine sum_congr rfl fun n _ => ?_
      rw [Complex.real_smul, Real.rpow_neg_one, Complex.ofReal_inv, Complex.ofReal_natCast,
        div_eq_mul_inv, mul_comm]
    rw [hcongr, sum_smul_eq_sub_sum_diff (fun k => χ k) (fun n => (n : ℝ) ^ (-1 : ℝ)) 1 N hN]
    have hIco_eq : -∑ n ∈ Ico 1 N, (((n + 1 : ℕ) : ℝ) ^ (-1 : ℝ) - (n : ℝ) ^ (-1 : ℝ)) • S n =
        ∑ n ∈ range N, term 1 n := by
      rw [← sum_neg_distrib]
      have hrN : range N = insert 0 (Ico 1 N) := by ext k; simp; omega
      rw [hrN, sum_insert (by simp)]
      simp only [term, ↓reduceIte, zero_add]
      refine sum_congr rfl fun n hn => ?_
      have hn0 : n ≠ 0 := by have := (mem_Ico.mp hn).1; omega
      simp only [hn0, ↓reduceIte, Complex.real_smul]
      push_cast; ring
    rw [sub_eq_add_neg, hIco_eq]
  have hsplit_tsum : ∑' n, term 1 n = (∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N) :=
    ((hterm_summable 1 ⟨le_rfl, by norm_num⟩).sum_add_tsum_nat_add N).symm
  rw [hpartial, hL_one, hsplit_tsum]
  have hsub_eq : (((N : ℝ) ^ (-1 : ℝ)) • S N + ∑ n ∈ range N, term 1 n) -
      ((∑ n ∈ range N, term 1 n) + ∑' k, term 1 (k + N)) =
      ((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N) := by abel
  rw [hsub_eq]
  have htele : HasSum (fun k : ℕ => (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)))
      ((q : ℝ) / (N : ℝ)) := by
    have hbase : HasSum (fun k : ℕ => 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ))
        (1 / (N : ℝ)) := by
      rw [hasSum_iff_tendsto_nat_of_nonneg]
      · have hsum_eq : ∀ M : ℕ,
            ∑ k ∈ range M, (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) =
              1 / (N : ℝ) - 1 / ((M + N : ℕ) : ℝ) := by
          intro M
          induction M with
          | zero => simp
          | succ m ih =>
            rw [sum_range_succ, ih]
            push_cast; ring
        simp_rw [hsum_eq]
        have h0 : Tendsto (fun M : ℕ => 1 / ((M + N : ℕ) : ℝ)) atTop (𝓝 0) := by
          have : Tendsto (fun M : ℕ => ((M + N : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat N)
          exact tendsto_const_nhds.div_atTop this
        simpa using tendsto_const_nhds.sub h0
      · intro k
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        have h2 : ((k + N : ℕ) : ℝ) ≤ ((k + N + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ (k + N)
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
    have hqbase := hbase.mul_left (q : ℝ)
    rwa [mul_one_div] at hqbase
  have htail_le : ‖∑' k, term 1 (k + N)‖ ≤ (q : ℝ) / (N : ℝ) := by
    have hs1 : Summable (fun k => term 1 (k + N)) :=
      (hterm_summable 1 ⟨le_rfl, by norm_num⟩).comp_injective (add_left_injective N)
    have hterm_le : ∀ k : ℕ, ‖term 1 (k + N)‖ ≤
        (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) := by
      intro k
      have hk0 : k + N ≠ 0 := by omega
      dsimp [term]
      simp only [hk0, ↓reduceIte, Real.rpow_neg_one, ← one_div]
      have hnn : 0 ≤ 1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ) := by
        have h1 : (0 : ℝ) < (k + N : ℕ) := by positivity
        exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 (by exact_mod_cast Nat.le_succ (k + N)))
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
      exact mul_le_mul_of_nonneg_right (hS (k + N)) hnn
    calc ‖∑' k, term 1 (k + N)‖
        ≤ ∑' k, ‖term 1 (k + N)‖ := norm_tsum_le_tsum_norm hs1.norm
      _ ≤ ∑' k, (q : ℝ) * (1 / ((k + N : ℕ) : ℝ) - 1 / ((k + N + 1 : ℕ) : ℝ)) :=
          Summable.tsum_le_tsum hterm_le hs1.norm htele.summable
      _ = (q : ℝ) / (N : ℝ) := htele.tsum_eq
  have hhead_le : ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ ≤ (q : ℝ) / (N : ℝ) := by
    rw [norm_smul, Real.rpow_neg_one, Real.norm_of_nonneg (by positivity), inv_mul_eq_div]
    exact div_le_div_of_nonneg_right (hS N) (Nat.cast_nonneg N)
  calc ‖((N : ℝ) ^ (-1 : ℝ)) • S N - ∑' k, term 1 (k + N)‖
      ≤ ‖((N : ℝ) ^ (-1 : ℝ)) • S N‖ + ‖∑' k, term 1 (k + N)‖ := norm_sub_le _ _
    _ ≤ (q : ℝ) / (N : ℝ) + (q : ℝ) / (N : ℝ) := add_le_add hhead_le htail_le
    _ = 2 * (q : ℝ) / (N : ℝ) := by ring

/-- `log n / n` is nonincreasing for `n ≥ 3`. -/
lemma log_div_anti (n : ℕ) (hn : 3 ≤ n) :
    Real.log ((n + 1 : ℕ) : ℝ) / ((n + 1 : ℕ) : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
  have hlog3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [← Real.exp_le_exp, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    linarith [Real.exp_one_lt_d9]
  have hlog_ge : (1 : ℝ) ≤ Real.log (n : ℝ) :=
    le_trans hlog3 (Real.log_le_log (by norm_num) (by exact_mod_cast hn))
  have hstep : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
    rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
    calc Real.log (((n + 1 : ℕ) : ℝ) / n)
        ≤ ((n + 1 : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
      _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
  rw [div_le_div_iff₀ hn1_pos hn_pos]
  have hmul : (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤ 1 := by
    calc (n : ℝ) * (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ))
        ≤ (n : ℝ) * (1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hstep hn_pos.le
      _ = 1 := by field_simp
  push_cast at hmul ⊢
  nlinarith

/-- Uniform bound `‖∑_{n=1}^X χ(n) (log n / n)‖ ≤ log 2 / 2 + 2q (log 3 / 3)` for nontrivial `χ`. -/
lemma norm_sum_char_log_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) (X : ℕ) :
    ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
      Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) := by
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have hlog2 : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hlog3 : 0 ≤ Real.log 3 / 3 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  by_cases hX3 : X < 3
  · interval_cases X
    · simp; positivity
    · simp; positivity
    · have hIcc : Icc 1 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 2 * q) hlog3]
  · push Not at hX3
    have hsplit : Icc 1 X = Icc 1 2 ∪ Icc 3 X := by ext k; simp only [mem_Icc, mem_union]; omega
    have hdisj : Disjoint (Icc 1 2) (Icc 3 X) := by
      rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
    rw [hsplit, sum_union hdisj]
    have h12 : ‖∑ n ∈ Icc (1 : ℕ) 2, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤ Real.log 2 / 2 := by
      have hIcc : Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, sum_pair (by decide)]
      simp only [Nat.cast_one, Real.log_one, zero_div, Complex.ofReal_zero, mul_zero, zero_add,
        Nat.cast_ofNat, norm_mul, Complex.norm_real, Real.norm_of_nonneg hlog2]
      have h1 : ‖χ (2 : ℕ)‖ * (Real.log 2 / 2) ≤ 1 * (Real.log 2 / 2) :=
        mul_le_mul_of_nonneg_right (χ.norm_le_one 2) hlog2
      linarith
    have h3X : ‖∑ n ∈ Icc (3 : ℕ) X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ ≤
        2 * (q : ℝ) * (Real.log 3 / 3) := by
      let w : ℕ → ℝ := fun n => Real.log n / (n : ℝ)
      have hcongr : ∑ n ∈ Icc (3 : ℕ) X, χ n * ((w n : ℝ) : ℂ) = ∑ n ∈ Icc 3 X, w n • χ n :=
        sum_congr rfl fun n _ => by rw [Complex.real_smul, mul_comm]
      rw [hcongr, sum_smul_eq_sub_sum_diff (fun k : ℕ => χ k) w 3 X hX3]
      have hS3 : ∀ m : ℕ, 3 ≤ m → ‖∑ k ∈ Icc (3 : ℕ) m, χ k‖ ≤ 2 * (q : ℝ) := by
        intro m hm
        have hsp : Icc (1 : ℕ) m = Icc 1 2 ∪ Icc 3 m := by ext k; simp only [mem_Icc, mem_union]; omega
        have hd : Disjoint (Icc (1 : ℕ) 2) (Icc 3 m) := by
          rw [disjoint_left]; intro k h1 h2; simp only [mem_Icc] at h1 h2; omega
        have heq : ∑ k ∈ Icc (3 : ℕ) m, χ k =
            (∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k) := by
          rw [hsp, sum_union hd, add_sub_cancel_left]
        rw [heq]
        calc ‖(∑ k ∈ Icc (1 : ℕ) m, χ k) - (∑ k ∈ Icc (1 : ℕ) 2, χ k)‖
            ≤ ‖∑ k ∈ Icc (1 : ℕ) m, χ k‖ + ‖∑ k ∈ Icc (1 : ℕ) 2, χ k‖ := norm_sub_le _ _
          _ ≤ q + q := add_le_add (norm_sum_char_Icc_le χ hχ m) (norm_sum_char_Icc_le χ hχ 2)
          _ = 2 * (q : ℝ) := by ring
      have hwX : 0 ≤ w X := div_nonneg (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ X))) (by positivity)
      have htele_all : ∀ M : ℕ, 3 ≤ M → ∑ n ∈ Ico 3 M, (w n - w (n + 1)) = w 3 - w M := by
        intro M hM
        induction M, hM using Nat.le_induction with
        | base => simp
        | succ m hm ih =>
          have hIco : Ico 3 (m + 1) = insert m (Ico 3 m) := by ext k; simp; omega
          rw [hIco, sum_insert (by simp), ih]; ring
      have htele : ∑ n ∈ Ico 3 X, (w n - w (n + 1)) = w 3 - w X := htele_all X hX3
      calc ‖w X • (∑ k ∈ Icc 3 X, χ k) - ∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
          ≤ ‖w X • (∑ k ∈ Icc 3 X, χ k)‖ + ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ :=
            norm_sub_le _ _
        _ ≤ w X * (2 * q) + ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
            refine add_le_add ?_ ?_
            · rw [norm_smul, Real.norm_of_nonneg hwX]
              exact mul_le_mul_of_nonneg_left (hS3 X hX3) hwX
            · calc ‖∑ n ∈ Ico 3 X, (w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖
                  ≤ ∑ n ∈ Ico 3 X, ‖(w (n + 1) - w n) • (∑ k ∈ Icc 3 n, χ k)‖ := norm_sum_le _ _
                _ ≤ ∑ n ∈ Ico 3 X, (w n - w (n + 1)) * (2 * q) := by
                    refine sum_le_sum fun n hn => ?_
                    have hn3 : 3 ≤ n := (mem_Ico.mp hn).1
                    have hanti : w (n + 1) ≤ w n := log_div_anti n hn3
                    rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr hanti), neg_sub]
                    exact mul_le_mul_of_nonneg_left (hS3 n hn3) (sub_nonneg.mpr hanti)
        _ = 2 * (q : ℝ) * (w X + ∑ n ∈ Ico 3 X, (w n - w (n + 1))) := by
            rw [← sum_mul]; ring
        _ = 2 * (q : ℝ) * w 3 := by rw [htele]; ring
        _ = 2 * (q : ℝ) * (Real.log 3 / 3) := by simp [w]
    exact le_trans (norm_add_le _ _) (add_le_add h12 h3X)

/-- For any nontrivial Dirichlet character `χ` mod `q`, `∑_{d=1}^X χ(d) Λ(d) / d` is uniformly bounded. -/
lemma norm_sum_char_vonMangoldt_div_le {q : ℕ} [NeZero q]
    (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      ‖∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
  have hLne : DirichletCharacter.LFunction χ 1 ≠ 0 := DirichletCharacter.LFunction_apply_one_ne_zero hχ
  have hLpos : 0 < ‖DirichletCharacter.LFunction χ 1‖ := norm_pos_iff.mpr hLne
  let Cnum : ℝ := Real.log 2 / 2 + 2 * (q : ℝ) * (Real.log 3 / 3) + 4 * (q : ℝ) * (Real.log 4 + 4)
  have hCnum : 0 ≤ Cnum := by
    have h2 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have h3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    positivity
  refine ⟨Cnum / ‖DirichletCharacter.LFunction χ 1‖, div_nonneg hCnum hLpos.le, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by positivity
  -- Divisor swap: ∑_{n=1}^X χ(n) (log n / n) = ∑_{d=1}^X (χ(d) Λ(d) / d) * ∑_{m=1}^{X/d} χ(m) / m
  have hswap : ∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) := by
    have h1 : ∀ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ) =
        ∑ d ∈ n.divisors, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ (n / d) / ((n / d : ℕ) : ℂ)) := by
      intro n hn
      have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
      rw [← ArithmeticFunction.vonMangoldt_sum (n := n)]
      push_cast
      rw [sum_div, mul_sum]
      refine sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hχmul : χ n = χ d * χ (n / d) := by
        conv_lhs => rw [← hmul]
        rw [Nat.cast_mul, map_mul]
      have hcast : (n : ℂ) = (d : ℂ) * ((n / d : ℕ) : ℂ) := by exact_mod_cast hmul.symm
      rw [hχmul, hcast]
      ring
    rw [sum_congr rfl h1]
    have h2 := sum_mul_divisor_sum (f := fun _ x => x)
      (h := fun d m => (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) * (χ m / (m : ℂ))) X (fun _ _ => rfl)
    rw [h2]
    exact sum_congr rfl fun d _ => (mul_sum _ _ _).symm
  -- Subtract L(1, χ) * ∑_{d=1}^X χ(d) Λ(d) / d
  let T : ℂ := ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)
  have hdiff : (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1 =
      ∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
        ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1) := by
    rw [hswap, sum_mul, ← sum_sub_distrib]
    exact sum_congr rfl fun d _ => by ring
  have hdiff_bound : ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
      T * DirichletCharacter.LFunction χ 1‖ ≤ 4 * (q : ℝ) * (Real.log 4 + 4) := by
    rw [hdiff]
    calc ‖∑ d ∈ Icc 1 X, (χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖
        ≤ ∑ d ∈ Icc 1 X, ‖(χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) *
            ((∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1)‖ :=
          norm_sum_le _ _
      _ ≤ ∑ d ∈ Icc 1 X, (4 * (q : ℝ) / (X : ℝ)) * Λ d := by
          refine sum_le_sum fun d hd => ?_
          have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
          have hdX : d ≤ X := (mem_Icc.mp hd).2
          have hdpos : (0 : ℝ) < d := by positivity
          have hm1 : 1 ≤ X / d := Nat.div_pos hdX hd1
          have hmpos : (0 : ℝ) < (X / d : ℕ) := by positivity
          have hLnn : 0 ≤ Λ d / (d : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg hdpos.le
          have h2dm : (X : ℝ) ≤ 2 * (d : ℝ) * ((X / d : ℕ) : ℝ) := by
            have hnat : X ≤ 2 * d * (X / d) := by
              have hlt : X < d * (X / d) + d := by
                have := Nat.div_add_mod X d
                have hmod : X % d < d := Nat.mod_lt X hd1
                omega
              nlinarith
            exact_mod_cast hnat
          have hinv_m : 1 / ((X / d : ℕ) : ℝ) ≤ 2 * (d : ℝ) / (X : ℝ) := by
            rw [div_le_div_iff₀ hmpos hXpos]; linarith
          rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hLnn]
          have h1 : ‖χ d‖ * (Λ d / (d : ℝ)) ≤ Λ d / (d : ℝ) := by
            have := mul_le_mul_of_nonneg_right (χ.norm_le_one d) hLnn
            simpa using this
          have h2 : ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖ ≤
              2 * (q : ℝ) / ((X / d : ℕ) : ℝ) :=
            norm_sum_char_div_sub_LFunction_one_le χ hχ (X / d) hm1
          calc (‖χ d‖ * (Λ d / (d : ℝ))) *
                ‖(∑ m ∈ Icc 1 (X / d), χ m / (m : ℂ)) - DirichletCharacter.LFunction χ 1‖
              ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ) / ((X / d : ℕ) : ℝ)) :=
                mul_le_mul h1 h2 (norm_nonneg _) hLnn
            _ = (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (1 / ((X / d : ℕ) : ℝ)) := by ring
            _ ≤ (Λ d / (d : ℝ)) * (2 * (q : ℝ)) * (2 * (d : ℝ) / (X : ℝ)) :=
                mul_le_mul_of_nonneg_left hinv_m (by positivity)
            _ = (4 * (q : ℝ) / (X : ℝ)) * Λ d := by field_simp; ring
      _ = (4 * (q : ℝ) / (X : ℝ)) * ∑ d ∈ Icc 1 X, Λ d := by rw [← mul_sum]
      _ ≤ (4 * (q : ℝ) / (X : ℝ)) * ((Real.log 4 + 4) * (X : ℝ)) :=
          mul_le_mul_of_nonneg_left (sum_vonMangoldt_Icc_le X) (by positivity)
      _ = 4 * (q : ℝ) * (Real.log 4 + 4) := by field_simp
  have hT_mul : ‖T‖ * ‖DirichletCharacter.LFunction χ 1‖ ≤ Cnum := by
    have htri : ‖T * DirichletCharacter.LFunction χ 1‖ ≤
        ‖∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)‖ +
        ‖(∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          T * DirichletCharacter.LFunction χ 1‖ := by
      have : T * DirichletCharacter.LFunction χ 1 =
          (∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
          ((∑ n ∈ Icc 1 X, χ n * (((Real.log n / (n : ℝ)) : ℝ) : ℂ)) -
            T * DirichletCharacter.LFunction χ 1) := by ring
      conv_lhs => rw [this]
      exact norm_sub_le _ _
    rw [norm_mul] at htri
    dsimp [Cnum]
    linarith [norm_sum_char_log_div_le χ hχ X, hdiff_bound]
  exact (le_div_iff₀ hLpos).mpr hT_mul

/-- Mertens' first theorem in residue classes modulo `2^k`:
`∑_{p ≤ X, p % 2^k = 2t+1} (log p) / p = (1 / 2^(k-1)) * log X + O(1)`. -/
lemma mertens_first_mod_pow_two (k t : ℕ) (hk : 1 ≤ k) (ht : t < 2 ^ (k - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          Real.log p / (p : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X| ≤ C := by
  let q : ℕ := 2 ^ k
  have : NeZero q := ⟨by positivity⟩
  have htot : q.totient = 2 ^ (k - 1) := by
    have h := Nat.totient_prime_pow Nat.prime_two (by omega : 0 < k)
    simpa [q] using h
  have h2t1_lt : 2 * t + 1 < q := by
    have hpow : q = 2 * 2 ^ (k - 1) := by
      dsimp [q]; conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
    omega
  let a : ZMod q := ((2 * t + 1 : ℕ) : ZMod q)
  have ha_unit : IsUnit a := by
    rw [ZMod.isUnit_iff_coprime]
    have hcop2 : Nat.Coprime (2 * t + 1) 2 := by
      rw [Nat.coprime_two_right]; exact ⟨t, rfl⟩
    exact hcop2.pow_right k
  -- Collect uniform bounds for every nontrivial character χ mod q
  have hχ_bound : ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 1 ≤ X →
        ‖∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ ≤ C := by
    intro χ hχ
    obtain ⟨C₁, hC₁, hΛ⟩ := norm_sum_char_vonMangoldt_div_le χ hχ
    obtain ⟨C₀, hC₀, hnp⟩ := exists_bound_vonMangoldt_nonprime_div
    refine ⟨C₁ + C₀, add_nonneg hC₁ hC₀, fun X hX => ?_⟩
    have hsplit : ∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ) =
        (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) +
        (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
      rw [← sum_filter_add_sum_filter_not (Icc 1 X) Nat.Prime
        (fun d => χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ))]
      congr 1
      refine sum_congr rfl fun p hp => ?_
      rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
    have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        (∑ d ∈ Icc 1 X, χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) -
        (∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)) := by
      rw [hsplit, add_sub_cancel_right]
    rw [heq]
    have hnp_norm : ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime),
        χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ ≤ C₀ := by
      calc ‖∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), ‖χ d * (((Λ d / (d : ℝ)) : ℝ) : ℂ)‖ :=
            norm_sum_le _ _
        _ ≤ ∑ d ∈ (Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := by
            refine sum_le_sum fun d _ => ?_
            have hnn : 0 ≤ Λ d / (d : ℝ) :=
              div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg _)
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hnn]
            simpa using mul_le_mul_of_nonneg_right (χ.norm_le_one d) hnn
        _ ≤ C₀ := hnp X
    exact le_trans (norm_sub_le _ _) (add_le_add (hΛ X hX) hnp_norm)
  choose Cχ hCχ_nn hCχ using hχ_bound
  obtain ⟨Call, hCall_nn, hmall⟩ := mertens_first_all
  let Ctot : ℝ := Call + Real.log 2 / 2 +
    ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ q)).erase 1,
      if h : χ ≠ 1 then Cχ χ h else 0
  have hCtot_nn : 0 ≤ Ctot := by
    refine add_nonneg (add_nonneg hCall_nn (by positivity)) (sum_nonneg fun χ _ => ?_)
    split_ifs with h
    · exact hCχ_nn χ h
    · exact le_rfl
  refine ⟨Ctot / (2 : ℝ) ^ (k - 1), div_nonneg hCtot_nn (by positivity), fun X hX => ?_⟩
  -- Orthogonality sum over all characters mod q
  have horth : (q.totient : ℂ) *
      (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
          Real.log p / (p : ℝ)) : ℝ) : ℂ) =
      ∑ χ : DirichletCharacter ℂ q,
        χ a⁻¹ * (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) := by
    have hswap : ∑ χ : DirichletCharacter ℂ q,
          χ a⁻¹ * (∑ p ∈ (Icc 1 X).filter Nat.Prime, χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ p) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by
      simp_rw [mul_sum, ← mul_assoc]
      rw [sum_comm]
      refine sum_congr rfl fun p _ => by rw [← sum_mul]
    rw [hswap]
    have hsimp : ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (∑ χ : DirichletCharacter ℂ q, χ a⁻¹ * χ p) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (if p % q = 2 * t + 1 then (q.totient : ℂ) * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) else 0) := by
      refine sum_congr rfl fun p _ => ?_
      rw [DirichletCharacter.sum_char_inv_mul_char_eq ℂ ha_unit (p : ZMod q)]
      have hiff : a = (p : ZMod q) ↔ p % q = 2 * t + 1 := by
        dsimp [a]
        constructor
        · intro heq
          have hv := congr_arg ZMod.val heq.symm
          rw [ZMod.val_natCast, ZMod.val_natCast_of_lt h2t1_lt] at hv
          exact hv
        · intro hmod
          rw [← ZMod.natCast_mod p q, hmod]
      by_cases h1 : a = (p : ZMod q)
      · rw [if_pos h1, if_pos (hiff.mp h1)]
      · rw [if_neg h1, if_neg (fun h2 => h1 (hiff.mpr h2)), zero_mul]
    rw [hsimp, ← sum_filter, ← mul_sum, Complex.ofReal_sum]
    have hfilt : ((Icc 1 X).filter Nat.Prime).filter (fun p => p % q = 2 * t + 1) =
        (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1) := by
      ext p; simp [and_assoc]
    rw [hfilt]
  -- Split off χ = 1 from the character sum
  have htriv : (1 : DirichletCharacter ℂ q) a⁻¹ *
      (∑ p ∈ (Icc 1 X).filter Nat.Prime,
        (1 : DirichletCharacter ℂ q) p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
      (((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) -
        (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) := by
    have h1a : (1 : DirichletCharacter ℂ q) a⁻¹ = 1 :=
      MulChar.one_apply (isUnit_iff_exists_inv.mpr ⟨a, (ZMod.inv_mul_eq_one_of_isUnit ha_unit a).mpr rfl⟩)
    rw [h1a, one_mul]
    have hval : ∀ p ∈ (Icc 1 X).filter Nat.Prime,
        (1 : DirichletCharacter ℂ q) p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) =
        if p = 2 then 0 else (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by
      intro p hp
      have hpr : p.Prime := (mem_filter.mp hp).2
      by_cases hp2 : p = 2
      · subst hp2
        have hnotu : ¬ IsUnit ((2 : ℕ) : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          intro hcop
          have hdvd : 2 ∣ q := dvd_pow_self 2 (by omega : k ≠ 0)
          have h2 : 2 ∣ Nat.gcd 2 q := Nat.dvd_gcd dvd_rfl hdvd
          rw [hcop.gcd_eq_one] at h2
          omega
        rw [if_pos rfl, MulChar.map_nonunit _ hnotu, zero_mul]
      · have hu : IsUnit (p : ZMod q) := by
          rw [ZMod.isUnit_iff_coprime]
          have hcop2 : Nat.Coprime p 2 :=
            (hpr.coprime_iff_not_dvd).mpr (fun hd => hp2 ((Nat.prime_dvd_prime_iff_eq hpr Nat.prime_two).mp hd))
          exact hcop2.pow_right k
        simp [hp2, MulChar.one_apply hu]
    rw [sum_congr rfl hval]
    have hsum_if : ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          (if p = 2 then (0 : ℂ) else (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
        (∑ p ∈ (Icc 1 X).filter Nat.Prime, (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) -
        (if 2 ≤ X then (((Real.log 2 / 2 : ℝ) : ℂ)) else 0) := by
      by_cases h2X : 2 ≤ X
      · have h2mem : 2 ∈ (Icc 1 X).filter Nat.Prime := by
          simp [mem_filter, mem_Icc, h2X, Nat.prime_two]
        rw [← add_sum_erase _ _ h2mem, ← add_sum_erase _ _ h2mem]
        simp only [↓reduceIte, h2X, zero_add, Nat.cast_ofNat]
        have hrest : ∑ p ∈ ((Icc 1 X).filter Nat.Prime).erase 2,
              (if p = 2 then (0 : ℂ) else (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) =
            ∑ p ∈ ((Icc 1 X).filter Nat.Prime).erase 2, (((Real.log p / (p : ℝ)) : ℝ) : ℂ) :=
          sum_congr rfl fun p hp => by simp [(mem_erase.mp hp).1]
        rw [hrest]; ring
      · simp only [h2X, ↓reduceIte, sub_zero]
        refine sum_congr rfl fun p hp => ?_
        have hp2 : p ≠ 2 := by have := (mem_Icc.mp (mem_filter.mp hp).1).2; omega
        simp [hp2]
    rw [hsum_if]
    push_cast
    split_ifs <;> simp
  have hnorm_tot : ‖(q.totient : ℂ) *
      (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
          Real.log p / (p : ℝ)) : ℝ) : ℂ) - ((Real.log X : ℝ) : ℂ)‖ ≤ Ctot := by
    rw [horth, ← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ q)), htriv]
    have hrew : ((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) -
          (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)) - ((Real.log X : ℝ) : ℂ) =
        ((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X) -
          (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ) +
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ) := by push_cast; ring
    rw [hrew]
    refine le_trans (norm_add_le _ _) ?_
    have h1 : ‖((((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X) -
        (if 2 ≤ X then Real.log 2 / 2 else 0) : ℝ) : ℂ)‖ ≤ Call + Real.log 2 / 2 := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have hsub := abs_sub ((∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ)) - Real.log X)
        (if 2 ≤ X then Real.log 2 / 2 else 0)
      have hif : |if 2 ≤ X then Real.log 2 / 2 else 0| ≤ Real.log 2 / 2 := by
        split_ifs
        · rw [abs_of_nonneg (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))]
        · simp; positivity
      linarith [hmall X hX]
    have h2 : ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
          χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ ≤
        ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, if h : χ ≠ 1 then Cχ χ h else 0 := by
      calc ‖∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
              χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖
          ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, ‖χ a⁻¹ * ∑ p ∈ (Icc 1 X).filter Nat.Prime,
              χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ χ ∈ (univ : Finset (DirichletCharacter ℂ q)).erase 1, if h : χ ≠ 1 then Cχ χ h else 0 := by
            refine sum_le_sum fun χ hχ => ?_
            have hne : χ ≠ 1 := (mem_erase.mp hχ).1
            rw [dif_pos hne, norm_mul]
            have hna : ‖χ a⁻¹‖ ≤ 1 := χ.norm_le_one a⁻¹
            calc ‖χ a⁻¹‖ * ‖∑ p ∈ (Icc 1 X).filter Nat.Prime,
                    χ p * (((Real.log p / (p : ℝ)) : ℝ) : ℂ)‖
                ≤ 1 * Cχ χ hne := mul_le_mul hna (hCχ χ hne X hX) (norm_nonneg _) zero_le_one
              _ = Cχ χ hne := one_mul _
    exact add_le_add h1 h2
  have hreal_norm : |(2 : ℝ) ^ (k - 1) *
      (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
        Real.log p / (p : ℝ)) - Real.log X| ≤ Ctot := by
    have hcast : (q.totient : ℂ) *
        (((∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
            Real.log p / (p : ℝ)) : ℝ) : ℂ) - ((Real.log X : ℝ) : ℂ) =
        (((2 : ℝ) ^ (k - 1) *
          (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1),
            Real.log p / (p : ℝ)) - Real.log X : ℝ) : ℂ) := by
      rw [htot]; push_cast; ring
    rw [hcast, Complex.norm_real, Real.norm_eq_abs] at hnorm_tot
    exact hnorm_tot
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := by positivity
  calc |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
          ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X|
      = |(2 : ℝ) ^ (k - 1) *
          (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
          Real.log X| / (2 : ℝ) ^ (k - 1) := by
        rw [show |(2 : ℝ) ^ (k - 1) *
            (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
            Real.log X| / (2 : ℝ) ^ (k - 1) =
            |((2 : ℝ) ^ (k - 1) *
              (∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % q = 2 * t + 1), Real.log p / (p : ℝ)) -
              Real.log X) / (2 : ℝ) ^ (k - 1)| by rw [abs_div, abs_of_pos hpow_pos]]
        congr 1
        rw [sub_div, mul_div_cancel_left₀ _ hpow_pos.ne', one_div, div_eq_inv_mul]
    _ ≤ Ctot / (2 : ℝ) ^ (k - 1) := div_le_div_of_nonneg_right hreal_norm hpow_pos.le

/-! ### Part 1.4: Mertens' Second Theorem and Turán–Kubilius Variance Bound -/

/-- Generic passage from Mertens' 1st theorem `∑_{n=2}^X u(n) (log n)/n = c log X + O(1)`
to Mertens' 2nd theorem `∑_{n=2}^X u(n)/n = c log(log X) + O(1)` for `X ≥ 3`. -/
lemma mertens_second_of_first (u : ℕ → ℝ) (c C : ℝ) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (h1 : ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) - c * Real.log X| ≤ C) :
    ∃ C' : ℝ, 0 ≤ C' ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ n ∈ Icc 2 X, u n / (n : ℝ)) - c * Real.log (Real.log X)| ≤ C' := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsq_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let Ssq : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
  have hSsq : 0 ≤ Ssq := tsum_nonneg fun n => by positivity
  let C' : ℝ := c + c * |Real.log (Real.log 2)| + c * (2 / (Real.log 2) ^ 2 * Ssq) +
    2 * C / Real.log 2
  have hC' : 0 ≤ C' := by positivity
  refine ⟨C', hC', fun X hX => ?_⟩
  let a : ℕ → ℝ := fun n => u n * Real.log n / (n : ℝ)
  let S : ℕ → ℝ := fun n => ∑ k ∈ Icc 2 n, a k
  let E : ℕ → ℝ := fun n => S n - c * Real.log n
  have hE : ∀ n : ℕ, 2 ≤ n → |E n| ≤ C := h1
  let w : ℕ → ℝ := fun n => 1 / Real.log n
  have hcongr : ∑ n ∈ Icc 2 X, u n / (n : ℝ) = ∑ n ∈ Icc 2 X, w n • a n := by
    refine sum_congr rfl fun n hn => ?_
    have hn2 : 2 ≤ n := (mem_Icc.mp hn).1
    have hln : Real.log (n : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    simp only [w, a, smul_eq_mul]; field_simp
  rw [hcongr, sum_smul_eq_sub_sum_diff a w 2 X (by omega)]
  have hrewrite : w X • S X - ∑ n ∈ Ico 2 X, (w (n + 1) - w n) • S n =
      c + c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n) := by
    have hXln : Real.log (X : ℝ) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < X))).ne'
    have hhead : w X • S X = c + w X * E X := by
      simp only [w, E, smul_eq_mul]; field_simp; ring
    have htail : -∑ n ∈ Ico 2 X, (w (n + 1) - w n) • S n =
        c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
        ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n := by
      rw [← sum_neg_distrib, mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun n hn => ?_
      have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
      have hln : Real.log (n : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
      have hln1 : Real.log ((n + 1 : ℕ) : ℝ) ≠ 0 :=
        (Real.log_pos (by exact_mod_cast (by omega : 1 < n + 1))).ne'
      have hSn : S n = c * Real.log n + E n := by dsimp [E]; ring
      simp only [w, smul_eq_mul, hSn]; field_simp; ring
    rw [sub_eq_add_neg, hhead, htail]; ring
  rw [hrewrite]
  have htele_ll_all : ∀ M : ℕ, 2 ≤ M →
      ∑ n ∈ Ico 2 M, (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))) =
        Real.log (Real.log (M : ℝ)) - Real.log (Real.log 2) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have hIco : Ico 2 (m + 1) = insert m (Ico 2 m) := by ext k; simp; omega
      rw [hIco, sum_insert (by simp), ih]; ring
  have htele_ll := htele_ll_all X (by omega)
  have hstep_ll : ∀ n : ℕ, 2 ≤ n →
      |(1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
        (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| ≤
        2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
    intro n hn
    have hn_pos : (0 : ℝ) < n := by positivity
    have hn1_pos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
    have hln_ge : Real.log 2 ≤ Real.log (n : ℝ) := Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hln_pos : 0 < Real.log (n : ℝ) := lt_of_lt_of_le hlog2_pos hln_ge
    have hln1_ge : Real.log (n : ℝ) ≤ Real.log ((n + 1 : ℕ) : ℝ) :=
      Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n)
    have hln1_pos : 0 < Real.log ((n + 1 : ℕ) : ℝ) := lt_of_lt_of_le hln_pos hln1_ge
    let d : ℝ := Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)
    have hd_nn : 0 ≤ d := sub_nonneg.mpr hln1_ge
    have hd_le : d ≤ 1 / (n : ℝ) := by
      dsimp [d]
      rw [← Real.log_div hn1_pos.ne' hn_pos.ne']
      calc Real.log (((n + 1 : ℕ) : ℝ) / n)
          ≤ ((n + 1 : ℕ) : ℝ) / n - 1 := Real.log_le_sub_one_of_pos (by positivity)
        _ = 1 / (n : ℝ) := by push_cast; field_simp; ring
    let δ : ℝ := d / Real.log (n : ℝ)
    have hδ_nn : 0 ≤ δ := div_nonneg hd_nn hln_pos.le
    have hδ_le : δ ≤ 1 / ((n : ℝ) * Real.log 2) := by
      dsimp [δ]
      calc d / Real.log (n : ℝ) ≤ (1 / (n : ℝ)) / Real.log (n : ℝ) :=
            div_le_div_of_nonneg_right hd_le hln_pos.le
        _ ≤ (1 / (n : ℝ)) / Real.log 2 :=
            div_le_div_of_nonneg_left (by positivity) hlog2_pos hln_ge
        _ = 1 / ((n : ℝ) * Real.log 2) := by ring
    have h1δ_pos : (0 : ℝ) < 1 + δ := by linarith
    have hratio : Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) = 1 + δ := by
      dsimp [δ, d]; field_simp; ring
    have hlog_sub : Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)) =
        Real.log (1 + δ) := by
      rw [← Real.log_div hln1_pos.ne' hln_pos.ne', hratio]
    have h1_sub : 1 - Real.log (n : ℝ) / Real.log ((n + 1 : ℕ) : ℝ) = δ / (1 + δ) := by
      have h1 : 1 + δ = Real.log ((n + 1 : ℕ) : ℝ) / Real.log (n : ℝ) := hratio.symm
      rw [h1]
      dsimp [δ, d]; field_simp
    rw [hlog_sub, h1_sub]
    have hupper : Real.log (1 + δ) ≤ δ := by
      have := Real.log_le_sub_one_of_pos h1δ_pos; linarith
    have hlower : δ / (1 + δ) ≤ Real.log (1 + δ) := by
      have hpos : 0 < (1 + δ)⁻¹ := inv_pos.mpr h1δ_pos
      have h := Real.log_le_sub_one_of_pos hpos
      rw [Real.log_inv] at h
      have heq : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp; ring
      linarith
    have hgap : Real.log (1 + δ) - δ / (1 + δ) ≤ δ ^ 2 := by
      have hdiff_δ : δ - δ / (1 + δ) = δ ^ 2 / (1 + δ) := by field_simp; ring
      have hdiv_le : δ ^ 2 / (1 + δ) ≤ δ ^ 2 :=
        div_le_self (sq_nonneg δ) (by linarith)
      linarith
    have habs : |δ / (1 + δ) - Real.log (1 + δ)| ≤ δ ^ 2 := by
      rw [abs_of_nonpos (sub_nonpos.mpr hlower), neg_sub]; exact hgap
    calc |δ / (1 + δ) - Real.log (1 + δ)|
        ≤ δ ^ 2 := habs
      _ ≤ (1 / ((n : ℝ) * Real.log 2)) ^ 2 := sq_le_sq' (by linarith [hδ_nn, hδ_le]) hδ_le
      _ = 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by ring
      _ ≤ 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by
          have hnn : 0 ≤ 1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) := by positivity
          have h2 : 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) =
              2 * (1 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2)) := by ring
          linarith
  have hmain_err : |(∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
      Real.log (Real.log (X : ℝ))| ≤
      |Real.log (Real.log 2)| + 2 / (Real.log 2) ^ 2 * Ssq := by
    have hsplit : (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
        Real.log (Real.log (X : ℝ)) =
        (∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))) -
        Real.log (Real.log 2) := by
      conv_rhs => rw [sum_sub_distrib, htele_ll]
      ring
    rw [hsplit]
    have hsum_le : |∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
          (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))| ≤
        2 / (Real.log 2) ^ 2 * Ssq := by
      calc |∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ))))|
          ≤ ∑ n ∈ Ico 2 X, |(1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
              (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico 2 X, 2 / (Real.log 2) ^ 2 * (1 / (n : ℝ) ^ 2) :=
            sum_le_sum fun n hn => hstep_ll n (mem_Ico.mp hn).1
        _ = 2 / (Real.log 2) ^ 2 * ∑ n ∈ Ico 2 X, (1 / (n : ℝ) ^ 2) := by rw [← mul_sum]
        _ ≤ 2 / (Real.log 2) ^ 2 * Ssq :=
            mul_le_mul_of_nonneg_left (hsq_sum.sum_le_tsum (Ico 2 X) fun n _ => by positivity)
              (by positivity)
    linarith [abs_sub (∑ n ∈ Ico 2 X, ((1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ)) -
      (Real.log (Real.log ((n + 1 : ℕ) : ℝ)) - Real.log (Real.log (n : ℝ)))))
      (Real.log (Real.log 2))]
  have hE_err : |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| ≤ 2 * C / Real.log 2 := by
    have htele_w_all : ∀ M : ℕ, 2 ≤ M → ∑ n ∈ Ico 2 M, (w n - w (n + 1)) = w 2 - w M := by
      intro M hM
      induction M, hM using Nat.le_induction with
      | base => simp
      | succ m hm ih =>
        have hIco : Ico 2 (m + 1) = insert m (Ico 2 m) := by ext k; simp; omega
        rw [hIco, sum_insert (by simp), ih]; ring
    have htele_w := htele_w_all X (by omega)
    have hwX_pos : 0 < w X := one_div_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
    have hwX_le : w X ≤ 1 / Real.log 2 :=
      one_div_le_one_div_of_le hlog2_pos (Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ X)))
    have h1 : |w X * E X| ≤ C / Real.log 2 := by
      rw [abs_mul, abs_of_pos hwX_pos]
      calc w X * |E X| ≤ (1 / Real.log 2) * C := mul_le_mul hwX_le (hE X (by omega)) (abs_nonneg _) (by positivity)
        _ = C / Real.log 2 := by ring
    have h2 : |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| ≤ C / Real.log 2 := by
      calc |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n|
          ≤ ∑ n ∈ Ico 2 X, |(w n - w (n + 1)) * E n| := abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * C := by
            refine sum_le_sum fun n hn => ?_
            have hn2 : 2 ≤ n := (mem_Ico.mp hn).1
            have hln_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
            have hanti : w (n + 1) ≤ w n :=
              one_div_le_one_div_of_le hln_pos
                (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
            rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hanti)]
            exact mul_le_mul_of_nonneg_left (hE n hn2) (sub_nonneg.mpr hanti)
        _ = (w 2 - w X) * C := by rw [← sum_mul, htele_w]
        _ ≤ (1 / Real.log 2) * C := by
            have hw2 : w 2 = 1 / Real.log 2 := by simp [w]
            have : w 2 - w X ≤ 1 / Real.log 2 := by linarith
            exact mul_le_mul_of_nonneg_right this hC
        _ = C / Real.log 2 := by ring
    calc |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n|
        ≤ |w X * E X| + |∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| := abs_add_le _ _
      _ ≤ C / Real.log 2 + C / Real.log 2 := add_le_add h1 h2
      _ = 2 * C / Real.log 2 := by ring
  have hfinal : (c + c * (∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n)) - c * Real.log (Real.log X) =
      c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
        Real.log (Real.log X)) +
      (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n) := by ring
  rw [hfinal]
  calc |c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X)) +
        (w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n)|
      ≤ |c + c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X))| +
        |w X * E X + ∑ n ∈ Ico 2 X, (w n - w (n + 1)) * E n| := abs_add_le _ _
    _ ≤ (|c| + |c * ((∑ n ∈ Ico 2 X, (1 - Real.log n / Real.log ((n + 1 : ℕ) : ℝ))) -
          Real.log (Real.log X))|) + 2 * C / Real.log 2 :=
        add_le_add (abs_add_le _ _) hE_err
    _ ≤ c + c * (|Real.log (Real.log 2)| + 2 / (Real.log 2) ^ 2 * Ssq) + 2 * C / Real.log 2 := by
        rw [abs_of_nonneg hc, abs_mul, abs_of_nonneg hc]
        linarith [mul_le_mul_of_nonneg_left hmain_err hc]
    _ = C' := by dsimp [C']; ring

/-- Mertens' second theorem for all primes: `|∑_{p ≤ X} 1/p - log(log X)| ≤ C` for `X ≥ 3`. -/
lemma mertens_second_all :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log X)| ≤ C := by
  obtain ⟨C₁, hC₁, hm1⟩ := mertens_first_all
  let u : ℕ → ℝ := fun n => if n.Prime then 1 else 0
  have h1 : ∀ X : ℕ, 2 ≤ X → |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) - 1 * Real.log X| ≤ C₁ := by
    intro X hX
    have heq : ∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ) =
        ∑ p ∈ (Icc 1 X).filter Nat.Prime, Real.log p / (p : ℝ) := by
      have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
      rw [hIcc, filter_insert, if_neg Nat.not_prime_one, sum_filter]
      refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
    rw [heq, one_mul]
    exact hm1 X (by omega)
  obtain ⟨C', hC', hm2⟩ := mertens_second_of_first u 1 C₁ zero_le_one hC₁ h1
  refine ⟨C', hC', fun X hX => ?_⟩
  have heq : ∑ p ∈ (Icc 1 X).filter Nat.Prime, (1 : ℝ) / (p : ℝ) = ∑ n ∈ Icc 2 X, u n / (n : ℝ) := by
    have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
    rw [hIcc, filter_insert, if_neg Nat.not_prime_one, sum_filter]
    refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
  rw [heq]
  simpa using hm2 X hX

/-- Mertens' second theorem in residue classes modulo `2^k`. -/
lemma mertens_second_mod_pow_two (k t : ℕ) (hk : 1 ≤ k) (ht : t < 2 ^ (k - 1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 3 ≤ X →
      |(∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          (1 : ℝ) / (p : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log (Real.log X)| ≤ C := by
  obtain ⟨C₁, hC₁, hm1⟩ := mertens_first_mod_pow_two k t hk ht
  let u : ℕ → ℝ := fun n => if n.Prime ∧ n % (2 ^ k) = 2 * t + 1 then 1 else 0
  have h1 : ∀ X : ℕ, 2 ≤ X →
      |(∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ)) -
        ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * Real.log X| ≤ C₁ := by
    intro X hX
    have heq : ∑ n ∈ Icc 2 X, u n * Real.log n / (n : ℝ) =
        ∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
          Real.log p / (p : ℝ) := by
      have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
      rw [hIcc, filter_insert, if_neg (by simp [Nat.not_prime_one]), sum_filter]
      refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
    rw [heq]
    exact hm1 X (by omega)
  obtain ⟨C', hC', hm2⟩ := mertens_second_of_first u ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) C₁
    (by positivity) hC₁ h1
  refine ⟨C', hC', fun X hX => ?_⟩
  have heq : ∑ p ∈ (Icc 1 X).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1),
        (1 : ℝ) / (p : ℝ) = ∑ n ∈ Icc 2 X, u n / (n : ℝ) := by
    have hIcc : Icc 1 X = insert 1 (Icc 2 X) := by ext k; simp; omega
    rw [hIcc, filter_insert, if_neg (by simp [Nat.not_prime_one]), sum_filter]
    refine sum_congr rfl fun n _ => by dsimp [u]; split_ifs <;> simp
  rw [heq]
  exact hm2 X hX

/-- Turán–Kubilius variance bound for `primeCount`:
`E_X[(ω(n) - log(log X))²] ≤ 2 log(log X) + C` for all `X ≥ 16`. -/
lemma turan_kubilius_primeCount :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℕ, 16 ≤ X →
      (∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2) / (X : ℝ) ≤
        2 * Real.log (Real.log X) + C := by
  obtain ⟨Cm, hCm, hm2⟩ := mertens_second_all
  let B : ℝ := 1 + Cm + Real.log 4
  have hB : 0 ≤ B := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  refine ⟨2 * (Cm + 2) + 2 * B ^ 2, by positivity, fun X hX => ?_⟩
  have hXpos : (0 : ℝ) < X := by positivity
  let y : ℕ := Nat.sqrt X
  have hy3 : 3 ≤ y := by
    dsimp [y]
    have : 4 ≤ Nat.sqrt X := Nat.le_sqrt.mpr (by omega)
    omega
  have hy_sq : y * y ≤ X := Nat.sqrt_le X
  have hX_lt : X < (y + 1) * (y + 1) := Nat.lt_succ_sqrt X
  let P : Finset ℕ := (Icc 1 y).filter Nat.Prime
  let ωy : ℕ → ℕ := fun n => (P.filter fun p => p ∣ n).card
  let μy : ℝ := ∑ p ∈ P, (1 : ℝ) / (p : ℝ)
  have hμy_nn : 0 ≤ μy := sum_nonneg fun p _ => by positivity
  have hdiff_le1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) ≤ primeCount n ∧ (primeCount n : ℝ) - ωy n ≤ 1 := by
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hsub : P.filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      simp only [mem_filter, P, mem_Icc, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1.2, hp.2, by omega⟩
    have hcard_le : ωy n ≤ primeCount n := card_le_card hsub
    have hrest_le : (n.primeFactors \ (P.filter fun p => p ∣ n)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro p hp q hq
      by_contra hne
      obtain ⟨hp_pf, hp_not⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hq_pf, hq_not⟩ := Finset.mem_sdiff.mp hq
      obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
      obtain ⟨hq_pr, hq_dvd, _⟩ := Nat.mem_primeFactors.mp hq_pf
      have hp_gt : y < p := by
        by_contra hle; push Not at hle
        exact hp_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, hle⟩, hp_pr⟩, hp_dvd⟩)
      have hq_gt : y < q := by
        by_contra hle; push Not at hle
        exact hq_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hq_pr.one_le, hle⟩, hq_pr⟩, hq_dvd⟩)
      have hcop : Nat.Coprime p q := (Nat.coprime_primes hp_pr hq_pr).mpr hne
      have hdvd : p * q ∣ n := hcop.mul_dvd_of_dvd_of_dvd hp_dvd hq_dvd
      have hle_n : p * q ≤ n := Nat.le_of_dvd (by omega) hdvd
      have hge : (y + 1) * (y + 1) ≤ p * q := Nat.mul_le_mul hp_gt hq_gt
      omega
    have hcard_eq : primeCount n = ωy n + (n.primeFactors \ (P.filter fun p => p ∣ n)).card := by
      dsimp [primeCount, ωy]
      rw [← card_union_of_disjoint disjoint_sdiff_self_right, union_sdiff_of_subset hsub]
    constructor
    · exact_mod_cast hcard_le
    · have : primeCount n ≤ ωy n + 1 := by omega
      have hR : (primeCount n : ℝ) ≤ (ωy n : ℝ) + 1 := by exact_mod_cast this
      linarith
  have hcount_dvd : ∀ d : ℕ, 1 ≤ d →
      ((Icc 1 X).filter fun n => d ∣ n).card = X / d := by
    intro d hd
    have hbij : ((Icc 1 X).filter fun n => d ∣ n).card = (Icc 1 (X / d)).card := by
      refine Finset.card_bij (fun n _ => n / d) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hd, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_filter] at hn₁ hn₂
        have h1 := Nat.mul_div_cancel' hn₁.2
        have h2 := Nat.mul_div_cancel' hn₂.2
        rw [← h1, ← h2, heq]
      · intro m hm
        simp only [mem_Icc, mem_filter] at hm ⊢
        refine ⟨d * m, ⟨⟨Nat.mul_pos hd hm.1, ?_⟩, dvd_mul_right d m⟩, Nat.mul_div_cancel_left m hd⟩
        have := (Nat.le_div_iff_mul_le hd).mp hm.2; linarith [mul_comm d m]
    rw [hbij, Nat.card_Icc]; exact Nat.add_sub_cancel (X / d) 1
  have hS1_ge : (X : ℝ) * μy - (y : ℝ) ≤ ∑ n ∈ Icc 1 X, (ωy n : ℝ) := by
    have heq : ∑ n ∈ Icc 1 X, (ωy n : ℝ) = ∑ p ∈ P, ((X / p : ℕ) : ℝ) := by
      have h1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by
        intro n _; dsimp [ωy]; rw [sum_boole]
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun p hp => ?_
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      rw [sum_boole, hcount_dvd p hp1]
    rw [heq]
    have hPcard : (P.card : ℝ) ≤ y := by
      have : P.card ≤ (Icc 1 y).card := card_le_card (filter_subset _ _)
      rw [Nat.card_Icc] at this; exact_mod_cast (by omega : P.card ≤ y)
    have hlow : ∑ p ∈ P, ((X : ℝ) / p - 1) ≤ ∑ p ∈ P, ((X / p : ℕ) : ℝ) := by
      refine sum_le_sum fun p hp => ?_
      have hp1 : 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hp_pos : (0 : ℝ) < p := by positivity
      have hlt : X < (X / p + 1) * p := by
        have := Nat.lt_div_mul_add (a := X) (b := p) hp1; linarith
      have hltR : (X : ℝ) < (((X / p : ℕ) : ℝ) + 1) * p := by exact_mod_cast hlt
      have := (div_lt_iff₀ hp_pos).mpr hltR
      linarith
    have hsum_split : ∑ p ∈ P, ((X : ℝ) / p - 1) = (X : ℝ) * μy - (P.card : ℝ) := by
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
      congr 1; refine sum_congr rfl fun p _ => by ring
    linarith
  have hS2_le : ∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 ≤ (X : ℝ) * μy + (X : ℝ) * μy ^ 2 := by
    have heq : ∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 =
        ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) := by
      have h1 : ∀ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2 =
          ∑ p ∈ P, ∑ q ∈ P, if p ∣ n ∧ q ∣ n then (1 : ℝ) else 0 := by
        intro n _
        have hω : (ωy n : ℝ) = ∑ p ∈ P, if p ∣ n then (1 : ℝ) else 0 := by dsimp [ωy]; rw [sum_boole]
        rw [sq, hω, sum_mul_sum]
        refine sum_congr rfl fun p _ => sum_congr rfl fun q _ => by split_ifs <;> simp_all
      rw [sum_congr rfl h1, sum_comm]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_comm]
      refine sum_congr rfl fun q _ => by rw [sum_boole]
    rw [heq]
    have hterm : ∀ p ∈ P, ∀ q ∈ P,
        (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ) ≤
          (if p = q then (X : ℝ) / p else 0) + (X : ℝ) / ((p : ℝ) * q) := by
      intro p hp q hq
      have hpr : p.Prime := (mem_filter.mp hp).2
      have hqr : q.Prime := (mem_filter.mp hq).2
      by_cases hpq : p = q
      · subst hpq
        simp only [↓reduceIte]
        have hf : ((Icc 1 X).filter fun n => p ∣ n ∧ p ∣ n) = (Icc 1 X).filter fun n => p ∣ n := by
          ext n; simp
        rw [hf, hcount_dvd p hpr.one_le]
        have hfl : ((X / p : ℕ) : ℝ) ≤ (X : ℝ) / p := Nat.cast_div_le
        linarith [show (0 : ℝ) ≤ (X : ℝ) / ((p : ℝ) * p) by positivity]
      · simp only [hpq, ↓reduceIte, zero_add]
        have hcop : Nat.Coprime p q := (Nat.coprime_primes hpr hqr).mpr hpq
        have hf : ((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n) = (Icc 1 X).filter fun n => p * q ∣ n := by
          ext n; simp only [mem_filter]
          exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, hcop.mul_dvd_of_dvd_of_dvd h2 h3⟩,
            fun ⟨h1, h2⟩ => ⟨h1, dvd_trans (dvd_mul_right p q) h2, dvd_trans (dvd_mul_left q p) h2⟩⟩
        rw [hf, hcount_dvd (p * q) (Nat.mul_pos hpr.pos hqr.pos)]
        have hfl : ((X / (p * q) : ℕ) : ℝ) ≤ (X : ℝ) / ((p * q : ℕ) : ℝ) := Nat.cast_div_le
        simpa [Nat.cast_mul] using hfl
    calc ∑ p ∈ P, ∑ q ∈ P, (((Icc 1 X).filter fun n => p ∣ n ∧ q ∣ n).card : ℝ)
        ≤ ∑ p ∈ P, ∑ q ∈ P, ((if p = q then (X : ℝ) / p else 0) + (X : ℝ) / ((p : ℝ) * q)) :=
          sum_le_sum fun p hp => sum_le_sum fun q hq => hterm p hp q hq
      _ = (∑ p ∈ P, (X : ℝ) / p) + ∑ p ∈ P, ∑ q ∈ P, (X : ℝ) / ((p : ℝ) * q) := by
          simp_rw [sum_add_distrib]
          congr 1
          refine sum_congr rfl fun p hp => ?_
          rw [sum_ite_eq]; simp [hp]
      _ = (X : ℝ) * μy + (X : ℝ) * μy ^ 2 := by
          congr 1
          · rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
          · rw [sq, sum_mul_sum, mul_sum]
            refine sum_congr rfl fun p _ => ?_
            rw [mul_sum]
            refine sum_congr rfl fun q _ => by ring
  have hvar_y : ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2 ≤ (X : ℝ) * μy + 2 * (X : ℝ) := by
    have hexp : ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2 =
        (∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2) - 2 * μy * (∑ n ∈ Icc 1 X, (ωy n : ℝ)) +
          (X : ℝ) * μy ^ 2 := by
      have hcard : ((Icc 1 X).card : ℝ) = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      calc ∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2
          = ∑ n ∈ Icc 1 X, ((ωy n : ℝ) ^ 2 - 2 * μy * (ωy n : ℝ) + μy ^ 2) :=
            sum_congr rfl fun n _ => by ring
        _ = (∑ n ∈ Icc 1 X, (ωy n : ℝ) ^ 2) - 2 * μy * (∑ n ∈ Icc 1 X, (ωy n : ℝ)) +
              (X : ℝ) * μy ^ 2 := by
            rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]
    have hμy_le_y : μy ≤ y := by
      calc μy ≤ ∑ _p ∈ P, (1 : ℝ) := by
            refine sum_le_sum fun p hp => ?_
            have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).1
            exact div_le_one_of_le₀ hp1 (by positivity)
        _ = (P.card : ℝ) := by simp
        _ ≤ y := by
            have : P.card ≤ (Icc 1 y).card := card_le_card (filter_subset _ _)
            rw [Nat.card_Icc] at this; exact_mod_cast (by omega : P.card ≤ y)
    have hy2_le_X : (y : ℝ) * (y : ℝ) ≤ X := by exact_mod_cast hy_sq
    have hμyy : μy * (y : ℝ) ≤ X := le_trans (mul_le_mul_of_nonneg_right hμy_le_y (Nat.cast_nonneg y)) hy2_le_X
    rw [hexp]
    nlinarith
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hlogy_pos : 0 < Real.log (y : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y))
  have hlog_comp : Real.log (X : ℝ) / 2 - Real.log 2 ≤ Real.log (y : ℝ) ∧
      Real.log (y : ℝ) ≤ Real.log (X : ℝ) / 2 := by
    constructor
    · have hXle : (X : ℝ) ≤ (2 * (y : ℝ)) ^ 2 := by
        have hnat : X ≤ (2 * y) * (2 * y) := by nlinarith
        have hR : (X : ℝ) ≤ ((2 * y : ℕ) : ℝ) * ((2 * y : ℕ) : ℝ) := by exact_mod_cast hnat
        push_cast at hR; nlinarith
      have h1 := Real.log_le_log hXpos hXle
      rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h1
      push_cast at h1; linarith
    · have hy2 : (y : ℝ) ^ 2 ≤ X := by
        have hR : ((y * y : ℕ) : ℝ) ≤ X := by exact_mod_cast hy_sq
        push_cast at hR; nlinarith
      have h1 := Real.log_le_log (by positivity) hy2
      rw [Real.log_pow] at h1; push_cast at h1; linarith
  have hll_diff : |Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ))| ≤ Real.log 4 := by
    have hle : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hlogy_pos (by linarith [hlog_comp.2, hlogX_pos])
    have hlog16 : 4 * Real.log 2 ≤ Real.log (X : ℝ) := by
      have : (2 : ℝ) ^ 4 ≤ X := by norm_num; exact_mod_cast hX
      have h := Real.log_le_log (by positivity) this
      rw [Real.log_pow] at h; push_cast at h; exact h
    have hge : Real.log (Real.log (X : ℝ)) - Real.log 4 ≤ Real.log (Real.log (y : ℝ)) := by
      rw [← Real.log_div hlogX_pos.ne' (by norm_num : (4 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) (by linarith [hlog_comp.1, hlog16])
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
  have hμy_diff : |μy - Real.log (Real.log (X : ℝ))| ≤ Cm + Real.log 4 := by
    have hmy := hm2 y hy3
    calc |μy - Real.log (Real.log (X : ℝ))|
        = |(μy - Real.log (Real.log (y : ℝ))) +
            (Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ)))| := by ring_nf
      _ ≤ |μy - Real.log (Real.log (y : ℝ))| +
            |Real.log (Real.log (y : ℝ)) - Real.log (Real.log (X : ℝ))| := abs_add_le _ _
      _ ≤ Cm + Real.log 4 := add_le_add hmy hll_diff
  have hμy_le : μy ≤ Real.log (Real.log (X : ℝ)) + Cm := by
    have hmy := hm2 y hy3
    have hle : Real.log (Real.log (y : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
      Real.log_le_log hlogy_pos (by linarith [hlog_comp.2, hlogX_pos])
    rw [abs_le] at hmy; linarith
  have htot : ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 ≤
      2 * ((X : ℝ) * μy + 2 * (X : ℝ)) + 2 * (X : ℝ) * B ^ 2 := by
    have hpt : ∀ n ∈ Icc 1 X,
        ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 ≤
          2 * ((ωy n : ℝ) - μy) ^ 2 + 2 * B ^ 2 := by
      intro n hn
      have hd := hdiff_le1 n hn
      set u : ℝ := (ωy n : ℝ) - μy
      set v : ℝ := ((primeCount n : ℝ) - ωy n) + (μy - Real.log (Real.log X))
      have heq : (primeCount n : ℝ) - Real.log (Real.log X) = u + v := by dsimp [u, v]; ring
      have hv_abs : |v| ≤ B := by
        calc |v| ≤ |(primeCount n : ℝ) - ωy n| + |μy - Real.log (Real.log X)| := abs_add_le _ _
          _ ≤ 1 + (Cm + Real.log 4) := by
              rw [abs_of_nonneg (sub_nonneg.mpr hd.1)]
              exact add_le_add hd.2 hμy_diff
          _ = B := by dsimp [B]; ring
      have hv_sq : v ^ 2 ≤ B ^ 2 := by
        rw [← sq_abs v]; exact sq_le_sq' (by linarith [abs_nonneg v, hB]) hv_abs
      rw [heq]
      nlinarith [sq_nonneg (u - v)]
    calc ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2
        ≤ ∑ n ∈ Icc 1 X, (2 * ((ωy n : ℝ) - μy) ^ 2 + 2 * B ^ 2) := sum_le_sum hpt
      _ = 2 * (∑ n ∈ Icc 1 X, ((ωy n : ℝ) - μy) ^ 2) + 2 * (X : ℝ) * B ^ 2 := by
          have hcard : ((Icc 1 X).card : ℝ) = X := by rw [Nat.card_Icc, Nat.add_sub_cancel]
          rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, hcard]; ring
      _ ≤ 2 * ((X : ℝ) * μy + 2 * (X : ℝ)) + 2 * (X : ℝ) * B ^ 2 := by linarith [hvar_y]
  rw [div_le_iff₀ hXpos]
  nlinarith

end MertensAP

section ErdosKac

open Filter MeasureTheory Finset ProbabilityTheory
open scoped BigOperators Topology ENNReal NNReal



/-! ### Part 2.1: Gaussian Moments, Complex Exponential Taylor Bound, and Lévy Continuity -/

/-- Moments of `N(0, 1)`: `0` for odd `r`, `(2m - 1)!!` for `r = 2m`. -/
def gaussianMoment : ℕ → ℝ
  | 0 => 1
  | 1 => 0
  | n + 2 => ((n + 1 : ℕ) : ℝ) * gaussianMoment n

lemma gaussianMoment_odd (m : ℕ) : gaussianMoment (2 * m + 1) = 0 := by
  induction m with
  | zero => rfl
  | succ k ih =>
    change ((2 * k + 2 : ℕ) : ℝ) * gaussianMoment (2 * k + 1) = 0
    rw [ih, mul_zero]

lemma gaussianMoment_even_succ (m : ℕ) :
    gaussianMoment (2 * (m + 1)) = (2 * (m : ℝ) + 1) * gaussianMoment (2 * m) := by
  change ((2 * m + 1 : ℕ) : ℝ) * gaussianMoment (2 * m) = _
  push_cast; ring

lemma gaussianMoment_nonneg (r : ℕ) : 0 ≤ gaussianMoment r := by
  induction r using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [gaussianMoment]
    | 1 => simp [gaussianMoment]
    | k + 2 =>
      simp only [gaussianMoment]
      exact mul_nonneg (Nat.cast_nonneg _) (ih k (by omega))

lemma gaussianMoment_even_div_factorial (m : ℕ) :
    gaussianMoment (2 * m) / ((2 * m).factorial : ℝ) = ((1 / 2 : ℝ) ^ m) / (m.factorial : ℝ) := by
  induction m with
  | zero => simp [gaussianMoment]
  | succ k ih =>
    rw [gaussianMoment_even_succ]
    have hfac : ((2 * (k + 1)).factorial : ℝ) =
        (2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ) := by
      have h1 : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
      rw [h1, Nat.factorial_succ, Nat.factorial_succ]
      push_cast; ring
    have hfac_k : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    rw [hfac, hfac_k]
    have h2k1 : (2 * (k : ℝ) + 1) ≠ 0 := by positivity
    have h2k2 : (2 * (k : ℝ) + 2) ≠ 0 := by positivity
    have hfk : ((2 * k).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hfk1 : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hk1 : ((k : ℝ) + 1) ≠ 0 := by positivity
    calc (2 * (k : ℝ) + 1) * gaussianMoment (2 * k) /
          ((2 * (k : ℝ) + 2) * (2 * (k : ℝ) + 1) * ((2 * k).factorial : ℝ))
        = (gaussianMoment (2 * k) / ((2 * k).factorial : ℝ)) / (2 * ((k : ℝ) + 1)) := by
          field_simp
      _ = (((1 / 2 : ℝ) ^ k) / (k.factorial : ℝ)) / (2 * ((k : ℝ) + 1)) := by rw [ih]
      _ = ((1 / 2 : ℝ) ^ (k + 1)) / (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
          rw [pow_succ]; field_simp

/-- Complex exponential Taylor remainder bound for real arguments:
`‖exp(i x) - ∑_{j < n} (i x)^j / j!‖ ≤ |x|^n / n!`. -/
lemma norm_cexp_I_mul_sub_taylor_le (n : ℕ) (x : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) -
      ∑ j ∈ range n, (((x : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))‖ ≤
      |x| ^ n / (n.factorial : ℝ) := by
  induction n generalizing x with
  | zero =>
    simp [Complex.norm_exp_ofReal_mul_I]
  | succ m ih =>
    let R : ℕ → ℝ → ℂ := fun k t =>
      Complex.exp ((t : ℂ) * Complex.I) -
        ∑ j ∈ range k, (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
    change ‖R (m + 1) x‖ ≤ |x| ^ (m + 1) / ((m + 1).factorial : ℝ)
    have hR0 : R (m + 1) 0 = 0 := by
      dsimp [R]
      rw [Finset.sum_range_succ']
      simp
    have hderiv : ∀ t : ℝ, HasDerivAt (R (m + 1)) (Complex.I * R m t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * Complex.I))
          (Complex.exp ((t : ℂ) * Complex.I) * Complex.I) t := by
        have hid : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
          simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
        exact hid.cexp
      have h2 : HasDerivAt (fun s : ℝ => ∑ j ∈ range (m + 1), (((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))
          (Complex.I * ∑ j ∈ range m, (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) t := by
        have hsum := HasDerivAt.fun_sum (u := range (m + 1))
          (A := fun j (s : ℝ) => ((s : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))
          (A' := fun j => if j = 0 then (0 : ℂ) else
            Complex.I * (((t : ℂ) * Complex.I) ^ (j - 1) / ((j - 1).factorial : ℂ)))
          (x := t) fun j _ => by
            cases j with
            | zero =>
              simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, ↓reduceIte]
              exact hasDerivAt_const t (1 : ℂ)
            | succ k =>
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
              have hbase : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
                simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).mul_const Complex.I
              have hpow := (hbase.pow (k + 1)).div_const (((k + 1).factorial : ℕ) : ℂ)
              refine hpow.congr_deriv ?_
              rw [Nat.factorial_succ, Nat.add_sub_cancel]
              push_cast
              have hk1 : ((k : ℂ) + 1) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero k)
              have hkf : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
              field_simp
        refine hsum.congr_deriv ?_
        rw [Finset.sum_range_succ', if_pos rfl, add_zero, Finset.mul_sum]
        refine sum_congr rfl fun k _ => by simp
      have hsub := h1.sub h2
      refine hsub.congr_deriv ?_
      dsimp [R]; ring
    have hcont : Continuous (fun t : ℝ => Complex.I * R m t) := by
      dsimp [R]
      refine continuous_const.mul ((Complex.continuous_exp.comp
        (Complex.continuous_ofReal.mul continuous_const)).sub ?_)
      exact continuous_finsetSum _ fun j _ =>
        ((Complex.continuous_ofReal.mul continuous_const).pow j).div_const _
    have hftc : R (m + 1) x = ∫ t in (0 : ℝ)..x, Complex.I * R m t := by
      have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ => hderiv t) (hcont.intervalIntegrable 0 x)
      rw [hR0, sub_zero] at h
      exact h.symm
    rw [hftc]
    have hbound_int : ∀ t : ℝ, ‖Complex.I * R m t‖ ≤ |t| ^ m / (m.factorial : ℝ) := by
      intro t
      rw [norm_mul, Complex.norm_I, one_mul]
      exact ih t
    by_cases hx : 0 ≤ x
    · calc ‖∫ t in (0 : ℝ)..x, Complex.I * R m t‖
          ≤ ∫ t in (0 : ℝ)..x, ‖Complex.I * R m t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx
        _ ≤ ∫ t in (0 : ℝ)..x, t ^ m / (m.factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx (hcont.norm.intervalIntegrable 0 x)
              (((continuous_pow m).div_const _).intervalIntegrable 0 x) fun t ht => ?_
            simpa [abs_of_nonneg ht.1] using hbound_int t
        _ = (∫ t in (0 : ℝ)..x, t ^ m) / (m.factorial : ℝ) := intervalIntegral.integral_div _ _
        _ = (x ^ (m + 1) / ((m : ℝ) + 1)) / (m.factorial : ℝ) := by
            rw [integral_pow]; simp
        _ = |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [abs_of_nonneg hx, Nat.factorial_succ]; push_cast; field_simp
    · push Not at hx
      rw [intervalIntegral.integral_symm, norm_neg]
      calc ‖∫ t in x..(0 : ℝ), Complex.I * R m t‖
          ≤ ∫ t in x..(0 : ℝ), ‖Complex.I * R m t‖ :=
            intervalIntegral.norm_integral_le_integral_norm hx.le
        _ ≤ ∫ t in x..(0 : ℝ), (-t) ^ m / (m.factorial : ℝ) := by
            refine intervalIntegral.integral_mono_on hx.le (hcont.norm.intervalIntegrable x 0)
              ((((continuous_neg.pow m).div_const _)).intervalIntegrable x 0) fun t ht => ?_
            simpa [abs_of_nonpos ht.2] using hbound_int t
        _ = (∫ t in x..(0 : ℝ), (-t) ^ m) / (m.factorial : ℝ) := intervalIntegral.integral_div _ _
        _ = (∫ t in (0 : ℝ)..(-x), t ^ m) / (m.factorial : ℝ) := by
            congr 1
            have h := intervalIntegral.integral_comp_neg (fun t : ℝ => t ^ m) (a := x) (b := 0)
            simpa using h
        _ = ((-x) ^ (m + 1) / ((m : ℝ) + 1)) / (m.factorial : ℝ) := by
            rw [integral_pow]; simp
        _ = |x| ^ (m + 1) / ((m + 1).factorial : ℝ) := by
            rw [abs_of_neg hx, Nat.factorial_succ]; push_cast; field_simp

/-- Method of moments implies pointwise convergence of empirical characteristic functions to
`exp(-t²/2)`. -/
lemma tendsto_charFun_of_tendsto_moments (Z : ℕ → ℕ → ℝ)
    (hmom : ∀ r : ℕ, Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (Z X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r))) (t : ℝ) :
    Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ))
      atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2) / 2))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Step 1: pick M large so partial sum of exp(-t²/2) and tail bound (t²/2)^M / M! are both small
  have hexp_sum : Tendsto (fun M : ℕ => ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ))
      atTop (𝓝 (Complex.exp (-((t : ℂ) ^ 2) / 2))) := by
    have hs := Complex.exp_eq_exp_ℂ ▸ (NormedSpace.expSeries_div_hasSum_exp (-((t : ℂ) ^ 2) / 2))
    simpa [div_eq_mul_inv] using hs.tendsto_sum_nat
  have htail_zero : Tendsto (fun M : ℕ => (t ^ 2 / 2) ^ M / (M.factorial : ℝ)) atTop (𝓝 0) :=
    (Real.summable_pow_div_factorial (t ^ 2 / 2)).tendsto_atTop_zero
  obtain ⟨M₁, hM₁⟩ := (Metric.tendsto_atTop.mp hexp_sum) (ε / 3) (by positivity)
  obtain ⟨M₂, hM₂⟩ := (Metric.tendsto_atTop.mp htail_zero) (ε / 4) (by positivity)
  let M : ℕ := max M₁ M₂
  have hM_exp : ‖(∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)) -
      Complex.exp (-((t : ℂ) ^ 2) / 2)‖ < ε / 3 := by
    simpa [dist_eq_norm] using hM₁ M (le_max_left _ _)
  have hM_tail : (t ^ 2 / 2) ^ M / (M.factorial : ℝ) < ε / 4 := by
    have h := hM₂ M (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Step 2: express the degree 2M Taylor polynomial in moments as the degree M partial sum of exp(-t²/2)
  have hpoly_eq : ∑ j ∈ range (2 * M),
        (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) * (gaussianMoment j : ℂ) =
      ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ) := by
    induction M with
    | zero => simp
    | succ k ih =>
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, sum_range_succ, sum_range_succ,
        sum_range_succ, ih, gaussianMoment_odd k, Complex.ofReal_zero, mul_zero, add_zero]
      congr 1
      have hI : Complex.I ^ (2 * k) = (-1 : ℂ) ^ k := by
        rw [pow_mul, Complex.I_sq]
      have hm_div : ((gaussianMoment (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) =
          (((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_div, gaussianMoment_even_div_factorial]
      calc (((t : ℂ) * Complex.I) ^ (2 * k) / ((2 * k).factorial : ℂ)) * (gaussianMoment (2 * k) : ℂ)
          = ((t : ℂ) ^ (2 * k) * Complex.I ^ (2 * k)) *
              ((gaussianMoment (2 * k) : ℂ) / ((2 * k).factorial : ℂ)) := by
            rw [mul_pow]; ring
        _ = ((t : ℂ) ^ 2) ^ k * (-1 : ℂ) ^ k * (((1 / 2 : ℝ) ^ k / (k.factorial : ℝ) : ℝ) : ℂ) := by
            rw [hI, hm_div, pow_mul]
        _ = (-((t : ℂ) ^ 2) / 2) ^ k / (k.factorial : ℂ) := by
            push_cast
            rw [mul_div_assoc', ← mul_pow, ← mul_pow]
            ring
  -- Step 3: finite sum of empirical moments converges to hpoly_eq
  have hpoly_lim : Tendsto (fun X : ℕ =>
      ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
        ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ))
      atTop (𝓝 (∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ))) := by
    rw [← hpoly_eq]
    refine tendsto_finsetSum _ fun j _ => ?_
    exact tendsto_const_nhds.mul (Complex.continuous_ofReal.continuousAt.tendsto.comp (hmom j))
  -- Step 4: error bound term t^(2M)/(2M)! * E_X[Z^(2M)] converges to (t^2/2)^M / M! < ε / 4
  have herr_lim : Tendsto (fun X : ℕ =>
      (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)))
      atTop (𝓝 ((t ^ 2 / 2) ^ M / (M.factorial : ℝ))) := by
    have heq_lim : (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * gaussianMoment (2 * M) =
        (t ^ 2 / 2) ^ M / (M.factorial : ℝ) := by
      have hsq : |t| ^ (2 * M) = (t ^ 2) ^ M := by rw [pow_mul, sq_abs]
      calc (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * gaussianMoment (2 * M)
          = (t ^ 2) ^ M * (gaussianMoment (2 * M) / ((2 * M).factorial : ℝ)) := by rw [hsq]; ring
        _ = (t ^ 2) ^ M * (((1 / 2 : ℝ) ^ M) / (M.factorial : ℝ)) := by
            rw [gaussianMoment_even_div_factorial]
        _ = ((t ^ 2) ^ M * (1 / 2 : ℝ) ^ M) / (M.factorial : ℝ) := by ring
        _ = (t ^ 2 / 2) ^ M / (M.factorial : ℝ) := by rw [← mul_pow, mul_one_div]
    rw [← heq_lim]
    exact tendsto_const_nhds.mul (hmom (2 * M))
  obtain ⟨N₁, hN₁⟩ := (Metric.tendsto_atTop.mp hpoly_lim) (ε / 3) (by positivity)
  obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp herr_lim) (ε / 12) (by positivity)
  refine ⟨max 1 (max N₁ N₂), fun X hX => ?_⟩
  have hX1 : 1 ≤ X := le_trans (le_max_left _ _) hX
  have hXpos : (0 : ℝ) < X := by positivity
  have hN₁' := hN₁ X (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX)
  have hN₂' := hN₂ X (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX)
  rw [dist_eq_norm] at hN₁' ⊢
  rw [Real.dist_eq] at hN₂'
  have happrox : ‖(∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
      ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
        ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)‖ ≤
      (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) := by
    have hrew : (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
        ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
          ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ) =
        (∑ n ∈ Icc 1 X, (Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
          ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))) /
          (X : ℂ) := by
      have hswap : ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
            ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ) =
          (∑ n ∈ Icc 1 X, ∑ j ∈ range (2 * M),
            ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))) / (X : ℂ) := by
        rw [sum_comm, sum_div]
        refine sum_congr rfl fun j _ => ?_
        push_cast
        rw [mul_div_assoc', mul_sum]
        congr 1
        refine sum_congr rfl fun n _ => ?_
        rw [mul_assoc, mul_pow, mul_pow]
        ring
      rw [hswap, ← sub_div, sum_sub_distrib]
    rw [hrew, norm_div, Complex.norm_natCast]
    calc ‖∑ n ∈ Icc 1 X, (Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
            ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)))‖ /
            (X : ℝ)
        ≤ (∑ n ∈ Icc 1 X, ‖Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I) -
            ∑ j ∈ range (2 * M), ((((Z X n * t : ℝ) : ℂ) * Complex.I) ^ j / (j.factorial : ℂ))‖) /
            (X : ℝ) := div_le_div_of_nonneg_right (norm_sum_le _ _) hXpos.le
      _ ≤ (∑ n ∈ Icc 1 X, |Z X n * t| ^ (2 * M) / ((2 * M).factorial : ℝ)) / (X : ℝ) := by
          refine div_le_div_of_nonneg_right (sum_le_sum fun n _ => ?_) hXpos.le
          exact norm_cexp_I_mul_sub_taylor_le (2 * M) (Z X n * t)
      _ = (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) *
            ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) := by
          have hterm : ∀ n ∈ Icc 1 X,
              |Z X n * t| ^ (2 * M) / ((2 * M).factorial : ℝ) =
                (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) * (Z X n) ^ (2 * M) := by
            intro n _
            rw [abs_mul, mul_pow, pow_mul (|Z X n|), sq_abs, ← pow_mul]
            ring
          rw [sum_congr rfl hterm, ← mul_sum, mul_div_assoc]
  have herr_small : (|t| ^ (2 * M) / ((2 * M).factorial : ℝ)) *
      ((∑ n ∈ Icc 1 X, (Z X n) ^ (2 * M)) / (X : ℝ)) < ε / 3 := by
    have hlt := (abs_lt.mp hN₂').2
    linarith
  let E₁ : ℂ := (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
    ∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
      ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)
  let E₂ : ℂ := (∑ j ∈ range (2 * M), (((t : ℂ) * Complex.I) ^ j / (j.factorial : ℂ)) *
      ((((∑ n ∈ Icc 1 X, (Z X n) ^ j) / (X : ℝ)) : ℝ) : ℂ)) -
    ∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)
  let E₃ : ℂ := (∑ m ∈ range M, (-((t : ℂ) ^ 2) / 2) ^ m / (m.factorial : ℂ)) -
    Complex.exp (-((t : ℂ) ^ 2) / 2)
  have hsub1 : (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ) -
      Complex.exp (-((t : ℂ) ^ 2) / 2) = E₁ + E₂ + E₃ := by dsimp [E₁, E₂, E₃]; ring
  rw [hsub1]
  have h1 : ‖E₁‖ < ε / 3 := lt_of_le_of_lt happrox herr_small
  have h2 : ‖E₂‖ < ε / 3 := hN₁'
  have h3 : ‖E₃‖ < ε / 3 := hM_exp
  calc ‖E₁ + E₂ + E₃‖ ≤ ‖E₁ + E₂‖ + ‖E₃‖ := norm_add_le _ _
    _ ≤ ‖E₁‖ + ‖E₂‖ + ‖E₃‖ := by linarith [norm_add_le E₁ E₂]
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

/-- Empirical probability measure on `ℝ` for `Z : ℕ → ℝ` over `n ∈ Icc 1 X`. -/
noncomputable def empMeasure (X : ℕ) (Z : ℕ → ℝ) : Measure ℝ :=
  if X = 0 then Measure.dirac 0
  else ((X : ℝ≥0∞)⁻¹) • ∑ n ∈ Icc 1 X, Measure.dirac (Z n)

lemma empMeasure_isProb (X : ℕ) (Z : ℕ → ℝ) : IsProbabilityMeasure (empMeasure X Z) := by
  constructor
  unfold empMeasure
  split_ifs with h0
  · simp
  · simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ, Pi.one_apply,
      sum_const, nsmul_eq_mul, mul_one, Nat.card_Icc, Nat.add_sub_cancel]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr h0) (ENNReal.natCast_ne_top X)

lemma gaussianCDF_eq_toReal_gaussianReal (u : ℝ) :
    gaussianCDF u = ((ProbabilityTheory.gaussianReal 0 1) (Set.Iic u)).toReal := by
  rw [ProbabilityTheory.gaussianReal_apply_eq_integral 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0) (Set.Iic u),
    ENNReal.toReal_ofReal (setIntegral_nonneg measurableSet_Iic fun x _ =>
      ProbabilityTheory.gaussianPDFReal_nonneg 0 1 x)]
  unfold gaussianCDF
  refine setIntegral_congr_fun measurableSet_Iic fun y _ => ?_
  simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]

lemma continuous_gaussianCDF : Continuous gaussianCDF := by
  rw [Metric.continuous_iff]
  intro u ε hε
  refine ⟨ε * Real.sqrt (2 * Real.pi), by positivity, fun v huv => ?_⟩
  have hdiff : ∀ a b : ℝ, a ≤ b →
      gaussianCDF b - gaussianCDF a ≤ (b - a) / Real.sqrt (2 * Real.pi) := by
    intro a b hab
    have hsplit : Set.Iic b = Set.Iic a ∪ Set.Ioc a b := by
      ext x; simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hx; by_cases hxa : x ≤ a; exact Or.inl hxa; exact Or.inr ⟨lt_of_not_ge hxa, hx⟩
      · rintro (h | h); exact le_trans h hab; exact h.2
    have hdisj : Disjoint (Set.Iic a) (Set.Ioc a b) := by
      rw [Set.disjoint_left]; intro x h1 h2; simp only [Set.mem_Iic, Set.mem_Ioc] at h1 h2; linarith
    have hint : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)) volume := by
      have h := ProbabilityTheory.integrable_gaussianPDFReal 0 1
      refine h.congr (ae_of_all _ fun y => ?_)
      simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]
    unfold gaussianCDF
    rw [hsplit, setIntegral_union hdisj measurableSet_Ioc hint.integrableOn hint.integrableOn,
      add_sub_cancel_left]
    calc ∫ y in Set.Ioc a b, Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)
        ≤ ∫ _y in Set.Ioc a b, (1 : ℝ) / Real.sqrt (2 * Real.pi) := by
          refine setIntegral_mono_on hint.integrableOn
            (integrableOn_const (hs := measure_Ioc_lt_top.ne)) measurableSet_Ioc fun y _ => ?_
          refine div_le_div_of_nonneg_right ?_ (by positivity)
          exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg y])
      _ = (b - a) / Real.sqrt (2 * Real.pi) := by
          rw [setIntegral_const, smul_eq_mul, Measure.real, Real.volume_Ioc,
            ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
          ring
  have hmono : Monotone gaussianCDF := fun a b hab => by
    have hint : Integrable (fun y : ℝ => Real.exp (-(y ^ 2) / 2) / Real.sqrt (2 * Real.pi)) volume := by
      have h := ProbabilityTheory.integrable_gaussianPDFReal 0 1
      refine h.congr (ae_of_all _ fun y => ?_)
      simp [ProbabilityTheory.gaussianPDFReal, div_eq_mul_inv, mul_comm]
    exact setIntegral_mono_set hint.integrableOn (ae_of_all _ fun y => by positivity)
      (Eventually.of_forall (Set.Iic_subset_Iic.mpr hab))
  rw [Real.dist_eq] at huv ⊢
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := by positivity
  rcases le_total u v with hle | hle
  · rw [abs_of_nonneg (sub_nonneg.mpr (hmono hle))]
    rw [abs_of_nonneg (sub_nonneg.mpr hle)] at huv
    calc gaussianCDF v - gaussianCDF u
        ≤ (v - u) / Real.sqrt (2 * Real.pi) := hdiff u v hle
      _ < (ε * Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) :=
          div_lt_div_of_pos_right huv hsqrt_pos
      _ = ε := mul_div_cancel_right₀ ε hsqrt_pos.ne'
  · rw [abs_of_nonpos (sub_nonpos.mpr (hmono hle)), neg_sub]
    rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub] at huv
    calc gaussianCDF u - gaussianCDF v
        ≤ (u - v) / Real.sqrt (2 * Real.pi) := hdiff v u hle
      _ < (ε * Real.sqrt (2 * Real.pi)) / Real.sqrt (2 * Real.pi) :=
          div_lt_div_of_pos_right huv hsqrt_pos
      _ = ε := mul_div_cancel_right₀ ε hsqrt_pos.ne'

lemma tendsto_gaussianCDF_neg_atTop :
    Tendsto (fun M : ℕ => gaussianCDF (-(M : ℝ))) atTop (𝓝 0) := by
  have hanti : Antitone (fun M : ℕ => Set.Iic (-(M : ℝ))) := fun a b hab x hx =>
    Set.mem_Iic.mpr (le_trans (Set.mem_Iic.mp hx) (neg_le_neg (Nat.cast_le.mpr hab)))
  have hinter : (⋂ M : ℕ, Set.Iic (-(M : ℝ))) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_Iic, Set.mem_empty_iff_false, iff_false, not_forall, not_le]
    obtain ⟨M, hM⟩ := exists_nat_gt (-x)
    exact ⟨M, by linarith⟩
  have hmeas := tendsto_measure_iInter_atTop (μ := ProbabilityTheory.gaussianReal 0 1)
    (fun M => measurableSet_Iic.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at hmeas
  have hreal := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hmeas
  simpa [Function.comp_def, gaussianCDF_eq_toReal_gaussianReal] using hreal

/-- Method of moments implies convergence of empirical CDFs to `gaussianCDF u` via Lévy continuity. -/
lemma tendsto_density_of_tendsto_moments (Z : ℕ → ℕ → ℝ)
    (hmom : ∀ r : ℕ, Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (Z X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r))) (u : ℝ) :
    Tendsto (fun X : ℕ => density X fun n => Z X n ≤ u) atTop (𝓝 (gaussianCDF u)) := by
  let μs : ℕ → ProbabilityMeasure ℝ := fun X => ⟨empMeasure X (Z X), empMeasure_isProb X (Z X)⟩
  let μ₀ : ProbabilityMeasure ℝ := ⟨ProbabilityTheory.gaussianReal 0 1, inferInstance⟩
  have hchar : ∀ t : ℝ, Tendsto (fun X : ℕ => charFun (μs X : Measure ℝ) t) atTop
      (𝓝 (charFun (μ₀ : Measure ℝ) t)) := by
    intro t
    have h0 : charFun (μ₀ : Measure ℝ) t = Complex.exp (-((t : ℂ) ^ 2) / 2) := by
      change charFun (ProbabilityTheory.gaussianReal 0 1) t = _
      rw [ProbabilityTheory.charFun_gaussianReal]
      simp [neg_div]
    rw [h0]
    have hev : (fun X : ℕ => charFun (μs X : Measure ℝ) t) =ᶠ[atTop]
        (fun X : ℕ => (∑ n ∈ Icc 1 X, Complex.exp (((Z X n * t : ℝ) : ℂ) * Complex.I)) / (X : ℂ)) := by
      filter_upwards [eventually_ge_atTop 1] with X hX
      have hX0 : X ≠ 0 := by omega
      change charFun (empMeasure X (Z X)) t = _
      rw [charFun_apply_real]
      unfold empMeasure
      rw [if_neg hX0, integral_smul_measure]
      have hint : ∀ n ∈ Icc 1 X, Integrable (fun x : ℝ => Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I))
          (Measure.dirac (Z X n)) := fun n _ => integrable_dirac (by simp)
      rw [integral_finsetSum_measure hint]
      simp only [integral_dirac, ENNReal.toReal_inv, ENNReal.toReal_natCast, Complex.real_smul,
        Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]
      congr 1
      exact sum_congr rfl fun n _ => by push_cast; ring
    exact (tendsto_charFun_of_tendsto_moments Z hmom t).congr' hev.symm
  have hweak : Tendsto μs atTop (𝓝 μ₀) := ProbabilityMeasure.tendsto_of_tendsto_charFun hchar
  have hnull : (μ₀ : Measure ℝ) (frontier (Set.Iic u)) = 0 := by
    rw [frontier_Iic]
    change ProbabilityTheory.gaussianReal 0 1 {u} = 0
    have : NullSingletonClass (ProbabilityTheory.gaussianReal 0 1) :=
      ProbabilityTheory.nullSingletonClass_gaussianReal (one_ne_zero : (1 : ℝ≥0) ≠ 0)
    exact measure_singleton u
  have hlim_enn := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' hweak hnull
  have hlim_real := (ENNReal.tendsto_toReal (measure_ne_top (μ₀ : Measure ℝ) (Set.Iic u))).comp hlim_enn
  change Tendsto (fun X : ℕ => ((μs X : Measure ℝ) (Set.Iic u)).toReal) atTop
    (𝓝 (((ProbabilityTheory.gaussianReal 0 1) (Set.Iic u)).toReal)) at hlim_real
  rw [← gaussianCDF_eq_toReal_gaussianReal u] at hlim_real
  have hev_dens : (fun X : ℕ => ((μs X : Measure ℝ) (Set.Iic u)).toReal) =ᶠ[atTop]
      (fun X : ℕ => density X fun n => Z X n ≤ u) := by
    filter_upwards [eventually_ge_atTop 1] with X hX
    have hX0 : X ≠ 0 := by omega
    change ((empMeasure X (Z X)) (Set.Iic u)).toReal = _
    unfold empMeasure density
    rw [if_neg hX0]
    simp only [Measure.smul_apply, smul_eq_mul, Measure.finsetSum_apply,
      Measure.dirac_apply' _ measurableSet_Iic, Set.indicator_apply, Set.mem_Iic, Pi.one_apply,
      ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    have hsum_card : ∑ n ∈ Icc 1 X, (if Z X n ≤ u then (1 : ℝ≥0∞) else 0) =
        (((Icc 1 X).filter fun n => Z X n ≤ u).card : ℝ≥0∞) := by
      rw [Finset.sum_boole]
    rw [hsum_card, ENNReal.toReal_natCast, inv_mul_eq_div]
  exact hlim_real.congr' hev_dens

/-! ### Part 2.2: Granville–Soundararajan Method of Moments -/

/-- Exact `m`-th central moment of `Bernoulli(1/p)`:
`(1 - 1/p) * (-1/p)^m + (1/p) * (1 - 1/p)^m`. -/
noncomputable def bernoulliMoment (p m : ℕ) : ℝ :=
  (1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ m + (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ m

lemma bernoulliMoment_one (p : ℕ) : bernoulliMoment p 1 = 0 := by
  unfold bernoulliMoment; ring

lemma bernoulliMoment_two (p : ℕ) :
    bernoulliMoment p 2 = 1 / (p : ℝ) - 1 / ((p : ℝ) ^ 2) := by
  unfold bernoulliMoment; ring

lemma bernoulliMoment_two_nonneg (p : ℕ) (hp : 1 ≤ p) : 0 ≤ bernoulliMoment p 2 := by
  rw [bernoulliMoment_two]
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hp_pos : (0 : ℝ) < p := by positivity
  rw [sub_nonneg, div_le_div_iff₀ (by positivity) hp_pos]
  nlinarith

lemma abs_bernoulliMoment_le (p m : ℕ) (hp : 2 ≤ p) (hm : 1 ≤ m) :
    |bernoulliMoment p m| ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hinv_nn : 0 ≤ 1 / (p : ℝ) := by positivity
  have hinv_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ (by linarith) (by positivity)
  have h1m_nn : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr hinv_le
  have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
  unfold bernoulliMoment
  calc |(1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ (k + 1) + (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1)|
      ≤ |(1 - 1 / (p : ℝ)) * (-(1 / (p : ℝ))) ^ (k + 1)| +
        |(1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1)| := abs_add_le _ _
    _ = (1 - 1 / (p : ℝ)) * (1 / (p : ℝ)) ^ (k + 1) +
        (1 / (p : ℝ)) * (1 - 1 / (p : ℝ)) ^ (k + 1) := by
        rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_of_nonneg h1m_nn, abs_of_nonneg hinv_nn]
    _ ≤ 1 * (1 / (p : ℝ)) + (1 / (p : ℝ)) * 1 := by
        refine add_le_add ?_ ?_
        · have hpow : (1 / (p : ℝ)) ^ (k + 1) ≤ 1 / (p : ℝ) := by
            rw [pow_succ']
            exact mul_le_of_le_one_right hinv_nn (pow_le_one₀ hinv_nn hinv_le)
          exact mul_le_mul h1m_le hpow (by positivity) zero_le_one
        · exact mul_le_mul_of_nonneg_left (pow_le_one₀ h1m_nn h1m_le) hinv_nn
    _ = 2 / (p : ℝ) := by ring

/-- Exact sieve approximation for the average over `n ∈ Icc 1 X` of a product of powers of
centered prime-divisibility indicators `∏_{p ∈ S} (1_{p | n} - 1/p)^{m(p)}`. -/
lemma avg_prod_centered_indicators (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (m : ℕ → ℕ) (X : ℕ) (hX : 1 ≤ X) :
    |(∑ n ∈ Icc 1 X, ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p)) / (X : ℝ) -
      ∏ p ∈ S, bernoulliMoment p (m p)| ≤ (3 : ℝ) ^ S.card / (X : ℝ) := by
  have hXpos : (0 : ℝ) < X := by positivity
  let α : ℕ → ℝ := fun p => (-(1 / (p : ℝ))) ^ (m p)
  let β : ℕ → ℝ := fun p => (1 - 1 / (p : ℝ)) ^ (m p) - (-(1 / (p : ℝ))) ^ (m p)
  have hpt : ∀ n : ℕ, ∀ p ∈ S,
      ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p) =
        (if p ∣ n then β p else 0) + α p := by
    intro n p _
    dsimp [α, β]
    split_ifs <;> ring
  have hdvd_all : ∀ n : ℕ, ∀ A : Finset ℕ, A ⊆ S → ((∀ p ∈ A, p ∣ n) ↔ (∏ p ∈ A, p) ∣ n) := by
    intro n A
    induction A using Finset.induction_on with
    | empty => intro _; simp
    | insert q B hqB ih =>
      intro hAS
      have hBS : B ⊆ S := Subset.trans (subset_insert q B) hAS
      have hqpr : q.Prime := hS q (hAS (mem_insert_self q B))
      rw [prod_insert hqB]
      have hcop : Nat.Coprime q (∏ p ∈ B, p) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : q ≠ p := fun h => hqB (h ▸ hp)
        exact (Nat.coprime_primes hqpr (hS p (hBS hp))).mpr hne
      constructor
      · intro hall
        exact hcop.mul_dvd_of_dvd_of_dvd (hall q (mem_insert_self q B))
          ((ih hBS).mp fun p hp => hall p (mem_insert_of_mem hp))
      · intro hdvd p hp
        rcases mem_insert.mp hp with hpq | hpB
        · rw [hpq]; exact dvd_trans (dvd_mul_right q _) hdvd
        · exact (ih hBS).mpr (dvd_trans (dvd_mul_left _ q) hdvd) p hpB
  have hprod_expand : ∀ n : ℕ,
      ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p) =
        ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
          (if (∏ p ∈ A, p) ∣ n then (1 : ℝ) else 0) := by
    intro n
    rw [Finset.prod_congr rfl (hpt n), Finset.prod_add]
    refine sum_congr rfl fun A hA => ?_
    have hAS : A ⊆ S := mem_powerset.mp hA
    have hdvd_iff := hdvd_all n A hAS
    by_cases hall : ∀ p ∈ A, p ∣ n
    · rw [if_pos (hdvd_iff.mp hall), mul_one, mul_comm (∏ p ∈ S \ A, α p)]
      congr 1
      exact prod_congr rfl fun p hp => if_pos (hall p hp)
    · rw [if_neg (fun h => hall (hdvd_iff.mpr h)), mul_zero]
      push Not at hall
      obtain ⟨p₀, hp₀A, hp₀n⟩ := hall
      have h0 : ∏ p ∈ A, (if p ∣ n then β p else 0) = 0 :=
        prod_eq_zero hp₀A (if_neg hp₀n)
      rw [h0, zero_mul]
  have hcount_dvd : ∀ D : ℕ, 1 ≤ D →
      ((Icc 1 X).filter fun n => D ∣ n).card = X / D := by
    intro D hD
    have hbij : ((Icc 1 X).filter fun n => D ∣ n).card = (Icc 1 (X / D)).card := by
      refine Finset.card_bij (fun n _ => n / D) ?_ ?_ ?_
      · intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hn.2) hD, Nat.div_le_div_right hn.1.2⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        simp only [mem_filter] at hn₁ hn₂
        rw [← Nat.mul_div_cancel' hn₁.2, ← Nat.mul_div_cancel' hn₂.2, heq]
      · intro k hk
        simp only [mem_Icc, mem_filter] at hk ⊢
        refine ⟨D * k, ⟨⟨Nat.mul_pos hD hk.1, ?_⟩, dvd_mul_right D k⟩, Nat.mul_div_cancel_left k hD⟩
        have := (Nat.le_div_iff_mul_le hD).mp hk.2; linarith [mul_comm D k]
    rw [hbij, Nat.card_Icc, Nat.add_sub_cancel]
  have hbern_expand : ∏ p ∈ S, bernoulliMoment p (m p) =
      ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)) := by
    have hbm : ∀ p ∈ S, bernoulliMoment p (m p) = β p * (1 / (p : ℝ)) + α p := by
      intro p _; dsimp [bernoulliMoment, α, β]; ring
    rw [Finset.prod_congr rfl hbm, Finset.prod_add]
    refine sum_congr rfl fun A _ => ?_
    rw [Finset.prod_mul_distrib, Nat.cast_prod]
    simp only [one_div, Finset.prod_inv_distrib]
    ring
  have havg_expand : (∑ n ∈ Icc 1 X, ∏ p ∈ S, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^ (m p)) / (X : ℝ) =
      ∑ A ∈ S.powerset, (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
        (((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) := by
    simp_rw [hprod_expand]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun A hA => ?_
    rw [← mul_sum, sum_boole, hcount_dvd (∏ p ∈ A, p)
      (Finset.prod_pos fun p hp => (hS p (mem_powerset.mp hA hp)).pos), mul_div_assoc]
  rw [havg_expand, hbern_expand, ← sum_sub_distrib]
  have hα_le : ∀ p ∈ S, |α p| ≤ 1 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    dsimp [α]
    rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (div_le_one_of_le₀ hp1 (by positivity))
  have hβ_le : ∀ p ∈ S, |β p| ≤ 2 := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).one_le
    have hinv_le : 1 / (p : ℝ) ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
    have h1m_nn : 0 ≤ 1 - 1 / (p : ℝ) := sub_nonneg.mpr hinv_le
    have h1m_le : 1 - 1 / (p : ℝ) ≤ 1 := by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity]
    dsimp [β]
    calc |(1 - 1 / (p : ℝ)) ^ (m p) - (-(1 / (p : ℝ))) ^ (m p)|
        ≤ |(1 - 1 / (p : ℝ)) ^ (m p)| + |(-(1 / (p : ℝ))) ^ (m p)| := abs_sub _ _
      _ ≤ 1 + 1 := by
          refine add_le_add ?_ ?_
          · rw [abs_pow, abs_of_nonneg h1m_nn]; exact pow_le_one₀ h1m_nn h1m_le
          · rw [abs_pow, abs_neg, abs_of_nonneg (by positivity)]
            exact pow_le_one₀ (by positivity) hinv_le
      _ = 2 := by norm_num
  calc |∑ A ∈ S.powerset, ((∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) -
          (∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) * (1 / ((∏ p ∈ A, p : ℕ) : ℝ)))|
      ≤ ∑ A ∈ S.powerset, |(∏ p ∈ S \ A, α p) * (∏ p ∈ A, β p) *
          ((((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ))| := by
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun A _ => ?_)
        rw [← mul_sub]
    _ ≤ ∑ A ∈ S.powerset, (2 : ℝ) ^ A.card / (X : ℝ) := by
        refine sum_le_sum fun A hA => ?_
        have hAS : A ⊆ S := mem_powerset.mp hA
        have hDpos : 1 ≤ ∏ p ∈ A, p := Finset.prod_pos fun p hp => (hS p (hAS hp)).pos
        have hDR_pos : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by positivity
        have herr : |(((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ)| ≤ 1 / (X : ℝ) := by
          set D := ∏ p ∈ A, p
          have hfl_le : ((X / D : ℕ) : ℝ) ≤ (X : ℝ) / D := Nat.cast_div_le
          have hfl_ge : (X : ℝ) / D - 1 < ((X / D : ℕ) : ℝ) := by
            have hlt : X < (X / D + 1) * D := by
              have := Nat.lt_div_mul_add (a := X) (b := D) hDpos; linarith
            have hltR : (X : ℝ) < (((X / D : ℕ) : ℝ) + 1) * D := by exact_mod_cast hlt
            have := (div_lt_iff₀ hDR_pos).mpr hltR
            linarith
          have hle1 : ((X / D : ℕ) : ℝ) / (X : ℝ) ≤ 1 / (D : ℝ) := by
            rw [div_le_div_iff₀ hXpos hDR_pos]
            have := (le_div_iff₀ hDR_pos).mp hfl_le
            linarith
          have hge1 : 1 / (D : ℝ) - 1 / (X : ℝ) ≤ ((X / D : ℕ) : ℝ) / (X : ℝ) := by
            have h1 : ((X : ℝ) / D - 1) / (X : ℝ) ≤ ((X / D : ℕ) : ℝ) / (X : ℝ) :=
              div_le_div_of_nonneg_right hfl_ge.le hXpos.le
            have h2 : ((X : ℝ) / D - 1) / (X : ℝ) = 1 / (D : ℝ) - 1 / (X : ℝ) := by
              field_simp
            linarith
          rw [abs_le]; constructor <;> linarith
        rw [abs_mul, abs_mul, Finset.abs_prod, Finset.abs_prod]
        have hPα : ∏ p ∈ S \ A, |α p| ≤ 1 :=
          Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun p hp => hα_le p (mem_sdiff.mp hp).1)
        have hPβ : ∏ p ∈ A, |β p| ≤ (2 : ℝ) ^ A.card := by
          calc ∏ p ∈ A, |β p| ≤ ∏ _p ∈ A, (2 : ℝ) :=
                Finset.prod_le_prod (fun _ _ => abs_nonneg _) (fun p hp => hβ_le p (hAS hp))
            _ = (2 : ℝ) ^ A.card := by simp
        calc (∏ p ∈ S \ A, |α p|) * (∏ p ∈ A, |β p|) *
              |(((X / (∏ p ∈ A, p) : ℕ) : ℝ) / (X : ℝ)) - 1 / ((∏ p ∈ A, p : ℕ) : ℝ)|
            ≤ (1 * (2 : ℝ) ^ A.card) * (1 / (X : ℝ)) :=
              mul_le_mul (mul_le_mul hPα hPβ (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one)
                herr (abs_nonneg _) (by positivity)
          _ = (2 : ℝ) ^ A.card / (X : ℝ) := by ring
    _ = (∑ A ∈ S.powerset, (2 : ℝ) ^ A.card) / (X : ℝ) := by rw [sum_div]
    _ = (3 : ℝ) ^ S.card / (X : ℝ) := by
        congr 1
        have h := Finset.prod_add (fun _ : ℕ => (2 : ℝ)) (fun _ : ℕ => (1 : ℝ)) S
        simp only [prod_const, one_pow, mul_one] at h
        norm_num at h
        exact h.symm

/-- Elementary bound `∑_{S ∈ P.powersetCard j} ∏_{p ∈ S} a p ≤ (∑_{p ∈ P} a p)^j` for `a ≥ 0`. -/
lemma sum_powersetCard_prod_le (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (j : ℕ) :
    ∑ S ∈ P.powersetCard j, ∏ p ∈ S, a p ≤ (∑ p ∈ P, a p) ^ j := by
  induction P using Finset.induction_on generalizing j with
  | empty =>
    cases j with
    | zero => simp
    | succ k =>
      have h0 : (∅ : Finset ℕ).powersetCard (k + 1) = ∅ := by
        ext S; simp [Finset.mem_powersetCard]; rintro rfl; simp
      rw [h0]; simp
  | insert q B hqB ih =>
    have haq : 0 ≤ a q := ha q (mem_insert_self q B)
    have haB : ∀ p ∈ B, 0 ≤ a p := fun p hp => ha p (mem_insert_of_mem hp)
    have hSB : 0 ≤ ∑ p ∈ B, a p := sum_nonneg haB
    rw [sum_insert hqB]
    cases j with
    | zero => simp
    | succ k =>
      rw [Finset.powersetCard_succ_insert hqB, sum_union]
      · have hinj : Set.InjOn (insert q) (B.powersetCard k : Set (Finset ℕ)) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have h1 : q ∉ S₁ := fun h => hqB ((mem_powersetCard.mp hS₁).1 h)
          have h2 : q ∉ S₂ := fun h => hqB ((mem_powersetCard.mp hS₂).1 h)
          rw [← erase_insert h1, heq, erase_insert h2]
        rw [sum_image hinj]
        have hprod_ins : ∀ S ∈ B.powersetCard k,
            ∏ p ∈ insert q S, a p = a q * ∏ p ∈ S, a p := fun S hS =>
          prod_insert (fun h => hqB ((mem_powersetCard.mp hS).1 h))
        rw [sum_congr rfl hprod_ins, ← mul_sum]
        have h1 := ih haB (k + 1)
        have h2 := ih haB k
        calc (∑ S ∈ B.powersetCard (k + 1), ∏ p ∈ S, a p) +
              a q * (∑ S ∈ B.powersetCard k, ∏ p ∈ S, a p)
            ≤ (∑ p ∈ B, a p) ^ (k + 1) + a q * (∑ p ∈ B, a p) ^ k :=
              add_le_add h1 (mul_le_mul_of_nonneg_left h2 haq)
          _ = (a q + ∑ p ∈ B, a p) * (∑ p ∈ B, a p) ^ k := by rw [pow_succ]; ring
          _ ≤ (a q + ∑ p ∈ B, a p) * (a q + ∑ p ∈ B, a p) ^ k :=
              mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ hSB (by linarith) k) (by linarith)
          _ = (a q + ∑ p ∈ B, a p) ^ (k + 1) := by rw [pow_succ']
      · rw [disjoint_left]
        intro S hS1 hS2
        obtain ⟨T, _, rfl⟩ := mem_image.mp hS2
        exact hqB ((mem_powersetCard.mp hS1).1 (mem_insert_self q T))

/-- Bound on tuples `τ : Fin r → P` whose image has cardinality `≤ k`. -/
lemma sum_tuples_small_image_le (P : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ p ∈ P, 0 ≤ a p) (r k : ℕ) :
    ∑ τ ∈ (Fintype.piFinset fun _ : Fin r => P).filter (fun τ => (univ.image τ).card ≤ k),
      ∏ p ∈ univ.image τ, a p ≤
      ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ r) * (1 + ∑ p ∈ P, a p) ^ k := by
  let F := (Fintype.piFinset fun _ : Fin r => P).filter (fun τ => (univ.image τ).card ≤ k)
  let G := P.powerset.filter (fun S => S.card ≤ k)
  have hfiber : ∑ τ ∈ F, ∏ p ∈ univ.image τ, a p =
      ∑ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p := by
    have hmap : ∀ τ ∈ F, univ.image τ ∈ G := by
      intro τ hτ
      simp only [F, G, mem_filter, Fintype.mem_piFinset, mem_powerset] at hτ ⊢
      exact ⟨fun p hp => by obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact hτ.1 i, hτ.2⟩
    rw [← Finset.sum_fiberwise_of_maps_to hmap]
    refine sum_congr rfl fun S _ => ?_
    calc ∑ τ ∈ F.filter (fun τ => univ.image τ = S), ∏ p ∈ univ.image τ, a p
        = ∑ _τ ∈ F.filter (fun τ => univ.image τ = S), ∏ p ∈ S, a p :=
          sum_congr rfl fun τ hτ => by rw [(mem_filter.mp hτ).2]
      _ = ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p := by simp
  rw [hfiber]
  have hcard_le : ∀ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) ≤ (k : ℝ) ^ r := by
    intro S hS
    have hSk : S.card ≤ k := (mem_filter.mp hS).2
    have hsub : F.filter (fun τ => univ.image τ = S) ⊆ Fintype.piFinset (fun _ : Fin r => S) := by
      intro τ hτ
      rw [Fintype.mem_piFinset]
      intro i
      rw [← (mem_filter.mp hτ).2]
      exact mem_image_of_mem τ (mem_univ i)
    have hc : (F.filter fun τ => univ.image τ = S).card ≤ S.card ^ r := by
      calc (F.filter fun τ => univ.image τ = S).card
          ≤ (Fintype.piFinset (fun _ : Fin r => S)).card := card_le_card hsub
        _ = S.card ^ r := by simp [Fintype.card_piFinset]
    have hcR : ((F.filter fun τ => univ.image τ = S).card : ℝ) ≤ (S.card : ℝ) ^ r := by
      exact_mod_cast hc
    exact le_trans hcR (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hSk) r)
  have hG_sum : ∑ S ∈ G, ∏ p ∈ S, a p ≤ ((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k := by
    have hpart : G = (range (k + 1)).biUnion (fun j => P.powersetCard j) := by
      ext S
      simp only [G, mem_filter, mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
      constructor
      · intro ⟨hSP, hSk⟩; exact ⟨S.card, by omega, hSP, rfl⟩
      · rintro ⟨j, hj, hSP, hcard⟩; exact ⟨hSP, by omega⟩
    rw [hpart, Finset.sum_biUnion]
    · calc ∑ j ∈ range (k + 1), ∑ S ∈ P.powersetCard j, ∏ p ∈ S, a p
          ≤ ∑ j ∈ range (k + 1), (∑ p ∈ P, a p) ^ j :=
            sum_le_sum fun j _ => sum_powersetCard_prod_le P a ha j
        _ ≤ ∑ _j ∈ range (k + 1), (1 + ∑ p ∈ P, a p) ^ k := by
            refine sum_le_sum fun j hj => ?_
            have hSP : 0 ≤ ∑ p ∈ P, a p := sum_nonneg ha
            have hjk : j ≤ k := Nat.lt_succ_iff.mp (mem_range.mp hj)
            calc (∑ p ∈ P, a p) ^ j ≤ (1 + ∑ p ∈ P, a p) ^ j :=
                  pow_le_pow_left₀ hSP (by linarith) j
              _ ≤ (1 + ∑ p ∈ P, a p) ^ k :=
                  pow_le_pow_right₀ (by linarith) hjk
        _ = ((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k := by simp
    · intro j₁ _ j₂ _ hne
      exact Finset.disjoint_left.mpr fun S h1 h2 =>
        hne ((mem_powersetCard.mp h1).2.symm.trans (mem_powersetCard.mp h2).2)
  calc ∑ S ∈ G, ((F.filter fun τ => univ.image τ = S).card : ℝ) * ∏ p ∈ S, a p
      ≤ ∑ S ∈ G, (k : ℝ) ^ r * ∏ p ∈ S, a p :=
        sum_le_sum fun S hS => mul_le_mul_of_nonneg_right (hcard_le S hS)
          (Finset.prod_nonneg fun p hp => ha p (mem_powerset.mp (mem_filter.mp hS).1 hp))
    _ = (k : ℝ) ^ r * ∑ S ∈ G, ∏ p ∈ S, a p := by rw [← mul_sum]
    _ ≤ (k : ℝ) ^ r * (((k + 1 : ℕ) : ℝ) * (1 + ∑ p ∈ P, a p) ^ k) :=
        mul_le_mul_of_nonneg_left hG_sum (by positivity)
    _ = ((k + 1 : ℕ) : ℝ) * ((k : ℝ) ^ r) * (1 + ∑ p ∈ P, a p) ^ k := by ring

/-- Finset of 2-to-1 tuples `τ : Fin r → P` (every prime in the image appears exactly twice). -/
noncomputable def pairTuples (r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => P).filter fun τ =>
    ∀ p ∈ univ.image τ, (univ.filter fun i : Fin r => τ i = p).card = 2

lemma mem_pairTuples {r : ℕ} {P : Finset ℕ} {τ : Fin r → ℕ} :
    τ ∈ pairTuples r P ↔
      (∀ i : Fin r, τ i ∈ P) ∧
      ∀ p ∈ univ.image τ, (univ.filter fun i : Fin r => τ i = p).card = 2 := by
  classical
  unfold pairTuples
  simp only [mem_filter, Fintype.mem_piFinset]

/-- Finset of tuples `τ : Fin r → P` in which every value in the image appears at least twice. -/
noncomputable def survTuples (r : ℕ) (P : Finset ℕ) : Finset (Fin r → ℕ) := by
  classical
  exact (Fintype.piFinset fun _ : Fin r => P).filter fun τ =>
    ∀ p ∈ univ.image τ, 2 ≤ (univ.filter fun i : Fin r => τ i = p).card

lemma mem_survTuples {r : ℕ} {P : Finset ℕ} {τ : Fin r → ℕ} :
    τ ∈ survTuples r P ↔
      (∀ i : Fin r, τ i ∈ P) ∧
      ∀ p ∈ univ.image τ, 2 ≤ (univ.filter fun i : Fin r => τ i = p).card := by
  classical
  unfold survTuples
  simp only [mem_filter, Fintype.mem_piFinset]

/-- Sum of `∏_{p ∈ image τ} w p` over all 2-to-1 tuples `τ : Fin (2m) → P`. -/
noncomputable def pairSum (m : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  ∑ τ ∈ pairTuples (2 * m) P, ∏ p ∈ univ.image τ, w p

lemma pairSum_mono_subset (m : ℕ) {P Q : Finset ℕ} (hPQ : P ⊆ Q)
    (w : ℕ → ℝ) (hw : ∀ p ∈ Q, 0 ≤ w p) :
    pairSum m P w ≤ pairSum m Q w := by
  refine sum_le_sum_of_subset_of_nonneg ?_ fun τ hτ _ =>
    Finset.prod_nonneg fun p hp => hw p (by
      obtain ⟨i, _, rfl⟩ := mem_image.mp hp
      exact (mem_pairTuples.mp hτ).1 i)
  intro τ hτ
  rw [mem_pairTuples] at hτ ⊢
  exact ⟨fun i => hPQ (hτ.1 i), hτ.2⟩

/-- Removing `0` and its unique partner `j.succ` gives the exact recursion
`pairSum (m + 1) P w = (2m + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w`. -/
lemma pairSum_succ (m : ℕ) (P : Finset ℕ) (w : ℕ → ℝ) :
    pairSum (m + 1) P w =
      (2 * (m : ℝ) + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w := by
  -- Define the bijection between `Σ p ∈ P, Fin (2m + 1) × pairTuples (2m) (P.erase p)` and `pairTuples (2m + 2) P`
  let dom := P.sigma fun p => (univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (2 * m) (P.erase p)
  let mk : ((_ : ℕ) × (Fin (2 * m + 1) × (Fin (2 * m) → ℕ))) → (Fin (2 * (m + 1)) → ℕ) :=
    fun x => (0 : Fin (2 * m + 2)).insertNth x.1 (x.2.1.insertNth x.1 x.2.2)
  have hmk_image : ∀ p : ℕ, ∀ j : Fin (2 * m + 1), ∀ τ' : Fin (2 * m) → ℕ,
      univ.image ((0 : Fin (2 * m + 2)).insertNth p (j.insertNth p τ')) =
        insert p (univ.image τ') := by
    intro p j τ'
    ext q
    simp only [mem_image, mem_univ, true_and, mem_insert]
    constructor
    · rintro ⟨i, rfl⟩
      by_cases hi0 : i = 0
      · subst hi0; left; simp
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        rw [Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; left; simp
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          right; exact ⟨k, by simp⟩
    · rintro (rfl | ⟨k, rfl⟩)
      · exact ⟨0, by simp⟩
      · exact ⟨(0 : Fin (2 * m + 2)).succAbove (j.succAbove k), by simp⟩
  have hmk_card_eq : ∀ p : ℕ, ∀ j : Fin (2 * m + 1), ∀ τ' ∈ pairTuples (2 * m) (P.erase p),
      ∀ q ∈ insert p (univ.image τ'),
        (univ.filter fun i : Fin (2 * m + 2) => mk ⟨p, j, τ'⟩ i = q).card = 2 := by
    intro p j τ' hτ' q hq
    have hτ'P : ∀ k, τ' k ∈ P.erase p := (mem_pairTuples.mp hτ').1
    have hτ'ne : ∀ k, τ' k ≠ p := fun k => (mem_erase.mp (hτ'P k)).1
    rcases mem_insert.mp hq with hqp | hq'
    · subst hqp
      have hfilt : (univ.filter fun i : Fin (2 * m + 2) => mk ⟨q, j, τ'⟩ i = q) =
          {0, (0 : Fin (2 * m + 2)).succAbove j} := by
        ext i
        simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton]
        by_cases hi0 : i = 0
        · subst hi0; simp [mk]
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          simp only [mk, Fin.insertNth_apply_succAbove]
          by_cases hij : i' = j
          · subst hij; simp
          · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
            rw [Fin.insertNth_apply_succAbove]
            simp only [hτ'ne k, false_iff, not_or]
            exact ⟨Fin.succAbove_ne 0 _, fun h => Fin.succAbove_ne j k (Fin.succAbove_right_injective h)⟩
      rw [hfilt, card_pair (Fin.succAbove_ne 0 j).symm]
    · have hqp : q ≠ p := by
        obtain ⟨k, _, rfl⟩ := mem_image.mp hq'; exact hτ'ne k
      have hbij : (univ.filter fun k : Fin (2 * m) => τ' k = q).card =
          (univ.filter fun i : Fin (2 * m + 2) => mk ⟨p, j, τ'⟩ i = q).card := by
        refine Finset.card_bij (fun k _ => (0 : Fin (2 * m + 2)).succAbove (j.succAbove k)) ?_ ?_ ?_
        · intro k hk
          simp only [mem_filter, mem_univ, true_and] at hk ⊢
          simp [mk, hk]
        · intro k₁ _ k₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi0 : i ≠ 0 := by intro h; subst h; simp [mk] at hi; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          simp only [mk, Fin.insertNth_apply_succAbove] at hi
          have hij : i' ≠ j := by intro h; subst h; simp at hi; exact hqp hi.symm
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove] at hi
          exact ⟨k, by simp [hi], rfl⟩
      rw [← hbij]
      exact (mem_pairTuples.mp hτ').2 q hq'
  -- Now establish the exact sum bijection between `dom` and `pairTuples (2 * (m + 1)) P`
  have hRHS : (2 * (m : ℝ) + 1) * ∑ p ∈ P, w p * pairSum m (P.erase p) w =
      ∑ x ∈ dom, w x.1 * ∏ q ∈ univ.image x.2.2, w q := by
    have hsigma := Finset.sum_sigma' P
      (fun p => (univ : Finset (Fin (2 * m + 1))) ×ˢ pairTuples (2 * m) (P.erase p))
      (fun p y => w p * ∏ q ∈ univ.image y.2, w q)
    rw [← hsigma]
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_product]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_sum]
    push_cast
    unfold pairSum
    ring
  rw [hRHS]
  unfold pairSum
  symm
  refine Finset.sum_bij (fun x _ => mk x) ?_ ?_ ?_ ?_
  · rintro ⟨p, j, τ'⟩ hx
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx
    obtain ⟨hpP, hτ'⟩ := hx
    rw [mem_pairTuples]
    refine ⟨fun i => ?_, fun q hq => ?_⟩
    · by_cases hi0 : i = 0
      · subst hi0; simp [mk, hpP]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        simp only [mk, Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; simp [hpP]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
          exact mem_of_mem_erase ((mem_pairTuples.mp hτ').1 k)
    · have himg : univ.image (mk ⟨p, j, τ'⟩) = insert p (univ.image τ') := hmk_image p j τ'
      rw [himg] at hq
      exact hmk_card_eq p j τ' hτ' q hq
  · rintro ⟨p₁, j₁, τ₁⟩ hx₁ ⟨p₂, j₂, τ₂⟩ hx₂ heq
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx₁ hx₂
    have hp_eq : p₁ = p₂ := by
      have h0 := congr_fun heq 0
      simpa [mk] using h0
    subst hp_eq
    have hj_eq : j₁ = j₂ := by
      have h1 := congr_fun heq ((0 : Fin (2 * m + 2)).succAbove j₁)
      simp only [mk, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at h1
      by_contra hne
      obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq hne
      rw [← hk, Fin.insertNth_apply_succAbove] at h1
      have hmem := (mem_pairTuples.mp hx₂.2).1 k
      exact (mem_erase.mp hmem).1 h1.symm
    subst hj_eq
    have hτ_eq : τ₁ = τ₂ := by
      ext k
      have hk := congr_fun heq ((0 : Fin (2 * m + 2)).succAbove (j₁.succAbove k))
      simpa [mk] using hk
    subst hτ_eq; rfl
  · intro τ hτ
    obtain ⟨hτP, hτ2⟩ := mem_pairTuples.mp hτ
    let p : ℕ := τ 0
    have hp_img : p ∈ univ.image τ := mem_image_of_mem τ (mem_univ 0)
    have hcard_p : (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).card = 2 := hτ2 p hp_img
    have h0_mem : (0 : Fin (2 * (m + 1))) ∈ univ.filter fun i => τ i = p := by simp [p]
    have herase_card : ((univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0).card = 1 := by
      rw [card_erase_of_mem h0_mem, hcard_p]
    obtain ⟨i₂, hi₂_eq⟩ := card_eq_one.mp herase_card
    have hi₂_mem : i₂ ∈ (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0 := by
      rw [hi₂_eq]; exact mem_singleton_self i₂
    have hi₂_ne0 : i₂ ≠ 0 := (mem_erase.mp hi₂_mem).1
    have hτi₂ : τ i₂ = p := (mem_filter.mp (mem_erase.mp hi₂_mem).2).2
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi₂_ne0
    let τ' : Fin (2 * m) → ℕ := fun k => τ ((0 : Fin (2 * m + 2)).succAbove (j.succAbove k))
    have hτ'_ne_p : ∀ k : Fin (2 * m), τ' k ≠ p := by
      intro k hk
      have hmem : (0 : Fin (2 * m + 2)).succAbove (j.succAbove k) ∈
          (univ.filter fun i : Fin (2 * (m + 1)) => τ i = p).erase 0 := by
        rw [mem_erase, mem_filter]
        exact ⟨Fin.succAbove_ne 0 _, mem_univ _, hk⟩
      rw [hi₂_eq, mem_singleton, ← hj] at hmem
      exact Fin.succAbove_ne j k (Fin.succAbove_right_injective hmem)
    have hτ'_in : τ' ∈ pairTuples (2 * m) (P.erase p) := by
      rw [mem_pairTuples]
      refine ⟨fun k => mem_erase.mpr ⟨hτ'_ne_p k, hτP _⟩, fun q hq => ?_⟩
      obtain ⟨k₀, _, rfl⟩ := mem_image.mp hq
      have hqp : τ' k₀ ≠ p := hτ'_ne_p k₀
      have hbij : (univ.filter fun k : Fin (2 * m) => τ' k = τ' k₀).card =
          (univ.filter fun i : Fin (2 * (m + 1)) => τ i = τ' k₀).card := by
        refine Finset.card_bij (fun k _ => (0 : Fin (2 * m + 2)).succAbove (j.succAbove k)) ?_ ?_ ?_
        · intro k hk; simp only [mem_filter, mem_univ, true_and] at hk ⊢; exact hk
        · intro k₁ _ k₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi0 : i ≠ 0 := by intro h; subst h; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
          have hij : i' ≠ j := by
            intro h; subst h; rw [hj] at hi; rw [hτi₂] at hi; exact hqp hi.symm
          obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          exact ⟨k, mem_filter.mpr ⟨mem_univ k, hi⟩, rfl⟩
      rw [hbij]
      exact hτ2 (τ' k₀) (mem_image_of_mem τ (mem_univ _))
    refine ⟨⟨p, j, τ'⟩, ?_, ?_⟩
    · simp only [dom, mem_sigma, mem_product, mem_univ, true_and]
      exact ⟨hτP 0, hτ'_in⟩
    · ext i
      by_cases hi0 : i = 0
      · subst hi0; simp [mk, p]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi0
        simp only [mk, Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; rw [Fin.insertNth_apply_same, hj, hτi₂]
        · obtain ⟨k, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
  · rintro ⟨p, j, τ'⟩ hx
    simp only [dom, mem_sigma, mem_product, mem_univ, true_and] at hx
    have hnot : p ∉ univ.image τ' := by
      intro hmem
      obtain ⟨k, _, hk⟩ := mem_image.mp hmem
      exact (mem_erase.mp ((mem_pairTuples.mp hx.2).1 k)).1 hk
    rw [hmk_image p j τ', prod_insert hnot]

/-- Upper bound on the difference `pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w`. -/
lemma pairSum_sub_erase_le (k : ℕ) (P : Finset ℕ) (p : ℕ) (w : ℕ → ℝ)
    (hw : ∀ q ∈ P, 0 ≤ w q) (hp : p ∈ P) :
    pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w ≤
      (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k P w := by
  have hsub : pairTuples (2 * (k + 1)) (P.erase p) ⊆ pairTuples (2 * (k + 1)) P := by
    intro τ hτ
    rw [mem_pairTuples] at hτ ⊢
    exact ⟨fun i => mem_of_mem_erase (hτ.1 i), hτ.2⟩
  have hsdiff : pairTuples (2 * (k + 1)) P \ pairTuples (2 * (k + 1)) (P.erase p) =
      (pairTuples (2 * (k + 1)) P).filter fun τ => p ∈ univ.image τ := by
    ext τ
    rw [Finset.mem_sdiff, Finset.mem_filter, mem_pairTuples, mem_pairTuples]
    constructor
    · rintro ⟨⟨hP, h2⟩, hnot⟩
      refine ⟨⟨hP, h2⟩, ?_⟩
      by_contra hnop
      have hne : ∀ i : Fin (2 * (k + 1)), τ i ≠ p := fun i hi =>
        hnop (mem_image.mpr ⟨i, mem_univ i, hi⟩)
      exact hnot ⟨fun i => mem_erase.mpr ⟨hne i, hP i⟩, h2⟩
    · rintro ⟨⟨hP, h2⟩, hp_img⟩
      refine ⟨⟨hP, h2⟩, ?_⟩
      intro h
      obtain ⟨i, _, hi⟩ := mem_image.mp hp_img
      exact (mem_erase.mp (h.1 i)).1 hi
  have hdiff_eq : pairSum (k + 1) P w - pairSum (k + 1) (P.erase p) w =
      ∑ τ ∈ (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ),
        ∏ q ∈ univ.image τ, w q := by
    unfold pairSum
    rw [← Finset.sum_sdiff hsub, hsdiff, add_sub_cancel_right]
  rw [hdiff_eq]
  -- Surject from `Fin (2k+2) × Fin (2k+1) × pairTuples (2k) (P.erase p)` onto the filtered set
  let dom := ((univ : Finset (Fin (2 * k + 2))) ×ˢ (univ : Finset (Fin (2 * k + 1)))) ×ˢ
    pairTuples (2 * k) (P.erase p)
  let mk : ((Fin (2 * k + 2) × Fin (2 * k + 1)) × (Fin (2 * k) → ℕ)) → (Fin (2 * (k + 1)) → ℕ) :=
    fun x => x.1.1.insertNth p (x.1.2.insertNth p x.2)
  have hcover : (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ) ⊆ dom.image mk := by
    intro τ hτ
    obtain ⟨hτ_pt, hp_img⟩ := mem_filter.mp hτ
    obtain ⟨hτP, hτ2⟩ := mem_pairTuples.mp hτ_pt
    have hcard_p : (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).card = 2 := hτ2 p hp_img
    obtain ⟨i₁, _, hi₁⟩ := mem_image.mp hp_img
    have hi₁_mem : i₁ ∈ univ.filter fun i : Fin (2 * (k + 1)) => τ i = p := by simp [hi₁]
    have herase_card : ((univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁).card = 1 := by
      rw [card_erase_of_mem hi₁_mem, hcard_p]
    obtain ⟨i₂, hi₂_eq⟩ := card_eq_one.mp herase_card
    have hi₂_mem : i₂ ∈ (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁ := by
      rw [hi₂_eq]; exact mem_singleton_self i₂
    have hi₂_ne : i₂ ≠ i₁ := (mem_erase.mp hi₂_mem).1
    have hτi₂ : τ i₂ = p := (mem_filter.mp (mem_erase.mp hi₂_mem).2).2
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hi₂_ne
    let τ' : Fin (2 * k) → ℕ := fun l => τ (i₁.succAbove (j.succAbove l))
    have hτ'_ne_p : ∀ l : Fin (2 * k), τ' l ≠ p := by
      intro l hl
      have hmem : i₁.succAbove (j.succAbove l) ∈
          (univ.filter fun i : Fin (2 * (k + 1)) => τ i = p).erase i₁ := by
        rw [mem_erase, mem_filter]
        exact ⟨Fin.succAbove_ne i₁ _, mem_univ _, hl⟩
      rw [hi₂_eq, mem_singleton, ← hj] at hmem
      exact Fin.succAbove_ne j l (Fin.succAbove_right_injective hmem)
    have hτ'_in : τ' ∈ pairTuples (2 * k) (P.erase p) := by
      rw [mem_pairTuples]
      refine ⟨fun l => mem_erase.mpr ⟨hτ'_ne_p l, hτP _⟩, fun q hq => ?_⟩
      obtain ⟨l₀, _, rfl⟩ := mem_image.mp hq
      have hqp : τ' l₀ ≠ p := hτ'_ne_p l₀
      have hbij : (univ.filter fun l : Fin (2 * k) => τ' l = τ' l₀).card =
          (univ.filter fun i : Fin (2 * (k + 1)) => τ i = τ' l₀).card := by
        refine Finset.card_bij (fun l _ => i₁.succAbove (j.succAbove l)) ?_ ?_ ?_
        · intro l hl; simp only [mem_filter, mem_univ, true_and] at hl ⊢; exact hl
        · intro l₁ _ l₂ _ heq
          exact Fin.succAbove_right_injective (Fin.succAbove_right_injective heq)
        · intro i hi
          simp only [mem_filter, mem_univ, true_and] at hi
          have hi1 : i ≠ i₁ := by intro h; subst h; rw [hi₁] at hi; exact hqp hi.symm
          obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi1
          have hij : i' ≠ j := by
            intro h; subst h; rw [hj, hτi₂] at hi; exact hqp hi.symm
          obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          exact ⟨l, by simp [τ', hi], rfl⟩
      rw [hbij]
      exact hτ2 (τ' l₀) (mem_image_of_mem τ (mem_univ _))
    refine mem_image.mpr ⟨((i₁, j), τ'), ?_, ?_⟩
    · simp only [dom, mem_product, mem_univ, true_and]; exact hτ'_in
    · ext i
      by_cases hi : i = i₁
      · subst hi; simp [mk, hi₁]
      · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
        dsimp [mk]; rw [Fin.insertNth_apply_succAbove]
        by_cases hij : i' = j
        · subst hij; rw [Fin.insertNth_apply_same, hj, hτi₂]
        · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
          rw [Fin.insertNth_apply_succAbove]
  have himg_mk : ∀ x ∈ dom, univ.image (mk x) = insert p (univ.image x.2) ∧ p ∉ univ.image x.2 := by
    rintro ⟨⟨i₁, j⟩, τ'⟩ hx
    simp only [dom, mem_product, mem_univ, true_and] at hx
    constructor
    · ext q
      simp only [mem_image, mem_univ, true_and, mem_insert]
      constructor
      · rintro ⟨i, rfl⟩
        by_cases hi : i = i₁
        · subst hi; left; simp [mk]
        · obtain ⟨i', rfl⟩ := Fin.exists_succAbove_eq hi
          dsimp [mk]; rw [Fin.insertNth_apply_succAbove]
          by_cases hij : i' = j
          · subst hij; left; simp
          · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hij
            right; exact ⟨l, by simp⟩
      · rintro (rfl | ⟨l, rfl⟩)
        · exact ⟨i₁, by simp [mk]⟩
        · exact ⟨i₁.succAbove (j.succAbove l), by simp [mk]⟩
    · intro hmem
      obtain ⟨l, _, hl⟩ := mem_image.mp hmem
      exact (mem_erase.mp ((mem_pairTuples.mp hx).1 l)).1 hl
  have hnonneg_img : ∀ τ ∈ dom.image mk, 0 ≤ ∏ q ∈ univ.image τ, w q := by
    intro τ hτ
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hτ
    obtain ⟨himg, _⟩ := himg_mk x hx
    rw [himg]
    refine Finset.prod_nonneg fun q hq => ?_
    rcases mem_insert.mp hq with hqp | hq'
    · rw [hqp]; exact hw p hp
    · obtain ⟨l, _, rfl⟩ := mem_image.mp hq'
      simp only [dom, mem_product, mem_univ, true_and] at hx
      exact hw _ (mem_of_mem_erase ((mem_pairTuples.mp hx).1 l))
  calc ∑ τ ∈ (pairTuples (2 * (k + 1)) P).filter (fun τ => p ∈ univ.image τ),
          ∏ q ∈ univ.image τ, w q
      ≤ ∑ τ ∈ dom.image mk, ∏ q ∈ univ.image τ, w q :=
        sum_le_sum_of_subset_of_nonneg hcover fun τ hτ _ => hnonneg_img τ hτ
    _ ≤ ∑ x ∈ dom, ∏ q ∈ univ.image (mk x), w q :=
        Finset.sum_image_le_of_nonneg fun τ hτ => hnonneg_img τ hτ
    _ = ∑ x ∈ dom, w p * ∏ q ∈ univ.image x.2, w q := by
        refine sum_congr rfl fun x hx => ?_
        obtain ⟨himg, hnot⟩ := himg_mk x hx
        rw [himg, prod_insert hnot]
    _ = (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k (P.erase p) w := by
        dsimp [dom]
        rw [Finset.sum_product]
        dsimp only
        rw [sum_const, card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
          nsmul_eq_mul, ← mul_sum]
        unfold pairSum
        push_cast; ring
    _ ≤ (((2 * k + 2) * (2 * k + 1) : ℕ) : ℝ) * w p * pairSum k P w := by
        refine mul_le_mul_of_nonneg_left
          (pairSum_mono_subset k (erase_subset p P) w hw)
          (mul_nonneg (Nat.cast_nonneg _) (hw p hp))

lemma pairSum_zero (P : Finset ℕ) (w : ℕ → ℝ) : pairSum 0 P w = 1 := by
  have hpt0 : pairTuples 0 P = {Fin.elim0} := by
    ext τ
    simp only [mem_pairTuples, mem_singleton]
    exact ⟨fun _ => by ext i; exact Fin.elim0 i,
      fun h => h ▸ ⟨fun i => Fin.elim0 i, fun p hp => by simp at hp⟩⟩
  unfold pairSum; simp [hpt0]

/-- Upper and lower bounds comparing `pairSum m P w` with `gaussianMoment (2m) * (∑ w)^m`. -/
lemma pairSum_bounds (m : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (P : Finset ℕ) (w : ℕ → ℝ), (∀ p ∈ P, 0 ≤ w p) →
      pairSum m P w ≤ gaussianMoment (2 * m) * (∑ p ∈ P, w p) ^ m ∧
      gaussianMoment (2 * m) * (∑ p ∈ P, w p) ^ m - pairSum m P w ≤
        C * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (m - 1) := by
  induction m with
  | zero =>
    refine ⟨0, le_rfl, fun P w _ => ?_⟩
    simp [pairSum_zero, gaussianMoment]
  | succ k ih =>
    obtain ⟨Ck, hCk, hih⟩ := ih
    let C : ℝ := (2 * (k : ℝ) + 1) * Ck +
      (2 * (k : ℝ) + 1) * ((2 * k) * (2 * k - 1) : ℕ) * gaussianMoment (2 * (k - 1))
    have hC : 0 ≤ C := by
      dsimp [C]
      exact add_nonneg (mul_nonneg (by positivity) hCk)
        (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _)) (gaussianMoment_nonneg _))
    refine ⟨C, hC, fun P w hw => ?_⟩
    have hS_nn : 0 ≤ ∑ p ∈ P, w p := sum_nonneg hw
    have hS2_nn : 0 ≤ ∑ p ∈ P, (w p) ^ 2 := sum_nonneg fun p _ => sq_nonneg _
    have hrec := pairSum_succ k P w
    have hupper : pairSum (k + 1) P w ≤ gaussianMoment (2 * (k + 1)) * (∑ p ∈ P, w p) ^ (k + 1) := by
      rw [hrec, gaussianMoment_even_succ, pow_succ']
      calc (2 * (k : ℝ) + 1) * ∑ p ∈ P, w p * pairSum k (P.erase p) w
          ≤ (2 * (k : ℝ) + 1) * ∑ p ∈ P, w p * pairSum k P w := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
            exact mul_le_mul_of_nonneg_left (pairSum_mono_subset k (erase_subset p P) w hw) (hw p hp)
        _ = (2 * (k : ℝ) + 1) * (∑ p ∈ P, w p) * pairSum k P w := by rw [← sum_mul]; ring
        _ ≤ (2 * (k : ℝ) + 1) * (∑ p ∈ P, w p) * (gaussianMoment (2 * k) * (∑ p ∈ P, w p) ^ k) :=
            mul_le_mul_of_nonneg_left (hih P w hw).1 (by positivity)
        _ = (2 * (k : ℝ) + 1) * gaussianMoment (2 * k) * ((∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ k) := by ring
    refine ⟨hupper, ?_⟩
    cases k with
    | zero =>
      have hps1 : pairSum 1 P w = ∑ p ∈ P, w p := by
        rw [pairSum_succ 0 P w]
        simp only [Nat.cast_zero, mul_zero, zero_add, one_mul, pairSum_zero, mul_one]
      rw [hps1]
      have hgm2 : gaussianMoment (2 * 1) = 1 := by simp [gaussianMoment]
      rw [hgm2, one_mul, pow_one, sub_self]
      positivity
    | succ j =>
      have hdecomp : gaussianMoment (2 * (j + 1 + 1)) * (∑ p ∈ P, w p) ^ (j + 1 + 1) -
            pairSum (j + 1 + 1) P w =
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
            (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w) +
          (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) := by
        rw [hrec, gaussianMoment_even_succ, pow_succ']
        have hsum_sub : ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) =
            (∑ p ∈ P, w p) * pairSum (j + 1) P w -
            ∑ p ∈ P, w p * pairSum (j + 1) (P.erase p) w := by
          simp_rw [mul_sub, sum_sub_distrib, ← sum_mul]
        rw [hsum_sub]; ring
      rw [hdecomp]
      have hterm1 : (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
            (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w) ≤
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
        have h1 := (hih P w hw).2
        simp only [Nat.add_sub_cancel] at h1
        calc (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
              (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P, w p) ^ (j + 1) - pairSum (j + 1) P w)
            ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (∑ p ∈ P, w p) *
              (Ck * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ j) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) *
              ((∑ p ∈ P, w p) * (1 + ∑ p ∈ P, w p) ^ j) := by ring
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * Ck * (∑ p ∈ P, (w p) ^ 2) *
              (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
              rw [pow_succ']
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      have hps_j_upper : pairSum j P w ≤ gaussianMoment (2 * j) * (∑ p ∈ P, w p) ^ j := by
        clear hih hterm1 hdecomp hupper hrec C hC Ck hCk
        induction j with
        | zero => simp [pairSum_zero, gaussianMoment]
        | succ l ihl =>
          rw [pairSum_succ, gaussianMoment_even_succ, pow_succ']
          calc (2 * (l : ℝ) + 1) * ∑ p ∈ P, w p * pairSum l (P.erase p) w
              ≤ (2 * (l : ℝ) + 1) * ∑ p ∈ P, w p * pairSum l P w :=
                mul_le_mul_of_nonneg_left (sum_le_sum fun p hp =>
                  mul_le_mul_of_nonneg_left (pairSum_mono_subset l (erase_subset p P) w hw) (hw p hp))
                  (by positivity)
            _ = (2 * (l : ℝ) + 1) * (∑ p ∈ P, w p) * pairSum l P w := by rw [← sum_mul]; ring
            _ ≤ (2 * (l : ℝ) + 1) * (∑ p ∈ P, w p) * (gaussianMoment (2 * l) * (∑ p ∈ P, w p) ^ l) :=
                mul_le_mul_of_nonneg_left ihl (by positivity)
            _ = (2 * (l : ℝ) + 1) * gaussianMoment (2 * l) * ((∑ p ∈ P, w p) * (∑ p ∈ P, w p) ^ l) := by ring
      have hterm2 : (2 * ((j + 1 : ℕ) : ℝ) + 1) *
            ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w) ≤
          (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
            gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
        have hnat_eq : (2 * j + 2) * (2 * j + 1) = (2 * (j + 1)) * (2 * (j + 1) - 1) := by
          have : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
          rw [this]; ring
        calc (2 * ((j + 1 : ℕ) : ℝ) + 1) *
              ∑ p ∈ P, w p * (pairSum (j + 1) P w - pairSum (j + 1) (P.erase p) w)
            ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
              ∑ p ∈ P, w p * ((((2 * j + 2) * (2 * j + 1) : ℕ) : ℝ) * w p * pairSum j P w) := by
              refine mul_le_mul_of_nonneg_left (sum_le_sum fun p hp => ?_) (by positivity)
              exact mul_le_mul_of_nonneg_left (pairSum_sub_erase_le j P p w hw hp) (hw p hp)
          _ = (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              (∑ p ∈ P, (w p) ^ 2) * pairSum j P w := by
              rw [hnat_eq]
              have hrew : ∑ p ∈ P, w p * ((((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) * w p * pairSum j P w) =
                  (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) * pairSum j P w * ∑ p ∈ P, (w p) ^ 2 := by
                rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
              rw [hrew]; ring
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              (∑ p ∈ P, (w p) ^ 2) * (gaussianMoment (2 * j) * (∑ p ∈ P, w p) ^ j) :=
              mul_le_mul_of_nonneg_left hps_j_upper (by positivity)
          _ ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) * (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
              gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) * (1 + ∑ p ∈ P, w p) ^ (j + 1) := by
              have hpow : (∑ p ∈ P, w p) ^ j ≤ (1 + ∑ p ∈ P, w p) ^ (j + 1) :=
                le_trans (pow_le_pow_left₀ hS_nn (by linarith) j)
                  (pow_le_pow_right₀ (by linarith) (Nat.le_succ j))
              have hge0 : 0 ≤ (2 * ((j + 1 : ℕ) : ℝ) + 1) *
                  (((2 * (j + 1)) * (2 * (j + 1) - 1) : ℕ) : ℝ) *
                  gaussianMoment (2 * j) * (∑ p ∈ P, (w p) ^ 2) :=
                mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Nat.cast_nonneg _))
                  (gaussianMoment_nonneg _)) hS2_nn
              nlinarith
      simp only [Nat.add_sub_cancel]
      dsimp [C]
      linarith

/-- Core Granville–Soundararajan method of moments for any bounded additive function
`f(n) = ∑_{p | n} c_p` with mean `O(1)` and variance `v₀ log(log X) + O(1)`. -/
lemma tendsto_moments_additive (c : ℕ → ℝ) (v₀ : ℝ) (hv₀ : 0 < v₀)
    (hc_bound : ∀ p : ℕ, |c p| ≤ 1)
    (hmean : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ y : ℕ, 3 ≤ y →
      |∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ)| ≤ Cμ)
    (hvar : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ y : ℕ, 3 ≤ y →
      |(∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log y)| ≤ Cv) :
    ∀ r : ℕ, Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, ((∑ p ∈ n.primeFactors, c p) /
        Real.sqrt (v₀ * Real.log (Real.log X))) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r)) := by
  obtain ⟨Cμ, hCμ, hmean⟩ := hmean
  obtain ⟨Cv, hCv, hvar⟩ := hvar
  obtain ⟨Cm, hCm, hm2⟩ := mertens_second_all
  have hsq_sum : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr one_lt_two
  let Ssq : ℝ := ∑' n : ℕ, (1 : ℝ) / ((n : ℝ) ^ 2)
  have hSsq : 0 ≤ Ssq := tsum_nonneg fun n => by positivity
  -- Helper: log(log X) → ∞
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hfloor_atTop : Tendsto (fun x : ℝ => Nat.floor x) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro b
    exact ⟨(b : ℝ), fun x hx => Nat.le_floor hx⟩
  -- For any fixed truncation exponent K ≥ 1 and y(X) = ⌊X^(1/K)⌋, prove moments of order k < K / 2
  have htrunc_mom : ∀ (K k : ℕ), 2 * k + 1 ≤ K →
      let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
      Tendsto (fun X : ℕ =>
        (∑ n ∈ Icc 1 X,
          ((∑ p ∈ (Icc 1 (y X)).filter Nat.Prime,
              c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) /
            Real.sqrt (v₀ * Real.log (Real.log X))) ^ k) / (X : ℝ))
        atTop (𝓝 (gaussianMoment k)) := by
    intro K k hKk
    dsimp only
    let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    -- y(X) → ∞
    have hy_atTop : Tendsto y atTop atTop := by
      refine Tendsto.comp hfloor_atTop ?_
      exact (tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop
    -- (3 * y(X))^k / X → 0
    have hsieve_zero : Tendsto (fun X : ℕ => ((3 * (y X : ℝ)) ^ k) / (X : ℝ)) atTop (𝓝 0) := by
      refine squeeze_zero' (g := fun X : ℕ => (3 : ℝ) ^ k * (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1))
        (Eventually.of_forall fun X => by positivity) ?_ ?_
      · filter_upwards [eventually_ge_atTop 1] with X hX
        have hXpos : (0 : ℝ) < X := by positivity
        have hy_le : (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
        have hpow : (3 * (y X : ℝ)) ^ k / (X : ℝ) ≤
            (3 : ℝ) ^ k * (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1) := by
          rw [mul_pow, mul_div_assoc]
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          calc (y X : ℝ) ^ k / (X : ℝ)
              ≤ ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ k / (X : ℝ) :=
                div_le_div_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hy_le k) hXpos.le
            _ = (X : ℝ) ^ ((k : ℝ) / (K : ℝ)) / (X : ℝ) ^ (1 : ℝ) := by
                rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul hXpos.le, Real.rpow_one]
                ring_nf
            _ = (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1) := (Real.rpow_sub hXpos _ _).symm
        exact hpow
      · have hexp_neg : ((k : ℝ) / (K : ℝ)) - 1 < 0 := by
          rw [sub_neg, div_lt_one hK_pos]
          have : k < K := by omega
          exact_mod_cast this
        have h0 : Tendsto (fun X : ℕ => (X : ℝ) ^ (((k : ℝ) / (K : ℝ)) - 1)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun X : ℕ => (X : ℝ) ^ (-(-(((k : ℝ) / (K : ℝ)) - 1)))) atTop (𝓝 0) :=
            (tendsto_rpow_neg_atTop (by linarith : 0 < -(((k : ℝ) / (K : ℝ)) - 1))).comp
              tendsto_natCast_atTop_atTop
          exact h1.congr fun X => by congr 1; ring
        simpa using h0.const_mul ((3 : ℝ) ^ k)
    -- Step A: Compare empirical k-th moment of f_y - μ_y with exact independent moment I_k(P_y)
    let P : ℕ → Finset ℕ := fun X => (Icc 1 (y X)).filter Nat.Prime
    let Ind : ℕ → ℝ := fun X =>
      ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
        (∏ i : Fin k, c (τ i)) *
        (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card)
    have hdiff_sieve : ∀ X : ℕ, 1 ≤ X →
        |(∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) / (X : ℝ) -
          Ind X| ≤ (3 * (y X : ℝ)) ^ k / (X : ℝ) := by
      intro X hX
      have hexp : ∀ n : ℕ,
          (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k =
            ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              (∏ i : Fin k, c (τ i)) *
              (∏ p ∈ univ.image τ,
                ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                  (univ.filter fun i : Fin k => τ i = p).card) := by
        intro n
        rw [Finset.sum_pow']
        refine sum_congr rfl fun τ _ => ?_
        rw [Finset.prod_mul_distrib]
        congr 1
        rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (t := univ.image τ)
          (fun i _ => mem_image_of_mem τ (mem_univ i))]
        refine prod_congr rfl fun p _ => ?_
        calc ∏ i ∈ univ.filter (fun i : Fin k => τ i = p),
              ((if τ i ∣ n then (1 : ℝ) else 0) - 1 / ((τ i : ℕ) : ℝ))
            = ∏ _i ∈ univ.filter (fun i : Fin k => τ i = p),
              ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) :=
              prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
          _ = ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                (univ.filter fun i : Fin k => τ i = p).card := by simp
      simp_rw [hexp]
      rw [sum_comm, sum_div]
      dsimp [Ind]
      rw [← sum_sub_distrib]
      calc |∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              ((∑ n ∈ Icc 1 X, (∏ i : Fin k, c (τ i)) *
                (∏ p ∈ univ.image τ, ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                  (univ.filter fun i : Fin k => τ i = p).card)) / (X : ℝ) -
               (∏ i : Fin k, c (τ i)) *
                (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card))|
          ≤ ∑ τ ∈ Fintype.piFinset (fun _ : Fin k => P X),
              |(∏ i : Fin k, c (τ i)) *
                ((∑ n ∈ Icc 1 X, ∏ p ∈ univ.image τ,
                    ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                      (univ.filter fun i : Fin k => τ i = p).card) / (X : ℝ) -
                  ∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card)| := by
            refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum fun τ _ => ?_)
            rw [← mul_sum, mul_div_assoc, ← mul_sub]
        _ ≤ ∑ _τ ∈ Fintype.piFinset (fun _ : Fin k => P X), (3 : ℝ) ^ k / (X : ℝ) := by
            refine sum_le_sum fun τ hτ => ?_
            have hτP : ∀ i, τ i ∈ P X := Fintype.mem_piFinset.mp hτ
            have hSpr : ∀ p ∈ univ.image τ, p.Prime := by
              intro p hp; obtain ⟨i, _, rfl⟩ := mem_image.mp hp; exact (mem_filter.mp (hτP i)).2
            have hcprod : |∏ i : Fin k, c (τ i)| ≤ 1 := by
              rw [Finset.abs_prod]
              exact Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
            have hcard : (univ.image τ).card ≤ k :=
              le_trans Finset.card_image_le (by simp)
            rw [abs_mul]
            calc |∏ i : Fin k, c (τ i)| *
                  |(∑ n ∈ Icc 1 X, ∏ p ∈ univ.image τ,
                      ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) ^
                        (univ.filter fun i : Fin k => τ i = p).card) / (X : ℝ) -
                    ∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card|
                ≤ 1 * ((3 : ℝ) ^ (univ.image τ).card / (X : ℝ)) :=
                  mul_le_mul hcprod (avg_prod_centered_indicators (univ.image τ) hSpr _ X hX)
                    (abs_nonneg _) zero_le_one
              _ ≤ (3 : ℝ) ^ k / (X : ℝ) := by
                  rw [one_mul]
                  exact div_le_div_of_nonneg_right
                    (pow_le_pow_right₀ (by norm_num) hcard) (Nat.cast_nonneg X)
        _ = ((P X).card : ℝ) ^ k * ((3 : ℝ) ^ k / (X : ℝ)) := by
            simp [Fintype.card_piFinset]
        _ ≤ (y X : ℝ) ^ k * ((3 : ℝ) ^ k / (X : ℝ)) := by
            have hPc : (P X).card ≤ y X := by
              have := card_le_card (filter_subset Nat.Prime (Icc 1 (y X)))
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hPc) k) (by positivity)
        _ = (3 * (y X : ℝ)) ^ k / (X : ℝ) := by rw [mul_pow]; ring
    -- Step B: Compare log(log y X) with log(log X)
    have hll_ratio : Tendsto (fun X : ℕ => Real.log (Real.log (y X : ℝ)) / Real.log (Real.log (X : ℝ)))
        atTop (𝓝 1) := by
      have hdiff_bound : ∀ᶠ X : ℕ in atTop,
          |Real.log (Real.log (y X : ℝ)) - Real.log (Real.log (X : ℝ))| ≤ Real.log (2 * (K : ℝ)) := by
        have hev1 : ∀ᶠ X : ℕ in atTop, (2 : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
          ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop).eventually
            (eventually_ge_atTop 2)
        have hev2 : ∀ᶠ X : ℕ in atTop, 2 * (K : ℝ) * Real.log 2 ≤ Real.log (X : ℝ) :=
          (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
            (eventually_ge_atTop (2 * (K : ℝ) * Real.log 2))
        filter_upwards [hev1, hev2, hy_atTop.eventually (eventually_ge_atTop 3),
          eventually_ge_atTop 3] with X h1 h2 hy3 hX3
        have hXpos : (0 : ℝ) < X := by positivity
        have hy_pos : (0 : ℝ) < y X := by positivity
        have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
        have hlogy_pos : 0 < Real.log (y X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < y X))
        have hy_le_X : (y X : ℝ) ≤ (X : ℝ) := by
          calc (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
                (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le)
            _ = (X : ℝ) := Real.rpow_one _
        have hle : Real.log (Real.log (y X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
          Real.log_le_log hlogy_pos (Real.log_le_log hy_pos hy_le_X)
        have hy_ge : (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) / 2 ≤ (y X : ℝ) := by
          have hlt := Nat.lt_floor_add_one ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
          linarith
        have hlogy_ge : Real.log (X : ℝ) / (2 * (K : ℝ)) ≤ Real.log (y X : ℝ) := by
          have hlog_step := Real.log_le_log (by positivity) hy_ge
          rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hXpos] at hlog_step
          have hmul : Real.log (X : ℝ) / (2 * (K : ℝ)) ≥ Real.log 2 := by
            rw [ge_iff_le, le_div_iff₀ (by positivity)]; linarith
          have hdiv_eq : Real.log (X : ℝ) * (1 / (K : ℝ)) = 2 * (Real.log (X : ℝ) / (2 * (K : ℝ))) := by
            field_simp
          linarith
        have hge : Real.log (Real.log (X : ℝ)) - Real.log (2 * (K : ℝ)) ≤ Real.log (Real.log (y X : ℝ)) := by
          rw [← Real.log_div hlogX_pos.ne' (by positivity)]
          exact Real.log_le_log (by positivity) hlogy_ge
        rw [abs_of_nonpos (sub_nonpos.mpr hle), neg_sub]; linarith
      have hdiv0 : Tendsto (fun X : ℕ =>
          (Real.log (Real.log (y X : ℝ)) - Real.log (Real.log (X : ℝ))) / Real.log (Real.log (X : ℝ)))
          atTop (𝓝 0) := by
        rw [tendsto_zero_iff_norm_tendsto_zero]
        refine squeeze_zero' (g := fun X : ℕ => Real.log (2 * (K : ℝ)) / Real.log (Real.log (X : ℝ)))
          (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
        · filter_upwards [hdiff_bound, hll_atTop.eventually (eventually_gt_atTop 0)] with X hd hpos
          rw [Real.norm_eq_abs, abs_div, abs_of_pos hpos]
          exact div_le_div_of_nonneg_right hd hpos.le
        · exact tendsto_const_nhds.div_atTop hll_atTop
      have h1 := hdiv0.const_add 1
      rw [add_zero] at h1
      refine h1.congr' ?_
      filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
      field_simp [hpos.ne']; ring
    -- Step C: Show Ind X / (v₀ * log(log X))^(k/2) → gaussianMoment k!
    have hInd_lim : Tendsto (fun X : ℕ =>
        Ind X / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k)
        atTop (𝓝 (gaussianMoment k)) := by
      have hsurv : ∀ X : ℕ, Ind X =
          ∑ τ ∈ survTuples k (P X),
            (∏ i : Fin k, c (τ i)) *
            (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin k => τ i = p).card) := by
        intro X
        dsimp [Ind]
        symm
        refine Finset.sum_subset (fun τ hτ => Fintype.mem_piFinset.mpr (mem_survTuples.mp hτ).1) ?_
        intro τ hτ hnot
        rw [mem_survTuples] at hnot
        push Not at hnot
        obtain ⟨p, hp_img, hlt2⟩ := hnot (Fintype.mem_piFinset.mp hτ)
        obtain ⟨i₀, _, rfl⟩ := mem_image.mp hp_img
        have hge1 : 1 ≤ (univ.filter fun i : Fin k => τ i = τ i₀).card :=
          Finset.card_pos.mpr ⟨i₀, by simp⟩
        have heq1 : (univ.filter fun i : Fin k => τ i = τ i₀).card = 1 := by omega
        have hprod0 : ∏ q ∈ univ.image τ,
            bernoulliMoment q (univ.filter fun i : Fin k => τ i = q).card = 0 :=
          prod_eq_zero hp_img (by rw [heq1, bernoulliMoment_one])
        rw [hprod0, mul_zero]
      -- Auxiliary bound on ∑_{p ∈ P X} (2 / p)
      have hsum2p : ∀ᶠ X : ℕ in atTop,
          ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 2 * Real.log (Real.log (X : ℝ)) + 2 * Cm := by
        filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3), eventually_ge_atTop 3] with X hy3 hX3
        have h1 := hm2 (y X) hy3
        have hy_le : (y X : ℝ) ≤ X := by
          calc (y X : ℝ) ≤ (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) := Nat.floor_le (by positivity)
            _ ≤ (X : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (by omega : 1 ≤ X))
                (div_le_one_of_le₀ (by exact_mod_cast (by omega : 1 ≤ K)) hK_pos.le)
            _ = (X : ℝ) := Real.rpow_one _
        have hll_le : Real.log (Real.log (y X : ℝ)) ≤ Real.log (Real.log (X : ℝ)) :=
          Real.log_le_log (Real.log_pos (by exact_mod_cast (by omega : 1 < y X)))
            (Real.log_le_log (by positivity) hy_le)
        have h2eq : ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ P X, (1 : ℝ) / (p : ℝ) := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
        rw [h2eq]
        rw [abs_le] at h1
        linarith
      -- Split by parity of k
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even case: k = m + m = 2 * m
        have hk2m : k = 2 * m := by omega
        subst hk2m
        let w : ℕ → ℝ := fun p => (c p) ^ 2 * bernoulliMoment p 2
        have hw_nn : ∀ X : ℕ, ∀ p ∈ P X, 0 ≤ w p := fun X p hp =>
          mul_nonneg (sq_nonneg _) (bernoulliMoment_two_nonneg p (mem_filter.mp hp).2.one_le)
        -- Split surviving tuples into pairTuples (card = m) and smaller image (card ≤ m - 1)
        have hsplit_even : ∀ X : ℕ,
            |Ind X - pairSum m (P X) w| ≤
              ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                (fun τ => (univ.image τ).card ≤ m - 1),
                ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
          intro X
          rw [hsurv X]
          have hpt_sub : pairTuples (2 * m) (P X) ⊆ survTuples (2 * m) (P X) := by
            intro τ hτ
            obtain ⟨hP, h2⟩ := mem_pairTuples.mp hτ
            exact mem_survTuples.mpr ⟨hP, fun p hp => (h2 p hp).ge⟩
          have hpair_eq : ∀ τ ∈ pairTuples (2 * m) (P X),
              (∏ i : Fin (2 * m), c (τ i)) *
              (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card) =
              ∏ p ∈ univ.image τ, w p := by
            intro τ hτ
            have h2 := (mem_pairTuples.mp hτ).2
            have hc_eq : ∏ i : Fin (2 * m), c (τ i) = ∏ p ∈ univ.image τ, (c p) ^ 2 := by
              rw [← Finset.prod_fiberwise_of_maps_to (g := τ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))]
              refine prod_congr rfl fun p hp => ?_
              calc ∏ i ∈ univ.filter (fun i : Fin (2 * m) => τ i = p), c (τ i)
                  = ∏ _i ∈ univ.filter (fun i : Fin (2 * m) => τ i = p), c p :=
                    prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
                _ = (c p) ^ (univ.filter fun i : Fin (2 * m) => τ i = p).card := by simp
                _ = (c p) ^ 2 := by rw [h2 p hp]
            rw [hc_eq, ← Finset.prod_mul_distrib]
            refine prod_congr rfl fun p hp => by dsimp [w]; rw [h2 p hp]
          have hps_eq : pairSum m (P X) w =
              ∑ τ ∈ pairTuples (2 * m) (P X),
                (∏ i : Fin (2 * m), c (τ i)) *
                (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card) :=
            sum_congr rfl fun τ hτ => (hpair_eq τ hτ).symm
          rw [hps_eq, ← Finset.sum_sdiff hpt_sub, add_sub_cancel_right]
          have hsdiff_sub : survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X) ⊆
              (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                (fun τ => (univ.image τ).card ≤ m - 1) := by
            intro τ hτ
            obtain ⟨hS, hnot⟩ := mem_sdiff.mp hτ
            obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hS
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_⟩
            have hsum_card : ∑ p ∈ univ.image τ,
                (univ.filter fun i : Fin (2 * m) => τ i = p).card = 2 * m := by
              have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))
              simpa using h.symm
            have hstrict : ∃ p₀ ∈ univ.image τ,
                3 ≤ (univ.filter fun i : Fin (2 * m) => τ i = p₀).card := by
              by_contra hall
              push Not at hall
              exact hnot (mem_pairTuples.mpr ⟨hpi,
                fun p hp => by have := hge2 p hp; have := hall p hp; omega⟩)
            obtain ⟨p₀, hp₀, hp₀3⟩ := hstrict
            have hlb : 2 * (univ.image τ).card + 1 ≤ 2 * m := by
              have h1 : 2 * (univ.image τ).card + 1 =
                  ∑ p ∈ univ.image τ, (if p = p₀ then 3 else 2) := by
                rw [← add_sum_erase _ _ hp₀, if_pos rfl]
                have hrest : ∑ p ∈ (univ.image τ).erase p₀, (if p = p₀ then 3 else 2) =
                    2 * ((univ.image τ).card - 1) := by
                  rw [sum_congr rfl fun p hp => if_neg (mem_erase.mp hp).1, sum_const,
                    card_erase_of_mem hp₀, smul_eq_mul]; ring
                rw [hrest]
                have hpos : 1 ≤ (univ.image τ).card := Finset.card_pos.mpr ⟨p₀, hp₀⟩
                omega
              calc 2 * (univ.image τ).card + 1
                  = ∑ p ∈ univ.image τ, (if p = p₀ then 3 else 2) := h1
                _ ≤ ∑ p ∈ univ.image τ, (univ.filter fun i : Fin (2 * m) => τ i = p).card := by
                    refine sum_le_sum fun p hp => ?_
                    split_ifs with heq
                    · subst heq; exact hp₀3
                    · exact hge2 p hp
                _ = 2 * m := hsum_card
            omega
          calc |∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X),
                  (∏ i : Fin (2 * m), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card)|
              ≤ ∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X),
                  |(∏ i : Fin (2 * m), c (τ i)) *
                   (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card)| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ τ ∈ survTuples (2 * m) (P X) \ pairTuples (2 * m) (P X), ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                refine sum_le_sum fun τ hτ => ?_
                have hS := (mem_sdiff.mp hτ).1
                obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hS
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                have hc1 : ∏ i : Fin (2 * m), |c (τ i)| ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
                have hbm : ∏ p ∈ univ.image τ,
                      |bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card| ≤
                    ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
                  have hpr : (τ i).Prime := (mem_filter.mp (hpi i)).2
                  exact abs_bernoulliMoment_le (τ i) _ hpr.two_le (by have := hge2 (τ i) hp; omega)
                calc (∏ i : Fin (2 * m), |c (τ i)|) *
                      (∏ p ∈ univ.image τ, |bernoulliMoment p (univ.filter fun i : Fin (2 * m) => τ i = p).card|)
                    ≤ 1 * ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                      mul_le_mul hc1 hbm (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
                  _ = ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := one_mul _
            _ ≤ ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m) => P X)).filter
                  (fun τ => (univ.image τ).card ≤ m - 1),
                  ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                sum_le_sum_of_subset_of_nonneg hsdiff_sub fun τ _ _ =>
                  Finset.prod_nonneg fun p _ => by positivity
        -- Show ∑_{p ∈ P X} w p / (v₀ * log(log X)) → 1
        have hw_ratio : Tendsto (fun X : ℕ => (∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X)))
            atTop (𝓝 1) := by
          have hw_diff : ∀ᶠ X : ℕ in atTop,
              |(∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ))| ≤ Cv + Ssq := by
            filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3)] with X hy3
            have h1 := hvar (y X) hy3
            have hdiff : (∑ p ∈ P X, (c p) ^ 2 / (p : ℝ)) - ∑ p ∈ P X, w p =
                ∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2) := by
              rw [← sum_sub_distrib]
              refine sum_congr rfl fun p _ => by dsimp [w]; rw [bernoulliMoment_two]; ring
            have h2 : |∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)| ≤ Ssq := by
              rw [abs_of_nonneg (sum_nonneg fun p _ => by positivity)]
              calc ∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)
                  ≤ ∑ p ∈ P X, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                    refine sum_le_sum fun p _ => div_le_div_of_nonneg_right ?_ (sq_nonneg _)
                    rw [← sq_abs (c p)]; nlinarith [hc_bound p, abs_nonneg (c p)]
                _ ≤ Ssq := hsq_sum.sum_le_tsum (P X) fun n _ => by positivity
            have hrew : (∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ)) =
                ((∑ p ∈ P X, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log (y X : ℝ))) -
                (∑ p ∈ P X, (c p) ^ 2 / ((p : ℝ) ^ 2)) := by linarith [hdiff]
            rw [hrew]
            exact le_trans (abs_sub _ _) (add_le_add h1 h2)
          have herr0 : Tendsto (fun X : ℕ =>
              ((∑ p ∈ P X, w p) - v₀ * Real.log (Real.log (y X : ℝ))) /
                (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            refine squeeze_zero' (g := fun X : ℕ => (Cv + Ssq) / (v₀ * Real.log (Real.log X)))
              (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
            · filter_upwards [hw_diff, hll_atTop.eventually (eventually_gt_atTop 0)] with X hd hpos
              rw [Real.norm_eq_abs, abs_div, abs_of_pos (mul_pos hv₀ hpos)]
              exact div_le_div_of_nonneg_right hd (mul_pos hv₀ hpos).le
            · exact tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
          have hsum := herr0.add hll_ratio
          rw [zero_add] at hsum
          refine hsum.congr' ?_
          filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
          field_simp [hv₀.ne', hpos.ne']; ring
        -- Now handle m = 0 vs m ≥ 1!
        cases m with
        | zero =>
          -- k = 0: Ind X = 1, denom = 1, gaussianMoment 0 = 1
          have heq1 : ∀ X : ℕ, Ind X / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * 0) = 1 := by
            intro X
            simp only [mul_zero, pow_zero, div_one, Ind]
            have hpi0 : Fintype.piFinset (fun _ : Fin 0 => P X) = {Fin.elim0} := by
              ext τ
              simp only [Fintype.mem_piFinset, mem_singleton]
              exact ⟨fun _ => by ext i; exact Fin.elim0 i, fun h => h ▸ fun i => Fin.elim0 i⟩
            rw [hpi0, sum_singleton]
            simp
          simp_rw [heq1]
          exact tendsto_const_nhds
        | succ j =>
          -- k = 2 * (j + 1) ≥ 2:
          -- (1) pairSum (j+1) (P X) w / (v₀ log log X)^(j+1) → gaussianMoment (2*(j+1))
          obtain ⟨Cpair, hCpair, hpb⟩ := pairSum_bounds (j + 1)
          have hpair_lim : Tendsto (fun X : ℕ =>
              pairSum (j + 1) (P X) w / (v₀ * Real.log (Real.log X)) ^ (j + 1))
              atTop (𝓝 (gaussianMoment (2 * (j + 1)))) := by
            have hmain_lim : Tendsto (fun X : ℕ =>
                gaussianMoment (2 * (j + 1)) * ((∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ (j + 1))
                atTop (𝓝 (gaussianMoment (2 * (j + 1)))) := by
              simpa using (hw_ratio.pow (j + 1)).const_mul (gaussianMoment (2 * (j + 1)))
            have hgap_zero : Tendsto (fun X : ℕ =>
                (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) - pairSum (j + 1) (P X) w) /
                  (v₀ * Real.log (Real.log X)) ^ (j + 1)) atTop (𝓝 0) := by
              have hw2_le : ∀ X : ℕ, ∑ p ∈ P X, (w p) ^ 2 ≤ Ssq := by
                intro X
                calc ∑ p ∈ P X, (w p) ^ 2
                    ≤ ∑ p ∈ P X, (1 : ℝ) / ((p : ℝ) ^ 2) := by
                      refine sum_le_sum fun p hp => ?_
                      have hpr : p.Prime := (mem_filter.mp hp).2
                      have hw_le : w p ≤ 1 / (p : ℝ) := by
                        dsimp [w]
                        have hbm_le : bernoulliMoment p 2 ≤ 1 / (p : ℝ) := by
                          rw [bernoulliMoment_two]; linarith [show (0 : ℝ) ≤ 1 / ((p : ℝ) ^ 2) by positivity]
                        have hc_le : (c p) ^ 2 ≤ 1 := by
                          rw [← sq_abs]; nlinarith [hc_bound p, abs_nonneg (c p)]
                        exact le_trans (mul_le_mul_of_nonneg_right hc_le (bernoulliMoment_two_nonneg p hpr.one_le))
                          (by rwa [one_mul])
                      have := sq_le_sq' (by linarith [hw_nn X p hp, hw_le]) hw_le
                      simpa [one_div, inv_pow] using this
                  _ ≤ Ssq := hsq_sum.sum_le_tsum (P X) fun n _ => by positivity
              have hbound_lim : Tendsto (fun X : ℕ =>
                  (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j /
                    (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
                have hbase : Tendsto (fun X : ℕ => (1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X)))
                    atTop (𝓝 1) := by
                  have h0 : Tendsto (fun X : ℕ => (1 : ℝ) / (v₀ * Real.log (Real.log X))) atTop (𝓝 0) :=
                    tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
                  simpa [add_div] using h0.add hw_ratio
                have hnum : Tendsto (fun X : ℕ =>
                    (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j)
                    atTop (𝓝 (Cpair * Ssq)) := by
                  simpa using (hbase.pow j).const_mul (Cpair * Ssq)
                exact hnum.div_atTop (hll_atTop.const_mul_atTop hv₀)
              refine squeeze_zero' ?_ ?_ hbound_lim
              · filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                exact div_nonneg (sub_nonneg.mpr (hpb (P X) w (hw_nn X)).1) (by positivity)
              · filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
                have h1 := (hpb (P X) w (hw_nn X)).2
                simp only [Nat.add_sub_cancel] at h1
                have h2 : gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) -
                      pairSum (j + 1) (P X) w ≤
                    Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j := by
                  have hnn : 0 ≤ (1 + ∑ p ∈ P X, w p) ^ j :=
                    pow_nonneg (by linarith [sum_nonneg (hw_nn X)]) j
                  calc _ ≤ Cpair * (∑ p ∈ P X, (w p) ^ 2) * (1 + ∑ p ∈ P X, w p) ^ j := h1
                    _ ≤ Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j :=
                        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hw2_le X) hCpair) hnn
                calc (gaussianMoment (2 * (j + 1)) * (∑ p ∈ P X, w p) ^ (j + 1) -
                        pairSum (j + 1) (P X) w) / (v₀ * Real.log (Real.log X)) ^ (j + 1)
                    ≤ (Cpair * Ssq * (1 + ∑ p ∈ P X, w p) ^ j) /
                        (v₀ * Real.log (Real.log X)) ^ (j + 1) :=
                      div_le_div_of_nonneg_right h2 (by positivity)
                  _ = (Cpair * Ssq) * ((1 + ∑ p ∈ P X, w p) / (v₀ * Real.log (Real.log X))) ^ j /
                        (v₀ * Real.log (Real.log X)) := by
                      rw [pow_succ, div_pow]; field_simp
            have hsub := hmain_lim.sub hgap_zero
            rw [sub_zero] at hsub
            refine hsub.congr' ?_
            filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
            rw [div_pow, ← mul_div_assoc, ← sub_div, sub_sub_cancel]
          -- (2) Non-pair error |Ind X - pairSum (j+1) (P X) w| / (v₀ log log X)^(j+1) → 0
          have hrem_zero : Tendsto (fun X : ℕ =>
              (Ind X - pairSum (j + 1) (P X) w) / (v₀ * Real.log (Real.log X)) ^ (j + 1))
              atTop (𝓝 0) := by
            rw [tendsto_zero_iff_norm_tendsto_zero]
            let Csmall : ℝ := ((j + 1 : ℕ) : ℝ) * ((j : ℝ) ^ (2 * (j + 1)))
            have hlim_b : Tendsto (fun X : ℕ =>
                Csmall * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ j /
                  (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
              have hbase : Tendsto (fun X : ℕ =>
                  (1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                  atTop (𝓝 (2 / v₀)) := by
                have h0 : Tendsto (fun X : ℕ => (1 + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                    atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
                have h1 := h0.add (tendsto_const_nhds (x := 2 / v₀))
                rw [zero_add] at h1
                refine h1.congr' ?_
                filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
                field_simp [hv₀.ne', hpos.ne']; ring
              exact ((hbase.pow j).const_mul Csmall).div_atTop (hll_atTop.const_mul_atTop hv₀)
            refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_b
            filter_upwards [hsum2p, hll_atTop.eventually (eventually_gt_atTop 0)] with X hs2 hpos
            have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
            rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hvL _)]
            have h1 := hsplit_even X
            simp only [Nat.add_sub_cancel] at h1
            have h2 := sum_tuples_small_image_le (P X) (fun p => (2 : ℝ) / (p : ℝ))
              (fun _ _ => by positivity) (2 * (j + 1)) j
            have h3 : 1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 1 + 2 * Real.log (Real.log X) + 2 * Cm := by
              linarith
            have hPnn : (0 : ℝ) ≤ ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) :=
              sum_nonneg fun _ _ => by positivity
            have h4 : |Ind X - pairSum (j + 1) (P X) w| ≤
                Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j := by
              calc |Ind X - pairSum (j + 1) (P X) w|
                  ≤ Csmall * (1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ)) ^ j := le_trans h1 h2
                _ ≤ Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j :=
                    mul_le_mul_of_nonneg_left
                      (pow_le_pow_left₀ (by linarith) h3 j) (by positivity)
            calc |Ind X - pairSum (j + 1) (P X) w| / (v₀ * Real.log (Real.log X)) ^ (j + 1)
                ≤ (Csmall * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ j) /
                    (v₀ * Real.log (Real.log X)) ^ (j + 1) :=
                  div_le_div_of_nonneg_right h4 (by positivity)
              _ = Csmall * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ j /
                    (v₀ * Real.log (Real.log X)) := by
                  rw [pow_succ, div_pow]; field_simp
          have htot := hpair_lim.add hrem_zero
          rw [add_zero] at htot
          refine htot.congr' ?_
          filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
          have hsq : (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * (j + 1)) =
              (v₀ * Real.log (Real.log X)) ^ (j + 1) := by
            rw [pow_mul, Real.sq_sqrt (mul_pos hv₀ hpos).le]
          rw [hsq]; ring
      · -- Odd case: k = 2 * m + 1; every surviving tuple has |image τ| ≤ m, so Ind X / σ^(2m+1) → 0
        subst hm
        rw [gaussianMoment_odd m]
        rw [tendsto_zero_iff_norm_tendsto_zero]
        let Codd : ℝ := ((m + 1 : ℕ) : ℝ) * ((m : ℝ) ^ (2 * m + 1))
        have hlim_b : Tendsto (fun X : ℕ =>
            Codd * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ m /
              Real.sqrt (v₀ * Real.log (Real.log X))) atTop (𝓝 0) := by
          have hbase : Tendsto (fun X : ℕ =>
              (1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X)))
              atTop (𝓝 (2 / v₀)) := by
            have h0 : Tendsto (fun X : ℕ => (1 + 2 * Cm) / (v₀ * Real.log (Real.log X)))
                atTop (𝓝 0) := tendsto_const_nhds.div_atTop (hll_atTop.const_mul_atTop hv₀)
            have h1 := h0.add (tendsto_const_nhds (x := 2 / v₀))
            rw [zero_add] at h1
            refine h1.congr' ?_
            filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
            field_simp [hv₀.ne', hpos.ne']; ring
          have hsqrt : Tendsto (fun X : ℕ => Real.sqrt (v₀ * Real.log (Real.log X))) atTop atTop :=
            Real.tendsto_sqrt_atTop.comp (hll_atTop.const_mul_atTop hv₀)
          exact ((hbase.pow m).const_mul Codd).div_atTop hsqrt
        refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim_b
        filter_upwards [hsum2p, hll_atTop.eventually (eventually_gt_atTop 0)] with X hs2 hpos
        have hvL : 0 < v₀ * Real.log (Real.log X) := mul_pos hv₀ hpos
        have hsq_pos : 0 < Real.sqrt (v₀ * Real.log (Real.log X)) := Real.sqrt_pos.mpr hvL
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hsq_pos _)]
        have hInd_le : |Ind X| ≤
            ∑ τ ∈ (Fintype.piFinset (fun _ : Fin (2 * m + 1) => P X)).filter
              (fun τ => (univ.image τ).card ≤ m),
              ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
          rw [hsurv X]
          have hsub : survTuples (2 * m + 1) (P X) ⊆ (Fintype.piFinset (fun _ : Fin (2 * m + 1) => P X)).filter
              (fun τ => (univ.image τ).card ≤ m) := by
            intro τ hτ
            obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hτ
            refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr hpi, ?_⟩
            have hsum_card : ∑ p ∈ univ.image τ,
                (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card = 2 * m + 1 := by
              have h := Finset.card_eq_sum_card_fiberwise (f := τ) (s := univ) (t := univ.image τ)
                (fun i _ => mem_image_of_mem τ (mem_univ i))
              simpa using h.symm
            have hlb : 2 * (univ.image τ).card ≤ 2 * m + 1 := by
              calc 2 * (univ.image τ).card = ∑ _p ∈ univ.image τ, 2 := by simp [mul_comm]
                _ ≤ ∑ p ∈ univ.image τ, (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card :=
                    sum_le_sum fun p hp => hge2 p hp
                _ = 2 * m + 1 := hsum_card
            omega
          calc |∑ τ ∈ survTuples (2 * m + 1) (P X), (∏ i : Fin (2 * m + 1), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card)|
              ≤ ∑ τ ∈ survTuples (2 * m + 1) (P X), |(∏ i : Fin (2 * m + 1), c (τ i)) *
                  (∏ p ∈ univ.image τ, bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card)| :=
                abs_sum_le_sum_abs _ _
            _ ≤ ∑ τ ∈ survTuples (2 * m + 1) (P X), ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                refine sum_le_sum fun τ hτ => ?_
                obtain ⟨hpi, hge2⟩ := mem_survTuples.mp hτ
                rw [abs_mul, Finset.abs_prod, Finset.abs_prod]
                have hc1 : ∏ i : Fin (2 * m + 1), |c (τ i)| ≤ 1 :=
                  Finset.prod_le_one (fun _ _ => abs_nonneg _) (fun i _ => hc_bound (τ i))
                have hbm : ∏ p ∈ univ.image τ,
                      |bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card| ≤
                    ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := by
                  refine Finset.prod_le_prod (fun _ _ => abs_nonneg _) fun p hp => ?_
                  obtain ⟨i, _, rfl⟩ := mem_image.mp hp
                  have hpr : (τ i).Prime := (mem_filter.mp (hpi i)).2
                  exact abs_bernoulliMoment_le (τ i) _ hpr.two_le (by have := hge2 (τ i) hp; omega)
                calc (∏ i : Fin (2 * m + 1), |c (τ i)|) *
                      (∏ p ∈ univ.image τ, |bernoulliMoment p (univ.filter fun i : Fin (2 * m + 1) => τ i = p).card|)
                    ≤ 1 * ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) :=
                      mul_le_mul hc1 hbm (Finset.prod_nonneg fun _ _ => abs_nonneg _) zero_le_one
                  _ = ∏ p ∈ univ.image τ, (2 : ℝ) / (p : ℝ) := one_mul _
            _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
                Finset.prod_nonneg fun _ _ => by positivity
        have h2 := sum_tuples_small_image_le (P X) (fun p => (2 : ℝ) / (p : ℝ))
          (fun _ _ => by positivity) (2 * m + 1) m
        have h3 : 1 + ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) ≤ 1 + 2 * Real.log (Real.log X) + 2 * Cm := by
          linarith
        have hPnn : (0 : ℝ) ≤ ∑ p ∈ P X, (2 : ℝ) / (p : ℝ) :=
          sum_nonneg fun _ _ => by positivity
        have h4 : |Ind X| ≤ Codd * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ m :=
          le_trans (le_trans hInd_le h2) (mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (by linarith) h3 m) (by positivity))
        have hpow_eq : (Real.sqrt (v₀ * Real.log (Real.log X))) ^ (2 * m + 1) =
            (v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X)) := by
          rw [pow_succ, pow_mul, Real.sq_sqrt hvL.le]
        rw [hpow_eq]
        calc |Ind X| / ((v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X)))
            ≤ (Codd * (1 + 2 * Real.log (Real.log X) + 2 * Cm) ^ m) /
                ((v₀ * Real.log (Real.log X)) ^ m * Real.sqrt (v₀ * Real.log (Real.log X))) :=
              div_le_div_of_nonneg_right h4 (by positivity)
          _ = Codd * ((1 + 2 * Real.log (Real.log X) + 2 * Cm) / (v₀ * Real.log (Real.log X))) ^ m /
                Real.sqrt (v₀ * Real.log (Real.log X)) := by
              rw [div_pow]; field_simp
    -- Step D: Combine sieve error (3 * y)^k / X → 0 with Ind X / σ^k → gaussianMoment k!
    have hsieve_div : Tendsto (fun X : ℕ =>
        ((∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) / (X : ℝ) -
          Ind X) / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k)
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hsieve_zero
      filter_upwards [eventually_ge_atTop 1,
        (hll_atTop.const_mul_atTop hv₀).eventually (eventually_ge_atTop 1)] with X hX1 hge1
      have hsq1 : 1 ≤ Real.sqrt (v₀ * Real.log (Real.log X)) := by
        rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hge1
      have hpow1 : 1 ≤ (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k := one_le_pow₀ hsq1
      rw [Real.norm_eq_abs, abs_div, abs_of_pos (lt_of_lt_of_le zero_lt_one hpow1)]
      exact le_trans (div_le_self (abs_nonneg _) hpow1) (hdiff_sieve X hX1)
    have hcomb := hInd_lim.add hsieve_div
    rw [add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop 1, hll_atTop.eventually (eventually_gt_atTop 0)] with X hX1 hpos
    have hrew : (∑ n ∈ Icc 1 X,
          ((∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) /
            Real.sqrt (v₀ * Real.log (Real.log X))) ^ k) / (X : ℝ) =
        ((∑ n ∈ Icc 1 X, (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) ^ k) /
          (X : ℝ)) / (Real.sqrt (v₀ * Real.log (Real.log X))) ^ k := by
      simp_rw [div_pow, ← sum_div]
      ring
    rw [hrew]; ring
  -- Now prove the full r-th moment for f(n) = ∑_{p | n} c_p using K = 4 * r + 4!
  intro r
  let K : ℕ := 4 * r + 4
  let y : ℕ → ℕ := fun X => Nat.floor ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ)))
  let P : ℕ → Finset ℕ := fun X => (Icc 1 (y X)).filter Nat.Prime
  let σ : ℕ → ℝ := fun X => Real.sqrt (v₀ * Real.log (Real.log X))
  let A : ℕ → ℕ → ℝ := fun X n =>
    (∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ))) / σ X
  let B : ℕ → ℕ → ℝ := fun X n => (∑ p ∈ n.primeFactors, c p) / σ X - A X n
  have hK_pos : (0 : ℝ) < K := by positivity
  have hy_atTop : Tendsto y atTop atTop :=
    hfloor_atTop.comp ((tendsto_rpow_atTop (by positivity)).comp tendsto_natCast_atTop_atTop)
  -- Uniform bound on |f(n) - (f_y(n) - μ_y)| ≤ K + Cμ
  have hB_bound : ∀ᶠ X : ℕ in atTop, ∀ n ∈ Icc 1 X, |B X n| ≤ ((K : ℝ) + Cμ) / σ X := by
    filter_upwards [hy_atTop.eventually (eventually_ge_atTop 3),
      hll_atTop.eventually (eventually_gt_atTop 0)] with X hy3 hpos
    intro n hn
    have hn1 : 1 ≤ n := (mem_Icc.mp hn).1
    have hnX : n ≤ X := (mem_Icc.mp hn).2
    have hσ_pos : 0 < σ X := Real.sqrt_pos.mpr (mul_pos hv₀ hpos)
    have hsub : (P X).filter (fun p => p ∣ n) ⊆ n.primeFactors := by
      intro p hp
      simp only [mem_filter, P, mem_Icc, Nat.mem_primeFactors] at hp ⊢
      exact ⟨hp.1.2, hp.2, by omega⟩
    have hlarge_card : (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤ K := by
      by_contra hgt
      push Not at hgt
      have hK1 : K + 1 ≤ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card := hgt
      have hprod_ge : ((y X + 1 : ℕ) : ℝ) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤ (n : ℝ) := by
        have hnat_ge : (y X + 1) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card ≤
            ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p := by
          calc (y X + 1) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card
              = ∏ _p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), (y X + 1) := by simp
            _ ≤ ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p := by
                refine Finset.prod_le_prod' fun p hp => ?_
                obtain ⟨hp_pf, hp_not⟩ := mem_sdiff.mp hp
                obtain ⟨hp_pr, hp_dvd, _⟩ := Nat.mem_primeFactors.mp hp_pf
                by_contra hle; push Not at hle
                exact hp_not (mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.one_le, by omega⟩, hp_pr⟩, hp_dvd⟩)
        have hdvd_n : (∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p) ∣ n := by
          have hsub_pf : n.primeFactors \ ((P X).filter fun p => p ∣ n) ⊆ n.primeFactors := sdiff_subset
          exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub_pf)
            (Nat.prod_primeFactors_dvd n)
        have hle_n : ∏ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), p ≤ n :=
          Nat.le_of_dvd (by omega) hdvd_n
        exact_mod_cast le_trans hnat_ge hle_n
      have hy1_gt : (X : ℝ) ^ ((1 : ℝ) / (K : ℝ)) < (y X + 1 : ℕ) := by
        push_cast; exact Nat.lt_floor_add_one _
      have hX_lt : (X : ℝ) < ((y X + 1 : ℕ) : ℝ) ^ K := by
        have h1 : ((X : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K < ((y X + 1 : ℕ) : ℝ) ^ K :=
          pow_lt_pow_left₀ hy1_gt (by positivity) (by omega)
        rw [← Real.rpow_natCast ((X : ℝ) ^ _), ← Real.rpow_mul (by positivity)] at h1
        have heq : (1 : ℝ) / (K : ℝ) * (K : ℝ) = 1 := one_div_mul_cancel hK_pos.ne'
        rw [heq, Real.rpow_one] at h1
        exact h1
      have hpow_mono : ((y X + 1 : ℕ) : ℝ) ^ K ≤
          ((y X + 1 : ℕ) : ℝ) ^ (n.primeFactors \ ((P X).filter fun p => p ∣ n)).card :=
        pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ y X + 1)) (by omega)
      have hnX_R : (n : ℝ) ≤ X := by exact_mod_cast hnX
      linarith
    have hsplit_f : (∑ p ∈ n.primeFactors, c p) -
        ∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
        (∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) +
        ∑ p ∈ P X, c p / (p : ℝ) := by
      have h1 : ∑ p ∈ P X, c p * ((if p ∣ n then (1 : ℝ) else 0) - 1 / (p : ℝ)) =
          (∑ p ∈ (P X).filter fun p => p ∣ n, c p) - ∑ p ∈ P X, c p / (p : ℝ) := by
        simp_rw [mul_sub, sum_sub_distrib]
        congr 1
        · rw [Finset.sum_filter (s := P X)]; exact sum_congr rfl fun p _ => by split_ifs <;> simp
        · exact sum_congr rfl fun p _ => by ring
      rw [h1, ← Finset.sum_sdiff hsub]; ring
    have hB_eq : B X n = ((∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) +
        ∑ p ∈ P X, c p / (p : ℝ)) / σ X := by
      dsimp [B, A]; rw [← sub_div, hsplit_f]
    rw [hB_eq, abs_div, abs_of_pos hσ_pos]
    refine div_le_div_of_nonneg_right ?_ hσ_pos.le
    calc |(∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p) + ∑ p ∈ P X, c p / (p : ℝ)|
        ≤ |∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p| + |∑ p ∈ P X, c p / (p : ℝ)| :=
          abs_add_le _ _
      _ ≤ (K : ℝ) + Cμ := by
          refine add_le_add ?_ (hmean (y X) hy3)
          calc |∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), c p|
              ≤ ∑ p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), |c p| := abs_sum_le_sum_abs _ _
            _ ≤ ∑ _p ∈ n.primeFactors \ ((P X).filter fun p => p ∣ n), (1 : ℝ) :=
                sum_le_sum fun p _ => hc_bound p
            _ = ((n.primeFactors \ ((P X).filter fun p => p ∣ n)).card : ℝ) := by simp
            _ ≤ K := by exact_mod_cast hlarge_card
  -- Expand (A + B)^r - A^r = ∑_{j < r} C(r, j) A^j B^(r - j) and show each term → 0!
  have hAr : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (A X n) ^ r) / (X : ℝ))
      atTop (𝓝 (gaussianMoment r)) := htrunc_mom K r (by omega)
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, ((A X n + B X n) ^ r - (A X n) ^ r)) / (X : ℝ)) atTop (𝓝 0) := by
    have hterm_zero : ∀ j ∈ range r, Tendsto (fun X : ℕ =>
        ((r.choose j : ℕ) : ℝ) * ((∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)) / (X : ℝ)))
        atTop (𝓝 0) := by
      intro j hj
      have hjr : j < r := mem_range.mp hj
      have hA2j : Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ))
          atTop (𝓝 (gaussianMoment (2 * j))) := htrunc_mom K (2 * j) (by omega)
      have hBpow : Tendsto (fun X : ℕ => (((K : ℝ) + Cμ) / σ X) ^ (r - j)) atTop (𝓝 0) := by
        have h1 : Tendsto (fun X : ℕ => ((K : ℝ) + Cμ) / σ X) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp (hll_atTop.const_mul_atTop hv₀))
        simpa [zero_pow (by omega : r - j ≠ 0)] using h1.pow (r - j)
      have hprod_zero : Tendsto (fun X : ℕ =>
          ((r.choose j : ℕ) : ℝ) * ((((K : ℝ) + Cμ) / σ X) ^ (r - j) *
            (1 + (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ)))) atTop (𝓝 0) := by
        simpa using (hBpow.mul (tendsto_const_nhds.add hA2j)).const_mul ((r.choose j : ℕ) : ℝ)
      rw [tendsto_zero_iff_norm_tendsto_zero]
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hprod_zero
      filter_upwards [hB_bound, eventually_ge_atTop 1,
        hll_atTop.eventually (eventually_gt_atTop 0)] with X hB hX1 hpos
      have hXpos : (0 : ℝ) < X := by positivity
      have hσ_pos : 0 < σ X := Real.sqrt_pos.mpr (mul_pos hv₀ hpos)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_div, abs_of_pos hXpos]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
      calc |∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)| / (X : ℝ)
          ≤ (∑ n ∈ Icc 1 X, |(A X n) ^ j * (B X n) ^ (r - j)|) / (X : ℝ) :=
            div_le_div_of_nonneg_right (abs_sum_le_sum_abs _ _) hXpos.le
        _ ≤ (∑ n ∈ Icc 1 X, (1 + (A X n) ^ (2 * j)) * (((K : ℝ) + Cμ) / σ X) ^ (r - j)) / (X : ℝ) := by
            refine div_le_div_of_nonneg_right (sum_le_sum fun n hn => ?_) hXpos.le
            rw [abs_mul, abs_pow, abs_pow]
            have hAj : |A X n| ^ j ≤ 1 + (A X n) ^ (2 * j) := by
              have hsq : |A X n| ^ (2 * j) = (A X n) ^ (2 * j) := by
                rw [pow_mul, sq_abs, ← pow_mul]
              by_cases h1 : |A X n| ≤ 1
              · have := pow_le_one₀ (abs_nonneg _) h1 (n := j)
                have hnn : 0 ≤ (A X n) ^ (2 * j) := by rw [← hsq]; positivity
                linarith
              · push Not at h1
                have := pow_le_pow_right₀ h1.le (by omega : j ≤ 2 * j)
                rw [hsq] at this; linarith
            have hBj : |B X n| ^ (r - j) ≤ (((K : ℝ) + Cμ) / σ X) ^ (r - j) :=
              pow_le_pow_left₀ (abs_nonneg _) (hB n hn) (r - j)
            exact mul_le_mul hAj hBj (by positivity) (by
              have : 0 ≤ (A X n) ^ (2 * j) := by rw [pow_mul]; positivity
              linarith)
        _ = (((K : ℝ) + Cμ) / σ X) ^ (r - j) * (1 + (∑ n ∈ Icc 1 X, (A X n) ^ (2 * j)) / (X : ℝ)) := by
            rw [← sum_mul, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel,
              nsmul_eq_mul, mul_one, mul_comm, mul_div_assoc]
            congr 1
            rw [add_div, div_self hXpos.ne']
    have hsum_zero : Tendsto (fun X : ℕ =>
        ∑ j ∈ range r, ((r.choose j : ℕ) : ℝ) *
          ((∑ n ∈ Icc 1 X, (A X n) ^ j * (B X n) ^ (r - j)) / (X : ℝ)))
        atTop (𝓝 0) := by
      simpa using tendsto_finsetSum (range r) hterm_zero
    refine hsum_zero.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with X _
    have hbin : ∀ n : ℕ, (A X n + B X n) ^ r - (A X n) ^ r =
        ∑ j ∈ range r, ((r.choose j : ℕ) : ℝ) * ((A X n) ^ j * (B X n) ^ (r - j)) := by
      intro n
      rw [add_pow, sum_range_succ, Nat.choose_self, Nat.sub_self, pow_zero, mul_one,
        Nat.cast_one, mul_one, add_sub_cancel_right]
      refine sum_congr rfl fun j _ => by ring
    simp_rw [hbin]
    rw [sum_comm, sum_div]
    refine sum_congr rfl fun j _ => by rw [← mul_sum, mul_div_assoc]
  have hfinal := hAr.add hdiff_zero
  rw [add_zero] at hfinal
  refine hfinal.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with X _
  have hAB : ∀ n : ℕ, (∑ p ∈ n.primeFactors, c p) / Real.sqrt (v₀ * Real.log (Real.log X)) =
      A X n + B X n := fun n => by dsimp [B, σ]; ring
  simp_rw [hAB]
  rw [← add_div, ← sum_add_distrib]
  congr 1
  exact sum_congr rfl fun n _ => by ring

/-! ### Part 2.3: Clauses 1 and 2 of MO216198 -/

/-- Auxiliary density bound from Turán–Kubilius: for any `δ > 0`,
`density X {n | |primeCount n / log(log X) - 1| > δ} → 0`. -/
lemma tendsto_density_primeCount_ratio_bad (δ : ℝ) (hδ : 0 < δ) :
    Tendsto (fun X : ℕ =>
      density X fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|)
      atTop (𝓝 0) := by
  obtain ⟨C, hC, htk⟩ := turan_kubilius_primeCount
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlim : Tendsto (fun X : ℕ =>
      (2 * Real.log (Real.log X) + C) / (δ * Real.log (Real.log X)) ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun X : ℕ => (2 / (δ ^ 2)) / Real.log (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hll_atTop
    have h2 : Tendsto (fun X : ℕ => (C / (δ ^ 2)) / (Real.log (Real.log X)) ^ 2) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop ((tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp hll_atTop)
    have h3 := h1.add h2
    rw [add_zero] at h3
    refine h3.congr' ?_
    filter_upwards [hll_atTop.eventually (eventually_gt_atTop 0)] with X hpos
    field_simp [hδ.ne', hpos.ne']
  refine squeeze_zero' (Eventually.of_forall fun X => by unfold density; positivity) ?_ hlim
  filter_upwards [eventually_ge_atTop 16, hll_atTop.eventually (eventually_gt_atTop 0)] with X hX16 hpos
  have hXpos : (0 : ℝ) < X := by positivity
  let Bad := (Icc 1 X).filter fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
  have hmarkov : (Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2 ≤
      ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 := by
    calc (Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2
        = ∑ _n ∈ Bad, (δ * Real.log (Real.log X)) ^ 2 := by simp
      _ ≤ ∑ n ∈ Bad, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 := by
          refine sum_le_sum fun n hn => ?_
          have hgt : δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1| := (mem_filter.mp hn).2
          have habs : δ * Real.log (Real.log X) < |(primeCount n : ℝ) - Real.log (Real.log X)| := by
            have hrew : |(primeCount n : ℝ) / Real.log (Real.log X) - 1| =
                |(primeCount n : ℝ) - Real.log (Real.log X)| / Real.log (Real.log X) := by
              have h1 : |(primeCount n : ℝ) - Real.log (Real.log X)| / Real.log (Real.log X) =
                  |((primeCount n : ℝ) - Real.log (Real.log X)) / Real.log (Real.log X)| := by
                rw [abs_div, abs_of_pos hpos]
              rw [h1, sub_div, div_self hpos.ne']
            rw [hrew, lt_div_iff₀ hpos] at hgt
            exact hgt
          have hnn1 : 0 ≤ |(primeCount n : ℝ) - Real.log (Real.log X)| := abs_nonneg _
          have hpos2 : 0 < δ * Real.log (Real.log X) := mul_pos hδ hpos
          rw [← sq_abs ((primeCount n : ℝ) - Real.log (Real.log X))]
          exact sq_le_sq' (by linarith) habs.le
      _ ≤ ∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => sq_nonneg _
  unfold density
  rw [le_div_iff₀ (pow_pos (mul_pos hδ hpos) 2)]
  calc ((Bad.card : ℝ) / (X : ℝ)) * (δ * Real.log (Real.log X)) ^ 2
      = ((Bad.card : ℝ) * (δ * Real.log (Real.log X)) ^ 2) / (X : ℝ) := by ring
    _ ≤ (∑ n ∈ Icc 1 X, ((primeCount n : ℝ) - Real.log (Real.log X)) ^ 2) / (X : ℝ) :=
        div_le_div_of_nonneg_right hmarkov hXpos.le
    _ ≤ 2 * Real.log (Real.log X) + C := htk X hX16

/-- Standardized Erdős–Kac CLT for `classCount n k t - p₀ * primeCount n`. -/
lemma tendsto_density_classCount_sub_mul_primeCount (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2 ^ (k - 1)) :
    let p₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
    let v₀ : ℝ := p₀ * (1 - p₀)
    ∀ u : ℝ, Tendsto (fun X : ℕ =>
      density X fun n =>
        ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) /
          Real.sqrt (v₀ * Real.log (Real.log X)) ≤ u)
      atTop (𝓝 (gaussianCDF u)) := by
  intro p₀ v₀ u
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le : p₀ ≤ 1 / 2 := by
    dsimp [p₀]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hv₀_pos : 0 < v₀ := mul_pos hp₀_pos (by linarith)
  let c : ℕ → ℝ := fun p => (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) else 0) - p₀
  have hc_bound : ∀ p : ℕ, |c p| ≤ 1 := by
    intro p; dsimp [c]; split_ifs <;> rw [abs_le] <;> constructor <;> linarith
  have hf_eq : ∀ n : ℕ, ∑ p ∈ n.primeFactors, c p = (classCount n k t : ℝ) - p₀ * (primeCount n : ℝ) := by
    intro n
    dsimp [c, classCount, primeCount]
    rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, mul_comm (n.primeFactors.card : ℝ) p₀]
  obtain ⟨Call, hCall, hmall⟩ := mertens_second_all
  obtain ⟨Ccls, hCcls, hmcls⟩ := mertens_second_mod_pow_two k t (by omega) ht
  have hmean : ∃ Cμ : ℝ, 0 ≤ Cμ ∧ ∀ y : ℕ, 3 ≤ y →
      |∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ)| ≤ Cμ := by
    refine ⟨Ccls + p₀ * Call, by positivity, fun y hy => ?_⟩
    have hsplit : ∑ p ∈ (Icc 1 y).filter Nat.Prime, c p / (p : ℝ) =
        (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
        p₀ * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
      have h1 : ∀ p ∈ (Icc 1 y).filter Nat.Prime,
          c p / (p : ℝ) = (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) / (p : ℝ) else 0) -
            p₀ * ((1 : ℝ) / (p : ℝ)) := by
        intro p _; dsimp [c]; split_ifs <;> ring
      rw [sum_congr rfl h1, sum_sub_distrib, ← sum_filter, ← mul_sum]
      congr 1; refine sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_assoc]
    rw [hsplit]
    have hrew : (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
          p₀ * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) =
        ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
          p₀ * Real.log (Real.log y)) -
        p₀ * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) := by ring
    rw [hrew]
    calc _ ≤ |(∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
              p₀ * Real.log (Real.log y)| +
            |p₀ * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))| :=
          abs_sub _ _
      _ ≤ Ccls + p₀ * Call := by
          rw [abs_mul, abs_of_pos hp₀_pos]
          exact add_le_add (hmcls y hy) (mul_le_mul_of_nonneg_left (hmall y hy) hp₀_pos.le)
  have hvar : ∃ Cv : ℝ, 0 ≤ Cv ∧ ∀ y : ℕ, 3 ≤ y →
      |(∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ)) - v₀ * Real.log (Real.log y)| ≤ Cv := by
    refine ⟨|1 - 2 * p₀| * Ccls + p₀ ^ 2 * Call, by positivity, fun y hy => ?_⟩
    have hsplit : ∑ p ∈ (Icc 1 y).filter Nat.Prime, (c p) ^ 2 / (p : ℝ) =
        (1 - 2 * p₀) *
          (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) +
        p₀ ^ 2 * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) := by
      have h1 : ∀ p ∈ (Icc 1 y).filter Nat.Prime,
          (c p) ^ 2 / (p : ℝ) =
            (1 - 2 * p₀) * (if p % (2 ^ k) = 2 * t + 1 then (1 : ℝ) / (p : ℝ) else 0) +
            p₀ ^ 2 * ((1 : ℝ) / (p : ℝ)) := by
        intro p _; dsimp [c]; split_ifs <;> ring
      rw [sum_congr rfl h1, sum_add_distrib, ← mul_sum, ← mul_sum, ← sum_filter]
      congr 2; refine sum_congr ?_ fun _ _ => rfl
      ext p; simp [and_assoc]
    rw [hsplit]
    have hrew : ((1 - 2 * p₀) *
            (∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) +
          p₀ ^ 2 * (∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ))) - v₀ * Real.log (Real.log y) =
        (1 - 2 * p₀) *
          ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
            p₀ * Real.log (Real.log y)) +
        p₀ ^ 2 * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y)) := by
      dsimp [v₀]; ring
    rw [hrew]
    calc _ ≤ |(1 - 2 * p₀) *
              ((∑ p ∈ (Icc 1 y).filter (fun p => p.Prime ∧ p % (2 ^ k) = 2 * t + 1), (1 : ℝ) / (p : ℝ)) -
                p₀ * Real.log (Real.log y))| +
            |p₀ ^ 2 * ((∑ p ∈ (Icc 1 y).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) - Real.log (Real.log y))| :=
          abs_add_le _ _
      _ ≤ |1 - 2 * p₀| * Ccls + p₀ ^ 2 * Call := by
          rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg p₀)]
          exact add_le_add (mul_le_mul_of_nonneg_left (hmcls y hy) (abs_nonneg _))
            (mul_le_mul_of_nonneg_left (hmall y hy) (sq_nonneg p₀))
  have hmom := tendsto_moments_additive c v₀ hv₀_pos hc_bound hmean hvar
  simp_rw [hf_eq] at hmom
  exact tendsto_density_of_tendsto_moments
    (fun X n => ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) /
      Real.sqrt (v₀ * Real.log (Real.log X))) hmom u

/-- Helper: monotonic sandwich inequality on `density X`. -/
lemma density_le_add_of_imp (X : ℕ) (P Q E : ℕ → Prop)
    (h : ∀ n ∈ Icc 1 X, P n → Q n ∨ E n) :
    density X P ≤ density X Q + density X E := by
  classical
  unfold density
  rw [← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg X)
  have hsub : (Icc 1 X).filter P ⊆ (Icc 1 X).filter Q ∪ (Icc 1 X).filter E := by
    intro n hn
    obtain ⟨hnI, hP⟩ := mem_filter.mp hn
    rcases h n hnI hP with hQ | hE
    · exact mem_union_left _ (mem_filter.mpr ⟨hnI, hQ⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hnI, hE⟩)
  have hcard : ((Icc 1 X).filter P).card ≤ ((Icc 1 X).filter Q).card + ((Icc 1 X).filter E).card :=
    le_trans (card_le_card hsub) (card_union_le _ _)
  exact_mod_cast hcard

/-- **Clause 1 of MO216198**: Gaussian transition for a cutoff `r(ω(n))`. -/
theorem clause1 (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2 ^ (k - 1))
    (r : ℕ → ℕ) (u : ℝ)
    (hr : Tendsto (fun m : ℕ =>
      ((r m : ℝ) - ((1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)) /
        Real.sqrt (((1 : ℝ) / (2 : ℝ) ^ (k - 1)) *
          (1 - (1 : ℝ) / (2 : ℝ) ^ (k - 1)) * (m : ℝ)))
      atTop (𝓝 u)) :
    Tendsto (fun X : ℕ =>
      density X fun n => classCount n k t ≤ r (primeCount n))
      atTop (𝓝 (gaussianCDF u)) := by
  let p₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
  let v₀ : ℝ := p₀ * (1 - p₀)
  have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
  have hp₀_le : p₀ ≤ 1 / 2 := by
    dsimp [p₀]
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
      have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
    exact one_div_le_one_div_of_le (by norm_num) h2
  have hv₀_pos : 0 < v₀ := mul_pos hp₀_pos (by linarith)
  have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  let Z : ℕ → ℕ → ℝ := fun X n =>
    ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X))
  have hclt : ∀ v : ℝ, Tendsto (fun X : ℕ => density X fun n => Z X n ≤ v)
      atTop (𝓝 (gaussianCDF v)) :=
    tendsto_density_classCount_sub_mul_primeCount k t hk ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Choose η > 0 so gaussianCDF(u ± η) are within ε / 2 of gaussianCDF(u)
  obtain ⟨η, hη_pos, hη⟩ := Metric.continuous_iff.mp continuous_gaussianCDF u (ε / 2) (by positivity)
  -- Choose δ ∈ (0, 1/2) and M₀ ≥ 1 so |h_r(m) * √s - u| ≤ η/2 whenever m ≥ M₀ and |s - 1| ≤ δ
  have hprod_cont : Continuous (fun q : ℝ × ℝ => q.1 * Real.sqrt q.2) :=
    continuous_fst.mul (Real.continuous_sqrt.comp continuous_snd)
  obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := Metric.continuous_iff.mp hprod_cont (u, 1) (η / 2) (by positivity)
  let δ : ℝ := min (1 / 2) (δ₀ / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_lt1 : δ < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  obtain ⟨M₀, hM₀⟩ := (Metric.tendsto_atTop.mp hr) (δ₀ / 2) (by positivity)
  have hbad0 := tendsto_density_primeCount_ratio_bad δ hδ_pos
  have hlo := hclt (u - η / 2)
  have hhi := hclt (u + η / 2)
  have hcdf_lo : |gaussianCDF (u - η / 2) - gaussianCDF u| < ε / 2 := by
    have h := hη (u - η / 2) (by
      rw [Real.dist_eq, show (u - η / 2) - u = -(η / 2) by ring, abs_neg,
        abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at h
  have hcdf_hi : |gaussianCDF (u + η / 2) - gaussianCDF u| < ε / 2 := by
    have h := hη (u + η / 2) (by
      rw [Real.dist_eq, show (u + η / 2) - u = η / 2 by ring,
        abs_of_pos (by positivity)]; linarith)
    rwa [Real.dist_eq] at h
  have hlo_sub : Tendsto (fun X : ℕ =>
      density X (fun n => Z X n ≤ u - η / 2) -
      density X (fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|))
      atTop (𝓝 (gaussianCDF (u - η / 2))) := by
    simpa using hlo.sub hbad0
  have hhi_add : Tendsto (fun X : ℕ =>
      density X (fun n => Z X n ≤ u + η / 2) +
      density X (fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|))
      atTop (𝓝 (gaussianCDF (u + η / 2))) := by
    simpa using hhi.add hbad0
  have hev_lo := hlo_sub.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hev_hi := hhi_add.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
  have hev_ll := hll_atTop.eventually (eventually_ge_atTop (max 2 (((max 1 M₀ : ℕ) : ℝ) / (1 - δ))))
  have hev_all : ∀ᶠ X : ℕ in atTop,
      dist (density X fun n => classCount n k t ≤ r (primeCount n)) (gaussianCDF u) < ε := by
    filter_upwards [hev_lo, hev_hi, hev_ll] with X hXlo hXhi hXll
    have hL_pos : 0 < Real.log (Real.log X) := lt_of_lt_of_le (by norm_num) (le_trans (le_max_left _ _) hXll)
    have hL_big : ((max 1 M₀ : ℕ) : ℝ) ≤ (1 - δ) * Real.log (Real.log X) := by
      have h := le_trans (le_max_right _ _) hXll
      have h1 := (div_le_iff₀ (by linarith : 0 < 1 - δ)).mp h
      linarith
    have hσ_pos : 0 < Real.sqrt (v₀ * Real.log (Real.log X)) := Real.sqrt_pos.mpr (mul_pos hv₀_pos hL_pos)
    let Bad : ℕ → Prop := fun n => δ < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
    -- On ¬Bad n: Z X n ≤ u - η/2 ⇒ classCount ≤ r(primeCount) ⇒ Z X n ≤ u + η/2!
    have hgood : ∀ n ∈ Icc 1 X, ¬ Bad n →
        |(r (primeCount n) - p₀ * (primeCount n : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X)) - u| < η / 2 := by
      intro n _ hnb
      dsimp only [Bad] at hnb
      push Not at hnb
      set m := primeCount n
      have hm_ge : ((max 1 M₀ : ℕ) : ℝ) ≤ (m : ℝ) := by
        have h1 := (abs_le.mp hnb).1
        have h2 : (1 - δ) * Real.log (Real.log X) ≤ (m : ℝ) := by
          have := (le_div_iff₀ hL_pos).mp (by linarith : 1 - δ ≤ (m : ℝ) / Real.log (Real.log X))
          linarith
        linarith
      have hm_M0 : M₀ ≤ m := by
        have : (M₀ : ℝ) ≤ (m : ℝ) := le_trans (by exact_mod_cast le_max_right 1 M₀) hm_ge
        exact_mod_cast this
      have hm_pos : (0 : ℝ) < m := by
        have h1le : (1 : ℝ) ≤ ((max 1 M₀ : ℕ) : ℝ) := by exact_mod_cast le_max_left 1 M₀
        linarith
      have hratio_eq : ((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X)) =
          (((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * (m : ℝ))) *
            Real.sqrt ((m : ℝ) / Real.log (Real.log X)) := by
        have hsq1 : Real.sqrt (v₀ * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hv₀_pos hm_pos)).ne'
        rw [Real.sqrt_div hm_pos.le, Real.sqrt_mul hv₀_pos.le, Real.sqrt_mul hv₀_pos.le]
        have hsqv : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀_pos).ne'
        have hsqm : Real.sqrt (m : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
        have hsqL : Real.sqrt (Real.log (Real.log X)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
        field_simp
      rw [hratio_eq]
      have hdist_pair : dist ((((r m : ℝ) - p₀ * (m : ℝ)) / Real.sqrt (v₀ * (m : ℝ))),
          ((m : ℝ) / Real.log (Real.log X))) (u, 1) < δ₀ := by
        rw [Prod.dist_eq, max_lt_iff]
        constructor
        · exact lt_trans (hM₀ m hm_M0) (by linarith)
        · rw [Real.dist_eq]
          exact lt_of_le_of_lt hnb (lt_of_le_of_lt (min_le_right _ _) (by linarith))
      have hclose := hδ₀ _ hdist_pair
      simpa [Real.dist_eq] using hclose
    have hupper_dens : density X (fun n => classCount n k t ≤ r (primeCount n)) ≤
        density X (fun n => Z X n ≤ u + η / 2) + density X Bad := by
      refine density_le_add_of_imp X _ _ Bad fun n hn hle => ?_
      by_cases hb : Bad n
      · exact Or.inr hb
      · left
        have hg := (abs_lt.mp (hgood n hn hb)).2
        have hleR : (classCount n k t : ℝ) ≤ (r (primeCount n) : ℝ) := by exact_mod_cast hle
        have hZle : Z X n ≤ ((r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ)) /
            Real.sqrt (v₀ * Real.log (Real.log X)) :=
          div_le_div_of_nonneg_right (by linarith) hσ_pos.le
        linarith
    have hlower_dens : density X (fun n => Z X n ≤ u - η / 2) ≤
        density X (fun n => classCount n k t ≤ r (primeCount n)) + density X Bad := by
      refine density_le_add_of_imp X _ _ Bad fun n hn hZ => ?_
      by_cases hb : Bad n
      · exact Or.inr hb
      · left
        have hg := (abs_lt.mp (hgood n hn hb)).1
        have hZle : Z X n ≤ ((r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ)) /
            Real.sqrt (v₀ * Real.log (Real.log X)) := by linarith
        have hdiff_le : (classCount n k t : ℝ) - p₀ * (primeCount n : ℝ) ≤
            (r (primeCount n) : ℝ) - p₀ * (primeCount n : ℝ) :=
          (div_le_div_iff_of_pos_right hσ_pos).mp hZle
        have hleR : (classCount n k t : ℝ) ≤ (r (primeCount n) : ℝ) := by linarith
        exact_mod_cast hleR
    rw [Real.dist_eq] at hXlo hXhi
    rw [Real.dist_eq, abs_lt]
    rw [abs_lt] at hXlo hXhi hcdf_lo hcdf_hi
    constructor <;> linarith
  exact eventually_atTop.mp hev_all

/-- **Clause 2 of MO216198**: Power cutoff `classCount n k t ≤ (primeCount n)^β`. -/
theorem clause2 (k t : ℕ) (hk : 2 ≤ k) (ht : t < 2 ^ (k - 1)) (β : ℝ) (hβ : 0 < β) :
    Tendsto (fun X : ℕ =>
      density X fun n => (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β)
      atTop (𝓝 (if β < 1 then 0 else 1)) := by
  split_ifs with hlt
  · -- Case 0 < β < 1: limit is 0
    let p₀ : ℝ := (1 : ℝ) / (2 : ℝ) ^ (k - 1)
    let v₀ : ℝ := p₀ * (1 - p₀)
    have hp₀_pos : 0 < p₀ := by dsimp [p₀]; positivity
    have hp₀_le : p₀ ≤ 1 / 2 := by
      dsimp [p₀]
      have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ (k - 1) := by
        have : 2 ^ 1 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
        simpa using (show ((2 : ℕ) : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) by exact_mod_cast this)
      exact one_div_le_one_div_of_le (by norm_num) h2
    have hv₀_pos : 0 < v₀ := mul_pos hp₀_pos (by linarith)
    have hll_atTop : Tendsto (fun X : ℕ => Real.log (Real.log (X : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    let Z : ℕ → ℕ → ℝ := fun X n =>
      ((classCount n k t : ℝ) - p₀ * (primeCount n : ℝ)) / Real.sqrt (v₀ * Real.log (Real.log X))
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.mp tendsto_gaussianCDF_neg_atTop) (ε / 2) (by positivity)
    have hcdf_small : gaussianCDF (-(M : ℝ)) < ε / 2 := by
      have h := hM M le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by
        rw [gaussianCDF_eq_toReal_gaussianReal]; exact ENNReal.toReal_nonneg)] at h
      exact h
    have hclt := tendsto_density_classCount_sub_mul_primeCount k t hk ht (-(M : ℝ))
    have hbad := tendsto_density_primeCount_ratio_bad (1 / 2) (by norm_num)
    have hsum_lim : Tendsto (fun X : ℕ =>
        density X (fun n => Z X n ≤ -(M : ℝ)) +
        density X (fun n => (1 / 2 : ℝ) < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|))
        atTop (𝓝 (gaussianCDF (-(M : ℝ)))) := by
      dsimp only [Z, p₀, v₀]
      simpa using hclt.add hbad
    have hev_sum := hsum_lim.eventually (Metric.ball_mem_nhds _ (by positivity : 0 < ε / 2))
    have hpow_neg : Tendsto (fun L : ℝ => (L / 2) ^ (β - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun L : ℝ => (L / 2) ^ (-(1 - β))) atTop (𝓝 0) :=
        (tendsto_rpow_neg_atTop (by linarith : 0 < 1 - β)).comp
          (Filter.Tendsto.atTop_div_const (by norm_num : (0 : ℝ) < 2) tendsto_id)
      exact h1.congr fun L => by congr 1; ring
    have hev_p1 : ∀ᶠ X : ℕ in atTop, (Real.log (Real.log X) / 2) ^ (β - 1) ≤ p₀ / 2 :=
      (hpow_neg.comp hll_atTop).eventually (eventually_le_nhds (by positivity : (0 : ℝ) < p₀ / 2))
    have hsqrt_atTop : Tendsto (fun X : ℕ => (p₀ / 4) * Real.sqrt (Real.log (Real.log X) / v₀))
        atTop atTop :=
      (Real.tendsto_sqrt_atTop.comp (Filter.Tendsto.atTop_div_const hv₀_pos hll_atTop)).const_mul_atTop
        (by positivity)
    have hev_p2 := hsqrt_atTop.eventually (eventually_ge_atTop (M : ℝ))
    have hev_Lpos := hll_atTop.eventually (eventually_gt_atTop 2)
    have hev_all : ∀ᶠ X : ℕ in atTop,
        dist (density X fun n => (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β) 0 < ε := by
      filter_upwards [hev_sum, hev_p1, hev_p2, hev_Lpos] with X hXs hp1 hp2 hLgt
      have hL_pos : 0 < Real.log (Real.log X) := by linarith
      have hσ_pos : 0 < Real.sqrt (v₀ * Real.log (Real.log X)) := Real.sqrt_pos.mpr (mul_pos hv₀_pos hL_pos)
      let Bad : ℕ → Prop := fun n => (1 / 2 : ℝ) < |(primeCount n : ℝ) / Real.log (Real.log X) - 1|
      have hle_dens : density X (fun n => (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β) ≤
          density X (fun n => Z X n ≤ -(M : ℝ)) + density X Bad := by
        refine density_le_add_of_imp X _ _ Bad fun n _ hcl => ?_
        by_cases hb : Bad n
        · exact Or.inr hb
        · left
          dsimp only [Bad] at hb
          push Not at hb
          set m := primeCount n
          have hm_ge : Real.log (Real.log X) / 2 ≤ (m : ℝ) := by
            have h1 := (abs_le.mp hb).1
            have := (le_div_iff₀ hL_pos).mp (by linarith : 1 / 2 ≤ (m : ℝ) / Real.log (Real.log X))
            linarith
          have hm_pos : (0 : ℝ) < m := lt_of_lt_of_le (by linarith) hm_ge
          have hpow_le : (m : ℝ) ^ (β - 1) ≤ p₀ / 2 := by
            have hanti : (m : ℝ) ^ (β - 1) ≤ (Real.log (Real.log X) / 2) ^ (β - 1) := by
              rw [show β - 1 = -(1 - β) by ring, Real.rpow_neg hm_pos.le,
                Real.rpow_neg (by linarith : 0 ≤ Real.log (Real.log X) / 2)]
              exact inv_anti₀ (Real.rpow_pos_of_pos (by linarith) _)
                (Real.rpow_le_rpow (by linarith) hm_ge (by linarith))
            exact le_trans hanti hp1
          have hm_beta : (m : ℝ) ^ β ≤ (p₀ / 2) * (m : ℝ) := by
            have heq : (m : ℝ) ^ β = (m : ℝ) ^ (β - 1) * (m : ℝ) := by
              rw [← Real.rpow_add_one hm_pos.ne', sub_add_cancel]
            rw [heq]
            exact mul_le_mul_of_nonneg_right hpow_le hm_pos.le
          have hnum_le : (classCount n k t : ℝ) - p₀ * (m : ℝ) ≤ -(p₀ / 4) * Real.log (Real.log X) := by
            nlinarith
          have hratio : (-(p₀ / 4) * Real.log (Real.log X)) / Real.sqrt (v₀ * Real.log (Real.log X)) =
              -((p₀ / 4) * Real.sqrt (Real.log (Real.log X) / v₀)) := by
            rw [Real.sqrt_mul hv₀_pos.le, Real.sqrt_div hL_pos.le]
            have hsqL : Real.sqrt (Real.log (Real.log X)) * Real.sqrt (Real.log (Real.log X)) =
                Real.log (Real.log X) := Real.mul_self_sqrt hL_pos.le
            have hsqv_ne : Real.sqrt v₀ ≠ 0 := (Real.sqrt_pos.mpr hv₀_pos).ne'
            have hsqL_ne : Real.sqrt (Real.log (Real.log X)) ≠ 0 := (Real.sqrt_pos.mpr hL_pos).ne'
            field_simp; nlinarith
          calc Z X n ≤ (-(p₀ / 4) * Real.log (Real.log X)) / Real.sqrt (v₀ * Real.log (Real.log X)) :=
                div_le_div_of_nonneg_right hnum_le hσ_pos.le
            _ = -((p₀ / 4) * Real.sqrt (Real.log (Real.log X) / v₀)) := hratio
            _ ≤ -(M : ℝ) := by linarith
      rw [Real.dist_eq] at hXs
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by unfold density; positivity)]
      linarith [(abs_lt.mp hXs).2]
    exact eventually_atTop.mp hev_all
  · -- Case β ≥ 1: identically 1 for all X ≥ 1!
    push Not at hlt
    have hev : (fun X : ℕ => density X fun n => (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β) =ᶠ[atTop]
        fun _ => (1 : ℝ) := by
      filter_upwards [eventually_ge_atTop 1] with X hX
      unfold density
      have hall : ∀ n ∈ Icc 1 X, (classCount n k t : ℝ) ≤ (primeCount n : ℝ) ^ β := by
        intro n _
        have hle_nat : classCount n k t ≤ primeCount n := card_le_card (filter_subset _ _)
        by_cases hm0 : primeCount n = 0
        · have hc0 : classCount n k t = 0 := by omega
          rw [hc0, hm0, Nat.cast_zero, Real.zero_rpow hβ.ne']
        · have hm1 : (1 : ℝ) ≤ (primeCount n : ℝ) := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hm0)
          calc (classCount n k t : ℝ) ≤ (primeCount n : ℝ) := by exact_mod_cast hle_nat
            _ = (primeCount n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
            _ ≤ (primeCount n : ℝ) ^ β := Real.rpow_le_rpow_of_exponent_le hm1 hlt
      rw [filter_true_of_mem hall, Nat.card_Icc, Nat.add_sub_cancel, div_self (by positivity)]
    exact tendsto_const_nhds.congr' hev.symm

end ErdosKac

section NewmanPNT

open Filter MeasureTheory Finset Complex
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real ComplexOrder


/-! ### Part 3.1: Rectangle Contour Integrals and Cauchy Formula for `F(z) / z` -/

/-- Counterclockwise boundary integral of `f : ℂ → ℂ` around `[a, b] × [c, d]`. -/
noncomputable def rectIntegral (f : ℂ → ℂ) (a b c d : ℝ) : ℂ :=
  (∫ x : ℝ in a..b, f ((x : ℂ) + (c : ℂ) * I)) -
  (∫ x : ℝ in a..b, f ((x : ℂ) + (d : ℂ) * I)) +
  I * (∫ y : ℝ in c..d, f ((b : ℂ) + (y : ℂ) * I)) -
  I * (∫ y : ℝ in c..d, f ((a : ℂ) + (y : ℂ) * I))

/-- Elementary real integral `∫ t in u..v, c / (t^2 + c^2) = arctan(v / c) - arctan(u / c)` for `c > 0`. -/
lemma integral_div_sq_add_sq {c : ℝ} (hc : 0 < c) (u v : ℝ) :
    ∫ t : ℝ in u..v, c / (t ^ 2 + c ^ 2) = Real.arctan (v / c) - Real.arctan (u / c) := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.arctan (x / c)) (c / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x / c) (1 / c) t := by
      simpa using (hasDerivAt_id t).div_const c
    have h2 := h1.arctan
    refine h2.congr_deriv ?_
    have hc0 : c ≠ 0 := hc.ne'
    have hpos : (t / c) ^ 2 + 1 ≠ 0 := by positivity
    have hpos2 : t ^ 2 + c ^ 2 ≠ 0 := by positivity
    field_simp
    ring
  have hcont : Continuous (fun t : ℝ => c / (t ^ 2 + c ^ 2)) :=
    continuous_const.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable u v)

/-- Odd integral `∫ t in (-R)..R, t / (t^2 + c^2) = 0`. -/
lemma integral_odd_div_sq_add_sq {c : ℝ} (hc : 0 < c) (R : ℝ) :
    ∫ t : ℝ in (-R)..R, t / (t ^ 2 + c ^ 2) = 0 := by
  have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.log (x ^ 2 + c ^ 2) / 2)
      (t / (t ^ 2 + c ^ 2)) t := by
    intro t
    have h1 : HasDerivAt (fun x : ℝ => x ^ 2 + c ^ 2) (2 * t) t := by
      have hadd := (hasDerivAt_pow 2 t).add (hasDerivAt_const t (c ^ 2))
      refine hadd.congr_deriv ?_; ring
    have h2 := (h1.log (by positivity)).div_const 2
    refine h2.congr_deriv ?_
    ring
  have hcont : Continuous (fun t : ℝ => t / (t ^ 2 + c ^ 2)) :=
    continuous_id.div ((continuous_pow 2).add continuous_const) (fun t => by positivity)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
    (hcont.intervalIntegrable (-R) R)]
  simp

/-- Exact boundary integral of `z⁻¹` around `[a, b] × [-R, R]` containing `0` equals `2πi`. -/
lemma rectIntegral_inv {a b R : ℝ} (ha : a < 0) (hb : 0 < b) (hR : 0 < R) :
    rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R = 2 * (Real.pi : ℂ) * I := by
  unfold rectIntegral
  -- Top minus bottom: ∫ x in a..b, (1/(x - iR) - 1/(x + iR)) dx = 2i ∫ x in a..b, R / (x^2 + R^2) dx
  have hcont_bot : Continuous (fun x : ℝ => ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hcont_top : Continuous (fun x : ℝ => ((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    refine Continuous.inv₀ (Complex.continuous_ofReal.add continuous_const) fun x => ?_
    intro h0
    have him := congr_arg Complex.im h0
    simp at him; linarith
  have hhoriz : (∫ x : ℝ in a..b, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) -
      (∫ x : ℝ in a..b, ((x : ℂ) + (R : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) := by
    rw [← intervalIntegral.integral_sub (hcont_bot.intervalIntegrable a b)
      (hcont_top.intervalIntegrable a b)]
    have hpt : ∀ x : ℝ, ((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹ - ((x : ℂ) + (R : ℂ) * I)⁻¹ =
        (2 * I) * (((R / (x ^ 2 + R ^ 2) : ℝ) : ℂ)) := by
      intro x
      have h1 : (x : ℂ) - (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h2 : (x : ℂ) + (R : ℂ) * I ≠ 0 := by
        intro h; have := congr_arg Complex.im h; simp at this; linarith
      have h3 : (x : ℂ) ^ 2 + (R : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < x ^ 2 + R ^ 2).ne'
      push_cast
      rw [neg_mul, ← sub_eq_add_neg]
      field_simp [h1, h2, h3]
      ring_nf
      rw [show I ^ 3 = -I by rw [pow_succ, Complex.I_sq]; ring]
      ring
    simp_rw [hpt, intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hR a b]
  -- Right vertical side: I * ∫ y in (-R)..R, 1/(b + i y) dy = 2i * arctan(R / b)
  have hright : I * (∫ y : ℝ in (-R)..R, ((b : ℂ) + (y : ℂ) * I)⁻¹) =
      2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) := by
    have hpt : ∀ y : ℝ, ((b : ℂ) + (y : ℂ) * I)⁻¹ =
        (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : ((y : ℂ) ^ 2 + (b : ℂ) ^ 2) ≠ 0 := by
        exact_mod_cast (by positivity : (0 : ℝ) < y ^ 2 + b ^ 2).ne'
      push_cast
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => (((b / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => by positivity))
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + b ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const) (fun y => by positivity)))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_ofReal,
      intervalIntegral.integral_ofReal, integral_div_sq_add_sq hb (-R) R,
      integral_odd_div_sq_add_sq hb R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  -- Left vertical side: -I * ∫ y in (-R)..R, 1/(a + i y) dy = 2i * arctan(R / (-a))
  have hleft : -(I * (∫ y : ℝ in (-R)..R, ((a : ℂ) + (y : ℂ) * I)⁻¹)) =
      2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ) := by
    have hna : 0 < -a := neg_pos.mpr ha
    have hpt : ∀ y : ℝ, ((a : ℂ) + (y : ℂ) * I)⁻¹ =
        -((( (-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) - I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ)) := by
      intro y
      have h1 : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
        intro h; have := congr_arg Complex.re h; simp at this; linarith
      have h2 : (a : ℂ) ^ 2 + (y : ℂ) ^ 2 ≠ 0 := by
        exact_mod_cast (by nlinarith : (0 : ℝ) < a ^ 2 + y ^ 2).ne'
      push_cast
      rw [neg_sq, add_comm ((y : ℂ) ^ 2)]
      field_simp [h1, h2]
      ring_nf
      rw [Complex.I_sq]
      ring
    have hc1 : Continuous (fun y : ℝ => -((((-a) / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      (Complex.continuous_ofReal.comp (continuous_const.div ((continuous_pow 2).add continuous_const)
        (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne'))).neg
    have hc2 : Continuous (fun y : ℝ => I * (((y / (y ^ 2 + (-a) ^ 2) : ℝ) : ℂ))) :=
      continuous_const.mul (Complex.continuous_ofReal.comp
        (continuous_id.div ((continuous_pow 2).add continuous_const)
          (fun y => (by nlinarith : (0 : ℝ) < y ^ 2 + (-a) ^ 2).ne')))
    simp_rw [hpt]
    rw [intervalIntegral.integral_sub (hc1.intervalIntegrable (-R) R) (hc2.intervalIntegrable (-R) R),
      intervalIntegral.integral_neg, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_ofReal, intervalIntegral.integral_ofReal,
      integral_div_sq_add_sq hna (-R) R, integral_odd_div_sq_add_sq hna R]
    simp only [neg_div, Real.arctan_neg, sub_neg_eq_add, Complex.ofReal_zero, mul_zero, sub_zero]
    push_cast; ring
  have hsum_atan : (Real.arctan (b / R) - Real.arctan (a / R)) + Real.arctan (R / b) +
      Real.arctan (R / (-a)) = Real.pi := by
    have h1 : Real.arctan (b / R) + Real.arctan (R / b) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos hb hR)
      rw [inv_div] at hinv; linarith
    have h2 : Real.arctan ((-a) / R) + Real.arctan (R / (-a)) = Real.pi / 2 := by
      have hinv := Real.arctan_inv_of_pos (div_pos (neg_pos.mpr ha) hR)
      rw [inv_div] at hinv; linarith
    have h3 : -Real.arctan (a / R) = Real.arctan ((-a) / R) := by
      rw [neg_div, Real.arctan_neg]
    linarith
  rw [hhoriz, sub_eq_add_neg, add_assoc, hright, hleft]
  have hcomb : 2 * I * ((Real.arctan (b / R) - Real.arctan (a / R) : ℝ) : ℂ) +
      (2 * I * ((Real.arctan (R / b) : ℝ) : ℂ) + 2 * I * ((Real.arctan (R / (-a)) : ℝ) : ℂ)) =
      2 * I * (((Real.arctan (b / R) - Real.arctan (a / R) + Real.arctan (R / b) +
        Real.arctan (R / (-a)) : ℝ) : ℂ)) := by push_cast; ring
  rw [hcomb, hsum_atan]
  ring

/-- Cauchy integral formula on a rectangle `[a, b] × [-R, R]` around `0` for `F(z) / z`,
using only `integral_boundary_rect_eq_zero_of_differentiable_on_off_countable` + `rectIntegral_inv`. -/
lemma rectIntegral_div_eq_two_pi_I_mul {F : ℂ → ℂ} {U : Set ℂ} {a b R : ℝ}
    (ha : a < 0) (hb : 0 < b) (hR : 0 < R)
    (hU : IsOpen U) (hF : DifferentiableOn ℂ F U)
    (hrect : Set.Icc a b ×ℂ Set.Icc (-R) R ⊆ U) :
    rectIntegral (fun z : ℂ => F z / z) a b (-R) R = 2 * (Real.pi : ℂ) * I * F 0 := by
  have h0U : (0 : ℂ) ∈ U := hrect ⟨⟨by simp [ha.le], by simp [hb.le]⟩, ⟨by simp; linarith, by simp [hR.le]⟩⟩
  have hF0 : DifferentiableAt ℂ F 0 := hF.differentiableAt (hU.mem_nhds h0U)
  let φ : ℂ → ℂ := fun z => if z = 0 then deriv F 0 else (F z - F 0) / z
  have hφ_cont : ContinuousOn φ (Set.uIcc a b ×ℂ Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b), Set.uIcc_of_le (by linarith : -R ≤ R)]
    intro z hz
    have hzU : z ∈ U := hrect hz
    by_cases hz0 : z = 0
    · subst hz0
      have hlim : Tendsto (fun w : ℂ => (F w - F 0) / (w - 0)) (𝓝[≠] 0) (𝓝 (deriv F 0)) :=
        (hasDerivAt_iff_tendsto_slope_zero.mp hF0.hasDerivAt).congr fun w => by
          simp [smul_eq_mul, div_eq_inv_mul]
      have hlim' : Tendsto φ (𝓝[≠] 0) (𝓝 (φ 0)) := by
        simp only [φ, ↓reduceIte]
        refine hlim.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with w hw
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hw
        simp [hw]
      exact (continuousAt_iff_punctured_nhds.mpr hlim').continuousWithinAt
    · have hFz : DifferentiableAt ℂ F z := hF.differentiableAt (hU.mem_nhds hzU)
      have hcont_div : ContinuousAt (fun w : ℂ => (F w - F 0) / w) z :=
        (hFz.continuousAt.sub continuousAt_const).div continuousAt_id hz0
      have hev : φ =ᶠ[𝓝 z] fun w : ℂ => (F w - F 0) / w := by
        filter_upwards [isOpen_ne.mem_nhds hz0] with w hw
        simp [φ, hw]
      exact (hcont_div.congr hev.symm).continuousWithinAt
  have hφ_diff : ∀ x ∈ Set.Ioo (min a b) (max a b) ×ℂ Set.Ioo (min (-R) R) (max (-R) R) \ {0},
      DifferentiableAt ℂ φ x := by
    intro x hx
    have hx_ne : x ≠ 0 := hx.2
    have hx_rect : x ∈ Set.Icc a b ×ℂ Set.Icc (-R) R := by
      have hmin1 : min a b = a := min_eq_left (by linarith)
      have hmax1 : max a b = b := max_eq_right (by linarith)
      have hmin2 : min (-R) R = -R := min_eq_left (by linarith)
      have hmax2 : max (-R) R = R := max_eq_right (by linarith)
      rw [hmin1, hmax1, hmin2, hmax2] at hx
      exact ⟨⟨hx.1.1.1.le, hx.1.1.2.le⟩, ⟨hx.1.2.1.le, hx.1.2.2.le⟩⟩
    have hFx : DifferentiableAt ℂ F x := hF.differentiableAt (hU.mem_nhds (hrect hx_rect))
    have hd : DifferentiableAt ℂ (fun w : ℂ => (F w - F 0) / w) x :=
      (hFx.sub (differentiableAt_const _)).div differentiableAt_id hx_ne
    have hev : φ =ᶠ[𝓝 x] fun w : ℂ => (F w - F 0) / w := by
      filter_upwards [isOpen_ne.mem_nhds hx_ne] with w hw
      simp [φ, hw]
    exact hd.congr_of_eventuallyEq hev
  have hrect_zero := integral_boundary_rect_eq_zero_of_differentiable_on_off_countable
    φ ((a : ℂ) + ((-R : ℝ) : ℂ) * I) ((b : ℂ) + (R : ℂ) * I) {0} (Set.countable_singleton 0)
    (by simpa using hφ_cont) (by simpa using hφ_diff)
  have hφ_rect0 : rectIntegral φ a b (-R) R = 0 := by
    simpa [rectIntegral, smul_eq_mul] using hrect_zero
  -- Compare rectIntegral φ with rectIntegral (F / z) - F 0 * rectIntegral (z⁻¹)
  have hcont_F : ContinuousOn F (Set.Icc a b ×ℂ Set.Icc (-R) R) :=
    hF.continuousOn.mono hrect
  have hside_bot : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + ((-R : ℝ) : ℂ) * I) =
      F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I) -
      F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_top : ∀ x ∈ Set.uIcc a b, φ ((x : ℂ) + (R : ℂ) * I) =
      F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I) -
      F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹) := by
    intro x _
    have hne : ((x : ℂ) + (R : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.im h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_right : ∀ y ∈ Set.uIcc (-R) R, φ ((b : ℂ) + (y : ℂ) * I) =
      F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I) -
      F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((b : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hside_left : ∀ y ∈ Set.uIcc (-R) R, φ ((a : ℂ) + (y : ℂ) * I) =
      F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I) -
      F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹) := by
    intro y _
    have hne : ((a : ℂ) + (y : ℂ) * I) ≠ 0 := by
      intro h; have := congr_arg Complex.re h; simp at this; linarith
    simp only [φ, if_neg hne, sub_div]; rw [div_eq_mul_inv (F 0)]
  have hint_side : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc a b) →
      IntervalIntegrable g₁ volume a b := fun g₁ hg => hg.intervalIntegrable
  have hint_vert : ∀ (g₁ : ℝ → ℂ), ContinuousOn g₁ (Set.uIcc (-R) R) →
      IntervalIntegrable g₁ volume (-R) R := fun g₁ hg => hg.intervalIntegrable
  have hc_bot_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + ((-R : ℝ) : ℂ) * I) / ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_bot_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + ((-R : ℝ) : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_top_F : ContinuousOn (fun x : ℝ => F ((x : ℂ) + (R : ℂ) * I) / ((x : ℂ) + (R : ℂ) * I))
      (Set.uIcc a b) := by
    rw [Set.uIcc_of_le (by linarith : a ≤ b)]
    refine (hcont_F.comp (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [le_of_lt hR]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hc_top_inv : ContinuousOn (fun x : ℝ => F 0 * (((x : ℂ) + (R : ℂ) * I)⁻¹)) (Set.uIcc a b) :=
    continuousOn_const.mul ((Complex.continuous_ofReal.add continuous_const).continuousOn.inv₀
      fun x _ h => by have := congr_arg Complex.im h; simp at this; linarith)
  have hc_right_F : ContinuousOn (fun y : ℝ => F ((b : ℂ) + (y : ℂ) * I) / ((b : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_right_inv : ContinuousOn (fun y : ℝ => F 0 * (((b : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hc_left_F : ContinuousOn (fun y : ℝ => F ((a : ℂ) + (y : ℂ) * I) / ((a : ℂ) + (y : ℂ) * I))
      (Set.uIcc (-R) R) := by
    rw [Set.uIcc_of_le (by linarith : -R ≤ R)]
    refine (hcont_F.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨by simp [le_trans ha.le hb.le], by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hc_left_inv : ContinuousOn (fun y : ℝ => F 0 * (((a : ℂ) + (y : ℂ) * I)⁻¹)) (Set.uIcc (-R) R) :=
    continuousOn_const.mul ((continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn.inv₀
      fun y _ h => by have := congr_arg Complex.re h; simp at this; linarith)
  have hsplit : rectIntegral φ a b (-R) R =
      rectIntegral (fun z : ℂ => F z / z) a b (-R) R - F 0 * rectIntegral (fun z : ℂ => z⁻¹) a b (-R) R := by
    unfold rectIntegral
    rw [intervalIntegral.integral_congr hside_bot, intervalIntegral.integral_congr hside_top,
      intervalIntegral.integral_congr hside_right, intervalIntegral.integral_congr hside_left,
      intervalIntegral.integral_sub (hint_side _ hc_bot_F) (hint_side _ hc_bot_inv),
      intervalIntegral.integral_sub (hint_side _ hc_top_F) (hint_side _ hc_top_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_right_F) (hint_vert _ hc_right_inv),
      intervalIntegral.integral_sub (hint_vert _ hc_left_F) (hint_vert _ hc_left_inv),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hsplit, rectIntegral_inv ha hb hR] at hφ_rect0
  linear_combination hφ_rect0

/-! ### Part 3.2: Rectangle-Only Newman Tauberian Theorem -/

/-- Entire truncated Laplace transform `g_T(z) = ∫ t in 0..T, h(t) * exp(-z * t)`. -/
lemma differentiable_truncated_laplace {h : ℝ → ℝ} {M : ℝ}
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M) {T : ℝ} (hT : 0 ≤ T) :
    Differentiable ℂ (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) := by
  intro z₀
  let μ : Measure ℝ := volume.restrict (Set.Ioc 0 T)
  have hrew : (fun z : ℂ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) =
      fun z : ℂ => ∫ t : ℝ, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) ∂μ := by
    ext z; exact intervalIntegral.integral_of_le hT
  rw [hrew]
  let B : ℝ := T * max M 0 * Real.exp ((‖z₀‖ + 1) * T)
  have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (μ := μ) (x₀ := z₀) (s := Metric.ball z₀ 1)
    (F := fun z t => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (F' := fun z t => -(t : ℂ) * (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (bound := fun _ => B)
    (Metric.ball_mem_nhds z₀ zero_lt_one)
    (Eventually.of_forall fun z =>
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      have hbdd : ∀ᵐ t ∂μ, ‖(h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))‖ ≤
          max M 0 * Real.exp (‖z₀‖ * T) := by
        filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
        have hre : (-z₀ * (t : ℂ)).re ≤ ‖z₀‖ * T := by
          have h1 : (-z₀ * (t : ℂ)).re = -z₀.re * t := by simp
          rw [h1]
          have h2 : -z₀.re ≤ ‖z₀‖ := le_trans (neg_le_abs _) (Complex.abs_re_le_norm z₀)
          calc -z₀.re * t ≤ ‖z₀‖ * t := mul_le_mul_of_nonneg_right h2 ht.1.le
            _ ≤ ‖z₀‖ * T := mul_le_mul_of_nonneg_left ht.2 (norm_nonneg _)
        exact mul_le_mul (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
          (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (le_max_right _ _)
      have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z₀ * (t : ℂ))) μ :=
        ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      exact Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd)
    (((Complex.continuous_ofReal.measurable.neg.mul
        (Complex.continuous_ofReal.measurable.comp hh_meas)).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht z hz
      rw [Metric.mem_ball, dist_eq_norm] at hz
      have hz_norm : ‖z‖ ≤ ‖z₀‖ + 1 := by
        have := norm_sub_norm_le z z₀; linarith
      rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht.1.le, Real.norm_eq_abs, Complex.norm_exp]
      have hre : (-z * (t : ℂ)).re ≤ (‖z₀‖ + 1) * T := by
        have h1 : (-z * (t : ℂ)).re = -z.re * t := by simp
        rw [h1]
        have h2 : -z.re ≤ ‖z₀‖ + 1 := le_trans (le_trans (neg_le_abs _) (Complex.abs_re_le_norm z)) hz_norm
        calc -z.re * t ≤ (‖z₀‖ + 1) * t := mul_le_mul_of_nonneg_right h2 ht.1.le
          _ ≤ (‖z₀‖ + 1) * T := mul_le_mul_of_nonneg_left ht.2 (by positivity)
      dsimp [B]
      exact mul_le_mul (mul_le_mul ht.2 (le_trans (hh_bound t ht.1.le) (le_max_left _ _))
        (abs_nonneg _) hT) (Real.exp_le_exp.mpr hre) (Real.exp_pos _).le (by positivity))
    (integrableOn_const (hs := measure_Ioc_lt_top.ne))
    (by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t _ z _
      have h1 : HasDerivAt (fun w : ℂ => -w * (t : ℂ)) (-(t : ℂ)) z := by
        simpa using (hasDerivAt_id z).neg.mul_const (t : ℂ)
      have h2 := h1.cexp.const_mul (h t : ℂ)
      refine h2.congr_deriv ?_; ring)
  exact hres.2.differentiableAt

/-- Key kernel bound on the horizontal sides `y = ±R` of `[-R, R] × [-R, R]`:
`‖1 + (x + y * I)^2 / R^2‖ ≤ 3 * |x| / R` when `|y| = R` and `|x| ≤ R`. -/
lemma norm_newman_kernel_horiz {x y R : ℝ} (hR : 0 < R) (hx : |x| ≤ R) (hy : y ^ 2 = R ^ 2) :
    ‖(1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R := by
  have hrew : (1 : ℂ) + (((x : ℂ) + (y : ℂ) * I) ^ 2) / ((R : ℂ) ^ 2) =
      (((x : ℂ) / (R : ℂ)) * (((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I)) := by
    have hR0 : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
    have hyC : (y : ℂ) ^ 2 = (R : ℂ) ^ 2 := by exact_mod_cast hy
    field_simp
    ring_nf
    rw [Complex.I_sq, hyC]
    ring
  rw [hrew, norm_mul, norm_div, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
    Real.norm_of_nonneg hR.le]
  have hsec : ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖ ≤ 3 := by
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR]
    calc ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
        ≤ ‖(x : ℂ) / (R : ℂ)‖ + ‖2 * ((y : ℂ) / (R : ℂ)) * I‖ := norm_add_le _ _
      _ = |x| / R + 2 * (|y| / R) := by
          rw [norm_div, norm_mul, norm_mul, norm_div, Complex.norm_I, mul_one,
            Complex.norm_real, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hR]
          norm_num
      _ ≤ 1 + 2 * 1 := by
          rw [hyabs, div_self hR.ne']
          linarith [div_le_one_of_le₀ hx hR.le]
      _ = 3 := by norm_num
  calc |x| / R * ‖((x : ℂ) / (R : ℂ)) + 2 * ((y : ℂ) / (R : ℂ)) * I‖
      ≤ |x| / R * 3 := mul_le_mul_of_nonneg_left hsec (by positivity)
    _ = 3 * |x| / R := by ring

/-- Tail Laplace bound on `Re(z) > 0`: `‖(g z - g_T z) * exp(T z)‖ ≤ M / z.re`. -/
lemma norm_laplace_tail_le {h : ℝ → ℝ} {M : ℝ} (_hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : 0 < z.re) :
    ‖(g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) *
      Complex.exp ((T : ℂ) * z)‖ ≤ M / z.re := by
  have hint_Ioi : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi 0) volume := by
    have hdom : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi 0) volume :=
      (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul M
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioi 0)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp]
    have hre : (-z * (t : ℂ)).re = -z.re * t := by simp
    rw [hre]
    exact mul_le_mul_of_nonneg_right (hh_bound t ht.le) (Real.exp_pos _).le
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 T ∪ Set.Ioi T := by
    ext t; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
    constructor
    · intro ht; by_cases hle : t ≤ T; exact Or.inl ⟨ht, hle⟩; exact Or.inr (lt_of_not_ge hle)
    · rintro (h | h); exact h.1; exact lt_of_le_of_lt hT h
  have hdisj : Disjoint (Set.Ioc (0 : ℝ) T) (Set.Ioi T) := by
    rw [Set.disjoint_left]; intro t h1 h2; exact not_lt_of_ge h1.2 h2
  have hsub_eq : g z - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) =
      ∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ)) := by
    rw [hg z hz, intervalIntegral.integral_of_le hT, hsplit,
      setIntegral_union hdisj measurableSet_Ioi
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_left))
        (hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)),
      add_sub_cancel_left]
  rw [hsub_eq, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hint_T : IntegrableOn (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ))) (Set.Ioi T) volume :=
    hint_Ioi.mono_set (by rw [hsplit]; exact Set.subset_union_right)
  have hdom_T : IntegrableOn (fun t : ℝ => M * Real.exp (-z.re * t)) (Set.Ioi T) volume :=
    (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) T).const_mul M
  have hnorm_le : ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * Real.exp (-z.re * T) / z.re := by
    calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t in Set.Ioi T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ t in Set.Ioi T, M * Real.exp (-z.re * t) := by
          refine setIntegral_mono_on hint_T.norm hdom_T measurableSet_Ioi fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t (le_trans hT ht.le)) (Real.exp_pos _).le
      _ = M * ∫ t in Set.Ioi T, Real.exp (-z.re * t) := integral_const_mul _ _
      _ = M * (-Real.exp (-z.re * T) / (-z.re)) := by
          rw [integral_exp_mul_Ioi (by linarith : -z.re < 0) T]
      _ = M * Real.exp (-z.re * T) / z.re := by ring
  calc ‖∫ t in Set.Ioi T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * Real.exp (-z.re * T) / z.re) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / z.re * (Real.exp (-z.re * T) * Real.exp (T * z.re)) := by ring
    _ = M / z.re := by rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero, mul_one]

/-- Left half-plane bound for the truncated Laplace transform:
for `z.re < 0`, `‖g_T(z) * exp(T z)‖ ≤ M / (-z.re)`. -/
lemma norm_truncated_laplace_left_le {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {T : ℝ} (hT : 0 ≤ T) {z : ℂ} (hz : z.re < 0) :
    ‖(∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))) *
      Complex.exp ((T : ℂ) * z)‖ ≤ M / (-z.re) := by
  have hint : IntervalIntegrable (fun t : ℝ => ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖) volume 0 T := by
    have hmeas : AEStronglyMeasurable (fun t : ℝ => (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
        (volume.restrict (Set.Ioc 0 T)) :=
      ((Complex.continuous_ofReal.measurable.comp hh_meas).mul
        (Complex.continuous_exp.measurable.comp
          (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioc 0 T)),
        ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤ M * Real.exp (-z.re * T) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
        show (-z * (t : ℂ)).re = -z.re * t by simp]
      exact mul_le_mul (hh_bound t ht.1.le)
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht.2 (by linarith)))
        (Real.exp_pos _).le hM
    exact (intervalIntegrable_iff_integrableOn_Ioc_of_le hT).mpr
      ((Integrable.mono' (integrableOn_const (hs := measure_Ioc_lt_top.ne)) hmeas hbdd).norm)
  rw [norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * z.re by simp]
  have hnorm_le : ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ ≤
      M * (Real.exp (-z.re * T) - 1) / (-z.re) := by
    have hdom_cont : Continuous (fun t : ℝ => M * Real.exp (-z.re * t)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖
        ≤ ∫ t : ℝ in (0 : ℝ)..T, ‖(h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ :=
          intervalIntegral.norm_integral_le_integral_norm hT
      _ ≤ ∫ t : ℝ in (0 : ℝ)..T, M * Real.exp (-z.re * t) := by
          refine intervalIntegral.integral_mono_on hT hint (hdom_cont.intervalIntegrable 0 T) fun t ht => ?_
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_exp,
            show (-z * (t : ℂ)).re = -z.re * t by simp]
          exact mul_le_mul_of_nonneg_right (hh_bound t ht.1) (Real.exp_pos _).le
      _ = M * ∫ t : ℝ in (0 : ℝ)..T, Real.exp (-z.re * t) := intervalIntegral.integral_const_mul _ _
      _ = M * ((Real.exp (-z.re * T) - Real.exp (-z.re * 0)) / (-z.re)) := by
          congr 1
          have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ => Real.exp (-z.re * x) / (-z.re))
              (Real.exp (-z.re * t)) t := by
            intro t
            have h1 : HasDerivAt (fun x : ℝ => -z.re * x) (-z.re) t := by
              have := (hasDerivAt_id t).const_mul (-z.re)
              refine this.congr_deriv ?_; ring
            have h2 := h1.exp.div_const (-z.re)
            refine h2.congr_deriv ?_
            have hne : -z.re ≠ 0 := by linarith
            exact mul_div_cancel_right₀ _ hne
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hderiv t)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable 0 T),
            ← sub_div]
      _ = M * (Real.exp (-z.re * T) - 1) / (-z.re) := by simp [mul_div_assoc]
  calc ‖∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))‖ * Real.exp (T * z.re)
      ≤ (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re) :=
        mul_le_mul_of_nonneg_right hnorm_le (Real.exp_pos _).le
    _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by
        have hexp1 : Real.exp (-z.re * T) * Real.exp (T * z.re) = 1 := by
          rw [← Real.exp_add, show -z.re * T + T * z.re = 0 by ring, Real.exp_zero]
        calc (M * (Real.exp (-z.re * T) - 1) / (-z.re)) * Real.exp (T * z.re)
            = M / (-z.re) * (Real.exp (-z.re * T) * Real.exp (T * z.re) - Real.exp (T * z.re)) := by ring
          _ = M / (-z.re) * (1 - Real.exp (T * z.re)) := by rw [hexp1]
    _ ≤ M / (-z.re) * 1 := by
        refine mul_le_mul_of_nonneg_left ?_ (div_nonneg hM (by linarith))
        linarith [Real.exp_pos (T * z.re)]
    _ = M / (-z.re) := mul_one _

/-- Helper: bound the right-half contour integral of `(g - g_T) * kern / z` by `12 * M / R`. -/
lemma newman_right_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ)))
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + ((-R : ℝ) : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc 0 R))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (g ((x : ℂ) + (R : ℂ) * I) - ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc 0 R)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
    ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern Φd
  have hΦd_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φd ((x : ℂ) + (y : ℂ) * I)) (Set.Icc 0 R) →
      ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hx0 : 0 < x := hx.1
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / x := by
        have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hx0)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_pos hx0]; exact hx.2.le) hy
      rw [abs_of_pos hx0] at h2
      have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [Φd, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / x) * (3 * x / R)) / R := by
            refine div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by field_simp [hx0.ne', hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (0 : ℝ) R, ‖Φd ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (0 : ℝ) R] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo hR_pos.ne]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - 0| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le hR_pos.le] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_zero, abs_of_pos hR_pos]; field_simp
  have h1_bot := hΦd_horiz (-R) (by ring) hc_bot
  have h2_top := hΦd_horiz R rfl hc_top
  have h3_right : ‖I * ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := (R : ℂ) + (y : ℂ) * I
          have hz_re : z.re = R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_of_pos hR_pos] at this
          have htail : ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_laplace_tail_le hM hh_meas hh_bound hg_lap hT_pos.le (by rw [hz_re]; exact hR_pos)
            rwa [hz_re] at hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : Φd z = ((g z - gT z) * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φd, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖(g z - gT z) * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖
      ≤ ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
          (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ := by
          linarith [norm_sub_le (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
            (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I))]
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- Helper: bound the left-half contour integral of `g_T * kern / z` by `12 * M / R`. -/
lemma newman_leftT_piece_bound {h : ℝ → ℝ} {M R T : ℝ} (hM : 0 ≤ M) (hR_pos : 0 < R) (hT_pos : 0 < T)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    (hc_bot : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + ((-R : ℝ) : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) * (1 + ((x : ℂ) + ((-R : ℝ) : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) 0))
    (hc_top : ContinuousOn (fun x : ℝ =>
      (∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-((x : ℂ) + (R : ℂ) * I) * (t : ℂ))) *
      (Complex.exp ((T : ℂ) * ((x : ℂ) + (R : ℂ) * I)) * (1 + ((x : ℂ) + (R : ℂ) * I) ^ 2 / ((R : ℂ) ^ 2))) /
      ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) 0)) :
    let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
    let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
    let ΦT : ℂ → ℂ := fun z => gT z * kern z / z
    ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R := by
  intro gT kern ΦT
  have hΦT_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) 0) →
      ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R := by
    intro y hy hc
    have hpt : ∀ x ∈ Set.Ioo (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have hnx : 0 < -x := neg_pos.mpr hx.2
      set z : ℂ := (x : ℂ) + (y : ℂ) * I
      have hz_re : z.re = x := by simp [z]
      have hz_im : z.im = y := by simp [z]
      have hz_norm : R ≤ ‖z‖ := by
        have hyabs : |y| = R := by
          have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
          nlinarith [abs_nonneg y, hR_pos]
        rw [← hyabs, ← hz_im]; exact Complex.abs_im_le_norm z
      have h1 : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / (-x) := by
        have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; exact hx.2)
        rwa [hz_re] at hraw
      have h2 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
        norm_newman_kernel_horiz hR_pos (by rw [abs_of_neg hx.2]; linarith [hx.1]) hy
      rw [abs_of_neg hx.2] at h2
      have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
        dsimp [ΦT, kern]; ring
      rw [hrew, norm_div, norm_mul]
      calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
          ≤ ((M / (-x)) * (3 * (-x) / R)) / R :=
            div_le_div₀ (by positivity)
              (mul_le_mul h1 h2 (norm_nonneg _) (by positivity)) hR_pos hz_norm
        _ = 3 * M / R ^ 2 := by
            have hx_ne : x ≠ 0 := hx.2.ne
            field_simp [hx_ne, hR_pos.ne']
    have hpt_closed : ∀ x ∈ Set.Icc (-R) (0 : ℝ), ‖ΦT ((x : ℂ) + (y : ℂ) * I)‖ ≤ 3 * M / R ^ 2 := by
      intro x hx
      have : (𝓝[Set.Ioo (-R) (0 : ℝ)] x).NeBot :=
        mem_closure_iff_nhdsWithin_neBot.mp (by rw [closure_Ioo (by linarith : (-R : ℝ) ≠ 0)]; exact hx)
      exact le_of_tendsto ((hc x hx).norm.mono Set.Ioo_subset_Icc_self)
        (eventually_nhdsWithin_of_forall hpt)
    calc ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |0 - (-R)| :=
          intervalIntegral.norm_integral_le_of_norm_le_const fun x hx => by
            rw [Set.uIoc_of_le (by linarith : -R ≤ 0)] at hx
            exact hpt_closed x ⟨hx.1.le, hx.2⟩
      _ = 3 * M / R := by rw [sub_neg_eq_add, zero_add, abs_of_pos hR_pos]; field_simp
  have h4_bot := hΦT_horiz (-R) (by ring) hc_bot
  have h5_top := hΦT_horiz R rfl hc_top
  have h6_left : ‖I * ∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤ 6 * M / R := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (3 * M / R ^ 2) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-R : ℝ) : ℂ) + (y : ℂ) * I
          have hz_re : z.re = -R := by simp [z]
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hR_pos] at this
          have htail : ‖gT z * Complex.exp ((T : ℂ) * z)‖ ≤ M / R := by
            have hraw := norm_truncated_laplace_left_le hM hh_meas hh_bound hT_pos.le (by rw [hz_re]; linarith)
            rw [hz_re, neg_neg] at hraw
            exact hraw
          have hk3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 := by
            have hzsq : ‖z‖ ^ 2 ≤ 2 * R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (2 * R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
              _ = 3 := by field_simp; ring
          have hrew : ΦT z = (gT z * Complex.exp ((T : ℂ) * z)) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [ΦT, kern]; ring
          rw [hrew, norm_div, norm_mul]
          calc ‖gT z * Complex.exp ((T : ℂ) * z)‖ * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ ((M / R) * 3) / R :=
                div_le_div₀ (by positivity) (mul_le_mul htail hk3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = 3 * M / R ^ 2 := by ring
      _ = 6 * M / R := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          field_simp; ring
  calc ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
          I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖
      ≤ ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
          (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_add_le _ _
    _ ≤ ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
        ‖∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)‖ +
        ‖I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
          have := norm_add_le (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)))
            (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I))
          rw [norm_neg] at this; linarith
    _ ≤ 3 * M / R + 3 * M / R + 6 * M / R := by linarith
    _ = 12 * M / R := by ring

/-- **Newman's Tauberian Theorem** proved via rectangle contours only:
if `h : ℝ → ℝ` is measurable and bounded on `[0, ∞)` and its Laplace transform extends
holomorphically to an open neighborhood `U` of `{z | 0 ≤ z.re}`, then `∫_0^T h(t) dt → g(0)`. -/
theorem newman_tauberian_rect {h : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hh_meas : Measurable h) (hh_bound : ∀ t, 0 ≤ t → |h t| ≤ M)
    {g : ℂ → ℂ} {U : Set ℂ} (hU : IsOpen U) (hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U)
    (hg_holo : DifferentiableOn ℂ g U)
    (hg_lap : ∀ z : ℂ, 0 < z.re → g z = ∫ t in Set.Ioi (0 : ℝ), (h t : ℂ) * Complex.exp (-z * (t : ℂ))) :
    Tendsto (fun T : ℝ => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ)) atTop (𝓝 (g 0)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  -- Pick R ≥ 1 large enough that 24 * M / (2 * π * R) < ε / 2
  let R : ℝ := max 1 (24 * M / (Real.pi * ε) + 1)
  have hR1 : 1 ≤ R := le_max_left _ _
  have hR_pos : 0 < R := by linarith
  have hR_big : 24 * M / R < Real.pi * ε := by
    have hgt : 24 * M / (Real.pi * ε) < R := lt_of_lt_of_le (by linarith) (le_max_right _ _)
    have h1 := (div_lt_iff₀ (by positivity : 0 < Real.pi * ε)).mp hgt
    rw [div_lt_iff₀ hR_pos]; linarith
  -- By compactness of {0} × [-R, R] ⊆ U, pick δ ∈ (0, 1] such that [-δ, R] × [-R, R] ⊆ U
  let Kvert : Set ℂ := ({0} : Set ℝ) ×ℂ Set.Icc (-R) R
  have hKvert_compact : IsCompact Kvert := isCompact_singleton.reProdIm isCompact_Icc
  have hKvert_sub : Kvert ⊆ U := fun z hz => hU_sub (by simp [Kvert] at hz; exact hz.1.ge)
  obtain ⟨δ₀, hδ₀_pos, hthick⟩ := hKvert_compact.exists_thickening_subset_open hU hKvert_sub
  let δ : ℝ := min 1 (min R (δ₀ / 2))
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_R : δ ≤ R := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ_lt_δ₀ : δ < δ₀ := lt_of_le_of_lt (le_trans (min_le_right _ _) (min_le_right _ _)) (by linarith)
  have hrect_sub : Set.Icc (-δ) R ×ℂ Set.Icc (-R) R ⊆ U := by
    intro z hz
    by_cases hre : 0 ≤ z.re
    · exact hU_sub hre
    · push Not at hre
      refine hthick (Metric.mem_thickening_iff.mpr ⟨(0 : ℂ) + (z.im : ℂ) * I, ?_, ?_⟩)
      · exact ⟨by simp, by simpa using hz.2⟩
      · have hdist : dist z ((0 : ℂ) + (z.im : ℂ) * I) = |z.re| := by
          rw [dist_eq_norm]
          have hsub : z - ((0 : ℂ) + (z.im : ℂ) * I) = (z.re : ℂ) := by
            apply Complex.ext <;> simp
          rw [hsub, Complex.norm_real, Real.norm_eq_abs]
        rw [hdist, abs_of_neg hre]
        linarith [hz.1.1]
  -- Continuous bound B_g on ‖g z‖ over the compact left box [-δ, 0] × [-R, R]
  let BoxL : Set ℂ := Set.Icc (-δ) 0 ×ℂ Set.Icc (-R) R
  have hBoxL_sub : BoxL ⊆ Set.Icc (-δ) R ×ℂ Set.Icc (-R) R := fun z hz =>
    ⟨⟨hz.1.1, le_trans hz.1.2 hR_pos.le⟩, hz.2⟩
  have hBoxL_compact : IsCompact BoxL := isCompact_Icc.reProdIm isCompact_Icc
  have hg_cont_box : ContinuousOn (fun z : ℂ => ‖g z‖) BoxL :=
    (hg_holo.continuousOn.mono (Set.Subset.trans hBoxL_sub hrect_sub)).norm
  obtain ⟨Bg, hBg⟩ := hBoxL_compact.exists_bound_of_continuousOn hg_cont_box
  let B : ℝ := max Bg 0
  have hB_nn : 0 ≤ B := le_max_right _ _
  have hBg' : ∀ z ∈ BoxL, ‖g z‖ ≤ B := fun z hz => by
    have := hBg z hz
    rw [Real.norm_of_nonneg (norm_nonneg _)] at this
    exact le_trans this (le_max_left _ _)
  -- Compute constant C_L for the left g-integrals so total left g-error ≤ C_L * (exp(-T δ) + 1 / T)
  let Kleft : ℝ := B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * (2 * R)
  let Khoriz : ℝ := 2 * (3 * B / R)
  have hKleft_nn : 0 ≤ Kleft := by positivity
  have hKhoriz_nn : 0 ≤ Khoriz := by positivity
  -- Choose T₀ ≥ 1 large enough that Kleft * exp(-T δ) + Khoriz / T < π * ε
  have hlim_left : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ) + Khoriz / T) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T : ℝ => Kleft * Real.exp (-T * δ)) atTop (𝓝 0) := by
      have hexp : Tendsto (fun T : ℝ => Real.exp (-T * δ)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp
          ((Filter.tendsto_neg_atTop_atBot.comp
              (Filter.Tendsto.atTop_mul_const hδ_pos tendsto_id)).congr
            fun T => by simp [neg_mul])
      simpa using hexp.const_mul Kleft
    have h2 : Tendsto (fun T : ℝ => Khoriz / T) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa using h1.add h2
  obtain ⟨T₁, hT₁⟩ := (Metric.tendsto_atTop.mp hlim_left) (Real.pi * ε) (by positivity)
  refine ⟨max 1 T₁, fun T hT => ?_⟩
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT_pos : 0 < T := by linarith
  have hleft_small : Kleft * Real.exp (-T * δ) + Khoriz / T < Real.pi * ε := by
    have h := hT₁ T (le_trans (le_max_right _ _) hT)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
    exact h
  -- Define g_T and the two holomorphic products F_g, F_T
  let gT : ℂ → ℂ := fun z => ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) * Complex.exp (-z * (t : ℂ))
  have hgT_diff : Differentiable ℂ gT := differentiable_truncated_laplace hh_meas hh_bound hT_pos.le
  have hgT0 : gT 0 = ∫ t : ℝ in (0 : ℝ)..T, (h t : ℂ) := by
    dsimp [gT]; simp
  let kern : ℂ → ℂ := fun z => Complex.exp ((T : ℂ) * z) * (1 + z ^ 2 / ((R : ℂ) ^ 2))
  have hkern_diff : Differentiable ℂ kern :=
    (differentiable_const _ |>.mul differentiable_id |>.cexp).mul
      ((differentiable_const _).add ((differentiable_id.pow 2).div_const _))
  have hkern0 : kern 0 = 1 := by simp [kern]
  let Fg : ℂ → ℂ := fun z => g z * kern z
  let FT : ℂ → ℂ := fun z => gT z * kern z
  have hFg_diff : DifferentiableOn ℂ Fg U := hg_holo.mul hkern_diff.differentiableOn
  have hFT_diff : DifferentiableOn ℂ FT Set.univ := (hgT_diff.mul hkern_diff).differentiableOn
  -- Apply Cauchy rectangle formula to Fg on [-δ, R] × [-R, R] and FT on [-R, R] × [-R, R]
  have hC_g := rectIntegral_div_eq_two_pi_I_mul (F := Fg) (U := U) (a := -δ) (b := R) (R := R)
    (by linarith) hR_pos hR_pos hU hFg_diff hrect_sub
  have hC_T := rectIntegral_div_eq_two_pi_I_mul (F := FT) (U := Set.univ) (a := -R) (b := R) (R := R)
    (by linarith) hR_pos hR_pos isOpen_univ hFT_diff (Set.subset_univ _)
  have hFg0 : Fg 0 = g 0 := by simp [Fg, hkern0]
  have hFT0 : FT 0 = gT 0 := by simp [FT, hkern0]
  rw [hFg0] at hC_g
  rw [hFT0] at hC_T
  -- Subtract the two rectangle formulas and split horizontal integrals at x = 0!
  let Φg : ℂ → ℂ := fun z => Fg z / z
  let ΦT : ℂ → ℂ := fun z => FT z / z
  let Φd : ℂ → ℂ := fun z => (g z - gT z) * kern z / z
  have hΦd_eq : ∀ z : ℂ, Φg z - ΦT z = Φd z := fun z => by dsimp [Φg, ΦT, Φd, Fg, FT]; ring
  have hcont_Φg_bot : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_top : ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-δ) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (Complex.continuous_ofReal.add continuous_const).continuousOn
      (fun x hx => ⟨by simpa using hx, by simp [hR_pos.le]⟩)).div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_bot : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_ΦT_top : ContinuousOn (fun x : ℝ => ΦT ((x : ℂ) + (R : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (Complex.continuous_ofReal.add continuous_const)).continuousOn.div
      (Complex.continuous_ofReal.add continuous_const).continuousOn fun x _ h => by
        have := congr_arg Complex.im h; simp at this; linarith
  have hcont_Φg_right : ContinuousOn (fun y : ℝ => Φg ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp; linarith, by simp⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_right : ContinuousOn (fun y : ℝ => ΦT ((R : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_Φg_left : ContinuousOn (fun y : ℝ => Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hFg_diff.continuousOn.mono hrect_sub).comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn
      (fun y hy => ⟨⟨by simp, by simp; linarith⟩, by simpa using hy⟩)).div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  have hcont_ΦT_left : ContinuousOn (fun y : ℝ => ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)) (Set.Icc (-R) R) := by
    refine ((hgT_diff.mul hkern_diff).continuous.comp
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).continuousOn.div
      (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)).continuousOn fun y _ h => by
        have := congr_arg Complex.re h; simp at this; linarith
  -- Split horizontal integrals at x = 0 and combine right halves!
  have h2pi_eq : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
      ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
      (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
       (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
       I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))) +
      ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
       (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
       I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))) := by
    have hsub_C : 2 * (Real.pi : ℂ) * I * (g 0 - gT 0) =
        rectIntegral Φg (-δ) R (-R) R - rectIntegral ΦT (-R) R (-R) R := by
      rw [mul_sub, hC_g, hC_T]
    rw [hsub_C]
    unfold rectIntegral
    have hsplit_g_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_g_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_bot := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hsplit_T_top := (intervalIntegral.integral_add_adjacent_intervals (μ := volume)
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le) |>.intervalIntegrable_of_Icc (by linarith))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)).symm
    have hcomb_bot : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_top : (∫ x : ℝ in (0 : ℝ)..R, Φg ((x : ℂ) + (R : ℂ) * I)) -
        (∫ x : ℝ in (0 : ℝ)..R, ΦT ((x : ℂ) + (R : ℂ) * I)) =
        ∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)
        (hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith)) |>.intervalIntegrable_of_Icc hR_pos.le)]
      exact intervalIntegral.integral_congr fun x _ => hΦd_eq _
    have hcomb_right : (∫ y : ℝ in (-R)..R, Φg ((R : ℂ) + (y : ℂ) * I)) -
        (∫ y : ℝ in (-R)..R, ΦT ((R : ℂ) + (y : ℂ) * I)) =
        ∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I) := by
      rw [← intervalIntegral.integral_sub
        (hcont_Φg_right.intervalIntegrable_of_Icc (by linarith))
        (hcont_ΦT_right.intervalIntegrable_of_Icc (by linarith))]
      exact intervalIntegral.integral_congr fun y _ => hΦd_eq _
    rw [hsplit_g_bot, hsplit_g_top, hsplit_T_bot, hsplit_T_top, ← hcomb_bot, ← hcomb_top, ← hcomb_right]
    ring
  -- Now bound the 3 groups using our helpers!
  have hA : ‖(∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
      (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_right_piece_bound hM hR_pos hT_pos hh_meas hh_bound hg_lap
      (by
        have h1 := hcont_Φg_bot.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_bot.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
      (by
        have h1 := hcont_Φg_top.mono (Set.Icc_subset_Icc_left (by linarith [hδ_pos] : (-δ : ℝ) ≤ 0))
        have h2 := hcont_ΦT_top.mono (Set.Icc_subset_Icc_left (by linarith [hR_pos] : (-R : ℝ) ≤ 0))
        exact (h1.sub h2).congr fun x _ => (hΦd_eq _).symm)
  have hB_est : ‖-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
      (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
      I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤ 12 * M / R :=
    newman_leftT_piece_bound hM hR_pos hT_pos hh_meas hh_bound
      (hcont_ΦT_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
      (hcont_ΦT_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Pieces 7 & 8: Left horizontal sides (-δ..0 at y = ±R) for Φg: each ≤ (3 * B / R) / T
  have hΦg_horiz : ∀ (y : ℝ), y ^ 2 = R ^ 2 →
      ContinuousOn (fun x : ℝ => Φg ((x : ℂ) + (y : ℂ) * I)) (Set.Icc (-δ) 0) →
      ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖ ≤ (3 * B / R) / T := by
    intro y hy hc
    have hyabs : |y| = R := by
      have : |y| ^ 2 = R ^ 2 := by rw [sq_abs, hy]
      nlinarith [abs_nonneg y, hR_pos]
    have hdom_cont : Continuous (fun x : ℝ => (3 * B / R) * Real.exp (T * x)) :=
      continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    calc ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (y : ℂ) * I)‖
        ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), ‖Φg ((x : ℂ) + (y : ℂ) * I)‖ :=
          intervalIntegral.norm_integral_le_integral_norm (by linarith)
      _ ≤ ∫ x : ℝ in (-δ)..(0 : ℝ), (3 * B / R) * Real.exp (T * x) := by
          refine intervalIntegral.integral_mono_on (by linarith)
            (hc.norm.intervalIntegrable_of_Icc (by linarith))
            (hdom_cont.intervalIntegrable (-δ) 0) fun x hx => ?_
          set z : ℂ := (x : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simpa [z] using hx, by
            have hz_im : z.im = y := by simp [z]
            exact Set.mem_Icc.mpr (by rw [hz_im]; exact abs_le.mp hyabs.le)⟩
          have hz_norm : R ≤ ‖z‖ := by
            have := Complex.abs_im_le_norm z
            simpa [z, hyabs] using this
          have hx_abs : |x| ≤ R := by rw [abs_of_nonpos hx.2]; linarith [hx.1, hδ_le_R]
          have hkern : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 * |x| / R :=
            norm_newman_kernel_horiz hR_pos hx_abs hy
          have hkern3 : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 3 :=
            le_trans hkern (by
              have : |x| / R ≤ 1 := div_le_one_of_le₀ hx_abs hR_pos.le
              linarith [show 3 * |x| / R = 3 * (|x| / R) by ring])
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = T * x by simp [z]]
          calc ‖g z‖ * Real.exp (T * x) * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (T * x) * 3) / R :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hkern3 (norm_nonneg _) (by positivity)) hR_pos hz_norm
            _ = (3 * B / R) * Real.exp (T * x) := by ring
      _ = (3 * B / R) * ∫ x : ℝ in (-δ)..(0 : ℝ), Real.exp (T * x) :=
          intervalIntegral.integral_const_mul _ _
      _ = (3 * B / R) * ((1 - Real.exp (T * (-δ))) / T) := by
          congr 1
          have hderiv : ∀ x : ℝ, HasDerivAt (fun t : ℝ => Real.exp (T * t) / T) (Real.exp (T * x)) x := by
            intro x
            have h1 : HasDerivAt (fun t : ℝ => T * t) T x := by
              have := (hasDerivAt_id x).const_mul T
              refine this.congr_deriv ?_; ring
            refine (h1.exp.div_const T).congr_deriv ?_
            exact mul_div_cancel_right₀ _ hT_pos.ne'
          rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => hderiv x)
            ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).intervalIntegrable (-δ) 0),
            ← sub_div, mul_zero, Real.exp_zero]
      _ ≤ (3 * B / R) * (1 / T) := by
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ hT_pos.le) (by positivity)
          linarith [Real.exp_pos (T * (-δ))]
      _ = (3 * B / R) / T := by ring
  have h7_bot : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz (-R) (by ring) (hcont_Φg_bot.mono (Set.Icc_subset_Icc_right hR_pos.le))
  have h8_top : ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ ≤ (3 * B / R) / T :=
    hΦg_horiz R rfl (hcont_Φg_top.mono (Set.Icc_subset_Icc_right hR_pos.le))
  -- Piece 9: Left vertical side (x = -δ, y ∈ [-R, R]) for Φg: ≤ Kleft * exp(-T * δ)
  have h9_left : ‖I * ∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖ ≤
      Kleft * Real.exp (-T * δ) := by
    rw [norm_mul, Complex.norm_I, one_mul]
    calc ‖∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)‖
        ≤ (B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ)) * |R - (-R)| := by
          refine intervalIntegral.norm_integral_le_of_norm_le_const fun y hy => ?_
          rw [Set.uIoc_of_le (by linarith : -R ≤ R)] at hy
          set z : ℂ := ((-δ : ℝ) : ℂ) + (y : ℂ) * I
          have hz_box : z ∈ BoxL := ⟨by simp [z, hδ_pos.le], ⟨by simpa [z] using hy.1.le, by simpa [z] using hy.2⟩⟩
          have hz_re : z.re = -δ := by simp [z]
          have hz_norm : δ ≤ ‖z‖ := by
            have := Complex.abs_re_le_norm z
            rwa [hz_re, abs_neg, abs_of_pos hδ_pos] at this
          have hk_le : ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by
            have hzsq : ‖z‖ ^ 2 ≤ δ ^ 2 + R ^ 2 := by
              rw [Complex.sq_norm, Complex.normSq_apply, hz_re, show z.im = y by simp [z]]
              have hy2 : y ^ 2 ≤ R ^ 2 := sq_le_sq' (by linarith [hy.1]) hy.2
              nlinarith
            calc ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖
                ≤ ‖(1 : ℂ)‖ + ‖z ^ 2 / ((R : ℂ) ^ 2)‖ := norm_add_le _ _
              _ = 1 + ‖z‖ ^ 2 / R ^ 2 := by
                  rw [norm_one, norm_div, norm_pow, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR_pos.le]
              _ ≤ 1 + (δ ^ 2 + R ^ 2) / R ^ 2 := by linarith [div_le_div_of_nonneg_right hzsq (sq_nonneg R)]
          have hrew : Φg z = g z * Complex.exp ((T : ℂ) * z) * ((1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)) / z := by
            dsimp [Φg, Fg, kern]; ring
          rw [hrew, norm_div, norm_mul, norm_mul, Complex.norm_exp, show ((T : ℂ) * z).re = -T * δ by simp [z]]
          calc ‖g z‖ * Real.exp (-T * δ) * ‖(1 : ℂ) + z ^ 2 / ((R : ℂ) ^ 2)‖ / ‖z‖
              ≤ (B * Real.exp (-T * δ) * (1 + (δ ^ 2 + R ^ 2) / R ^ 2)) / δ :=
                div_le_div₀ (by positivity)
                  (mul_le_mul (mul_le_mul_of_nonneg_right (hBg' z hz_box) (Real.exp_pos _).le)
                    hk_le (norm_nonneg _) (by positivity)) hδ_pos hz_norm
            _ = B * (1 + (δ ^ 2 + R ^ 2) / R ^ 2) / δ * Real.exp (-T * δ) := by ring
      _ = Kleft * Real.exp (-T * δ) := by
          rw [show R - -R = 2 * R by ring, abs_of_pos (by positivity : 0 < 2 * R)]
          dsimp [Kleft]; ring
  -- Combine all 3 groups!
  have htot : 2 * Real.pi * ‖g 0 - gT 0‖ < 2 * Real.pi * ε := by
    have hnorm_lhs : ‖2 * (Real.pi : ℂ) * I * (g 0 - gT 0)‖ = 2 * Real.pi * ‖g 0 - gT 0‖ := by
      rw [norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
      norm_num
    rw [← hnorm_lhs, h2pi_eq]
    have hC_est : ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
        (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
        I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ ≤
        Kleft * Real.exp (-T * δ) + Khoriz / T := by
      calc _ ≤ ‖(∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := norm_sub_le _ _
        _ ≤ ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)‖ +
            ‖∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)‖ +
            ‖I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I))‖ := by
              linarith [norm_sub_le (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I))
                (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I))]
        _ ≤ (3 * B / R) / T + (3 * B / R) / T + Kleft * Real.exp (-T * δ) := by linarith
        _ = Kleft * Real.exp (-T * δ) + Khoriz / T := by dsimp [Khoriz]; ring
    calc _ ≤ 12 * M / R + 12 * M / R + (Kleft * Real.exp (-T * δ) + Khoriz / T) := by
          have h1 := norm_add_le
            (((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
              (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I))) +
             (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
              (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
              I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I))))
            ((∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (-δ)..(0 : ℝ), Φg ((x : ℂ) + (R : ℂ) * I)) -
             I * (∫ y : ℝ in (-R)..R, Φg (((-δ : ℝ) : ℂ) + (y : ℂ) * I)))
          have h2 := norm_add_le
            ((∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) -
             (∫ x : ℝ in (0 : ℝ)..R, Φd ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, Φd ((R : ℂ) + (y : ℂ) * I)))
            (-(∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + ((-R : ℝ) : ℂ) * I)) +
             (∫ x : ℝ in (-R)..(0 : ℝ), ΦT ((x : ℂ) + (R : ℂ) * I)) +
             I * (∫ y : ℝ in (-R)..R, ΦT (((-R : ℝ) : ℂ) + (y : ℂ) * I)))
          linarith
      _ < Real.pi * ε + Real.pi * ε := by
          have h24 : 12 * M / R + 12 * M / R = 24 * M / R := by ring
          linarith
      _ = 2 * Real.pi * ε := by ring
  rw [dist_eq_norm, ← hgT0, norm_sub_rev]
  nlinarith [Real.pi_pos]

/-! ### Part 3.3: Prime Number Theorem in Residue Class `3 mod 4` and `ψ_a(x) / x → 1/2` -/

/-- Chebyshev `ψ(x; 4, 3) = ∑_{n ≤ x, n ≡ 3 mod 4} Λ(n)`. -/
noncomputable def psi3 (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n

lemma psi3_nonneg (x : ℝ) : 0 ≤ psi3 x :=
  sum_nonneg fun n _ => by
    simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
    split_ifs
    · exact ArithmeticFunction.vonMangoldt_nonneg
    · exact le_rfl

lemma psi3_mono : Monotone psi3 := fun x y hxy => by
  unfold psi3
  refine sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right (Nat.floor_mono hxy)) fun n _ _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact ArithmeticFunction.vonMangoldt_nonneg
  · exact le_rfl

lemma psi3_le_psi (x : ℝ) : psi3 x ≤ ψ x := by
  unfold psi3
  rw [Chebyshev.psi_eq_sum_Icc]
  have h0 : ∑ n ∈ Icc 0 ⌊x⌋₊, Λ n = ∑ n ∈ Icc 1 ⌊x⌋₊, Λ n := by
    have : Icc 0 ⌊x⌋₊ = insert 0 (Icc 1 ⌊x⌋₊) := by ext k; simp; omega
    rw [this, sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
  rw [h0]
  refine sum_le_sum fun n _ => ?_
  simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
  split_ifs
  · exact le_rfl
  · exact ArithmeticFunction.vonMangoldt_nonneg

/-- `ψ(x; 4, 3) / x → 1/2` as `x → ∞`, proved via Newman's Tauberian theorem and Mathlib's
`LFunctionResidueClassAux (3 : ZMod 4)`. -/
theorem tendsto_psi3_div_self : Tendsto (fun x : ℝ => psi3 x / x) atTop (𝓝 (1 / 2)) := by
  have ha_unit : IsUnit (3 : ZMod 4) := by decide
  have htot4 : (4 : ℕ).totient = 2 := by decide
  let h : ℝ → ℝ := fun u => psi3 (Real.exp u) / Real.exp u - 1 / 2
  have hh_meas : Measurable h := by
    have h1 : Measurable (fun u : ℝ => psi3 (Real.exp u)) :=
      (psi3_mono.comp Real.exp_monotone).measurable
    exact (h1.div Real.continuous_exp.measurable).sub measurable_const
  let M : ℝ := Real.log 4 + 5
  have hM_nn : 0 ≤ M := by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)]
  have hh_bound : ∀ u : ℝ, 0 ≤ u → |h u| ≤ M := by
    intro u _
    have hexp_pos : 0 < Real.exp u := Real.exp_pos u
    have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) hexp_pos.le
    have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
      rw [div_le_iff₀ hexp_pos]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self hexp_pos.le)
    dsimp [h, M]
    rw [abs_le]
    have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
    constructor <;> linarith
  let g : ℂ → ℂ := fun z =>
    (ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (3 : ZMod 4) (z + 1) - 1 / 2) / (z + 1)
  let U : Set ℂ :=
    {z : ℂ | z + 1 ≠ 0 ∧ DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0 ∧
      ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0}
  have hU_open : IsOpen U := by
    have h1 : IsOpen {z : ℂ | z + 1 ≠ 0} :=
      isOpen_ne.preimage (continuous_id.add continuous_const)
    have h2 : IsOpen {z : ℂ | DirichletCharacter.LFunctionTrivChar₁ 4 (z + 1) ≠ 0} :=
      isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).continuous.comp
        (continuous_id.add continuous_const))
    have h3 : IsOpen {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
        DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
      have heq : {z : ℂ | ∀ χ : DirichletCharacter ℂ 4, χ ≠ 1 →
          DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
          ⋂ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ 4)),
            {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
        ext z; simp
      rw [heq]
      refine isOpen_biInter_finset fun χ _ => ?_
      by_cases hχ : χ = 1
      · simp [hχ]
      · have hset : {z : ℂ | χ ≠ 1 → DirichletCharacter.LFunction χ (z + 1) ≠ 0} =
            {z : ℂ | DirichletCharacter.LFunction χ (z + 1) ≠ 0} := by
          ext z; simp [hχ]
        rw [hset]
        exact isOpen_ne.preimage ((DirichletCharacter.differentiable_LFunction hχ).continuous.comp
          (continuous_id.add continuous_const))
    exact h1.inter (h2.inter h3)
  have hU_sub : {z : ℂ | 0 ≤ z.re} ⊆ U := by
    intro z hz
    have hz_re : 0 ≤ z.re := hz
    have hz1 : 1 ≤ (z + 1).re := by simp; exact hz_re
    refine ⟨?_, ?_, fun χ hχ => DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (.inl hχ) hz1⟩
    · intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    · by_cases hs : z + 1 = 1
      · rw [hs]; exact DirichletCharacter.LFunctionTrivChar₁_apply_one_ne_zero 4
      · rw [DirichletCharacter.LFunctionTrivChar₁, Function.update_of_ne hs]
        exact mul_ne_zero (sub_ne_zero.mpr hs)
          (DirichletCharacter.LFunction_ne_zero_of_one_le_re (1 : DirichletCharacter ℂ 4) (.inr hs) hz1)
  have hg_holo : DifferentiableOn ℂ g U := by
    intro z hz
    have hshift : DifferentiableAt ℂ (fun w : ℂ => w + 1) z :=
      differentiableAt_id.add (differentiableAt_const _)
    have haux : DifferentiableAt ℂ
        (fun w : ℂ => ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux (3 : ZMod 4) (w + 1)) z := by
      unfold ArithmeticFunction.vonMangoldt.LFunctionResidueClassAux
      refine DifferentiableAt.const_mul ?_ _
      refine DifferentiableAt.sub ?_ ?_
      · have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunctionTrivChar₁ 4) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunctionTrivChar₁ 4).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunctionTrivChar₁ 4 (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunctionTrivChar₁ 4 (z + 1)) hshift
        exact hd1.neg.div hd0 hz.2.1
      · refine DifferentiableAt.fun_sum fun χ hχ => ?_
        have hne : χ ≠ 1 := by simpa using hχ
        have hd1 : DifferentiableAt ℂ
            (fun w : ℂ => deriv (DirichletCharacter.LFunction χ) (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            ((DirichletCharacter.differentiable_LFunction hne).deriv (z + 1)) hshift
        have hd0 : DifferentiableAt ℂ
            (fun w : ℂ => DirichletCharacter.LFunction χ (w + 1)) z :=
          DifferentiableAt.comp (f := fun w : ℂ => w + 1) z
            (DirichletCharacter.differentiable_LFunction hne (z + 1)) hshift
        exact (hd1.const_mul _).div hd0 (hz.2.2 χ hne)
    exact ((haux.sub (differentiableAt_const _)).div hshift hz.1).differentiableWithinAt
  -- Verify Laplace transform identity g(z) = ∫_0^∞ h(u) * exp(-z * u) du for 0 < z.re
  have hg_lap : ∀ z : ℂ, 0 < z.re →
      g z = ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
    intro z hz
    set s : ℂ := z + 1
    have hs : 1 < s.re := by simp [s]; exact hz
    have hs0 : s ≠ 0 := by intro h0; have := congr_arg Complex.re h0; simp at this; linarith
    have hz0 : z ≠ 0 := by intro h0; rw [h0] at hz; simp at hz
    have haux_eq := ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux ha_unit hs
    simp only [htot4, Nat.cast_ofNat, s, add_sub_cancel_right] at haux_eq
    have hf_nonneg : ∀ n : ℕ, 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n := fun n => by
      simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
      split_ifs
      · exact ArithmeticFunction.vonMangoldt_nonneg
      · exact le_rfl
    have hf_O : (fun n : ℕ => ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k)
        =O[atTop] fun n : ℕ => (n : ℝ) ^ (1 : ℝ) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨Real.log 4 + 4, eventually_atTop.mpr ⟨1, fun n _ => ?_⟩⟩
      have hnn : 0 ≤ ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k :=
        sum_nonneg fun k _ => hf_nonneg k
      rw [Real.norm_of_nonneg hnn, Real.rpow_one, Real.norm_of_nonneg (Nat.cast_nonneg n)]
      have hle : ∑ k ∈ Icc 1 n, ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k ≤ psi3 n := by
        unfold psi3; rw [Nat.floor_natCast]
      exact le_trans hle (le_trans (psi3_le_psi n) (Chebyshev.psi_le_const_mul_self (Nat.cast_nonneg n)))
    have hL_int := LSeries_eq_mul_integral_of_nonneg
      (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4)) zero_le_one hs hf_O hf_nonneg
    -- Change variables t = exp u on (1, ∞) ↔ u ∈ (0, ∞):
    have hsubst : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        ∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ)) := by
      have hcomp := MeasureTheory.integral_comp_exp_Ioi (a := (0 : ℝ))
        (g := fun t : ℝ => (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)))
      rw [Real.exp_zero] at hcomp
      have hLHS_eq : ∫ t in Set.Ioi (1 : ℝ),
            (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
              (t : ℂ) ^ (-(s + 1)) =
          ∫ t in Set.Ioi (1 : ℝ), (psi3 t : ℂ) * (t : ℂ) ^ (-(s + 1)) := by
        refine setIntegral_congr_fun measurableSet_Ioi fun t _ => ?_
        unfold psi3; push_cast; rfl
      rw [hLHS_eq, ← hcomp]
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      have hexp_pos : 0 < Real.exp u := Real.exp_pos u
      have hcpow : ((Real.exp u : ℝ) : ℂ) ^ (-(s + 1)) = Complex.exp (-(s + 1) * (u : ℂ)) := by
        rw [Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hexp_pos.ne'),
          ← Complex.ofReal_log hexp_pos.le, Real.log_exp, mul_comm]
      rw [Complex.real_smul, hcpow, Complex.ofReal_div, Complex.ofReal_exp]
      have hexp_ne : Complex.exp (u : ℂ) ≠ 0 := Complex.exp_ne_zero _
      have hexp_comb : Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)) =
          (Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ)) := by
        rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_add]
        congr 1; dsimp [s]; ring
      calc Complex.exp (u : ℂ) * ((psi3 (Real.exp u) : ℂ) * Complex.exp (-(s + 1) * (u : ℂ)))
          = (psi3 (Real.exp u) : ℂ) * (Complex.exp (u : ℂ) * Complex.exp (-(s + 1) * (u : ℂ))) := by ring
        _ = (psi3 (Real.exp u) : ℂ) * ((Complex.exp (u : ℂ))⁻¹ * Complex.exp (-z * (u : ℂ))) := by
            rw [hexp_comb]
        _ = (psi3 (Real.exp u) : ℂ) / Complex.exp (u : ℂ) * Complex.exp (-z * (u : ℂ)) := by
            rw [div_eq_mul_inv]; ring
    -- Subtract ∫_0^∞ (1/2) * exp(-z * u) du = (1/2) / z
    have hexp_int : ∫ u in Set.Ioi (0 : ℝ), Complex.exp (-z * (u : ℂ)) = z⁻¹ := by
      have h1 := integral_exp_mul_complex_Ioi (a := -z) (by simp; exact hz) 0
      simpa [div_eq_mul_inv] using h1
    have hint1 : IntegrableOn (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
        Complex.exp (-z * (u : ℂ))) (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (Real.log 4 + 4) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      have hmeas : AEStronglyMeasurable (fun u : ℝ => ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ))) (volume.restrict (Set.Ioi 0)) :=
        ((Complex.continuous_ofReal.measurable.comp
            ((psi3_mono.comp Real.exp_monotone).measurable.div Real.continuous_exp.measurable)).mul
          (Complex.continuous_exp.measurable.comp
            (measurable_const.mul Complex.continuous_ofReal.measurable))).aestronglyMeasurable
      refine Integrable.mono' hdom hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (div_nonneg (psi3_nonneg _) (Real.exp_pos u).le),
        Complex.norm_exp, show (-z * (u : ℂ)).re = -z.re * u by simp]
      refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
      rw [div_le_iff₀ (Real.exp_pos u)]
      exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
    have hint2 : IntegrableOn (fun u : ℝ => ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)))
        (Set.Ioi 0) volume := by
      have hdom : IntegrableOn (fun u : ℝ => (1 / 2 : ℝ) * Real.exp (-z.re * u)) (Set.Ioi 0) volume :=
        (integrableOn_exp_mul_Ioi (by linarith : -z.re < 0) 0).const_mul _
      refine Integrable.mono' hdom
        (continuous_const.mul (Complex.continuous_exp.comp
          (continuous_const.mul Complex.continuous_ofReal))).aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u _
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by norm_num), Complex.norm_exp,
        show (-z * (u : ℂ)).re = -z.re * u by simp]
    have hRHS_eq : ∫ u in Set.Ioi (0 : ℝ), (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
        (∫ u in Set.Ioi (0 : ℝ), ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) *
          Complex.exp (-z * (u : ℂ))) - ((1 / 2 : ℂ) * z⁻¹) := by
      have hpt : ∀ u : ℝ, (h u : ℂ) * Complex.exp (-z * (u : ℂ)) =
          ((psi3 (Real.exp u) / Real.exp u : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) -
          ((1 / 2 : ℝ) : ℂ) * Complex.exp (-z * (u : ℂ)) := by
        intro u; dsimp [h]; push_cast; ring
      simp_rw [hpt]
      rw [integral_sub hint1 hint2, integral_const_mul, hexp_int]
      push_cast; rfl
    rw [hRHS_eq, ← hsubst]
    have hI_eq : ∫ t in Set.Ioi (1 : ℝ),
          (∑ k ∈ Icc 1 ⌊t⌋₊, (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) k : ℂ)) *
            (t : ℂ) ^ (-(s + 1)) =
        LSeries (fun n => (ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n : ℂ)) s / s := by
      rw [hL_int, mul_div_cancel_left₀ _ hs0]
    rw [hI_eq]
    dsimp [g]
    rw [haux_eq]
    have hz1 : (z + 1 : ℂ) ≠ 0 := hs0
    have h1z : (1 + z : ℂ) ≠ 0 := by rw [add_comm]; exact hz1
    dsimp [s]
    field_simp [hz1, h1z, hz0]
    ring
  -- Apply Newman's Tauberian theorem to get ∫_0^T h(u) du → g(0)!
  have hnewman := newman_tauberian_rect hM_nn hh_meas hh_bound hU_open hU_sub hg_holo hg_lap
  have hreal_lim : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..T, h u) atTop (𝓝 (g 0).re) := by
    have h1 := Complex.continuous_re.continuousAt.tendsto.comp hnewman
    refine h1.congr fun T => ?_
    simp [intervalIntegral.integral_ofReal]
  -- Deduce ψ₃(x) / x → 1/2 from convergence of ∫_0^T (ψ₃(e^u)/e^u - 1/2) du and monotonicity of ψ₃!
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / 2)
  have hδ_pos : 0 < δ := by positivity
  have hδ_le_half : δ ≤ 1 / 2 := min_le_left _ _
  have hδ_le_eps : δ ≤ ε / 2 := min_le_right _ _
  have hlog_hi : 0 < Real.log (1 + δ) := Real.log_pos (by linarith)
  have hlog_lo : 0 < -Real.log (1 - δ) := neg_pos.mpr (Real.log_neg (by linarith) (by linarith))
  -- Differences ∫_T^(T + c) h(u) du → 0 as T → ∞ for c = log(1+δ) and c = -log(1-δ)
  have hdiff_zero : ∀ c : ℝ, Tendsto (fun T : ℝ => ∫ u : ℝ in T..(T + c), h u) atTop (𝓝 0) := by
    intro c
    have hshift : Tendsto (fun T : ℝ => ∫ u : ℝ in (0 : ℝ)..(T + c), h u) atTop (𝓝 (g 0).re) :=
      hreal_lim.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hsub := hshift.sub hreal_lim
    rw [sub_self] at hsub
    refine hsub.congr' ?_
    filter_upwards [eventually_ge_atTop (max 0 (-c))] with T hT
    have hT0 : 0 ≤ T := le_trans (le_max_left _ _) hT
    have hTc0 : 0 ≤ T + c := by linarith [le_trans (le_max_right _ _) hT]
    have hint : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable h volume a b := by
      intro a b ha hb
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hu0 : 0 ≤ u := by
        rcases le_total a b with hab | hab
        · rw [Set.uIoc_of_le hab] at hu; exact le_trans ha hu.1.le
        · rw [Set.uIoc_of_ge hab] at hu; exact le_trans hb hu.1.le
      simpa [Real.norm_eq_abs] using hh_bound u hu0
    have hadj := intervalIntegral.integral_add_adjacent_intervals (hint 0 T le_rfl hT0)
      (hint T (T + c) hT0 hTc0)
    linarith
  have hev_hi := (hdiff_zero (Real.log (1 + δ))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < Real.log (1 + δ) * (ε / 4)))
  have hev_lo := ((hdiff_zero (-Real.log (1 - δ))).comp
      (tendsto_id.atTop_add (tendsto_const_nhds (x := Real.log (1 - δ))))).eventually
    (Metric.ball_mem_nhds 0 (by positivity : 0 < (-Real.log (1 - δ)) * (ε / 4)))
  have hev_all : ∀ᶠ x : ℝ in atTop, dist (psi3 x / x) (1 / 2) < ε := by
    filter_upwards [Real.tendsto_log_atTop.eventually hev_hi,
      Real.tendsto_log_atTop.eventually hev_lo, eventually_ge_atTop (2 : ℝ)] with x hxhi hxlo hx2
    have hx_pos : 0 < x := by linarith
    have hhint : ∀ a b : ℝ, a ≤ b → IntervalIntegrable h volume a b := fun a b hab => by
      refine IntervalIntegrable.mono_fun' (g := fun _ => M) intervalIntegrable_const
        hh_meas.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem measurableSet_uIoc] with u hu
      have hge0 : 0 ≤ psi3 (Real.exp u) / Real.exp u := div_nonneg (psi3_nonneg _) (Real.exp_pos u).le
      have hle : psi3 (Real.exp u) / Real.exp u ≤ Real.log 4 + 4 := by
        rw [div_le_iff₀ (Real.exp_pos u)]
        exact le_trans (psi3_le_psi _) (Chebyshev.psi_le_const_mul_self (Real.exp_pos u).le)
      rw [Real.norm_eq_abs]; dsimp [h, M]; rw [abs_le]
      have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
      constructor <;> linarith
    -- Upper bound from [log x, log x + log(1 + δ)]
    have hupper : psi3 x / x < 1 / 2 + ε := by
      have hmono_int : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) ≤
          ∫ u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)), h u := by
        have hconst : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) =
            ∫ _u : ℝ in Real.log x..(Real.log x + Real.log (1 + δ)),
              (psi3 x / ((1 + δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith) intervalIntegrable_const
          (hhint _ _ (by linarith)) fun u hu => ?_
        dsimp [h]
        have h1 : x ≤ Real.exp u := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.1
        have h2 : Real.exp u ≤ (1 + δ) * x := by
          have : Real.exp (Real.log x + Real.log (1 + δ)) = (1 + δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.2
        have hdiv : psi3 x / ((1 + δ) * x) ≤ psi3 (Real.exp u) / Real.exp u := by
          calc psi3 x / ((1 + δ) * x) ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (Real.exp_pos u) h2
            _ ≤ psi3 (Real.exp u) / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
        linarith
      rw [Real.dist_eq, sub_zero] at hxhi
      have hlt_int := (abs_lt.mp hxhi).2
      have hstep : psi3 x / ((1 + δ) * x) - 1 / 2 < ε / 4 := by
        have : Real.log (1 + δ) * (psi3 x / ((1 + δ) * x) - 1 / 2) < Real.log (1 + δ) * (ε / 4) :=
          lt_of_le_of_lt hmono_int hlt_int
        exact lt_of_mul_lt_mul_left this hlog_hi.le
      have hmul : psi3 x / x < (1 + δ) * (1 / 2 + ε / 4) := by
        have : psi3 x / ((1 + δ) * x) = (psi3 x / x) / (1 + δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (div_lt_iff₀ (by linarith : 0 < 1 + δ)).mp (by linarith : (psi3 x / x) / (1 + δ) < 1 / 2 + ε / 4)
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    -- Lower bound from [log x + log(1 - δ), log x]
    have hlower : 1 / 2 - ε < psi3 x / x := by
      have hmono_int : ∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u ≤
          (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
        have hconst : (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) =
            ∫ _u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x,
              (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        rw [hconst]
        refine intervalIntegral.integral_mono_on (by linarith)
          (hhint _ _ (by linarith)) intervalIntegrable_const fun u hu => ?_
        dsimp [h]
        have h1 : Real.exp u ≤ x := by
          rw [← Real.exp_log hx_pos]; exact Real.exp_le_exp.mpr hu.2
        have h2 : (1 - δ) * x ≤ Real.exp u := by
          have : Real.exp (Real.log x + Real.log (1 - δ)) = (1 - δ) * x := by
            rw [Real.exp_add, Real.exp_log hx_pos, Real.exp_log (by linarith)]; ring
          rw [← this]; exact Real.exp_le_exp.mpr hu.1
        have hdiv : psi3 (Real.exp u) / Real.exp u ≤ psi3 x / ((1 - δ) * x) := by
          calc psi3 (Real.exp u) / Real.exp u ≤ psi3 x / Real.exp u :=
                div_le_div_of_nonneg_right (psi3_mono h1) (Real.exp_pos u).le
            _ ≤ psi3 x / ((1 - δ) * x) :=
                div_le_div_of_nonneg_left (psi3_nonneg x) (mul_pos (by linarith) hx_pos) h2
        linarith
      have hxlo' : dist (∫ u : ℝ in (Real.log x + Real.log (1 - δ))..Real.log x, h u) 0 <
          (-Real.log (1 - δ)) * (ε / 4) := by
        simpa [add_assoc, add_neg_cancel, add_zero] using hxlo
      rw [Real.dist_eq, sub_zero] at hxlo'
      have hgt_int := (abs_lt.mp hxlo').1
      have hstep : -(ε / 4) < psi3 x / ((1 - δ) * x) - 1 / 2 := by
        have : (-Real.log (1 - δ)) * (-(ε / 4)) < (-Real.log (1 - δ)) * (psi3 x / ((1 - δ) * x) - 1 / 2) := by
          linarith
        exact lt_of_mul_lt_mul_left this hlog_lo.le
      have hmul : (1 - δ) * (1 / 2 - ε / 4) < psi3 x / x := by
        have : psi3 x / ((1 - δ) * x) = (psi3 x / x) / (1 - δ) := by rw [mul_comm, ← div_div]
        rw [this] at hstep
        have := (lt_div_iff₀ (by linarith : 0 < 1 - δ)).mp (by linarith : 1 / 2 - ε / 4 < (psi3 x / x) / (1 - δ))
        linarith
      nlinarith [hδ_le_half, hδ_le_eps]
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith
  exact eventually_atTop.mp hev_all

/-! ### Part 3.4: Bridge from `ψ(x; 4, 3)` to `ψ_a(x) = ∑_{n ≤ x} a(n) Λ(n)` -/

/-- Indicator `a(n) = 1_{classCount n 2 0 = 0}` (no prime divisor `≡ 1 mod 4`). -/
noncomputable def noMod1Ind (n : ℕ) : ℝ :=
  if classCount n 2 0 = 0 then 1 else 0

/-- Weighted Chebyshev sum `ψ_a(x) = ∑_{n ≤ x} a(n) Λ(n)`. -/
noncomputable def psiA (x : ℝ) : ℝ :=
  ∑ n ∈ Icc 1 ⌊x⌋₊, noMod1Ind n * Λ n

/-- `ψ_a(x) / x → 1/2` as `x → ∞`, deduced from `tendsto_psi3_div_self` and
`Chebyshev.psi_sub_theta_le_mul_sqrt`. -/
theorem tendsto_psiA_div_self : Tendsto (fun x : ℝ => psiA x / x) atTop (𝓝 (1 / 2)) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hdiff_bound : ∀ x : ℝ, 1 ≤ x → |psiA x - psi3 x| ≤ Real.log 2 + max C 0 * Real.sqrt x := by
    intro x hx
    unfold psiA psi3
    rw [← sum_sub_distrib]
    have hsplit : ∑ n ∈ Icc 1 ⌊x⌋₊,
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n) =
        (∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)) +
        (∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
          (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)) :=
      (sum_filter_add_sum_filter_not _ _ _).symm
    rw [hsplit]
    -- Prime part: vanishes for all odd primes, equals log 2 for p = 2 (if 2 ≤ ⌊x⌋₊)
    have hprime_part : |∑ n ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
        (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)| ≤ Real.log 2 := by
      have hterm : ∀ p ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime,
          noMod1Ind p * Λ p - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p =
            if p = 2 then Real.log 2 else 0 := by
        intro p hp
        have hpr : p.Prime := (mem_filter.mp hp).2
        have hpf : p.primeFactors = {p} := Nat.Prime.primeFactors hpr
        by_cases hp2 : p = 2
        · subst hp2
          have hcc : classCount 2 2 0 = 0 := by unfold classCount; rw [hpf]; decide
          have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) 2 = 0 := by
            simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
            rw [if_neg (by decide : ((2 : ℕ) : ZMod 4) ≠ (3 : ZMod 4))]
          simp [noMod1Ind, hcc, hrc, ArithmeticFunction.vonMangoldt_apply_prime Nat.prime_two]
        · rw [if_neg hp2]
          have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
          have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
          rcases hmod with h1 | h3
          · have hcc : classCount p 2 0 = 1 := by
              unfold classCount; rw [hpf]; simp [Finset.filter_singleton, h1]
            have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p = 0 := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              have hne : (p : ZMod 4) ≠ (3 : ZMod 4) := by
                intro heq
                have hv := congr_arg ZMod.val heq
                rw [ZMod.val_natCast] at hv
                have h3v : (3 : ZMod 4).val = 3 := by decide
                omega
              rw [if_neg hne]
            simp [noMod1Ind, hcc, hrc]
          · have hcc : classCount p 2 0 = 0 := by
              unfold classCount; rw [hpf]
              have hne1 : p % 4 ≠ 1 := by omega
              simp [Finset.filter_singleton, hne1]
            have hrc : ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) p = Λ p := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              have heq : (p : ZMod 4) = (3 : ZMod 4) := by
                rw [← ZMod.natCast_mod p 4, h3]; rfl
              rw [if_pos heq]
            simp [noMod1Ind, hcc, hrc]
      rw [sum_congr rfl hterm]
      by_cases h2 : 2 ∈ (Icc 1 ⌊x⌋₊).filter Nat.Prime
      · rw [sum_ite_eq', if_pos h2, abs_of_nonneg (Real.log_nonneg (by norm_num))]
      · rw [sum_ite_eq', if_neg h2, abs_zero]; exact Real.log_nonneg (by norm_num)
    -- Non-prime part: bounded by ∑_{n ≤ x, ¬n.Prime} Λ n = ψ x - θ x ≤ max C 0 * √x
    have hnonprime_part : |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
        (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)| ≤
        max C 0 * Real.sqrt x := by
      calc |∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
              (noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n)|
          ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime),
              |noMod1Ind n * Λ n - ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ n ∈ (Icc 1 ⌊x⌋₊).filter (fun n => ¬ n.Prime), Λ n := by
            refine sum_le_sum fun n _ => ?_
            have hL : 0 ≤ Λ n := ArithmeticFunction.vonMangoldt_nonneg
            have h1 : 0 ≤ noMod1Ind n * Λ n ∧ noMod1Ind n * Λ n ≤ Λ n := by
              unfold noMod1Ind; split_ifs <;> constructor <;> linarith
            have h2 : 0 ≤ ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n ∧
                ArithmeticFunction.vonMangoldt.residueClass (3 : ZMod 4) n ≤ Λ n := by
              simp only [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_apply, Set.mem_ofPred_eq]
              split_ifs <;> constructor <;> linarith
            rw [abs_le]; constructor <;> linarith
        _ = ψ x - θ x := by
            rw [Chebyshev.psi_sub_theta_eq_sum_not_prime]
            have hI : Icc 1 ⌊x⌋₊ = Ioc 0 ⌊x⌋₊ := by ext k; simp; omega
            rw [hI]
        _ ≤ C * Real.sqrt x := hC x
        _ ≤ max C 0 * Real.sqrt x := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.sqrt_nonneg x)
    exact le_trans (abs_add_le _ _) (add_le_add hprime_part hnonprime_part)
  have hdiff_zero : Tendsto (fun x : ℝ => (psiA x - psi3 x) / x) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hlim : Tendsto (fun x : ℝ => (Real.log 2 + max C 0 * Real.sqrt x) / x) atTop (𝓝 0) := by
      have h1 : Tendsto (fun x : ℝ => Real.log 2 / x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h2 : Tendsto (fun x : ℝ => max C 0 / Real.sqrt x) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop Real.tendsto_sqrt_atTop
      have h3 := h1.add h2
      rw [add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      have hsq_ne : Real.sqrt x ≠ 0 := (Real.sqrt_pos.mpr hx).ne'
      have hterm2 : max C 0 / Real.sqrt x = max C 0 * Real.sqrt x / x := by
        field_simp [hsq_ne, hx.ne']
        rw [sq, hsq]
      rw [add_div, hterm2]
    refine squeeze_zero' (g := fun x : ℝ => (Real.log 2 + max C 0 * Real.sqrt x) / x)
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (show 0 < x by linarith)]
    exact div_le_div_of_nonneg_right (hdiff_bound x hx) (by linarith)
  have hcomb := tendsto_psi3_div_self.add hdiff_zero
  rw [add_zero] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with x _
  ring

end NewmanPNT

section LandauRamanujan

open Filter MeasureTheory Finset
open scoped BigOperators Topology ArithmeticFunction Chebyshev Real Polynomial



/-! ### Part 4.1: Completely Multiplicative Structure and Real Euler Product Identity -/

lemma noMod1Ind_nonneg (n : ℕ) : 0 ≤ noMod1Ind n := by
  unfold noMod1Ind; split_ifs <;> norm_num

lemma noMod1Ind_le_one (n : ℕ) : noMod1Ind n ≤ 1 := by
  unfold noMod1Ind; split_ifs <;> norm_num

lemma classCount_two_zero_eq_zero_iff (n : ℕ) :
    classCount n 2 0 = 0 ↔ ∀ p ∈ n.primeFactors, p % 4 ≠ 1 := by
  unfold classCount
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  norm_num

lemma noMod1Ind_one : noMod1Ind 1 = 1 := by
  simp [noMod1Ind, classCount]

lemma noMod1Ind_mul {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    noMod1Ind (m * n) = noMod1Ind m * noMod1Ind n := by
  have hiff : classCount (m * n) 2 0 = 0 ↔ classCount m 2 0 = 0 ∧ classCount n 2 0 = 0 := by
    rw [classCount_two_zero_eq_zero_iff, classCount_two_zero_eq_zero_iff,
      classCount_two_zero_eq_zero_iff, Nat.primeFactors_mul hm hn]
    constructor
    · intro h
      exact ⟨fun p hp => h p (Finset.mem_union_left _ hp),
             fun p hp => h p (Finset.mem_union_right _ hp)⟩
    · rintro ⟨hm', hn'⟩ p hp
      rcases Finset.mem_union.mp hp with h1 | h2
      · exact hm' p h1
      · exact hn' p h2
  unfold noMod1Ind
  by_cases h1 : classCount m 2 0 = 0 <;> by_cases h2 : classCount n 2 0 = 0
  · simp [hiff.mpr ⟨h1, h2⟩, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h2 (hiff.mp h).2
    simp [h12, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h1 (hiff.mp h).1
    simp [h12, h1, h2]
  · have h12 : ¬ classCount (m * n) 2 0 = 0 := fun h => h1 (hiff.mp h).1
    simp [h12, h1, h2]

lemma noMod1Ind_prime {p : ℕ} (hp : p.Prime) :
    noMod1Ind p = if p % 4 = 1 then 0 else 1 := by
  have hpf : p.primeFactors = {p} := Nat.Prime.primeFactors hp
  have hiff : classCount p 2 0 = 0 ↔ p % 4 ≠ 1 := by
    rw [classCount_two_zero_eq_zero_iff, hpf]
    simp
  unfold noMod1Ind
  by_cases h : p % 4 = 1
  · have hne : classCount p 2 0 ≠ 0 := by intro hz; exact hiff.mp hz h
    simp [h, hne]
  · simp [h, hiff.mpr h]

/-- Real Dirichlet character mod 4: `1` for `n ≡ 1`, `-1` for `n ≡ 3`, `0` for even `n`. -/
def chi4Real (n : ℕ) : ℝ :=
  if n % 4 = 1 then 1 else if n % 4 = 3 then -1 else 0

lemma chi4Real_zero : chi4Real 0 = 0 := by simp [chi4Real]
lemma chi4Real_one : chi4Real 1 = 1 := by simp [chi4Real]

lemma chi4Real_mul (m n : ℕ) : chi4Real (m * n) = chi4Real m * chi4Real n := by
  unfold chi4Real
  have hmod : (m * n) % 4 = (m % 4 * (n % 4)) % 4 := Nat.mul_mod m n 4
  have hm : m % 4 < 4 := Nat.mod_lt m (by norm_num)
  have hn : n % 4 < 4 := Nat.mod_lt n (by norm_num)
  rw [hmod]
  interval_cases (m % 4) <;> interval_cases (n % 4) <;> norm_num

lemma abs_chi4Real_le_one (n : ℕ) : |chi4Real n| ≤ 1 := by
  unfold chi4Real; split_ifs <;> norm_num

/-- Completely multiplicative real Dirichlet summand `n ↦ noMod1Ind n * n^(-σ)`. -/
noncomputable def noMod1PowHom {σ : ℝ} (hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := noMod1Ind n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
  map_one' := by simp [noMod1Ind_one]
  map_mul' m n := by
    by_cases hm : m = 0
    · subst hm; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    by_cases hn : n = 0
    · subst hn; simp [Real.zero_rpow (by linarith : -σ ≠ 0)]
    rw [noMod1Ind_mul hm hn, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Completely multiplicative real Dirichlet summand `n ↦ chi4Real n * n^(-σ)`. -/
noncomputable def chi4PowHom {σ : ℝ} (_hσ : 0 < σ) : ℕ →*₀ ℝ where
  toFun n := chi4Real n * (n : ℝ) ^ (-σ)
  map_zero' := by simp [chi4Real_zero]
  map_one' := by simp [chi4Real_one]
  map_mul' m n := by
    rw [chi4Real_mul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
    ring

/-- Dirichlet series `F(σ) = ∑' n, a(n) * n^(-σ)`. -/
noncomputable def F_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, noMod1Ind n * (n : ℝ) ^ (-σ)

/-- Dirichlet L-series `L(σ, χ₄) = ∑' n, χ₄(n) * n^(-σ)`. -/
noncomputable def L4_series (σ : ℝ) : ℝ :=
  ∑' n : ℕ, chi4Real n * (n : ℝ) ^ (-σ)

lemma summable_noMod1PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖noMod1PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |noMod1Ind n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg n),
    abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (noMod1Ind_le_one n)

lemma summable_chi4PowHom {σ : ℝ} (hσ : 1 < σ) :
    Summable (fun n : ℕ => ‖chi4PowHom (by linarith : 0 < σ) n‖) := by
  have hbase : Summable (fun n : ℕ => ((n : ℝ) ^ σ)⁻¹) := Real.summable_nat_rpow_inv.mpr hσ
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  change |chi4Real n * (n : ℝ) ^ (-σ)| ≤ ((n : ℝ) ^ σ)⁻¹
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _),
    Real.rpow_neg (Nat.cast_nonneg n)]
  exact mul_le_of_le_one_left (inv_nonneg.mpr (Real.rpow_nonneg (Nat.cast_nonneg n) _))
    (abs_chi4Real_le_one n)

/-- Factor of the convergent `q ≡ 3 mod 4` quadratic Euler product `P₃(σ)`. -/
noncomputable def P3_term (σ : ℝ) (q : ℕ) : ℝ :=
  if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1

/-- Convergent Euler product `P₃(σ) = ∏'_{q ≡ 3 mod 4} (1 - q^{-2σ})⁻¹`. -/
noncomputable def P3_prod (σ : ℝ) : ℝ :=
  ∏' q : ℕ, P3_term σ q

lemma P3_prod_one_eq :
    P3_prod 1 = ∏' q : ℕ, if q.Prime ∧ q % 4 = 3 then (1 - ((q : ℝ) ^ 2)⁻¹)⁻¹ else 1 := by
  unfold P3_prod P3_term
  congr 1; ext q
  split_ifs
  · rw [mul_one, Real.rpow_two]
  · rfl

lemma P3_term_pos {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) : 0 < P3_term σ q := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by
        have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hpow : (9 : ℝ) ≤ (q : ℝ) ^ (2 * σ) := by
      calc (9 : ℝ) = (3 : ℝ) ^ (2 : ℝ) := by norm_num
        _ ≤ (q : ℝ) ^ (2 : ℝ) := Real.rpow_le_rpow (by norm_num) hq3 (by norm_num)
        _ ≤ (q : ℝ) ^ (2 * σ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    have hinv : ((q : ℝ) ^ (2 * σ))⁻¹ ≤ 1 / 9 := by
      rw [one_div]; exact inv_anti₀ (by norm_num) hpow
    exact inv_pos.mpr (by linarith)
  · exact zero_lt_one

lemma P3_log_bounds {σ : ℝ} (hσ : 1 ≤ σ) (q : ℕ) :
    0 ≤ Real.log (P3_term σ q) ∧ Real.log (P3_term σ q) ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by
  unfold P3_term
  split_ifs with hq
  · have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
      have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
      exact_mod_cast this
    have hq2_pos : (0 : ℝ) < (q : ℝ) ^ 2 := by positivity
    have hpow_ge : (q : ℝ) ^ 2 ≤ (q : ℝ) ^ (2 * σ) := by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    set x : ℝ := ((q : ℝ) ^ (2 * σ))⁻¹
    have hx_pos : 0 < x := inv_pos.mpr (lt_of_lt_of_le hq2_pos hpow_ge)
    have hx_le_q2 : x ≤ ((q : ℝ) ^ 2)⁻¹ := inv_anti₀ hq2_pos hpow_ge
    have hx_half : x ≤ 1 / 2 := by
      have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
      calc x ≤ ((q : ℝ) ^ 2)⁻¹ := hx_le_q2
        _ ≤ (9 : ℝ)⁻¹ := inv_anti₀ (by norm_num) h9
        _ ≤ 1 / 2 := by norm_num
    have h1mx : 0 < 1 - x := by linarith
    have hinv_ge : 1 ≤ (1 - x)⁻¹ := one_le_inv₀ h1mx |>.mpr (by linarith)
    constructor
    · exact Real.log_nonneg hinv_ge
    · calc Real.log ((1 - x)⁻¹) ≤ (1 - x)⁻¹ - 1 := Real.log_le_sub_one_of_pos (inv_pos.mpr h1mx)
        _ = x / (1 - x) := by field_simp [h1mx.ne']; ring
        _ ≤ x / (1 / 2) := div_le_div_of_nonneg_left hx_pos.le (by norm_num) (by linarith)
        _ = 2 * x := by ring
        _ ≤ 2 * ((q : ℝ) ^ 2)⁻¹ := by linarith
  · rw [Real.log_one]
    exact ⟨le_rfl, by positivity⟩

lemma summable_log_P3_term {σ : ℝ} (hσ : 1 ≤ σ) :
    Summable (fun q : ℕ => Real.log (P3_term σ q)) := by
  have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
    (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
  exact hdom.of_nonneg_of_le (fun q => (P3_log_bounds hσ q).1) (fun q => (P3_log_bounds hσ q).2)

lemma P3_prod_eq_exp_tsum {σ : ℝ} (hσ : 1 ≤ σ) :
    P3_prod σ = Real.exp (∑' q : ℕ, Real.log (P3_term σ q)) :=
  (Real.rexp_tsum_eq_tprod (P3_term_pos hσ) (summable_log_P3_term hσ)).symm

lemma P3_prod_pos {σ : ℝ} (hσ : 1 ≤ σ) : 0 < P3_prod σ := by
  rw [P3_prod_eq_exp_tsum hσ]; exact Real.exp_pos _

lemma tendsto_P3_partial {σ : ℝ} (hσ : 1 ≤ σ) :
    Tendsto (fun N : ℕ => ∏ q ∈ range N, P3_term σ q) atTop (𝓝 (P3_prod σ)) := by
  have hprod : HasProd (P3_term σ) (P3_prod σ) := by
    rw [P3_prod_eq_exp_tsum hσ]
    exact Real.hasProd_of_hasSum_log (P3_term_pos hσ) (summable_log_P3_term hσ).hasSum
  exact hprod.tendsto_prod_nat

lemma tendsto_P3_prod_one : Tendsto P3_prod (𝓝[>] (1 : ℝ)) (𝓝 (P3_prod 1)) := by
  have hsum_lim : Tendsto (fun σ : ℝ => ∑' q : ℕ, Real.log (P3_term σ q))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑' q : ℕ, Real.log (P3_term 1 q))) := by
    have hdom : Summable (fun q : ℕ => 2 * ((q : ℝ) ^ 2)⁻¹) :=
      (Real.summable_nat_pow_inv.mpr one_lt_two).mul_left 2
    refine tendsto_tsum_of_dominated_convergence hdom (fun q => ?_) ?_
    · unfold P3_term
      split_ifs with hq
      · have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.1.ne_zero
        have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq.1.pos
        have hq3 : (3 : ℝ) ≤ (q : ℝ) := by
          have : 3 ≤ q := by have hp2 := hq.1.two_le; omega
          exact_mod_cast this
        have h1_pos : 0 < 1 - ((q : ℝ) ^ (2 * (1 : ℝ)))⁻¹ := by
          rw [mul_one, Real.rpow_two]
          have h9 : (9 : ℝ) ≤ (q : ℝ) ^ 2 := by nlinarith
          have : ((q : ℝ) ^ 2)⁻¹ ≤ 9⁻¹ := inv_anti₀ (by norm_num) h9
          linarith
        have hc : ContinuousAt (fun σ : ℝ => Real.log ((1 - ((q : ℝ) ^ (2 * σ))⁻¹)⁻¹)) 1 := by
          refine ContinuousAt.log ?_ (inv_ne_zero h1_pos.ne')
          refine ContinuousAt.inv₀ ?_ h1_pos.ne'
          refine continuousAt_const.sub (ContinuousAt.inv₀ ?_ (Real.rpow_pos_of_pos hq_pos _).ne')
          exact ContinuousAt.rpow continuousAt_const (continuousAt_const.mul continuousAt_id) (Or.inl hq0)
        exact hc.tendsto.mono_left nhdsWithin_le_nhds
      · exact tendsto_const_nhds
    · filter_upwards [self_mem_nhdsWithin] with σ hσ q
      have hσ1 : 1 ≤ σ := le_of_lt hσ
      rw [Real.norm_of_nonneg (P3_log_bounds hσ1 q).1]
      exact (P3_log_bounds hσ1 q).2
  have hexp_lim := (Real.continuous_exp.continuousAt.tendsto.comp hsum_lim)
  rw [← P3_prod_eq_exp_tsum le_rfl] at hexp_lim
  refine hexp_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with σ hσ
  exact (P3_prod_eq_exp_tsum (le_of_lt hσ)).symm

/-- Exact real Euler-product identity for `σ > 1`:
`F(σ)² * L(σ, χ₄) = (1 - 2^{-σ})⁻¹ * Re(ζ(σ)) * P₃(σ)`. -/
theorem euler_identity_real {σ : ℝ} (hσ : 1 < σ) :
    F_series σ ^ 2 * L4_series σ =
      (1 - (2 : ℝ) ^ (-σ))⁻¹ * (riemannZeta (σ : ℂ)).re * P3_prod σ := by
  have hσ0 : 0 < σ := by linarith
  have hF_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - noMod1Ind p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (F_series σ)) := by
    simpa [F_series, noMod1PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_noMod1PowHom hσ)
  have hL_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - chi4Real p * (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 (L4_series σ)) := by
    simpa [L4_series, chi4PowHom] using
      EulerProduct.eulerProduct_completely_multiplicative (summable_chi4PowHom hσ)
  have hZ_lim : Tendsto (fun N : ℕ => ∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹)
      atTop (𝓝 ((riemannZeta (σ : ℂ)).re)) := by
    have hZ_c := Complex.continuous_re.continuousAt.tendsto.comp
      (riemannZeta_eulerProduct (by simpa using hσ : 1 < (σ : ℂ).re))
    refine hZ_c.congr fun N => ?_
    have hprod_eq : ∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹ =
        ((∏ p ∈ Nat.primesBelow N, (1 - (p : ℝ) ^ (-σ))⁻¹ : ℝ) : ℂ) := by
      push_cast
      refine Finset.prod_congr rfl fun p _ => ?_
      have hcp : (((p : ℝ) ^ (-σ) : ℝ) : ℂ) = (p : ℂ) ^ (-(σ : ℂ)) := by
        rw [Complex.ofReal_cpow (Nat.cast_nonneg p)]; simp
      rw [← hcp]
    change (∏ p ∈ Nat.primesBelow N, (1 - (p : ℂ) ^ (-(σ : ℂ)))⁻¹).re = _
    rw [hprod_eq, Complex.ofReal_re]
  have hP3_lim := tendsto_P3_partial hσ.le
  have hLHS := (hF_lim.pow 2).mul hL_lim
  have hRHS := ((tendsto_const_nhds (x := (1 - (2 : ℝ) ^ (-σ))⁻¹)).mul hZ_lim).mul hP3_lim
  refine tendsto_nhds_unique hLHS (hRHS.congr' ?_)
  filter_upwards [eventually_ge_atTop 3] with N hN
  -- Rewrite P3 partial product as a product over primesBelow N
  have hP3_eq : ∏ q ∈ range N, P3_term σ q =
      ∏ p ∈ Nat.primesBelow N, if p % 4 = 3 then (1 - ((p : ℝ) ^ (2 * σ))⁻¹)⁻¹ else 1 := by
    rw [Nat.primesBelow, Finset.prod_filter]
    refine Finset.prod_congr rfl fun q _ => ?_
    unfold P3_term
    by_cases hp : q.Prime <;> by_cases h3 : q % 4 = 3 <;> simp [hp, h3]
  rw [hP3_eq]
  have h2_mem : 2 ∈ Nat.primesBelow N := Nat.mem_primesBelow.mpr ⟨by omega, Nat.prime_two⟩
  -- Pull the (1 - 2^{-σ})⁻¹ factor inside the product at p = 2
  have h2_factor : (1 - (2 : ℝ) ^ (-σ))⁻¹ =
      ∏ p ∈ Nat.primesBelow N, if p = 2 then (1 - (2 : ℝ) ^ (-σ))⁻¹ else 1 := by
    rw [Finset.prod_ite_eq', if_pos h2_mem]
  rw [h2_factor, ← Finset.prod_pow, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun p hp => ?_
  have hpr : p.Prime := (Nat.mem_primesBelow.mp hp).2
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
  have hps_lt1 : (p : ℝ) ^ (-σ) < 1 := by
    rw [Real.rpow_neg hp_pos.le]
    have h2le : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    have h1lt : (1 : ℝ) < (p : ℝ) ^ σ := Real.one_lt_rpow (by linarith) hσ0
    exact inv_lt_one_of_one_lt₀ h1lt
  have h1m_ne : 1 - (p : ℝ) ^ (-σ) ≠ 0 := by linarith
  have h1p_ne : 1 + (p : ℝ) ^ (-σ) ≠ 0 := by
    have : 0 < (p : ℝ) ^ (-σ) := Real.rpow_pos_of_pos hp_pos _
    linarith
  have h2pow : ((p : ℝ) ^ (2 * σ))⁻¹ = ((p : ℝ) ^ (-σ)) ^ 2 := by
    rw [← Real.rpow_neg hp_pos.le, ← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le]
    congr 1; ring
  rw [noMod1Ind_prime hpr]
  by_cases hp2 : p = 2
  · subst hp2
    have hc2 : chi4Real 2 = 0 := by unfold chi4Real; norm_num
    simp [hc2, sq]
  · have hodd : p % 2 = 1 := hpr.eq_two_or_odd.resolve_left hp2
    have hmod : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod with h1 | h3
    · have hc1 : chi4Real p = 1 := by unfold chi4Real; simp [h1]
      have hne3 : p % 4 ≠ 3 := by omega
      simp only [if_pos h1, if_neg hp2, if_neg hne3, hc1, zero_mul, sub_zero, inv_one, one_pow,
        one_mul, mul_one]
    · have hc3 : chi4Real p = -1 := by unfold chi4Real; simp [h3]
      have hne1 : p % 4 ≠ 1 := by omega
      simp only [if_neg hne1, if_neg hp2, if_pos h3, hc3, one_mul, neg_mul, sub_neg_eq_add]
      rw [h2pow]
      have hsq_ne : 1 - ((p : ℝ) ^ (-σ)) ^ 2 ≠ 0 := by
        have : 1 - ((p : ℝ) ^ (-σ)) ^ 2 = (1 - (p : ℝ) ^ (-σ)) * (1 + (p : ℝ) ^ (-σ)) := by ring
        rw [this]; exact mul_ne_zero h1m_ne h1p_ne
      field_simp [h1m_ne, h1p_ne, hsq_ne]
      ring

/-! ### Part 4.2: Asymptotic `√s * F(1 + s) → √π * zeroCutoffConstant` as `s → 0+` -/

lemma chi4Real_two_mul (k : ℕ) : chi4Real (2 * k) = 0 := by
  have h4 : (2 * k) % 4 = 0 ∨ (2 * k) % 4 = 2 := by omega
  unfold chi4Real; rcases h4 with h | h <;> simp [h]

lemma chi4Real_two_mul_add_one (k : ℕ) : chi4Real (2 * k + 1) = (-1 : ℝ) ^ k := by
  unfold chi4Real
  rcases Nat.even_or_odd k with ⟨j, rfl⟩ | ⟨j, rfl⟩
  · have h1 : (2 * (j + j) + 1) % 4 = 1 := by omega
    rw [if_pos h1, show j + j = 2 * j by omega, pow_mul]; norm_num
  · have h3 : (2 * (2 * j + 1) + 1) % 4 = 3 := by omega
    have hne1 : (2 * (2 * j + 1) + 1) % 4 ≠ 1 := by omega
    rw [if_neg hne1, if_pos h3, pow_succ, pow_mul]; norm_num

/-- Exact alternating-series representation `L4(σ) = ∑' k, (-1)^k * (2k+1)^{-σ}` for `σ > 1`. -/
lemma L4_series_eq_tsum_odd {σ : ℝ} (hσ : 1 < σ) :
    L4_series σ = ∑' k : ℕ, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
  unfold L4_series
  have hsum : Summable (fun n : ℕ => chi4Real n * (n : ℝ) ^ (-σ)) :=
    (summable_chi4PowHom hσ).of_norm
  have hodd_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) := by
    refine Summable.of_norm ?_
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul,
      Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hfin : ∀ N : ℕ, ∑ n ∈ range (2 * N), chi4Real n * (n : ℝ) ^ (-σ) =
      ∑ k ∈ range N, (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ) := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_succ, ih, chi4Real_two_mul, zero_mul, add_zero, chi4Real_two_mul_add_one]
  have h2N : Tendsto (fun N : ℕ => 2 * N) atTop atTop :=
    Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩
  have hL := hsum.hasSum.tendsto_sum_nat.comp h2N
  have hR := hodd_sum.hasSum.tendsto_sum_nat
  refine tendsto_nhds_unique (hL.congr fun N => hfin N) hR

/-- Elementary alternating-series bounds: for antitone summable `a`, `0 ≤ ∑' (-1)^k a_k ≤ a_0`. -/
lemma alternating_tsum_bounds {a : ℕ → ℝ} (ha_anti : Antitone a) (ha_nn : ∀ k, 0 ≤ a k)
    (ha_sum : Summable a) :
    0 ≤ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ∧ ∑' k : ℕ, (-1 : ℝ) ^ k * a k ≤ a 0 := by
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * a k) := by
    refine Summable.of_norm ?_
    refine ha_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (ha_nn k)]
  have heven_ge0 : ∀ N : ℕ, 0 ≤ ∑ k ∈ range (2 * N), (-1 : ℝ) ^ k * a k := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N) = 1 := by rw [pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N ≤ 2 * N + 1)]
  have hodd_lea0 : ∀ N : ℕ, ∑ k ∈ range (2 * N + 1), (-1 : ℝ) ^ k * a k ≤ a 0 := by
    intro N
    induction N with
    | zero => simp
    | succ N ih =>
      rw [show 2 * (N + 1) + 1 = (2 * N + 1) + 1 + 1 by omega,
        Finset.sum_range_succ, Finset.sum_range_succ]
      have h1 : (-1 : ℝ) ^ (2 * N + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
      have h2 : (-1 : ℝ) ^ (2 * N + 1 + 1) = 1 := by
        rw [show 2 * N + 1 + 1 = 2 * (N + 1) by omega, pow_mul]; norm_num
      rw [h1, h2]
      linarith [ha_anti (by omega : 2 * N + 1 ≤ 2 * N + 1 + 1)]
  have hlim := hterm_sum.hasSum.tendsto_sum_nat
  constructor
  · exact ge_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall heven_ge0)
  · exact le_of_tendsto (hlim.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun k hk => by omega⟩))
      (Eventually.of_forall hodd_lea0)

/-- Uniform alternating-series remainder bound for `L4_series σ` (`σ > 1`). -/
lemma abs_L4_sub_partial_le {σ : ℝ} (hσ : 1 < σ) (m : ℕ) :
    |L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)| ≤
      1 / ((4 * m + 1 : ℕ) : ℝ) := by
  let u : ℕ → ℝ := fun k => ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  have hu_pos : ∀ k, 0 < u k := fun k => Real.rpow_pos_of_pos (by positivity) _
  have hu_anti : Antitone u := by
    intro a b hab
    dsimp [u]
    rw [Real.rpow_neg (by positivity), Real.rpow_neg (by positivity)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : 2 * a + 1 ≤ 2 * b + 1))
        (by linarith))
  have hu_sum : Summable u := by
    have hbase : Summable (fun k : ℕ => (((k + 1 : ℕ) : ℝ) ^ σ)⁻¹) :=
      (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hσ)
    refine hbase.of_nonneg_of_le (fun k => (hu_pos k).le) fun k => ?_
    dsimp [u]; rw [Real.rpow_neg (Nat.cast_nonneg _)]
    exact inv_anti₀ (Real.rpow_pos_of_pos (by positivity) _)
      (Real.rpow_le_rpow (by positivity) (by exact_mod_cast (by omega : k + 1 ≤ 2 * k + 1)) (by linarith))
  have hterm_sum : Summable (fun k : ℕ => (-1 : ℝ) ^ k * u k) := by
    refine Summable.of_norm ?_
    refine hu_sum.congr fun k => ?_
    rw [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, Real.norm_of_nonneg (hu_pos k).le]
  have hdiff : L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * u k =
      ∑' k : ℕ, (-1 : ℝ) ^ k * u (k + 2 * m) := by
    rw [L4_series_eq_tsum_odd hσ, ← hterm_sum.sum_add_tsum_nat_add (2 * m)]
    have hsign : ∀ k : ℕ, (-1 : ℝ) ^ (k + 2 * m) = (-1 : ℝ) ^ k := fun k => by
      rw [pow_add, pow_mul]; norm_num
    simp_rw [hsign]; ring
  rw [hdiff]
  have hb := alternating_tsum_bounds
    (fun a b hab => hu_anti (by omega : a + 2 * m ≤ b + 2 * m))
    (fun k => (hu_pos (k + 2 * m)).le)
    ((summable_nat_add_iff (2 * m)).mpr hu_sum)
  have hu_le : u (0 + 2 * m) ≤ 1 / ((4 * m + 1 : ℕ) : ℝ) := by
    dsimp [u]
    rw [zero_add, show 2 * (2 * m) + 1 = 4 * m + 1 by omega, Real.rpow_neg (by positivity), one_div]
    have hge1 : (1 : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 4 * m + 1)
    have hpow : ((4 * m + 1 : ℕ) : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) ^ σ := by
      simpa using Real.rpow_le_rpow_of_exponent_le hge1 hσ.le
    exact inv_anti₀ (by positivity) hpow
  rw [abs_of_nonneg hb.1]
  exact le_trans hb.2 hu_le

/-- `L(σ, χ₄) → π / 4` as `σ → 1+`, proved directly from Leibniz's series + uniform alternating tail! -/
lemma tendsto_L4_series_pi_div_four :
    Tendsto L4_series (𝓝[>] (1 : ℝ)) (𝓝 (Real.pi / 4)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hleib : Tendsto (fun m : ℕ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
      atTop (𝓝 (Real.pi / 4)) :=
    Real.tendsto_sum_pi_div_four.comp (Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun a ha => by omega⟩)
  obtain ⟨m₁, hm₁⟩ := (Metric.tendsto_atTop.mp hleib) (ε / 3) (by positivity)
  obtain ⟨m₂, hm₂⟩ := exists_nat_gt (3 / ε)
  let m : ℕ := max m₁ m₂
  have htail : 1 / ((4 * m + 1 : ℕ) : ℝ) < ε / 3 := by
    have hm_gt : 3 / ε < ((4 * m + 1 : ℕ) : ℝ) := by
      have : (m₂ : ℝ) ≤ ((4 * m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (le_trans (le_max_right m₁ m₂) (by omega : m ≤ 4 * m + 1))
      linarith
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < ((4 * m + 1 : ℕ) : ℝ))]
    have h1 := (div_lt_iff₀ hε).mp hm_gt
    linarith
  have hleib_m : |∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4| < ε / 3 := by
    have := hm₁ m (le_max_left m₁ m₂)
    rwa [Real.dist_eq] at this
  have hfin_lim : Tendsto (fun σ : ℝ => ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ))
      (𝓝[>] (1 : ℝ)) (𝓝 (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)))) := by
    refine tendsto_finsetSum (range (2 * m)) fun k _ => ?_
    have hc : ContinuousAt (fun σ : ℝ => (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) 1 :=
      ContinuousAt.mul continuousAt_const
        (ContinuousAt.rpow continuousAt_const continuousAt_id.neg
          (Or.inl (Nat.cast_ne_zero.mpr (by omega))))
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hfin_ev : ∀ᶠ σ in 𝓝[>] (1 : ℝ),
      |(∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
       (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))| < ε / 3 := by
    have hlim := (Metric.tendsto_nhds.mp hfin_lim) (ε / 3) (by positivity)
    filter_upwards [hlim] with σ hσ
    rw [Real.dist_eq] at hσ
    have heq : ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-(1 : ℝ)) =
        ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.rpow_neg_one, ← div_eq_mul_inv]; push_cast; rfl
    rwa [heq] at hσ
  filter_upwards [self_mem_nhdsWithin, hfin_ev] with σ hσ hfin
  rw [Real.dist_eq]
  have h1 := abs_L4_sub_partial_le hσ m
  set A := L4_series σ - ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)
  set B := (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k * ((2 * k + 1 : ℕ) : ℝ) ^ (-σ)) -
      (∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1))
  set C := ∑ k ∈ range (2 * m), (-1 : ℝ) ^ k / (2 * (k : ℝ) + 1) - Real.pi / 4
  have hsum_abc : L4_series σ - Real.pi / 4 = A + B + C := by dsimp [A, B, C]; ring
  rw [hsum_abc]
  have ht1 := abs_add_le (A + B) C
  have ht2 := abs_add_le A B
  linarith

/-- Key Laplace/Dirichlet asymptotic: `√s * F(1 + s) → √π * zeroCutoffConstant` as `s → 0+`. -/
theorem tendsto_sqrt_mul_F :
    Tendsto (fun s : ℝ => Real.sqrt s * F_series (1 + s))
      (𝓝[>] (0 : ℝ)) (𝓝 (Real.sqrt Real.pi * zeroCutoffConstant)) := by
  have hshift : Tendsto (fun s : ℝ => (1 : ℝ) + s) (𝓝[>] (0 : ℝ)) (𝓝[>] (1 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hid
    · filter_upwards [self_mem_nhdsWithin] with s hs; simp [Set.mem_Ioi]; linarith [Set.mem_Ioi.mp hs]
  have hzeta_real : Tendsto (fun σ : ℝ => (σ - 1) * (riemannZeta (σ : ℂ)).re) (𝓝[>] (1 : ℝ)) (𝓝 1) := by
    have hmap : Tendsto (fun σ : ℝ => (σ : ℂ)) (𝓝[>] (1 : ℝ)) (𝓝[≠] (1 : ℂ)) := by
      refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        (Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds) ?_
      filter_upwards [self_mem_nhdsWithin] with σ hσ
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      intro heq
      have := congr_arg Complex.re heq
      simp at this; linarith [Set.mem_Ioi.mp hσ]
    have hres := Complex.continuous_re.continuousAt.tendsto.comp (riemannZeta_residue_one.comp hmap)
    simpa [Function.comp_def] using hres
  have htwo_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) (𝓝[>] (1 : ℝ)) (𝓝 2) := by
    have hc : ContinuousAt (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹) 1 := by
      refine ContinuousAt.inv₀ ?_ (by norm_num)
      exact continuousAt_const.sub (ContinuousAt.rpow continuousAt_const continuousAt_id.neg (Or.inl (by norm_num)))
    have hval : (1 - (2 : ℝ) ^ (-(1 : ℝ)))⁻¹ = 2 := by norm_num
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (1 : ℝ)))
    rwa [hval] at h1
  have hnum_lim : Tendsto (fun σ : ℝ => (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * P3_prod σ)
      (𝓝[>] (1 : ℝ)) (𝓝 (2 * 1 * P3_prod 1)) :=
    (htwo_lim.mul hzeta_real).mul tendsto_P3_prod_one
  have hpi4_ne : Real.pi / 4 ≠ 0 := by positivity
  have hsq_lim : Tendsto (fun σ : ℝ => (σ - 1) * F_series σ ^ 2)
      (𝓝[>] (1 : ℝ)) (𝓝 ((2 * 1 * P3_prod 1) / (Real.pi / 4))) := by
    have hdiv := hnum_lim.div tendsto_L4_series_pi_div_four hpi4_ne
    have hL_ne : ∀ᶠ σ in 𝓝[>] (1 : ℝ), L4_series σ ≠ 0 :=
      tendsto_L4_series_pi_div_four.eventually_ne hpi4_ne
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin, hL_ne] with σ hσ hL0
    dsimp only [Pi.div_apply]
    have heul := euler_identity_real hσ
    have hmul : (σ - 1) * (F_series σ ^ 2 * L4_series σ) =
        (1 - (2 : ℝ) ^ (-σ))⁻¹ * ((σ - 1) * (riemannZeta (σ : ℂ)).re) * P3_prod σ := by
      rw [heul]; ring
    rw [← hmul]
    field_simp [hL0]
  have hsq_s := hsq_lim.comp hshift
  have hsqrt_s := Real.continuous_sqrt.continuousAt.tendsto.comp hsq_s
  have htarget : Real.sqrt ((2 * 1 * P3_prod 1) / (Real.pi / 4)) = Real.sqrt Real.pi * zeroCutoffConstant := by
    unfold zeroCutoffConstant
    rw [← P3_prod_one_eq]
    have hP3_nn : 0 ≤ P3_prod 1 := (P3_prod_pos le_rfl).le
    have hpi_pos : 0 < Real.pi := Real.pi_pos
    have hrew : (2 * 1 * P3_prod 1) / (Real.pi / 4) = 8 * P3_prod 1 / Real.pi := by ring
    rw [hrew, Real.sqrt_div (by positivity : 0 ≤ 8 * P3_prod 1)]
    have hsqpi : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt hpi_pos.le
    have hsqpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr hpi_pos).ne'
    field_simp [hpi_pos.ne', hsqpi_ne]
    rw [sq, hsqpi]
  rw [htarget] at hsqrt_s
  refine hsqrt_s.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hF_nn : 0 ≤ F_series (1 + s) :=
    tsum_nonneg fun n => mul_nonneg (noMod1Ind_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  simp only [Function.comp_def, add_sub_cancel_left]
  rw [Real.sqrt_mul hs_pos.le, Real.sqrt_sq hF_nn]

/-! ### Part 4.3: Karamata's 1931 Real Tauberian Theorem for `∑_{n ≤ X} a(n) / n` -/

/-- Harmonic weight `w(n) = a(n) / n` for `n ≥ 1`, `0` for `n = 0`. -/
noncomputable def noMod1Harm (n : ℕ) : ℝ :=
  if n = 0 then 0 else noMod1Ind n / (n : ℝ)

lemma noMod1Harm_nonneg (n : ℕ) : 0 ≤ noMod1Harm n := by
  unfold noMod1Harm; split_ifs
  · exact le_rfl
  · exact div_nonneg (noMod1Ind_nonneg n) (Nat.cast_nonneg n)

lemma F_series_eq_tsum_harm_exp {s : ℝ} (hs : 0 < s) :
    F_series (1 + s) = ∑' n : ℕ, noMod1Harm n * Real.exp (-s * Real.log n) := by
  unfold F_series
  congr 1; ext n
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

lemma summable_noMod1Harm_mul_exp {s : ℝ} (hs : 0 < s) :
    Summable (fun n : ℕ => noMod1Harm n * Real.exp (-s * Real.log n)) := by
  have hsum := (summable_noMod1PowHom (by linarith : 1 < 1 + s)).of_norm
  refine hsum.congr fun n => ?_
  change noMod1Ind n * (n : ℝ) ^ (-(1 + s)) = noMod1Harm n * Real.exp (-s * Real.log n)
  by_cases hn : n = 0
  · subst hn
    rw [Nat.cast_zero, Real.zero_rpow (by linarith : -(1 + s) ≠ 0)]
    simp [noMod1Harm]
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    simp only [noMod1Harm, if_neg hn]
    rw [Real.rpow_def_of_pos hn_pos, div_eq_mul_inv, mul_assoc]
    congr 1
    calc Real.exp (Real.log n * -(1 + s))
        = Real.exp (-Real.log n) * Real.exp (-s * Real.log n) := by
            rw [← Real.exp_add]; congr 1; ring
      _ = (n : ℝ)⁻¹ * Real.exp (-s * Real.log n) := by
            rw [Real.exp_neg, Real.exp_log hn_pos]

/-- Moment identity for every monomial `x^k`:
`√s * ∑' n, w(n) * e^{-(k+1) s log n} → zeroCutoffConstant * ∫_0^∞ u^{-1/2} e^{-u} (e^{-u})^k du`. -/
lemma karamata_monomial (k : ℕ) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hint : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k =
      Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1) := by
    have hrew : ∀ u : ℝ, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k =
        u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-(((k : ℝ) + 1) * u)) := by
      intro u
      rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, mul_assoc]
      congr 1
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      congr 1; ring
    simp_rw [hrew]
    rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num : (0 : ℝ) < 1 / 2) hk_pos,
      Real.Gamma_one_half_eq, Real.div_rpow zero_le_one hk_pos.le, Real.one_rpow, ← Real.sqrt_eq_rpow]
    ring
  rw [hint]
  have hscale : Tendsto (fun s : ℝ => ((k : ℝ) + 1) * s) (𝓝[>] (0 : ℝ)) (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hid : Tendsto (fun s : ℝ => s) (𝓝[>] (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        (continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds
      simpa using (tendsto_const_nhds (x := (k : ℝ) + 1)).mul hid
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact mul_pos hk_pos hs
  have hcomp := (tendsto_sqrt_mul_F.comp hscale).const_mul (1 / Real.sqrt ((k : ℝ) + 1))
  have hlim_eq : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt Real.pi * zeroCutoffConstant) =
      zeroCutoffConstant * (Real.sqrt Real.pi / Real.sqrt ((k : ℝ) + 1)) := by ring
  rw [hlim_eq] at hcomp
  refine hcomp.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hks_pos : 0 < ((k : ℝ) + 1) * s := mul_pos hk_pos hs_pos
  simp only [Function.comp_def]
  rw [F_series_eq_tsum_harm_exp hks_pos, Real.sqrt_mul hk_pos.le]
  have hsq_ne : Real.sqrt ((k : ℝ) + 1) ≠ 0 := (Real.sqrt_pos.mpr hk_pos).ne'
  have hpref : 1 / Real.sqrt ((k : ℝ) + 1) * (Real.sqrt ((k : ℝ) + 1) * Real.sqrt s) = Real.sqrt s := by
    field_simp [hsq_ne]
  rw [← mul_assoc, hpref]
  congr 1; congr 1; ext n; congr 1
  rw [← Real.exp_nat_mul, ← Real.exp_add]
  congr 1; ring

/-- Karamata limit for any real polynomial `P : ℝ[X]`. -/
lemma karamata_polynomial (P : ℝ[X]) :
    Tendsto (fun s : ℝ => Real.sqrt s *
        ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n))))
      (𝓝[>] (0 : ℝ))
      (𝓝 (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)))) := by
  have hint_mono : ∀ k : ℕ, IntegrableOn (fun u : ℝ =>
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) (Set.Ioi 0) volume := by
    intro k
    have hdom : IntegrableOn (fun u : ℝ => u ^ (((1 / 2 : ℝ) - 1)) * Real.exp (-u)) (Set.Ioi 0) volume :=
      (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
        (fun u _ => mul_comm _ _) measurableSet_Ioi
    have hmeas : AEStronglyMeasurable (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k)
        (volume.restrict (Set.Ioi 0)) :=
      (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        ((Real.continuous_exp.measurable.comp measurable_id.neg).pow_const k)).aestronglyMeasurable
    refine Integrable.mono' hdom hmeas ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])
    have hu_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) := Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _
    rw [Real.norm_of_nonneg (by positivity), show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]
    exact mul_le_of_le_one_right (mul_nonneg hu_nn (Real.exp_pos _).le)
      (pow_le_one₀ (Real.exp_pos _).le hexp_le1)
  have hfin_lim : Tendsto (fun s : ℝ => ∑ k ∈ P.support, P.coeff k *
      (Real.sqrt s * ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k))) :=
    tendsto_finsetSum P.support fun k _ => (karamata_monomial k).const_mul (P.coeff k)
  have hRHS_eq : ∑ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * P.eval (Real.exp (-u)) := by
    have h1 : ∀ k ∈ P.support, P.coeff k * (zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) =
        zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
          P.coeff k * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * (Real.exp (-u)) ^ k) := by
      intro k _; rw [integral_const_mul]; ring
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, ← integral_finsetSum P.support
      (fun k _ => (hint_mono k).const_mul (P.coeff k))]
    congr 1; refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
    rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    ring
  rw [hRHS_eq] at hfin_lim
  refine hfin_lim.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s hs
  have hs_pos : 0 < s := hs
  have hsum_k : ∀ k : ℕ, Summable (fun n : ℕ =>
      P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k))) := by
    intro k
    have hbase := summable_noMod1Harm_mul_exp (mul_pos (by positivity : (0 : ℝ) < (k : ℝ) + 1) hs_pos)
    refine (hbase.mul_left (P.coeff k)).congr fun n => ?_
    congr 1; congr 1
    rw [← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
  have hLHS1 : ∑ k ∈ P.support, P.coeff k * (Real.sqrt s *
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) =
      Real.sqrt s * ∑ k ∈ P.support,
        ∑' n : ℕ, P.coeff k * (noMod1Harm n * (Real.exp (-s * Real.log n) * (Real.exp (-s * Real.log n)) ^ k)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [tsum_mul_left]; ring
  rw [hLHS1, ← Summable.tsum_finsetSum (fun k _ => hsum_k k)]
  congr 1; congr 1; ext n
  rw [Polynomial.eval_eq_sum, Polynomial.sum_def, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  ring

/-- Helper: `∫ u in Ioc 0 1, u ^ (-1/2) = 2`. -/
lemma integral_rpow_neg_half_Ioc_zero_one :
    ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) = 2 := by
  rw [← intervalIntegral.integral_of_le zero_le_one]
  have h := integral_rpow (a := (0 : ℝ)) (b := 1) (r := -1 / 2) (Or.inl (by norm_num))
  simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using h

lemma karamata_dom_int :
    IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) (Set.Ioi 0) volume := by
  have h1 := (Real.GammaIntegral_convergent (by norm_num : (0 : ℝ) < 1 / 2)).congr_fun
    (fun u _ => mul_comm _ _) measurableSet_Ioi
  refine h1.congr_fun (fun u _ => ?_) measurableSet_Ioi
  rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num]

lemma karamata_dom_val :
    ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) = Real.sqrt Real.pi := by
  have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 / 2) (r := 1) (by norm_num) zero_lt_one
  have hrew : (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) =
      (fun u : ℝ => u ^ ((1 / 2 : ℝ) - 1) * Real.exp (-(1 * u))) := by
    ext u; rw [show (1 / 2 : ℝ) - 1 = -1 / 2 by norm_num, one_mul]
  rw [hrew, h1, Real.Gamma_one_half_eq]
  norm_num

/-- Upper Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_upper_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PUp : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, (if Real.exp (-1) ≤ x then x⁻¹ else 0) ≤ PUp.eval x) ∧
      zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 * zeroCutoffConstant + ε / 2 := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    have hP3 := P3_prod_pos le_rfl
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_up : Tendsto (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => Real.exp 1 * (-Real.log (e1 - δ) - 1)) 0 := by
      refine continuousAt_const.mul ((ContinuousAt.log (continuousAt_const.sub continuousAt_id)
        (by simp [Real.exp_ne_zero])).neg.sub continuousAt_const)
    have h0 : Real.exp 1 * (-Real.log (e1 - 0) - 1) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < e1 / 2 ∧
      Real.exp 1 * (-Real.log (e1 - δ) - 1) < ε / (4 * zeroCutoffConstant) := by
    have h1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < e1 / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h3 := hlim_up.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    filter_upwards [self_mem_nhdsWithin, h1, h3] with δ h0 ha hc
    exact ⟨h0, ha, hc⟩
  obtain ⟨δ, hδ_pos, hδ_e1, herr_up⟩ := hev_δ.exists
  let gUp : ℝ → ℝ := fun x =>
    if x ≤ e1 - δ then 0
    else if x ≤ e1 then Real.exp 1 * ((x - (e1 - δ)) / δ)
    else x⁻¹
  have hgUp_nn : ∀ x : ℝ, 0 < x → 0 ≤ gUp x := fun x hx => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgUp_le_e : ∀ x : ℝ, 0 < x → gUp x ≤ Real.exp 1 := fun x _ => by
    dsimp [gUp]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (Real.exp_pos 1).le
        _ = Real.exp 1 := mul_one _
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (le_of_not_ge h2)
  have hgUp_cont : ContinuousOn gUp (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min (Real.exp 1 * ((x - (e1 - δ)) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gUp]
    split_ifs with hx1 hx2
    · have hle0 : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos 1).le
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 - δ < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) :=
        mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ x⁻¹ := by
        have hfrac : (x - (e1 - δ)) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have he_inv : Real.exp 1 ≤ x⁻¹ := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ (by linarith) hx2
        calc Real.exp 1 * ((x - (e1 - δ)) / δ) ≤ Real.exp 1 * 1 :=
              mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
          _ = Real.exp 1 := mul_one _
          _ ≤ x⁻¹ := he_inv
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := by
        have hfrac : 1 ≤ (x - (e1 - δ)) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ Real.exp 1 := by
          rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
          exact inv_anti₀ he1_pos hgt.le
        calc x⁻¹ ≤ Real.exp 1 := hinv_le
          _ = Real.exp 1 * 1 := (mul_one _).symm
          _ ≤ Real.exp 1 * ((x - (e1 - δ)) / δ) := mul_le_mul_of_nonneg_left hfrac (Real.exp_pos 1).le
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgu_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, (if e1 ≤ x then x⁻¹ else 0) ≤ gUp x := fun x _ => by
    dsimp [gUp]
    by_cases h1 : x ≤ e1 - δ
    · have hne : ¬ e1 ≤ x := by linarith
      simp [h1, hne]
    · by_cases h2 : x ≤ e1
      · by_cases h3 : e1 ≤ x
        · have hx_eq : x = e1 := le_antisymm h2 h3
          subst hx_eq
          simp only [if_neg h1, if_pos le_rfl, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
          simp [e1, Real.exp_neg]
        · simp only [if_neg h1, if_pos h2, if_neg h3]
          exact mul_nonneg (Real.exp_pos 1).le (div_nonneg (by linarith) hδ_pos.le)
      · have h3 : e1 ≤ x := le_of_not_ge h2
        simp [h1, h2, h3]
  have hint_up : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gUp :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgUp_nn _ (Real.exp_pos (-u))
      have hle := hgUp_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gUp_le : ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤ 2 + ε / (4 * zeroCutoffConstant) := by
    let b : ℝ := -Real.log (e1 - δ)
    have hb_gt1 : 1 < b := by
      have hlt : Real.log (e1 - δ) < -1 := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log (by linarith) (by linarith)
      dsimp [b]; linarith
    have hint_Ioc01 := hint_up.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) 1) => hu.1)
    have hint_Ioi1 := hint_up.mono_set (Set.Ioi_subset_Ioi zero_le_one)
    have hint_Ioc1b := hint_Ioi1.mono_set (fun u (hu : u ∈ Set.Ioc (1 : ℝ) b) => hu.1)
    have hint_Ioib := hint_Ioi1.mono_set (Set.Ioi_subset_Ioi hb_gt1.le)
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ Set.Ioi 1 := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ 1; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsplit2 : Set.Ioi (1 : ℝ) = Set.Ioc 1 b ∪ Set.Ioi b := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ b; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hsub1 : ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 2 := by
      calc ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          = ∫ u in Set.Ioc (0 : ℝ) 1, u ^ ((-1 / 2 : ℝ)) := by
            refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
            have hge : e1 ≤ Real.exp (-u) := Real.exp_le_exp.mpr (by linarith [hu.2])
            have heq_gUp : gUp (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
              dsimp [gUp]; split_ifs with h1 h2
              · exfalso; linarith
              · have hx_eq : Real.exp (-u) = e1 := le_antisymm h2 hge
                rw [hx_eq, show (e1 - (e1 - δ)) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
                simp [e1, Real.exp_neg]
              · rfl
            rw [heq_gUp, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
        _ = 2 := integral_rpow_neg_half_Ioc_zero_one
    have hsub3 : ∫ u in Set.Ioi b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun u hu => ?_
      have hle : Real.exp (-u) ≤ e1 - δ := by
        rw [← Real.exp_log (by linarith : 0 < e1 - δ)]
        exact Real.exp_le_exp.mpr (by linarith [Set.mem_Ioi.mp hu])
      simp [gUp, hle]
    have hsub2 : ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) ≤
        Real.exp 1 * (b - 1) := by
      calc ∫ u in Set.Ioc 1 b, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
          ≤ ∫ _u in Set.Ioc 1 b, Real.exp 1 := by
            refine setIntegral_mono_on hint_Ioc1b (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu1 : 1 ≤ u := hu.1.le
            have hrpow_le1 : u ^ ((-1 / 2 : ℝ)) ≤ 1 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              exact inv_le_one_of_one_le₀ (Real.one_le_rpow hu1 (by norm_num))
            have hexp_le1 : Real.exp (-u) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
            have hle1 : u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 := by
              calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) ≤ 1 * 1 :=
                    mul_le_mul hrpow_le1 hexp_le1 (Real.exp_pos _).le zero_le_one
                _ = 1 := one_mul 1
            calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))
                ≤ 1 * Real.exp 1 := mul_le_mul hle1 (hgUp_le_e _ (Real.exp_pos (-u)))
                  (hgUp_nn _ (Real.exp_pos (-u))) zero_le_one
              _ = Real.exp 1 := one_mul _
        _ = Real.exp 1 * (b - 1) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le hb_gt1.le, smul_eq_mul, mul_comm]
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc01 hint_Ioi1, hsub1, hsplit2,
      setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
        measurableSet_Ioi hint_Ioc1b hint_Ioib, hsub3, add_zero]
    linarith [herr_up]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PUp, hPUp⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gUp x + η) (hgUp_cont.add continuousOn_const) η hη_pos
  refine ⟨PUp, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPUp x hx)).1
    linarith [hgu_ge x hx]
  · have hPUp_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, PUp.eval x ≤ gUp x + 2 * η := fun x hx => by
      have h1 := (abs_lt.mp (hPUp x hx)).2; linarith
    have hint_PUp : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PUp.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PUp.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PUp.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hle : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
        2 * η * Real.sqrt Real.pi := by
      have hrhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u))) +
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gUp (Real.exp (-u)) +
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_add hint_up (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hrhs]
      refine setIntegral_mono_on hint_PUp (hint_up.add (karamata_dom_int.const_mul (2 * η)))
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPUp_le _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PUp.eval (Real.exp (-u)) ≤
        2 + ε / (4 * zeroCutoffConstant) + 2 * η * Real.sqrt Real.pi := by linarith [hle, hint_gUp_le]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Lower Weierstrass polynomial approximation to `x ↦ 1_{[e⁻¹, 1]}(x) / x` on `[0, 1]`. -/
lemma karamata_lower_poly {ε : ℝ} (hε : 0 < ε) :
    ∃ PLo : ℝ[X],
      (∀ x ∈ Set.Icc (0 : ℝ) 1, PLo.eval x ≤ (if Real.exp (-1) ≤ x then x⁻¹ else 0)) ∧
      2 * zeroCutoffConstant - ε / 2 ≤ zeroCutoffConstant * ∫ u in Set.Ioi (0 : ℝ),
        u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    have hP3 := P3_prod_pos le_rfl
    exact div_pos (Real.sqrt_pos.mpr (by positivity)) Real.pi_pos
  let e1 : ℝ := Real.exp (-1)
  have he1_pos : 0 < e1 := Real.exp_pos (-1)
  have he1_lt1 : e1 < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hlim_lo : Tendsto (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    have hc : ContinuousAt (fun δ : ℝ => 2 * Real.exp 1 * (1 + Real.log (e1 + δ))) 0 := by
      refine continuousAt_const.mul (continuousAt_const.add
        (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [he1_pos.ne'])))
    have h0 : 2 * Real.exp 1 * (1 + Real.log (e1 + 0)) = 0 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hlim_loglo : Tendsto (fun δ : ℝ => -Real.log (e1 + δ)) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
    have hc : ContinuousAt (fun δ : ℝ => -Real.log (e1 + δ)) 0 :=
      (ContinuousAt.log (continuousAt_const.add continuousAt_id) (by simp [Real.exp_ne_zero])).neg
    have h0 : -Real.log (e1 + 0) = 1 := by simp [e1, Real.log_exp]
    have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    rwa [h0] at h1
  have hev_δ : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      0 < δ ∧ δ < (1 - e1) / 2 ∧
      2 * Real.exp 1 * (1 + Real.log (e1 + δ)) < ε / (4 * zeroCutoffConstant) ∧
      (1 / 2 : ℝ) < -Real.log (e1 + δ) := by
    have h2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ < (1 - e1) / 2 :=
      ((continuous_id.continuousAt (x := (0 : ℝ))).tendsto.mono_left nhdsWithin_le_nhds).eventually
        (Iio_mem_nhds (by simp; linarith))
    have h4 := hlim_lo.eventually (Iio_mem_nhds (by positivity : 0 < ε / (4 * zeroCutoffConstant)))
    have h5 := hlim_loglo.eventually (Ioi_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1))
    filter_upwards [self_mem_nhdsWithin, h2, h4, h5] with δ h0 hb hd he
    exact ⟨h0, hb, hd, he⟩
  obtain ⟨δ, hδ_pos, hδ_1me1, herr_lo, hlog_half⟩ := hev_δ.exists
  let gLo : ℝ → ℝ := fun x =>
    if x ≤ e1 then 0
    else if x ≤ e1 + δ then (e1 + δ)⁻¹ * ((x - e1) / δ)
    else x⁻¹
  have hgLo_nn : ∀ x : ℝ, 0 < x → 0 ≤ gLo x := fun x hx => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact le_rfl
    · exact mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
    · exact inv_nonneg.mpr hx.le
  have hgLo_le_e : ∀ x : ℝ, 0 < x → gLo x ≤ Real.exp 1 := fun x _ => by
    dsimp [gLo]; split_ifs with h1 h2
    · exact (Real.exp_pos 1).le
    · have hinv : (e1 + δ)⁻¹ ≤ Real.exp 1 := by
        rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
        exact inv_anti₀ he1_pos (by linarith)
      calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left ((div_le_one hδ_pos).mpr (by linarith)) (inv_nonneg.mpr (by linarith))
        _ = (e1 + δ)⁻¹ := mul_one _
        _ ≤ Real.exp 1 := hinv
    · rw [show Real.exp 1 = e1⁻¹ by simp [e1, Real.exp_neg]]
      exact inv_anti₀ he1_pos (by linarith [not_le.mp h2])
  have hgLo_cont : ContinuousOn gLo (Set.Icc 0 1) := by
    have h1 : Continuous (fun x : ℝ =>
        max 0 (min ((e1 + δ)⁻¹ * ((x - e1) / δ)) (max x (e1 / 2))⁻¹)) := by
      refine continuous_const.max (Continuous.min ?_ ?_)
      · exact continuous_const.mul ((continuous_id.sub continuous_const).div_const δ)
      · exact Continuous.inv₀ (continuous_id.max continuous_const)
          (fun x => (lt_of_lt_of_le (by linarith : 0 < e1 / 2) (le_max_right x (e1 / 2))).ne')
    refine h1.continuousOn.congr fun x _ => ?_
    dsimp [gLo]
    split_ifs with hx1 hx2
    · have hle0 : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (by linarith))
          (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ_pos.le)
      exact (max_eq_left (le_trans (min_le_left _ _) hle0)).symm
    · have hgt : e1 < x := lt_of_not_ge hx1
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hnn : 0 ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) :=
        mul_nonneg (inv_nonneg.mpr (by linarith)) (div_nonneg (by linarith) hδ_pos.le)
      have hle_inv : (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ x⁻¹ := by
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv_le : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) hx2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ = (e1 + δ)⁻¹ := mul_one _
          _ ≤ x⁻¹ := hinv_le
      rw [min_eq_left hle_inv, max_eq_right hnn]
    · have hgt : e1 + δ < x := lt_of_not_ge hx2
      rw [max_eq_left (by linarith : e1 / 2 ≤ x)]
      have hge_inv : x⁻¹ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := by
        have hfrac : 1 ≤ (x - e1) / δ := (one_le_div hδ_pos).mpr (by linarith)
        have hinv_le : x⁻¹ ≤ (e1 + δ)⁻¹ := inv_anti₀ (by linarith) hgt.le
        calc x⁻¹ ≤ (e1 + δ)⁻¹ := hinv_le
          _ = (e1 + δ)⁻¹ * 1 := (mul_one _).symm
          _ ≤ (e1 + δ)⁻¹ * ((x - e1) / δ) := mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
      rw [min_eq_right hge_inv, max_eq_right (inv_nonneg.mpr (by linarith))]
  have hgl_le : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x ≤ (if e1 ≤ x then x⁻¹ else 0) := fun x _ => by
    dsimp [gLo]
    by_cases h1 : x ≤ e1
    · rw [if_pos h1]; split_ifs with h3
      · exact inv_nonneg.mpr (by linarith)
      · exact le_rfl
    · have h3 : e1 ≤ x := le_of_not_ge h1
      rw [if_neg h1, if_pos h3]
      by_cases h2 : x ≤ e1 + δ
      · rw [if_pos h2]
        have hfrac : (x - e1) / δ ≤ 1 := (div_le_one hδ_pos).mpr (by linarith)
        have hinv : (e1 + δ)⁻¹ ≤ x⁻¹ := inv_anti₀ (by linarith) h2
        calc (e1 + δ)⁻¹ * ((x - e1) / δ) ≤ (e1 + δ)⁻¹ * 1 :=
              mul_le_mul_of_nonneg_left hfrac (inv_nonneg.mpr (by linarith))
          _ ≤ x⁻¹ := by linarith
      · rw [if_neg h2]
  have hint_lo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)))
      (Set.Ioi 0) volume := by
    refine Integrable.mono' (karamata_dom_int.const_mul (Real.exp 1)) ?_ ?_
    · have hm : Measurable gLo :=
        measurable_const.ite measurableSet_Iic
          ((measurable_const.mul ((measurable_id.sub measurable_const).div_const δ)).ite
            measurableSet_Iic measurable_inv)
      exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
        (hm.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
      have hnn := hgLo_nn _ (Real.exp_pos (-u))
      have hle := hgLo_le_e _ (Real.exp_pos (-u))
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      rw [Real.norm_of_nonneg (mul_nonneg hbase_nn hnn)]
      have := mul_le_mul_of_nonneg_left hle hbase_nn
      linarith
  have hint_gLo_ge : 2 - ε / (4 * zeroCutoffConstant) ≤ ∫ u in Set.Ioi (0 : ℝ),
      u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
    let a : ℝ := -Real.log (e1 + δ)
    have ha_lt1 : a < 1 := by
      have hgt : -1 < Real.log (e1 + δ) := by
        rw [← Real.log_exp (-1)]; exact Real.log_lt_log he1_pos (by linarith)
      dsimp [a]; linarith
    have ha_half : (1 / 2 : ℝ) < a := hlog_half
    have hsplit1 : Set.Ioi (0 : ℝ) = Set.Ioc 0 a ∪ Set.Ioi a := by
      ext u; simp only [Set.mem_Ioi, Set.mem_union, Set.mem_Ioc]
      constructor
      · intro hu; by_cases h1 : u ≤ a; exact Or.inl ⟨hu, h1⟩; exact Or.inr (lt_of_not_ge h1)
      · rintro (h | h); exact h.1; linarith
    have hint_Ioc0a := hint_lo.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => hu.1)
    have hint_Ioia := hint_lo.mono_set (Set.Ioi_subset_Ioi (by linarith : (0 : ℝ) ≤ a))
    have hge_part2 : 0 ≤ ∫ u in Set.Ioi a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) := by
      refine setIntegral_nonneg measurableSet_Ioi fun u hu => ?_
      exact mul_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith [Set.mem_Ioi.mp hu]) _)
        (Real.exp_pos _).le) (hgLo_nn _ (Real.exp_pos (-u)))
    have hpart1 : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) =
        ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioc fun u hu => ?_
      have hge : e1 + δ ≤ Real.exp (-u) := by
        rw [← Real.exp_log (by linarith : 0 < e1 + δ)]
        exact Real.exp_le_exp.mpr (by linarith [hu.2])
      have heq_gLo : gLo (Real.exp (-u)) = (Real.exp (-u))⁻¹ := by
        dsimp [gLo]; split_ifs with h1 h2
        · exfalso; linarith
        · have hx_eq : Real.exp (-u) = e1 + δ := le_antisymm h2 hge
          rw [hx_eq, show (e1 + δ - e1) / δ = 1 by field_simp [hδ_pos.ne']; ring, mul_one]
        · rfl
      rw [heq_gLo, mul_assoc, mul_inv_cancel₀ (Real.exp_pos (-u)).ne', mul_one]
    have hdiff_int : ∫ u in Set.Ioc (0 : ℝ) a, u ^ ((-1 / 2 : ℝ)) =
        2 - ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc 0 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      have hsp : Set.Ioc (0 : ℝ) 1 = Set.Ioc 0 a ∪ Set.Ioc a 1 := by
        ext u; simp only [Set.mem_Ioc, Set.mem_union]
        constructor
        · rintro ⟨h1, h2⟩; by_cases ha' : u ≤ a; exact Or.inl ⟨h1, ha'⟩; exact Or.inr ⟨lt_of_not_ge ha', h2⟩
        · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩); exact ⟨h1, by linarith⟩; exact ⟨by linarith, h2⟩
      have hdisj : Disjoint (Set.Ioc (0 : ℝ) a) (Set.Ioc a 1) := by
        rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, h2.1]
      have hadd := setIntegral_union hdisj measurableSet_Ioc
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc (0 : ℝ) a) => ⟨hu.1, by linarith [hu.2]⟩))
        (hu_int.mono_set (fun u (hu : u ∈ Set.Ioc a 1) => ⟨by linarith [hu.1], hu.2⟩))
      rw [← hsp, integral_rpow_neg_half_Ioc_zero_one] at hadd
      linarith
    have hgap_le : ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ)) ≤ 2 * Real.exp 1 * (1 - a) := by
      have hu_int : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ))) (Set.Ioc a 1) volume := by
        rw [← intervalIntegrable_iff_integrableOn_Ioc_of_le ha_lt1.le]
        exact intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -1 / 2)
      calc ∫ u in Set.Ioc a 1, u ^ ((-1 / 2 : ℝ))
          ≤ ∫ _u in Set.Ioc a 1, (2 * Real.exp 1 : ℝ) := by
            refine setIntegral_mono_on hu_int (integrableOn_const (hs := measure_Ioc_lt_top.ne))
              measurableSet_Ioc fun u hu => ?_
            have hu_ge : (1 / 2 : ℝ) ≤ u := by linarith [hu.1]
            have hrpow_le : u ^ ((-1 / 2 : ℝ)) ≤ 2 := by
              rw [neg_div, Real.rpow_neg (by linarith)]
              have hsq : (1 / 2 : ℝ) ≤ u ^ (1 / 2 : ℝ) := by
                have h1 : (1 / 2 : ℝ) ^ (2 : ℝ) ≤ u := by norm_num; linarith
                calc (1 / 2 : ℝ) = ((1 / 2 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
                      rw [← Real.rpow_mul (by norm_num)]; norm_num
                  _ ≤ u ^ (1 / 2 : ℝ) := Real.rpow_le_rpow (by positivity) h1 (by norm_num)
              have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hsq
              norm_num at hinv; exact hinv
            have hexp1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
            linarith
        _ = 2 * Real.exp 1 * (1 - a) := by
            rw [setIntegral_const, Real.volume_real_Ioc_of_le ha_lt1.le, smul_eq_mul, mul_comm]
    have h1ma : 1 - a = 1 + Real.log (e1 + δ) := by dsimp [a]; ring
    rw [hsplit1, setIntegral_union (by rw [Set.disjoint_left]; intro u h1 h2; linarith [h1.2, Set.mem_Ioi.mp h2])
      measurableSet_Ioi hint_Ioc0a hint_Ioia, hpart1, hdiff_int]
    rw [h1ma] at hgap_le
    linarith [herr_lo]
  let η : ℝ := ε / (8 * zeroCutoffConstant * Real.sqrt Real.pi)
  have hη_pos : 0 < η := by positivity
  obtain ⟨PLo, hPLo⟩ := exists_polynomial_near_of_continuousOn 0 1
    (fun x => gLo x - η) (hgLo_cont.sub continuousOn_const) η hη_pos
  refine ⟨PLo, fun x hx => ?_, ?_⟩
  · have h1 := (abs_lt.mp (hPLo x hx)).2
    linarith [hgl_le x hx]
  · have hPLo_ge : ∀ x ∈ Set.Icc (0 : ℝ) 1, gLo x - 2 * η ≤ PLo.eval x := fun x hx => by
      have h1 := (abs_lt.mp (hPLo x hx)).1; linarith
    have hint_PLo : IntegrableOn (fun u : ℝ => u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)))
        (Set.Ioi 0) volume := by
      obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn PLo.continuous.continuousOn
      refine Integrable.mono' (karamata_dom_int.const_mul (max M 0)) ?_ ?_
      · exact (((measurable_id.pow_const _).mul (Real.continuous_exp.measurable.comp measurable_id.neg)).mul
          (PLo.continuous.measurable.comp (Real.continuous_exp.measurable.comp measurable_id.neg))).aestronglyMeasurable
      · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
        have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
        rw [norm_mul, Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)]
        have hMb := le_trans (hM (Real.exp (-u)) hexp_mem) (le_max_left M 0)
        calc u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * ‖PLo.eval (Real.exp (-u))‖
            ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * max M 0 :=
              mul_le_mul_of_nonneg_left hMb (mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le)
          _ = max M 0 * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u)) := by ring
    have hge : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
        2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      have hlhs : (∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u))) -
          2 * η * Real.sqrt Real.pi =
          ∫ u in Set.Ioi (0 : ℝ), (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * gLo (Real.exp (-u)) -
            2 * η * (u ^ ((-1 / 2 : ℝ)) * Real.exp (-u))) := by
        rw [integral_sub hint_lo (karamata_dom_int.const_mul (2 * η)), integral_const_mul, karamata_dom_val]
      rw [hlhs]
      refine setIntegral_mono_on (hint_lo.sub (karamata_dom_int.const_mul (2 * η))) hint_PLo
        measurableSet_Ioi fun u hu => ?_
      have hexp_mem : Real.exp (-u) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [Set.mem_Ioi.mp hu])⟩
      have hbase_nn : 0 ≤ u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) :=
        mul_nonneg (Real.rpow_nonneg (Set.mem_Ioi.mp hu).le _) (Real.exp_pos _).le
      have := mul_le_mul_of_nonneg_left (hPLo_ge _ hexp_mem) hbase_nn
      linarith
    have h2eta : zeroCutoffConstant * (2 * η * Real.sqrt Real.pi) = ε / 4 := by
      dsimp [η]; field_simp [hC_pos.ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']; ring
    have htot_int : 2 - ε / (4 * zeroCutoffConstant) - 2 * η * Real.sqrt Real.pi ≤
        ∫ u in Set.Ioi (0 : ℝ), u ^ ((-1 / 2 : ℝ)) * Real.exp (-u) * PLo.eval (Real.exp (-u)) := by
      linarith [hge, hint_gLo_ge]
    have hmul := mul_le_mul_of_nonneg_left htot_int hC_pos.le
    have hC4 : zeroCutoffConstant * (ε / (4 * zeroCutoffConstant)) = ε / 4 := by
      field_simp [hC_pos.ne']
    linarith [h2eta, hC4, hmul]

/-- Karamata's 1931 real Tauberian theorem applied to `w(n) = a(n)/n`:
`√s * ∑_{n ≤ exp(1/s)} a(n) / n → 2 * zeroCutoffConstant` as `s → 0+`. -/
theorem karamata_step_limit :
    Tendsto (fun s : ℝ => Real.sqrt s * ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ))
      (𝓝[>] (0 : ℝ)) (𝓝 (2 * zeroCutoffConstant)) := by
  let e1 : ℝ := Real.exp (-1)
  let g : ℝ → ℝ := fun x => if e1 ≤ x then x⁻¹ else 0
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨PUp, hPUp_ge, hI_PUp⟩ := karamata_upper_poly hε
  obtain ⟨PLo, hPLo_le, hI_PLo⟩ := karamata_lower_poly hε
  -- Step 5: Apply karamata_polynomial to PUp and PLo and sandwich the target sum!
  have hev_up := (Metric.tendsto_nhds.mp (karamata_polynomial PUp)) (ε / 2) (by positivity)
  have hev_lo := (Metric.tendsto_nhds.mp (karamata_polynomial PLo)) (ε / 2) (by positivity)
  filter_upwards [self_mem_nhdsWithin, hev_up, hev_lo] with s hs hup hlo
  have hs_pos : 0 < s := hs
  -- Rewrite the finite sum ∑_{n ≤ exp(1/s)} a(n)/n as ∑' n, w(n) * x_n * g(x_n)
  have hsum_eq : ∑ n ∈ Icc 1 ⌊Real.exp (1 / s)⌋₊, noMod1Ind n / (n : ℝ) =
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    have hsupp : ∀ n : ℕ, n ∉ Icc 1 ⌊Real.exp (1 / s)⌋₊ →
        noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) = 0 := by
      intro n hn
      by_cases hn0 : n = 0
      · subst hn0; simp [noMod1Harm]
      · have hn_ge1 : 1 ≤ n := Nat.pos_of_ne_zero hn0
        have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
          by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨hn_ge1, le_of_not_gt hle⟩)
        have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
          have := Nat.lt_floor_add_one (Real.exp (1 / s))
          have h1 : (⌊Real.exp (1 / s)⌋₊ + 1 : ℕ) ≤ n := hgt_fl
          have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
          linarith
        have hlog_gt : 1 / s < Real.log n := by
          rw [← Real.log_exp (1 / s)]
          exact Real.log_lt_log (Real.exp_pos _) hgt_exp
        have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
          refine Real.exp_lt_exp.mpr ?_
          have := (div_lt_iff₀ hs_pos).mp hlog_gt
          linarith
        rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
        simp
    rw [tsum_eq_sum hsupp]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    have hn0 : n ≠ 0 := by omega
    have hn_le : (n : ℝ) ≤ Real.exp (1 / s) := (Nat.le_floor_iff (Real.exp_pos _).le).mp (Finset.mem_Icc.mp hn).2
    have hlog_le : Real.log n ≤ 1 / s := by
      rw [← Real.log_exp (1 / s)]
      exact Real.log_le_log (Nat.cast_pos.mpr hn_ge1) hn_le
    have hge_e1 : e1 ≤ Real.exp (-s * Real.log n) := by
      refine Real.exp_le_exp.mpr ?_
      have := (le_div_iff₀ hs_pos).mp hlog_le
      linarith
    simp only [noMod1Harm, if_neg hn0, g, if_pos hge_e1,
      mul_inv_cancel₀ (Real.exp_pos _).ne', mul_one]
  -- Summability for the three series at this s > 0
  have hsum_poly : ∀ P : ℝ[X], Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * P.eval (Real.exp (-s * Real.log n)))) := by
    intro P
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn P.continuous.continuousOn
    refine ((summable_noMod1Harm_mul_exp hs_pos).mul_left (max M 0)).of_norm_bounded fun n => ?_
    have hn_log : 0 ≤ Real.log n := Real.log_natCast_nonneg n
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith)⟩
    rw [norm_mul, norm_mul, Real.norm_of_nonneg (noMod1Harm_nonneg n),
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hMb := le_trans (hM _ hexp_mem) (le_max_left M 0)
    have hbase_nn : 0 ≤ noMod1Harm n * Real.exp (-s * Real.log n) :=
      mul_nonneg (noMod1Harm_nonneg n) (Real.exp_pos _).le
    calc noMod1Harm n * (Real.exp (-s * Real.log n) * ‖P.eval (Real.exp (-s * Real.log n))‖)
        = (noMod1Harm n * Real.exp (-s * Real.log n)) * ‖P.eval (Real.exp (-s * Real.log n))‖ := by ring
      _ ≤ (noMod1Harm n * Real.exp (-s * Real.log n)) * max M 0 := mul_le_mul_of_nonneg_left hMb hbase_nn
      _ = max M 0 * (noMod1Harm n * Real.exp (-s * Real.log n)) := by ring
  have hsum_g : Summable (fun n : ℕ =>
      noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n)))) := by
    refine summable_of_ne_finset_zero (s := Icc 1 ⌊Real.exp (1 / s)⌋₊) fun n hn => ?_
    by_cases hn0 : n = 0
    · subst hn0; simp [noMod1Harm]
    · have hgt_fl : ⌊Real.exp (1 / s)⌋₊ < n := by
        by_contra hle; exact hn (Finset.mem_Icc.mpr ⟨Nat.pos_of_ne_zero hn0, le_of_not_gt hle⟩)
      have hgt_exp : Real.exp (1 / s) < (n : ℝ) := by
        have := Nat.lt_floor_add_one (Real.exp (1 / s))
        have h2 : (⌊Real.exp (1 / s)⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show ⌊Real.exp (1 / s)⌋₊ + 1 ≤ n by omega)
        linarith
      have hlog_gt : 1 / s < Real.log n := by
        rw [← Real.log_exp (1 / s)]; exact Real.log_lt_log (Real.exp_pos _) hgt_exp
      have hlt_e1 : Real.exp (-s * Real.log n) < e1 := by
        refine Real.exp_lt_exp.mpr ?_; have := (div_lt_iff₀ hs_pos).mp hlog_gt; linarith
      rw [show g (Real.exp (-s * Real.log n)) = 0 by simp only [g, if_neg (not_le.mpr hlt_e1)]]
      simp
  have hsand_up : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PUp.eval (Real.exp (-s * Real.log n))) := by
    refine hsum_g.tsum_le_tsum (fun n => ?_) (hsum_poly PUp)
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPUp_ge _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  have hsand_lo : ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * PLo.eval (Real.exp (-s * Real.log n))) ≤
      ∑' n : ℕ, noMod1Harm n * (Real.exp (-s * Real.log n) * g (Real.exp (-s * Real.log n))) := by
    refine (hsum_poly PLo).tsum_le_tsum (fun n => ?_) hsum_g
    have hexp_mem : Real.exp (-s * Real.log n) ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by nlinarith [Real.log_natCast_nonneg n])⟩
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hPLo_le _ hexp_mem) (Real.exp_pos _).le)
      (noMod1Harm_nonneg n)
  rw [Real.dist_eq] at hup hlo ⊢
  rw [hsum_eq, abs_lt]
  have hup2 := (abs_lt.mp hup).2
  have hlo1 := (abs_lt.mp hlo).1
  have hsq_nn : 0 ≤ Real.sqrt s := Real.sqrt_nonneg s
  have hle_tot := mul_le_mul_of_nonneg_left hsand_up hsq_nn
  have hge_tot := mul_le_mul_of_nonneg_left hsand_lo hsq_nn
  constructor <;> linarith

/-- Harmonic sum asymptotic along `X : ℕ`:
`(∑_{n=1}^X a(n) / n) / √(log X) → 2 * zeroCutoffConstant`. -/
theorem tendsto_harmonic_noMod1_div_sqrt_log :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, noMod1Ind n / (n : ℝ)) / Real.sqrt (Real.log X))
      atTop (𝓝 (2 * zeroCutoffConstant)) := by
  have hs_lim : Tendsto (fun X : ℕ => (Real.log X)⁻¹) atTop (𝓝[>] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact tendsto_inv_atTop_zero.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    · filter_upwards [eventually_ge_atTop 2] with X hX
      exact inv_pos.mpr (Real.log_pos (by exact_mod_cast (by omega : 1 < X)))
  have hcomp := karamata_step_limit.comp hs_lim
  refine hcomp.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with X hX
  have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
  have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  change Real.sqrt (Real.log X)⁻¹ * ∑ n ∈ Icc 1 ⌊Real.exp (1 / (Real.log X)⁻¹)⌋₊, noMod1Ind n / (n : ℝ) = _
  rw [one_div, inv_inv, Real.exp_log hX_pos, Nat.floor_natCast, Real.sqrt_inv, inv_mul_eq_div]

/-! ### Part 4.4: Dirichlet Convolution Bridge + Summation by Parts → Clause 4 -/

/-- Exact Dirichlet convolution identity:
`∑_{n=1}^X a(n) log n = ∑_{m=1}^X a(m) * psiA (X / m)`. -/
lemma sum_noMod1_log_eq_conv (X : ℕ) :
    ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
      ∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m) := by
  have h1 : ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
      ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn_ge1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← ArithmeticFunction.vonMangoldt_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hd0 : d ≠ 0 := by intro h0; subst h0; simp at hd_dvd; omega
    have hq0 : n / d ≠ 0 := by
      have hmul := Nat.div_mul_cancel hd_dvd
      intro h; rw [h, zero_mul] at hmul; omega
    have hmul_eq : noMod1Ind n = noMod1Ind (n / d) * noMod1Ind d := by
      conv_lhs => rw [← Nat.div_mul_cancel hd_dvd]
      exact noMod1Ind_mul hq0 hd0
    rw [hmul_eq]; ring
  rw [h1]
  have h3 : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) =
      ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d := by
    have hLHS : ∑ n ∈ Icc 1 X, ∑ d ∈ n.divisors, noMod1Ind (n / d) * (noMod1Ind d * Λ d) =
        ∑ p ∈ (Icc 1 X).sigma Nat.divisors, noMod1Ind (p.1 / p.2) * (noMod1Ind p.2 * Λ p.2) :=
      Finset.sum_sigma' (Icc 1 X) Nat.divisors (fun n d => noMod1Ind (n / d) * (noMod1Ind d * Λ d))
    have hRHS : ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d =
        ∑ p ∈ (Icc 1 X).sigma (fun m => Icc 1 (X / m)), noMod1Ind p.1 * (noMod1Ind p.2 * Λ p.2) := by
      calc ∑ m ∈ Icc 1 X, noMod1Ind m * ∑ d ∈ Icc 1 (X / m), noMod1Ind d * Λ d
          = ∑ m ∈ Icc 1 X, ∑ d ∈ Icc 1 (X / m), noMod1Ind m * (noMod1Ind d * Λ d) :=
            Finset.sum_congr rfl fun m _ => Finset.mul_sum _ _ _
        _ = ∑ p ∈ (Icc 1 X).sigma (fun m => Icc 1 (X / m)), noMod1Ind p.1 * (noMod1Ind p.2 * Λ p.2) :=
            Finset.sum_sigma' (Icc 1 X) (fun m => Icc 1 (X / m)) (fun m d => noMod1Ind m * (noMod1Ind d * Λ d))
    rw [hLHS, hRHS]
    refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
    · intro ⟨n, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
      rcases hp with ⟨⟨hn1, hnX⟩, hd_dvd, _⟩
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
      have hq_pos : 1 ≤ n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
      have hq_le : n / d ≤ X := le_trans (Nat.div_le_self n d) hnX
      have hd_le : d ≤ X / (n / d) := by
        rw [Nat.le_div_iff_mul_le hq_pos, mul_comm, Nat.div_mul_cancel hd_dvd]
        exact hnX
      exact ⟨⟨hq_pos, hq_le⟩, ⟨hd_pos, hd_le⟩⟩
    · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
      rcases heq with ⟨hq, rfl⟩
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have h1' := Nat.div_mul_cancel hp₁.2.1
      have h2' := Nat.div_mul_cancel hp₂.2.1
      have hn : n₁ = n₂ := by rw [← h1', ← h2', hq]
      subst hn; rfl
    · intro ⟨m, d⟩ hp
      simp only [Finset.mem_sigma, Finset.mem_Icc] at hp
      rcases hp with ⟨⟨hm1, _⟩, ⟨hd1, hd_le⟩⟩
      have hmd_le : m * d ≤ X := by
        have := (Nat.le_div_iff_mul_le hm1).mp hd_le
        linarith
      refine ⟨⟨m * d, d⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
        exact ⟨⟨by nlinarith, hmd_le⟩, dvd_mul_left d m, by positivity⟩
      · simp [Nat.mul_div_cancel m (by omega : 0 < d)]
    · intro ⟨n, d⟩ _; rfl
  rw [h3]
  refine Finset.sum_congr rfl fun m hm => ?_
  congr 1
  unfold psiA
  rw [Nat.floor_div_eq_div]

/-- Tail harmonic bound: `∑_{m ∈ Ioc M X} 1 / m ≤ Real.log (X / M) + 1` for `1 ≤ M ≤ X`. -/
lemma sum_inv_Ioc_le {M X : ℕ} (hM : 1 ≤ M) (hMX : M ≤ X) :
    ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) ≤ Real.log ((X : ℝ) / (M : ℝ)) + 1 := by
  -- Direct telescoping bound: for every m ≥ 2, 1/m ≤ log(m) - log(m-1)
  have hstep : ∀ m : ℕ, 2 ≤ m → (1 : ℝ) / (m : ℝ) ≤ Real.log m - Real.log ((m - 1 : ℕ) : ℝ) := by
    intro m hm2
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hpos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < m - 1)
    have hcast : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [← Real.log_div hm_pos.ne' hpos.ne', hcast]
    have hrew : (m : ℝ) / ((m : ℝ) - 1) = (1 - (1 : ℝ) / (m : ℝ))⁻¹ := by
      have hm1 : (m : ℝ) - 1 ≠ 0 := by
        have h2m : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm2
        linarith
      field_simp [hm_pos.ne', hm1]
    rw [hrew, Real.log_inv]
    have hle := Real.log_le_sub_one_of_pos (show 0 < 1 - (1 : ℝ) / (m : ℝ) by
      have : (1 : ℝ) / (m : ℝ) ≤ 1 / 2 := by
        rw [one_div_le_one_div hm_pos (by norm_num)]; exact_mod_cast hm2
      linarith)
    linarith
  have htelesc : ∑ m ∈ Ioc M X, (Real.log m - Real.log ((m - 1 : ℕ) : ℝ)) =
      Real.log X - Real.log M := by
    induction X, hMX using Nat.le_induction with
    | base => simp
    | succ k hk ih =>
      have hIoc : Ioc M (k + 1) = insert (k + 1) (Ioc M k) := by
        ext x; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
      rw [hIoc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]; ring
  have hsum_le : ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) ≤
      ∑ m ∈ Ioc M X, (Real.log m - Real.log ((m - 1 : ℕ) : ℝ)) :=
    Finset.sum_le_sum fun m hm => hstep m (by have := (Finset.mem_Ioc.mp hm).1; omega)
  have hX_ne : (X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM_ne : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [htelesc, ← Real.log_div hX_ne hM_ne] at hsum_le
  linarith

/-- Logarithmic-weighted asymptotic: `(∑_{n=1}^X a(n) log n) / (X √(log X)) → zeroCutoffConstant`. -/
theorem tendsto_sum_noMod1_log_div :
    Tendsto (fun X : ℕ => (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)))
      atTop (𝓝 zeroCutoffConstant) := by
  have hC_pos : 0 < zeroCutoffConstant := by
    unfold zeroCutoffConstant; rw [← P3_prod_one_eq]
    exact div_pos (Real.sqrt_pos.mpr (by positivity [P3_prod_pos le_rfl])) Real.pi_pos
  have hpsiA_le : ∀ y : ℝ, 0 ≤ y → psiA y ≤ (Real.log 4 + 4) * y := fun y hy => by
    have h1 : psiA y ≤ ψ y := by
      unfold psiA
      rw [Chebyshev.psi_eq_sum_Icc]
      have h0 : ∑ n ∈ Icc 0 ⌊y⌋₊, Λ n = ∑ n ∈ Icc 1 ⌊y⌋₊, Λ n := by
        have : Icc 0 ⌊y⌋₊ = insert 0 (Icc 1 ⌊y⌋₊) := by ext k; simp; omega
        rw [this, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
      rw [h0]
      exact Finset.sum_le_sum fun n _ => mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (noMod1Ind_le_one n)
    exact le_trans h1 (Chebyshev.psi_le_const_mul_self hy)
  have hpsiA_nn : ∀ y : ℝ, 0 ≤ psiA y := fun y =>
    Finset.sum_nonneg fun n _ => mul_nonneg (noMod1Ind_nonneg n) ArithmeticFunction.vonMangoldt_nonneg
  -- Compare (∑ a(n) log n) / (X √(log X)) with (1/2) * (∑ a(m)/m) / √(log X)
  have hdiff_zero : Tendsto (fun X : ℕ =>
      (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) -
      (1 / 2 : ℝ) * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)))
      atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    let K : ℝ := 2 * zeroCutoffConstant + 1
    have hK_pos : 0 < K := by positivity
    let η : ℝ := ε / (2 * K)
    have hη_pos : 0 < η := by positivity
    obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp tendsto_psiA_div_self) η hη_pos
    let R : ℕ := max 2 (⌈R₀⌉₊ + 1)
    have hR2 : 2 ≤ R := le_max_left _ _
    have hR_pos : (0 : ℝ) < (R : ℝ) := by positivity
    have hpsi_close : ∀ y : ℝ, (R : ℝ) ≤ y → |psiA y / y - 1 / 2| < η := fun y hy => by
      have hge : R₀ ≤ y := le_trans (le_trans (Nat.le_ceil R₀)
        (by exact_mod_cast (le_trans (Nat.le_succ _) (le_max_right 2 (⌈R₀⌉₊ + 1))))) hy
      simpa [Real.dist_eq] using hR₀ y hge
    -- Eventually H(X) / √(log X) ≤ K and tail error / √(log X) < ε / 2
    have hev_H : ∀ᶠ X : ℕ in atTop,
        (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X) ≤ K := by
      have h1 := (Metric.tendsto_atTop.mp tendsto_harmonic_noMod1_div_sqrt_log) 1 zero_lt_one
      rw [eventually_atTop]
      obtain ⟨N₁, hN₁⟩ := h1
      exact ⟨N₁, fun X hX => by
        have h := hN₁ X hX
        rw [Real.dist_eq, abs_lt] at h
        dsimp [K]; linarith⟩
    let Ctail : ℝ := (Real.log 4 + 5) * (Real.log (2 * (R : ℝ)) + 1)
    have htail_lim : Tendsto (fun X : ℕ => Ctail / Real.sqrt (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    have hev_tail : ∀ᶠ X : ℕ in atTop, Ctail / Real.sqrt (Real.log X) < ε / 2 := by
      obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp htail_lim) (ε / 2) (by positivity)
      rw [eventually_atTop]
      exact ⟨max 2 N₂, fun X hX => by
        have h := hN₂ X (le_trans (le_max_right _ _) hX)
        rw [Real.dist_eq, sub_zero] at h
        exact (abs_lt.mp h).2⟩
    have hev_all := hev_H.and (hev_tail.and (eventually_ge_atTop (2 * R)))
    obtain ⟨N, hN⟩ := eventually_atTop.mp hev_all
    refine ⟨N, fun X hX => ?_⟩
    rcases hN X hX with ⟨hH_le, htail_lt, hX_big⟩
    have hX_pos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
    have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
    have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
    rw [Real.dist_eq, sub_zero, sum_noMod1_log_eq_conv]
    let M : ℕ := X / R
    have hM_ge2 : 2 ≤ M := by
      dsimp [M]; exact (Nat.le_div_iff_mul_le (by omega : 0 < R)).mpr (by omega)
    have hM_leX : M ≤ X := Nat.div_le_self X R
    have hrew : (∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m)) / ((X : ℝ) * Real.sqrt (Real.log X)) -
        (1 / 2 : ℝ) * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)) =
        (∑ m ∈ Icc 1 X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))) /
          ((X : ℝ) * Real.sqrt (Real.log X)) := by
      have hcomb : ∑ m ∈ Icc 1 X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)) =
          (∑ m ∈ Icc 1 X, noMod1Ind m * psiA ((X : ℝ) / m)) -
          (1 / 2 : ℝ) * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun m _ => by ring
      rw [hcomb, sub_div]
      congr 1
      field_simp [hX_pos.ne', hsq_pos.ne']
    rw [hrew, abs_div, abs_of_pos (mul_pos hX_pos hsq_pos)]
    -- Split Icc 1 X into Icc 1 M and Ioc M X
    have hsplit : Icc 1 X = Icc 1 M ∪ Ioc M X := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Icc 1 M) (Ioc M X) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      have := (Finset.mem_Icc.mp h1).2; have := (Finset.mem_Ioc.mp h2).1; omega
    rw [hsplit, Finset.sum_union hdisj]
    -- Head part (1 ≤ m ≤ M): X / m ≥ R so |psiA(X/m) - (1/2)*(X/m)| ≤ η * (X / m)
    have hhead : |∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| ≤
        η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
      calc |∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))|
          ≤ ∑ m ∈ Icc 1 M, |noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Icc 1 M, η * (X : ℝ) * (noMod1Ind m / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm1 : 1 ≤ m := (Finset.mem_Icc.mp hm).1
            have hmM : m ≤ M := (Finset.mem_Icc.mp hm).2
            have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
            have hXm_pos : (0 : ℝ) < (X : ℝ) / (m : ℝ) := div_pos hX_pos hm_pos
            have hXm_geR : (R : ℝ) ≤ (X : ℝ) / (m : ℝ) := by
              rw [le_div_iff₀ hm_pos]
              have hprod : m * R ≤ X := le_trans (Nat.mul_le_mul_right R hmM) (Nat.div_mul_le_self X R)
              exact_mod_cast (by linarith : R * m ≤ X)
            have hcl := (hpsi_close ((X : ℝ) / m) hXm_geR).le
            have hmul_cl : |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)| ≤ η * ((X : ℝ) / m) := by
              set y : ℝ := (X : ℝ) / m
              have h1 : |psiA y - (1 / 2 : ℝ) * y| = |psiA y / y - 1 / 2| * y := by
                calc |psiA y - (1 / 2 : ℝ) * y|
                    = |(psiA y / y - 1 / 2) * y| := by congr 1; field_simp [hXm_pos.ne']
                  _ = |psiA y / y - 1 / 2| * y := by rw [abs_mul, abs_of_pos hXm_pos]
              rw [h1]
              exact mul_le_mul_of_nonneg_right hcl hXm_pos.le
            rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg m)]
            calc noMod1Ind m * |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)|
                ≤ noMod1Ind m * (η * ((X : ℝ) / m)) :=
                  mul_le_mul_of_nonneg_left hmul_cl (noMod1Ind_nonneg m)
              _ = η * (X : ℝ) * (noMod1Ind m / (m : ℝ)) := by ring
        _ = η * (X : ℝ) * (∑ m ∈ Icc 1 M, noMod1Ind m / (m : ℝ)) := (Finset.mul_sum _ _ _).symm
        _ ≤ η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hM_leX)
              fun m _ _ => div_nonneg (noMod1Ind_nonneg m) (Nat.cast_nonneg m)
    -- Tail part (M < m ≤ X): |psiA(X/m) - (1/2)*(X/m)| ≤ (log 4 + 5) * (X/m)
    have htail : |∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| ≤
        (X : ℝ) * Ctail := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast (by omega : 0 < M)
      have hX_div_M : (X : ℝ) / (M : ℝ) ≤ 2 * (R : ℝ) := by
        rw [div_le_iff₀ hM_pos]
        have h1 : X < (M + 1) * R := by
          dsimp [M]
          have hrem := Nat.div_add_mod X R
          have hlt := Nat.mod_lt X (by omega : 0 < R)
          nlinarith
        have h2 : M + 1 ≤ 2 * M := by omega
        have h3 : X ≤ 2 * R * M := by nlinarith
        exact_mod_cast h3
      calc |∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))|
          ≤ ∑ m ∈ Ioc M X, |noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ m ∈ Ioc M X, (Real.log 4 + 5) * (X : ℝ) * ((1 : ℝ) / (m : ℝ)) := by
            refine Finset.sum_le_sum fun m hm => ?_
            have hm_pos : (0 : ℝ) < (m : ℝ) := by
              have := (Finset.mem_Ioc.mp hm).1; exact_mod_cast (by omega : 0 < m)
            have hXm_nn : 0 ≤ (X : ℝ) / (m : ℝ) := div_nonneg hX_pos.le hm_pos.le
            have hbound_y : |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)| ≤
                (Real.log 4 + 5) * ((X : ℝ) / m) := by
              have h1 := hpsiA_le ((X : ℝ) / m) hXm_nn
              have h2 := hpsiA_nn ((X : ℝ) / m)
              have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
              rw [abs_le]; constructor <;> nlinarith
            rw [abs_mul, abs_of_nonneg (noMod1Ind_nonneg m)]
            calc noMod1Ind m * |psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)|
                ≤ 1 * ((Real.log 4 + 5) * ((X : ℝ) / m)) :=
                  mul_le_mul (noMod1Ind_le_one m) hbound_y (abs_nonneg _) zero_le_one
              _ = (Real.log 4 + 5) * (X : ℝ) * ((1 : ℝ) / (m : ℝ)) := by ring
        _ = (Real.log 4 + 5) * (X : ℝ) * ∑ m ∈ Ioc M X, (1 : ℝ) / (m : ℝ) := (Finset.mul_sum _ _ _).symm
        _ ≤ (Real.log 4 + 5) * (X : ℝ) * (Real.log ((X : ℝ) / (M : ℝ)) + 1) := by
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            exact mul_le_mul_of_nonneg_left (sum_inv_Ioc_le (by omega) hM_leX) (by positivity)
        _ ≤ (Real.log 4 + 5) * (X : ℝ) * (Real.log (2 * (R : ℝ)) + 1) := by
            have hlog4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            linarith [Real.log_le_log (div_pos hX_pos hM_pos) hX_div_M]
        _ = (X : ℝ) * Ctail := by dsimp [Ctail]; ring
    have htri := abs_add_le
      (∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))
      (∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))
    calc |(∑ m ∈ Icc 1 M, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m))) +
          (∑ m ∈ Ioc M X, noMod1Ind m * (psiA ((X : ℝ) / m) - (1 / 2 : ℝ) * ((X : ℝ) / m)))| /
            ((X : ℝ) * Real.sqrt (Real.log X))
        ≤ (η * (X : ℝ) * (∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) + (X : ℝ) * Ctail) /
            ((X : ℝ) * Real.sqrt (Real.log X)) :=
          div_le_div_of_nonneg_right (by linarith) (mul_pos hX_pos hsq_pos).le
      _ = η * ((∑ m ∈ Icc 1 X, noMod1Ind m / (m : ℝ)) / Real.sqrt (Real.log X)) +
            Ctail / Real.sqrt (Real.log X) := by
          field_simp [hX_pos.ne', hsq_pos.ne']
      _ ≤ η * K + Ctail / Real.sqrt (Real.log X) := by
          linarith [mul_le_mul_of_nonneg_left hH_le hη_pos.le]
      _ < ε / 2 + ε / 2 := by
          have hηK : η * K = ε / 2 := by dsimp [η]; field_simp [hK_pos.ne']
          linarith
      _ = ε := by ring
  have hmain := hdiff_zero.add (tendsto_harmonic_noMod1_div_sqrt_log.const_mul (1 / 2 : ℝ))
  have hlim_val : (0 : ℝ) + (1 / 2 : ℝ) * (2 * zeroCutoffConstant) = zeroCutoffConstant := by ring
  rw [hlim_val] at hmain
  refine hmain.congr fun X => by ring

/-- **Clause 4 (Landau–Ramanujan asymptotic):**
`density X {n | classCount n 2 0 = 0} * √(log X) → zeroCutoffConstant` as `X → ∞`. -/
theorem clause4 :
    Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X))
      atTop (𝓝 zeroCutoffConstant) := by
  have hS_eq : ∀ X : ℕ, (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) =
      density X (fun n => classCount n 2 0 = 0) := by
    intro X
    unfold density noMod1Ind
    congr 1
    rw [Finset.sum_boole]
    congr 1
    convert rfl
  -- Summation by parts: 0 ≤ S(X) log X - ∑_{n=1}^X a(n) log n ≤ X
  have hsbp : ∀ X : ℕ, 1 ≤ X →
      0 ≤ (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) ∧
      (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) ≤ (X : ℝ) := by
    intro X hX
    have hsum_id := sum_smul_eq_sub_sum_diff noMod1Ind (fun n => Real.log n) 1 X hX
    simp only [smul_eq_mul] at hsum_id
    have hcomm : ∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n =
        ∑ n ∈ Icc 1 X, Real.log n * noMod1Ind n :=
      Finset.sum_congr rfl fun n _ => mul_comm _ _
    have hdiff_eq : (∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X -
        (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) =
        ∑ n ∈ Ico 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
          (∑ k ∈ Icc 1 n, noMod1Ind k) := by
      rw [hcomm, hsum_id]; ring
    rw [hdiff_eq]
    constructor
    · refine Finset.sum_nonneg fun n hn => ?_
      have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
      have hlog_ge : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
        sub_nonneg.mpr (Real.log_le_log (by positivity) (by exact_mod_cast Nat.le_succ n))
      exact mul_nonneg hlog_ge (Finset.sum_nonneg fun k _ => noMod1Ind_nonneg k)
    · calc ∑ n ∈ Ico 1 X, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) *
            (∑ k ∈ Icc 1 n, noMod1Ind k)
          ≤ ∑ _n ∈ Ico 1 X, (1 : ℝ) := by
            refine Finset.sum_le_sum fun n hn => ?_
            have hn1 : 1 ≤ n := (Finset.mem_Ico.mp hn).1
            have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
            have hSn_le : ∑ k ∈ Icc 1 n, noMod1Ind k ≤ (n : ℝ) := by
              calc ∑ k ∈ Icc 1 n, noMod1Ind k ≤ ∑ _k ∈ Icc 1 n, (1 : ℝ) :=
                    Finset.sum_le_sum fun k _ => noMod1Ind_le_one k
                _ = (n : ℝ) := by simp
            have hlog_le : Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) ≤ 1 / (n : ℝ) := by
              rw [← Real.log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) hn_pos.ne']
              have h1 := Real.log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) hn_pos)
              have hrew : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
                push_cast; field_simp [hn_pos.ne']; ring
              linarith
            have hlog_nn : 0 ≤ Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ) :=
              sub_nonneg.mpr (Real.log_le_log hn_pos (by exact_mod_cast Nat.le_succ n))
            calc (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) * (∑ k ∈ Icc 1 n, noMod1Ind k)
                ≤ (1 / (n : ℝ)) * (n : ℝ) :=
                  mul_le_mul hlog_le hSn_le (Finset.sum_nonneg fun k _ => noMod1Ind_nonneg k) (by positivity)
              _ = 1 := one_div_mul_cancel hn_pos.ne'
        _ = ((X - 1 : ℕ) : ℝ) := by simp
        _ ≤ (X : ℝ) := by exact_mod_cast Nat.sub_le X 1
  -- Difference tends to 0 by squeeze with 1 / √(log X)
  have hgap_zero : Tendsto (fun X : ℕ =>
      density X (fun n => classCount n 2 0 = 0) * Real.sqrt (Real.log X) -
      (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)))
      atTop (𝓝 0) := by
    have hlim_inv : Tendsto (fun X : ℕ => (1 : ℝ) / Real.sqrt (Real.log X)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop))
    refine squeeze_zero' (g := fun X : ℕ => (1 : ℝ) / Real.sqrt (Real.log X)) ?_ ?_ hlim_inv
    · filter_upwards [eventually_ge_atTop 2] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsq_mul : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
        Real.mul_self_sqrt hlog_pos.le
      rw [← hS_eq X]
      have hrew : (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) * Real.sqrt (Real.log X) -
          (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) =
          ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
            ((X : ℝ) * Real.sqrt (Real.log X)) := by
        field_simp [hX_pos.ne', hsq_pos.ne']
        rw [sq, hsq_mul]
      rw [hrew]
      exact div_nonneg (hsbp X (by omega)).1 (mul_pos hX_pos hsq_pos).le
    · filter_upwards [eventually_ge_atTop 2] with X hX
      have hX_pos : (0 : ℝ) < (X : ℝ) := by positivity
      have hlog_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
      have hsq_pos : 0 < Real.sqrt (Real.log (X : ℝ)) := Real.sqrt_pos.mpr hlog_pos
      have hsq_mul : Real.sqrt (Real.log X) * Real.sqrt (Real.log X) = Real.log X :=
        Real.mul_self_sqrt hlog_pos.le
      rw [← hS_eq X]
      have hrew : (∑ n ∈ Icc 1 X, noMod1Ind n) / (X : ℝ) * Real.sqrt (Real.log X) -
          (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n) / ((X : ℝ) * Real.sqrt (Real.log X)) =
          ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
            ((X : ℝ) * Real.sqrt (Real.log X)) := by
        field_simp [hX_pos.ne', hsq_pos.ne']
        rw [sq, hsq_mul]
      rw [hrew]
      calc ((∑ n ∈ Icc 1 X, noMod1Ind n) * Real.log X - (∑ n ∈ Icc 1 X, noMod1Ind n * Real.log n)) /
              ((X : ℝ) * Real.sqrt (Real.log X))
          ≤ (X : ℝ) / ((X : ℝ) * Real.sqrt (Real.log X)) :=
            div_le_div_of_nonneg_right (hsbp X (by omega)).2 (mul_pos hX_pos hsq_pos).le
        _ = 1 / Real.sqrt (Real.log X) := by field_simp [hX_pos.ne', hsq_pos.ne']
  have hcomb := hgap_zero.add tendsto_sum_noMod1_log_div
  rw [zero_add] at hcomb
  refine hcomb.congr fun X => by ring

end LandauRamanujan

end MO216198

theorem OMA.solution : type_of% @OMA.S_mo_216198.main :=
  ⟨MO216198.clause1, MO216198.clause2, MO216198.clause3, MO216198.clause4⟩

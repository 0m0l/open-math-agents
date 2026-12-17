import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1
import Mathlib

/-!
# Endpoint-mean transport for Sidon sets with a bounded dyadic profile

Let `A` be a Sidon set of positive integers with `c(2^j)^2 * j ≍ 2^j`, where
`c(n) = |A ∩ [1, n]|`. Write `b` for the exact lower-endpoint code of `A`.
Then the endpoint mean `S(N) = ∑_{i ≤ N} ⌊√⌊N / b i⌋⌋` is of exact order `N`.

* Upper bound. Each lower mark `x < N` is the lower end of at most `c(2N)` differences
  `≤ N`. Grouping the marks dyadically gives
  `S(N) ≤ c(2^{L+2}) ∑_{t ≤ L} c(2^{t+1}) √(N / 2^t)`, where `L = ⌊log₂ N⌋`.
  The uniform profile bound `c(2^t)^2 t ≤ K 2^t` and `∑_{t<n} 1/√(t+1) ≤ 2√n` then
  give `S(N) ≤ 6 K N`.
* Lower bound. Every pair `x < y ≤ N` of marks yields the difference `y - x`, and
  `b (y - x) = x + 1`. Pair a top window `A ∩ (2^{n-G}, 2^n]` with the windows
  `A ∩ (2^{Gq}, 2^{Gq+G}]`, where `2^G ≥ 8 C d`. Each window holds at least half
  the count at its upper scale, and each block of pairs contributes at least
  `2^n / (8 d n)`. With about `n / (2G)` blocks this gives `N ≤ 32 G d S(N)`.
-/

namespace Erd1191EndpointMean

open Finset

/-- Counting function of `A` on `[1, n]`, as a finset cardinality. -/
noncomputable def cnt (A : Set ℕ) (n : ℕ) : ℕ := by
  classical exact ((Icc 1 n).filter (· ∈ A)).card

theorem cnt_eq_ncard (A : Set ℕ) (n : ℕ) : (A ∩ Set.Icc 1 n).ncard = cnt A n := by
  classical
  unfold cnt
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Set.mem_inter_iff, Set.mem_Icc, coe_filter, mem_Icc, Set.mem_ofPred_eq]
  tauto

theorem cnt_le_self (A : Set ℕ) (n : ℕ) : cnt A n ≤ n := by
  classical
  unfold cnt
  exact (card_filter_le _ _).trans (by simp)

theorem cnt_mono (A : Set ℕ) {m n : ℕ} (h : m ≤ n) : cnt A m ≤ cnt A n := by
  classical
  unfold cnt
  apply card_le_card
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

/-- A uniform dyadic profile bound valid for every scale. -/
theorem uniform_profile (A : Set ℕ) (C J : ℕ)
    (h : ∀ j ≥ J, cnt A (2 ^ j) ^ 2 * j ≤ C * 2 ^ j) (t : ℕ) :
    cnt A (2 ^ t) ^ 2 * t ≤ (C + J * 2 ^ J) * 2 ^ t := by
  rcases le_or_gt J t with ht | ht
  · calc cnt A (2 ^ t) ^ 2 * t ≤ C * 2 ^ t := h t ht
      _ ≤ (C + J * 2 ^ J) * 2 ^ t := by gcongr; omega
  · have h1 := cnt_le_self A (2 ^ t)
    have h2 : 2 ^ t ≤ 2 ^ J := Nat.pow_le_pow_right (by norm_num) ht.le
    calc cnt A (2 ^ t) ^ 2 * t ≤ (2 ^ t) ^ 2 * J := by gcongr
      _ = 2 ^ t * J * 2 ^ t := by ring
      _ ≤ 2 ^ J * J * 2 ^ t := by gcongr
      _ ≤ (C + J * 2 ^ J) * 2 ^ t := by gcongr; nlinarith

open Classical in
/-- Fibre bound: the endpoint mean is at most `c(2N)` times the weighted count of lower marks. -/
theorem fiber_bound (A : Set ℕ) (b : ℕ → ℕ)
    (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) (N : ℕ) :
    ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) ≤
      ∑ v ∈ (Icc 1 N).filter (fun v => v - 1 ∈ A), cnt A (2 * N) * Nat.sqrt (N / v) := by
  classical
  set T := (Icc 1 N).filter (fun v => v - 1 ∈ A) with hT
  have step1 : ∑ i ∈ (Icc 1 N).filter (fun i => b i ∈ T), Nat.sqrt (N / b i) =
      ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
    apply sum_filter_of_ne
    intro i hi hne
    have hi1 : 0 < i := (mem_Icc.1 hi).1
    have hdiv : N / b i ≠ 0 := fun h0 => hne (by rw [h0]; rfl)
    have hbpos : b i ≠ 0 := fun h0 => hdiv (by rw [h0, Nat.div_zero])
    have hbN : b i ≤ N := by
      by_contra hc
      exact hdiv (Nat.div_eq_of_lt (by omega))
    have hrep := (hb i hi1 (b i - 1)).1 (by omega)
    simp only [hT, mem_filter, mem_Icc]
    exact ⟨⟨by omega, hbN⟩, hrep.1⟩
  rw [← step1, ← sum_fiberwise_of_maps_to (g := b) (t := T) (fun i hi => (mem_filter.1 hi).2)]
  apply sum_le_sum
  intro v hv
  have hvT := mem_filter.1 hv
  have hv1 : 1 ≤ v := (mem_Icc.1 hvT.1).1
  have hvN : v ≤ N := (mem_Icc.1 hvT.1).2
  calc ∑ i ∈ ((Icc 1 N).filter (fun i => b i ∈ T)).filter (fun i => b i = v),
        Nat.sqrt (N / b i)
      = ∑ i ∈ ((Icc 1 N).filter (fun i => b i ∈ T)).filter (fun i => b i = v),
        Nat.sqrt (N / v) := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.1 hi).2]
    _ = (((Icc 1 N).filter (fun i => b i ∈ T)).filter (fun i => b i = v)).card *
        Nat.sqrt (N / v) := by rw [sum_const, smul_eq_mul]
    _ ≤ cnt A (2 * N) * Nat.sqrt (N / v) := by
        apply Nat.mul_le_mul_right
        unfold cnt
        apply card_le_card_of_injOn (fun i => v - 1 + i)
        · intro i hi
          have hi' := mem_filter.1 hi
          have hiI := mem_Icc.1 (mem_filter.1 hi'.1).1
          have hrep := (hb i hiI.1 (v - 1)).1 (by omega)
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc]
          exact ⟨⟨by omega, by omega⟩, hrep.2⟩
        · intro i _ j _ hij
          simp only at hij
          omega

open Classical in
/-- Dyadic bound for the weighted count of lower marks. -/
theorem dyadic_bound (A : Set ℕ) (hpos : ∀ a ∈ A, 1 ≤ a) (N : ℕ) :
    ∑ v ∈ (Icc 1 N).filter (fun v => v - 1 ∈ A), Nat.sqrt (N / v) ≤
      ∑ t ∈ range (Nat.log 2 N + 1), cnt A (2 ^ (t + 1)) * Nat.sqrt (N / 2 ^ t) := by
  classical
  set T := (Icc 1 N).filter (fun v => v - 1 ∈ A) with hT
  have hmaps : ∀ v ∈ T, Nat.log 2 v ∈ range (Nat.log 2 N + 1) := by
    intro v hv
    have := (mem_Icc.1 (mem_filter.1 hv).1).2
    exact mem_range.2 (Nat.lt_succ_of_le (Nat.log_mono_right this))
  rw [← sum_fiberwise_of_maps_to hmaps]
  apply sum_le_sum
  intro t _
  have hfib : ∀ v ∈ T.filter (fun v => Nat.log 2 v = t), 1 ≤ v ∧ 2 ^ t ≤ v ∧ v < 2 ^ (t + 1) ∧
      v - 1 ∈ A := by
    intro v hv
    have hv' := mem_filter.1 hv
    have hvT := mem_filter.1 hv'.1
    have hv1 : 1 ≤ v := (mem_Icc.1 hvT.1).1
    refine ⟨hv1, ?_, ?_, hvT.2⟩
    · rw [← hv'.2]; exact Nat.pow_log_le_self 2 (by omega)
    · rw [← hv'.2]; exact Nat.lt_pow_succ_log_self (by norm_num) v
  calc ∑ v ∈ T.filter (fun v => Nat.log 2 v = t), Nat.sqrt (N / v)
      ≤ ∑ v ∈ T.filter (fun v => Nat.log 2 v = t), Nat.sqrt (N / 2 ^ t) := by
        apply sum_le_sum
        intro v hv
        obtain ⟨_, h2, _, _⟩ := hfib v hv
        exact Nat.sqrt_le_sqrt (Nat.div_le_div_left h2 (by positivity))
    _ = (T.filter (fun v => Nat.log 2 v = t)).card * Nat.sqrt (N / 2 ^ t) := by
        rw [sum_const, smul_eq_mul]
    _ ≤ cnt A (2 ^ (t + 1)) * Nat.sqrt (N / 2 ^ t) := by
        apply Nat.mul_le_mul_right
        unfold cnt
        apply card_le_card_of_injOn (fun v => v - 1)
        · intro v hv
          obtain ⟨h1, _, h3, h4⟩ := hfib v hv
          have := hpos _ h4
          simp only [coe_filter, Set.mem_ofPred_eq, mem_Icc]
          exact ⟨⟨this, by omega⟩, h4⟩
        · intro v hv w hw hvw
          have := (hfib v hv).1
          have := (hfib w hw).1
          simp only at hvw
          omega

/-- `∑_{t < n} 1/√(t+1) ≤ 2√n`. -/
theorem sum_inv_sqrt (n : ℕ) :
    ∑ t ∈ range n, (1 / Real.sqrt (t + 1)) ≤ 2 * Real.sqrt n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have h0 : 0 ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
    have hle : Real.sqrt (n : ℝ) ≤ Real.sqrt ((n : ℝ) + 1) :=
      Real.sqrt_le_sqrt (by linarith)
    have hsq : Real.sqrt ((n : ℝ) + 1) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsq0 : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt (by positivity)
    have key : 1 / Real.sqrt ((n : ℝ) + 1) ≤
        2 * Real.sqrt ((n : ℝ) + 1) - 2 * Real.sqrt n := by
      rw [div_le_iff₀ hs]
      nlinarith
    push_cast
    linarith

/-- The real-analytic core of the upper bound. -/
theorem real_core (a : ℕ → ℕ) (K : ℕ) (hK : ∀ t, a t ^ 2 * t ≤ K * 2 ^ t) (N L : ℕ)
    (hL : 2 ^ L ≤ N) :
    (a (L + 2) : ℝ) * ∑ t ∈ range (L + 1), (a (t + 1) : ℝ) * Real.sqrt ((N : ℝ) / 2 ^ t) ≤
      6 * K * N := by
  have hKr : ∀ t, (a t : ℝ) ^ 2 * t ≤ K * 2 ^ t := fun t => by exact_mod_cast hK t
  have hLr : (2 : ℝ) ^ L ≤ N := by exact_mod_cast hL
  have hN0 : (0 : ℝ) ≤ N := by positivity
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have term : ∀ t ∈ range (L + 1),
      (a (L + 2) : ℝ) * ((a (t + 1) : ℝ) * Real.sqrt ((N : ℝ) / 2 ^ t)) ≤
        3 * K * N / Real.sqrt (L + 2) * (1 / Real.sqrt (t + 1)) := by
    intro t _
    have hs1 : 0 < Real.sqrt ((t : ℝ) + 1) := Real.sqrt_pos.2 (by positivity)
    have hs2 : 0 < Real.sqrt ((L : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
    rw [div_mul_div_comm, mul_one, le_div_iff₀ (by positivity)]
    set X := (a (L + 2) : ℝ) * ((a (t + 1) : ℝ) * Real.sqrt ((N : ℝ) / 2 ^ t)) with hX
    have hX0 : 0 ≤ X := by positivity
    have hsq1 : Real.sqrt ((t : ℝ) + 1) ^ 2 = (t : ℝ) + 1 := Real.sq_sqrt (by positivity)
    have hsq2 : Real.sqrt ((L : ℝ) + 2) ^ 2 = (L : ℝ) + 2 := Real.sq_sqrt (by positivity)
    have hsqN : Real.sqrt ((N : ℝ) / 2 ^ t) ^ 2 = (N : ℝ) / 2 ^ t := Real.sq_sqrt (by positivity)
    have h1 := hKr (t + 1)
    have h2 := hKr (L + 2)
    push_cast at h1 h2
    have ht2 : (0 : ℝ) < 2 ^ t := by positivity
    have key : (X * (Real.sqrt ((L : ℝ) + 2) * Real.sqrt ((t : ℝ) + 1))) ^ 2 ≤
        (3 * K * N) ^ 2 := by
      have e : (X * (Real.sqrt ((L : ℝ) + 2) * Real.sqrt ((t : ℝ) + 1))) ^ 2 =
          ((a (L + 2) : ℝ) ^ 2 * ((L : ℝ) + 2)) * ((a (t + 1) : ℝ) ^ 2 * ((t : ℝ) + 1)) *
            ((N : ℝ) / 2 ^ t) := by
        rw [hX]; simp only [mul_pow]; rw [hsq1, hsq2, hsqN]; ring
      rw [e]
      have hA : 0 ≤ (a (L + 2) : ℝ) ^ 2 * ((L : ℝ) + 2) := by positivity
      have hB : 0 ≤ (a (t + 1) : ℝ) ^ 2 * ((t : ℝ) + 1) := by positivity
      calc ((a (L + 2) : ℝ) ^ 2 * ((L : ℝ) + 2)) * ((a (t + 1) : ℝ) ^ 2 * ((t : ℝ) + 1)) *
            ((N : ℝ) / 2 ^ t)
          ≤ (K * 2 ^ (L + 2)) * (K * 2 ^ (t + 1)) * ((N : ℝ) / 2 ^ t) := by
            gcongr
        _ = 8 * K ^ 2 * 2 ^ L * N := by
            rw [pow_succ, pow_succ, pow_succ]; field_simp; ring
        _ ≤ 8 * K ^ 2 * N * N := by gcongr
        _ ≤ (3 * K * N) ^ 2 := by nlinarith
    have := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (two_ne_zero)).1 key
    linarith
  rw [mul_sum]
  calc ∑ t ∈ range (L + 1), (a (L + 2) : ℝ) * ((a (t + 1) : ℝ) * Real.sqrt ((N : ℝ) / 2 ^ t))
      ≤ ∑ t ∈ range (L + 1), 3 * K * N / Real.sqrt (L + 2) * (1 / Real.sqrt (t + 1)) :=
        sum_le_sum term
    _ = 3 * K * N / Real.sqrt (L + 2) * ∑ t ∈ range (L + 1), (1 / Real.sqrt (t + 1)) := by
        rw [mul_sum]
    _ ≤ 3 * K * N / Real.sqrt (L + 2) * (2 * Real.sqrt ((L + 1 : ℕ) : ℝ)) := by
        gcongr
        exact sum_inv_sqrt (L + 1)
    _ ≤ 6 * K * N := by
        have hs2 : 0 < Real.sqrt ((L : ℝ) + 2) := Real.sqrt_pos.2 (by positivity)
        have hle : Real.sqrt ((L + 1 : ℕ) : ℝ) ≤ Real.sqrt ((L : ℝ) + 2) :=
          Real.sqrt_le_sqrt (by push_cast; linarith)
        rw [div_mul_eq_mul_div, div_le_iff₀ hs2]
        have : 0 ≤ 3 * (K : ℝ) * N := by positivity
        nlinarith

open Classical in
/-- Upper bound `S(N) = O(N)` from the upper dyadic profile alone. -/
theorem upper_bound (A : Set ℕ) (hpos : ∀ a ∈ A, 1 ≤ a) (C J : ℕ)
    (hC : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) (b : ℕ → ℕ)
    (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) :
    ∃ M U : ℕ, ∀ N ≥ U, ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) ≤ M * N := by
  set K := C + J * 2 ^ J
  have hK : ∀ t, cnt A (2 ^ t) ^ 2 * t ≤ K * 2 ^ t :=
    uniform_profile A C J (fun j hj => by rw [← cnt_eq_ncard]; exact hC j hj)
  refine ⟨6 * K, 1, fun N hN => ?_⟩
  set L := Nat.log 2 N
  have hL : 2 ^ L ≤ N := Nat.pow_log_le_self 2 (by omega)
  have hL' : N < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have step : ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) ≤
      cnt A (2 ^ (L + 2)) * ∑ t ∈ range (L + 1), cnt A (2 ^ (t + 1)) * Nat.sqrt (N / 2 ^ t) := by
    calc _ ≤ _ := fiber_bound A b hb N
      _ = cnt A (2 * N) * ∑ v ∈ (Icc 1 N).filter (fun v => v - 1 ∈ A), Nat.sqrt (N / v) := by
          rw [mul_sum]
      _ ≤ _ := by
          apply Nat.mul_le_mul (cnt_mono A (by rw [pow_succ 2 (L + 1)]; omega))
            (dyadic_bound A hpos N)
  have hreal := real_core (fun t => cnt A (2 ^ t)) K hK N L hL
  beta_reduce at hreal
  have hfin : ((∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) : ℕ) : ℝ) ≤ 6 * K * N := by
    refine (Nat.cast_le.2 step).trans ?_
    push_cast
    refine le_trans ?_ hreal
    gcongr with t ht
    refine Real.nat_sqrt_le_real_sqrt.trans (Real.sqrt_le_sqrt ?_)
    have := (Nat.cast_div_le (α := ℝ) (m := N) (n := 2 ^ t))
    push_cast at this
    exact this
  exact_mod_cast hfin

/-- A dyadic window of length `K - k` carries at least half of the count at scale `2^K`. -/
theorem gap (A : Set ℕ) (d C J k K : ℕ) (hJ : J ≤ k) (hk1 : 1 ≤ k) (hkK : k ≤ K)
    (hK2 : K ≤ 2 * k) (hG : 8 * C * d * 2 ^ k ≤ 2 ^ K)
    (hlo : ∀ j ≥ J, 2 ^ j < d * cnt A (2 ^ j) ^ 2 * j)
    (hhi : ∀ j ≥ J, cnt A (2 ^ j) ^ 2 * j ≤ C * 2 ^ j) :
    2 ^ K < 4 * d * K * (cnt A (2 ^ K) - cnt A (2 ^ k)) ^ 2 := by
  set a := cnt A (2 ^ K) with ha
  set c := cnt A (2 ^ k) with hc
  have hca : c ≤ a := cnt_mono A (Nat.pow_le_pow_right (by norm_num) hkK)
  have h1 : 2 ^ K < d * a ^ 2 * K := hlo K (by omega)
  have h2 : c ^ 2 * k ≤ C * 2 ^ k := hhi k hJ
  have key : (2 * c) ^ 2 < a ^ 2 := by
    by_contra h
    push Not at h
    have h4 : a ^ 2 ≤ 4 * c ^ 2 := by nlinarith
    have : k * 2 ^ K < k * 2 ^ K :=
      calc k * 2 ^ K < k * (d * a ^ 2 * K) := Nat.mul_lt_mul_of_pos_left h1 hk1
        _ ≤ k * (d * (4 * c ^ 2) * K) := by gcongr
        _ = 4 * d * K * (c ^ 2 * k) := by ring
        _ ≤ 4 * d * K * (C * 2 ^ k) := by gcongr
        _ ≤ 4 * d * (2 * k) * (C * 2 ^ k) := by gcongr
        _ = k * (8 * C * d * 2 ^ k) := by ring
        _ ≤ k * 2 ^ K := by gcongr
    exact lt_irrefl _ this
  have h3 : 2 * c < a := (Nat.pow_lt_pow_iff_left two_ne_zero).1 key
  have h5 : a ≤ 2 * (a - c) := by omega
  calc 2 ^ K < d * a ^ 2 * K := h1
    _ ≤ d * (2 * (a - c)) ^ 2 * K := by gcongr
    _ = 4 * d * K * (a - c) ^ 2 := by ring

open Classical in
/-- Pairs `x < y` of marks inject into the differences up to `N`. -/
theorem pair_bound (A : Set ℕ) (b : ℕ → ℕ)
    (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) (N : ℕ) (R : Finset ℕ)
    (B : ℕ → Finset ℕ) (T : Finset ℕ) (w : ℕ → ℕ)
    (hBA : ∀ q ∈ R, ∀ x ∈ B q, x ∈ A) (hTA : ∀ y ∈ T, y ∈ A)
    (hlt : ∀ q ∈ R, ∀ x ∈ B q, ∀ y ∈ T, x < y) (hTN : ∀ y ∈ T, y ≤ N)
    (hdisj : ∀ q ∈ R, ∀ q' ∈ R, ∀ x ∈ B q, x ∈ B q' → q = q')
    (hw : ∀ q ∈ R, ∀ x ∈ B q, w q ≤ Nat.sqrt (N / (x + 1))) :
    ∑ q ∈ R, (B q).card * T.card * w q ≤ ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  have e : ∑ q ∈ R, (B q).card * T.card * w q =
      ∑ z ∈ R.sigma (fun q => B q ×ˢ T), w z.1 := by
    rw [sum_sigma]
    apply sum_congr rfl
    intro q _
    simp only [sum_const, card_product, smul_eq_mul]
  have hrep : ∀ z ∈ R.sigma (fun q => B q ×ˢ T),
      b (z.2.2 - z.2.1) = z.2.1 + 1 ∧ z.2.1 < z.2.2 := by
    intro z hz
    rcases z with ⟨q, x, y⟩
    simp only [mem_sigma, mem_product] at hz
    obtain ⟨hq, hx, hy⟩ := hz
    have hxy := hlt q hq x hx y hy
    refine ⟨(hb (y - x) (by omega) x).2 ⟨hBA q hq x hx, ?_⟩, hxy⟩
    rw [show x + (y - x) = y by omega]
    exact hTA y hy
  rw [e]
  calc ∑ z ∈ R.sigma (fun q => B q ×ˢ T), w z.1
      ≤ ∑ z ∈ R.sigma (fun q => B q ×ˢ T), Nat.sqrt (N / b (z.2.2 - z.2.1)) := by
        apply sum_le_sum
        intro z hz
        rw [(hrep z hz).1]
        rcases z with ⟨q, x, y⟩
        simp only [mem_sigma, mem_product] at hz
        exact hw q hz.1 x hz.2.1
    _ = ∑ i ∈ (R.sigma (fun q => B q ×ˢ T)).image (fun z => z.2.2 - z.2.1),
        Nat.sqrt (N / b i) := by
        rw [sum_image]
        intro z hz z' hz' heq
        have h1 := hrep z hz
        have h2 := hrep z' hz'
        have heq' : z.2.2 - z.2.1 = z'.2.2 - z'.2.1 := heq
        rw [heq'] at h1
        have hx : z.2.1 = z'.2.1 := by omega
        have hy : z.2.2 = z'.2.2 := by omega
        rcases z with ⟨q, x, y⟩
        rcases z' with ⟨q', x', y'⟩
        simp only [coe_sigma, Set.mem_sigma_iff, mem_coe, mem_product] at hz hz'
        simp only at hx hy
        subst hx hy
        have hq := hdisj q hz.1 q' hz'.1 x hz.2.1 hz'.2.1
        subst hq
        rfl
    _ ≤ ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
        apply sum_le_sum_of_subset
        intro i hi
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hi
        have h1 := hrep z hz
        rcases z with ⟨q, x, y⟩
        simp only [mem_sigma, mem_product] at hz
        have := hTN y hz.2.2
        simp only at h1 ⊢
        exact mem_Icc.2 ⟨by omega, by omega⟩

open Classical in
theorem blk_mem (A : Set ℕ) (hpos : ∀ a ∈ A, 1 ≤ a) (lo hi x : ℕ) :
    x ∈ (Icc 1 hi).filter (· ∈ A) \ (Icc 1 lo).filter (· ∈ A) ↔ x ∈ A ∧ lo < x ∧ x ≤ hi := by
  simp only [mem_sdiff, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
    refine ⟨h3, ?_, h2⟩
    by_contra h
    exact h4 ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨h3, h1, h2⟩
    have := hpos x h3
    exact ⟨⟨⟨this, h2⟩, h3⟩, fun h => by omega⟩

open Classical in
theorem blk_card (A : Set ℕ) (lo hi : ℕ) (h : lo ≤ hi) :
    ((Icc 1 hi).filter (· ∈ A) \ (Icc 1 lo).filter (· ∈ A)).card = cnt A hi - cnt A lo := by
  unfold cnt
  rw [card_sdiff_of_subset]
  intro x hx
  simp only [mem_filter, mem_Icc] at hx ⊢
  exact ⟨⟨hx.1.1, hx.1.2.trans h⟩, hx.2⟩

open Classical in
/-- Lower bound `N = O(S(N))` from both dyadic profile bounds. -/
theorem lower_bound (A : Set ℕ) (hpos : ∀ a ∈ A, 1 ≤ a) (d C J : ℕ)
    (hlo : ∀ j ≥ J, 2 ^ j < d * (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j)
    (hhi : ∀ j ≥ J, (A ∩ Set.Icc 1 (2 ^ j)).ncard ^ 2 * j ≤ C * 2 ^ j) (b : ℕ → ℕ)
    (hb : ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A) :
    ∃ m U : ℕ, ∀ N ≥ U, N ≤ m * ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
  have hlo' : ∀ j ≥ J, 2 ^ j < d * cnt A (2 ^ j) ^ 2 * j := fun j hj => by
    rw [← cnt_eq_ncard]; exact hlo j hj
  have hhi' : ∀ j ≥ J, cnt A (2 ^ j) ^ 2 * j ≤ C * 2 ^ j := fun j hj => by
    rw [← cnt_eq_ncard]; exact hhi j hj
  set G := 8 * C * d + 1 with hGdef
  have hG1 : 1 ≤ G := by omega
  have hG : 8 * C * d ≤ 2 ^ G := (Nat.lt_two_pow_self).le.trans' (by omega)
  refine ⟨32 * G * d, 2 ^ (2 * G * (J + 3)), fun N hN => ?_⟩
  have hN0 : N ≠ 0 := (lt_of_lt_of_le (Nat.two_pow_pos _) hN).ne'
  set n := Nat.log 2 N with hndef
  have hn : 2 ^ n ≤ N := Nat.pow_log_le_self 2 hN0
  have hn' : N < 2 ^ (n + 1) := Nat.lt_pow_succ_log_self (by norm_num) N
  have hnbig : 2 * G * (J + 3) ≤ n := Nat.le_log_of_pow_le (by norm_num) hN
  have hP2 : 2 * G * (J + 3) = 2 * (G * J) + 6 * G := by ring
  have hJP : J ≤ G * J := Nat.le_mul_of_pos_left J (by omega)
  set B : ℕ → Finset ℕ := fun q =>
    (Icc 1 (2 ^ (G * q + G))).filter (· ∈ A) \ (Icc 1 (2 ^ (G * q))).filter (· ∈ A) with hB
  set T : Finset ℕ := (Icc 1 (2 ^ n)).filter (· ∈ A) \ (Icc 1 (2 ^ (n - G))).filter (· ∈ A)
    with hT
  set R : Finset ℕ := Ico (J + 1) (n / G - 1) with hR
  set w : ℕ → ℕ := fun q => 2 ^ ((n - (G * q + G + 1)) / 2) with hw
  have hqR : ∀ q ∈ R, J + 1 ≤ q ∧ G * q + G + G ≤ n := by
    intro q hq
    have h := mem_Ico.1 hq
    refine ⟨h.1, ?_⟩
    have h2 : q + 2 ≤ n / G := by omega
    have h3 : G * (q + 2) ≤ G * (n / G) := Nat.mul_le_mul_left G h2
    have h4 : G * (n / G) ≤ n := Nat.mul_div_le n G
    nlinarith
  have hPB := pair_bound A b hb N R B T w
    (fun q _ x hx => ((blk_mem A hpos _ _ x).1 hx).1)
    (fun y hy => ((blk_mem A hpos _ _ y).1 hy).1)
    (fun q hq x hx y hy => by
      have h1 := (blk_mem A hpos _ _ x).1 hx
      have h2 := (blk_mem A hpos _ _ y).1 hy
      have h3 : 2 ^ (G * q + G) ≤ 2 ^ (n - G) :=
        Nat.pow_le_pow_right (by norm_num) (by have := (hqR q hq).2; omega)
      omega)
    (fun y hy => by have := ((blk_mem A hpos _ _ y).1 hy).2.2; omega)
    (fun q _ q' _ x hx hx' => by
      have h1 := (blk_mem A hpos _ _ x).1 hx
      have h2 := (blk_mem A hpos _ _ x).1 hx'
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with h | h
      · have h5 := Nat.mul_le_mul_left G (show q + 1 ≤ q' by omega)
        rw [Nat.mul_succ] at h5
        have : 2 ^ (G * q + G) ≤ 2 ^ (G * q') := Nat.pow_le_pow_right (by norm_num) h5
        omega
      · have h5 := Nat.mul_le_mul_left G (show q' + 1 ≤ q by omega)
        rw [Nat.mul_succ] at h5
        have : 2 ^ (G * q' + G) ≤ 2 ^ (G * q) := Nat.pow_le_pow_right (by norm_num) h5
        omega)
    (fun q hq x hx => by
      have h1 := (blk_mem A hpos _ _ x).1 hx
      have hq2 := (hqR q hq).2
      set e := G * q + G + 1
      have he : e ≤ n := by omega
      have hx1 : x + 1 ≤ 2 ^ e := by
        have : 2 ^ e = 2 * 2 ^ (G * q + G) := by rw [pow_succ]; ring
        have := Nat.one_le_two_pow (n := G * q + G)
        omega
      have hdiv : 2 ^ (n - e) ≤ N / (x + 1) := by
        rw [Nat.le_div_iff_mul_le (by omega)]
        calc 2 ^ (n - e) * (x + 1) ≤ 2 ^ (n - e) * 2 ^ e := Nat.mul_le_mul_left _ hx1
          _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
          _ ≤ N := hn
      refine le_trans ?_ (Nat.sqrt_le_sqrt hdiv)
      rw [Nat.le_sqrt, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega))
  -- per-block bound
  have hTc : 2 ^ n < 4 * d * n * T.card ^ 2 := by
    rw [hT, blk_card A _ _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
    refine gap A d C J (n - G) n (by omega) (by omega) (by omega) (by omega) ?_
      hlo' hhi'
    calc 8 * C * d * 2 ^ (n - G) ≤ 2 ^ G * 2 ^ (n - G) := Nat.mul_le_mul_right _ hG
      _ = 2 ^ n := by rw [← pow_add]; congr 1; omega
  have per : ∀ q ∈ R, 2 ^ n ≤ 8 * d * n * ((B q).card * T.card * w q) := by
    intro q hq
    obtain ⟨hq1, hq2⟩ := hqR q hq
    have hGq : q ≤ G * q := Nat.le_mul_of_pos_left q (by omega)
    have hGq' : G ≤ G * q := Nat.le_mul_of_pos_right G (by omega)
    set K := G * q + G
    have hBc : 2 ^ K < 4 * d * K * (B q).card ^ 2 := by
      rw [hB]
      simp only
      rw [blk_card A _ _ (Nat.pow_le_pow_right (by norm_num) (by omega))]
      refine gap A d C J (G * q) K (by omega) (by omega) (by omega) (by omega) ?_
        hlo' hhi'
      calc 8 * C * d * 2 ^ (G * q) ≤ 2 ^ G * 2 ^ (G * q) := Nat.mul_le_mul_right _ hG
        _ = 2 ^ K := by rw [← pow_add]; congr 1; ring
    set s := (n - (K + 1)) / 2
    have hws : w q = 2 ^ s := rfl
    have hs : n ≤ K + 2 * s + 2 := by omega
    have hpow : 2 ^ n ≤ 4 * (2 ^ K * (2 ^ s) ^ 2) := by
      rw [← pow_mul, ← pow_add, show 4 = 2 ^ 2 by rfl, ← pow_add]
      exact Nat.pow_le_pow_right (by norm_num) (by omega)
    have hKn : K ≤ n := by omega
    have hsq : (2 ^ n) ^ 2 < (8 * d * n * ((B q).card * T.card * w q)) ^ 2 := by
      rw [hws]
      calc (2 ^ n) ^ 2 = 2 ^ n * 2 ^ n := by ring
        _ ≤ 2 ^ n * (4 * (2 ^ K * (2 ^ s) ^ 2)) := Nat.mul_le_mul_left _ hpow
        _ < (4 * d * n * T.card ^ 2) * (4 * ((4 * d * K * (B q).card ^ 2) * (2 ^ s) ^ 2)) := by
            have hle : 4 * (2 ^ K * (2 ^ s) ^ 2) ≤
                4 * ((4 * d * K * (B q).card ^ 2) * (2 ^ s) ^ 2) := by gcongr
            have hpos4 : 0 < 4 * (2 ^ K * (2 ^ s) ^ 2) := by positivity
            exact Nat.mul_lt_mul_of_lt_of_le hTc hle (lt_of_lt_of_le hpos4 hle)
        _ ≤ (4 * d * n * T.card ^ 2) * (4 * ((4 * d * n * (B q).card ^ 2) * (2 ^ s) ^ 2)) := by
            gcongr
        _ = (8 * d * n * ((B q).card * T.card * 2 ^ s)) ^ 2 := by ring
    exact ((Nat.pow_lt_pow_iff_left two_ne_zero).1 hsq).le
  have hsum : R.card * 2 ^ n ≤ 8 * d * n * ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i) := by
    calc R.card * 2 ^ n = ∑ q ∈ R, 2 ^ n := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ q ∈ R, 8 * d * n * ((B q).card * T.card * w q) := sum_le_sum per
      _ = 8 * d * n * ∑ q ∈ R, (B q).card * T.card * w q := by rw [mul_sum]
      _ ≤ _ := Nat.mul_le_mul_left _ hPB
  have hRc : n ≤ 2 * G * R.card := by
    rw [hR, Nat.card_Ico]
    have h4 : n < G * (n / G) + G := by
      have := Nat.div_add_mod n G
      have := Nat.mod_lt n (show G > 0 by omega)
      nlinarith
    have h5 : J + 3 ≤ n / G := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      nlinarith
    have h6 : n / G - 1 - (J + 1) + (J + 2) = n / G := by omega
    have h7 : G * (n / G) = G * (n / G - 1 - (J + 1)) + G * (J + 2) := by
      rw [← mul_add, h6]
    nlinarith
  have hn0 : 0 < n := by nlinarith
  set S := ∑ i ∈ Icc 1 N, Nat.sqrt (N / b i)
  have hfin : n * 2 ^ n ≤ n * (16 * G * d * S) :=
    calc n * 2 ^ n ≤ 2 * G * R.card * 2 ^ n := Nat.mul_le_mul_right _ hRc
      _ = 2 * G * (R.card * 2 ^ n) := by ring
      _ ≤ 2 * G * (8 * d * n * S) := Nat.mul_le_mul_left _ hsum
      _ = n * (16 * G * d * S) := by ring
  have h2n := Nat.le_of_mul_le_mul_left hfin hn0
  rw [pow_succ] at hn'
  nlinarith

end Erd1191EndpointMean

namespace Erd1191EndpointMean

theorem lower_endpoint_unique {A : Set ℕ} (hA : IsSidon A) {i x z : ℕ} (hi : 0 < i)
    (hx : x ∈ A) (hxi : x + i ∈ A) (hz : z ∈ A) (hzi : z + i ∈ A) : x = z := by
  have key := hA x hx z hz (z + i) hzi (x + i) hxi (by omega)
  rcases key with ⟨k1, _⟩ | ⟨k1, _⟩
  · exact k1
  · omega

theorem exists_code {A : Set ℕ} (hA : IsSidon A) :
    ∃ b : ℕ → ℕ, ∀ i, 0 < i → ∀ x, b i = x + 1 ↔ x ∈ A ∧ x + i ∈ A := by
  classical
  refine ⟨fun i => if h : ∃ x, x ∈ A ∧ x + i ∈ A then h.choose + 1 else 0, ?_⟩
  intro i hi x
  beta_reduce
  by_cases h : ∃ x, x ∈ A ∧ x + i ∈ A
  · rw [dif_pos h]
    obtain ⟨h1, h2⟩ := h.choose_spec
    constructor
    · intro hx
      have hxe : h.choose = x := by omega
      rw [← hxe]
      exact ⟨h1, h2⟩
    · rintro ⟨hxA, hxiA⟩
      have := lower_endpoint_unique hA hi h1 h2 hxA hxiA
      omega
  · rw [dif_neg h]
    constructor
    · intro hx
      omega
    · intro hx
      exact absurd ⟨x, hx⟩ h

end Erd1191EndpointMean

theorem OMA.solution : OMA.R_Erdos1191_erdos_1191_parts_i_R2_H1_R3_H1_R1.H1 := by
  intro A hpos hsid d C J hlo hhi
  obtain ⟨b, hb⟩ := Erd1191EndpointMean.exists_code hsid
  obtain ⟨M, U₁, hM⟩ := Erd1191EndpointMean.upper_bound A hpos C J hhi b hb
  obtain ⟨m, U₂, hm⟩ := Erd1191EndpointMean.lower_bound A hpos d C J hlo hhi b hb
  refine ⟨b, m, M, max U₁ U₂, hb, ?_⟩
  intro N hN
  exact ⟨hm N (le_of_max_le_right hN), hM N (le_of_max_le_left hN)⟩

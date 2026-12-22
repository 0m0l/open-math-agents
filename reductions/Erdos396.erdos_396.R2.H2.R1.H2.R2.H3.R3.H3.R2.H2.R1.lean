import OMAReductions.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2

/-!
# Bounded-shell simple-prime digit tests on square-root smooth windows

We split `Erdos396.erdos_396.R2.H2.R1.H2.R2.H3.R3.H3.R2.H2` into:
1. `H1`: local prime-power progression digit-box estimate for periods `p ^ (d + 1) ≤ T`.
2. `H2`: bounded-shell smooth-window digit test restricted to simple prime divisors
   `p ‖ m` (`¬ p ^ 2 ∣ m`) with `T < p ^ (r + 1)` and geometric tail margin.

`main` closes `A = 0` and `D ≤ 2` unconditionally, eliminates square prime divisors via
coprime progression spacing and a telescoping floor sum, bounds prime reciprocals per shell
by `2` via `large_prime_divisor_count`, and sums `H1` geometrically over `d ∈ [r, D)`.
-/

namespace OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1

open Finset
open scoped Classical

/-- Local prime-power sieve for low base-`p` cofactor digits along an invertible progression. -/
def H1 : Prop := by
  classical
  exact ∀ M T i p d : ℕ, i + 1 < M → p.Prime → p.Coprime M → p ^ (d + 1) ≤ T →
    let F := (range T).filter fun t =>
      let m := M * (t + 1) - 1 - i
      p ∣ m ∧ ∀ j < d, 2 * ((m / p / p ^ j) % p) < p
    (F.card : ℚ) ≤ 2 * T * (2 / 3 : ℚ) ^ d / p

/-- Bounded-shell smooth-window digit test for simple prime divisors above `T ^ (1 / (r + 1))`. -/
def H2 : Prop := by
  classical
  exact ∀ k A : ℕ, 0 < A → ∃ C r : ℕ, 0 < C ∧ 1 ≤ r ∧
    48 * (k + 1) * A * C * 2 ^ r ≤ 3 ^ r ∧
    ∀ M : ℕ, k + 1 < M → ∃ L : ℕ, ∀ T ≥ L,
      let smooth := (range T).filter fun t => ∀ i ≤ k,
        ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
      T ≤ A * smooth.card → smooth.card ≤ C * (smooth.filter fun t => ∀ i ≤ k,
        let m := M * (t + 1) - 1 - i
        ∀ p ∈ m.primeFactors, T < p ^ (r + 1) → p ^ 2 ≤ m → ¬ p ^ 2 ∣ m →
          ∃ j ≤ r, p ≤ 2 * ((m / p / p ^ j) % p)).card

lemma digit_index_lt {m p D j : ℕ} (hp : 0 < p) (hm : m < p ^ D)
    (hj : p ≤ 2 * ((m / p / p ^ j) % p)) : j < D := by
  by_contra! hle
  have hpow : p ^ D ≤ p ^ (j + 1) := Nat.pow_le_pow_right hp (by omega)
  have hzero : m / p / p ^ j = 0 := by
    rw [Nat.div_div_eq_div_mul, ← pow_succ']; exact Nat.div_eq_of_lt (hm.trans_le hpow)
  rw [hzero, Nat.zero_mod, mul_zero] at hj; omega

private lemma no_prime_small_depth {M T D t i p : ℕ} (hM : 1 < M) (ht : t < T)
    (hD : D ≤ 2) (hpf : p ∈ (M * (t + 1) - 1 - i).primeFactors)
    (hlarge : M * T < p ^ D) (hsq : p ^ 2 ≤ M * (t + 1) - 1 - i) : False := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors hpf
  have hle : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
  have hpos : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
  have hp2 : p ^ D ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hD
  omega

private lemma progression_mod_card {M T i q : ℕ} (hi : i + 1 < M) (hq : 0 < q)
    (hcop : q.Coprime M) :
    ((range T).filter fun t => q ∣ M * (t + 1) - 1 - i).card ≤ T / q + 1 := by
  let S := (range T).filter fun t => q ∣ M * (t + 1) - 1 - i
  change S.card ≤ T / q + 1
  by_cases hne : S.Nonempty
  · let t₀ := S.min' hne
    obtain ⟨_, hd₀⟩ := mem_filter.mp (S.min'_mem hne)
    have hdvd_diff (t : ℕ) (ht : t ∈ S) : t₀ ≤ t ∧ q ∣ t - t₀ := by
      have hle : t₀ ≤ t := S.min'_le t ht
      obtain ⟨_, hd⟩ := mem_filter.mp ht
      have hdiff : M * (t - t₀) = (M * (t + 1) - 1 - i) - (M * (t₀ + 1) - 1 - i) := by
        have h2 : M * t₀ ≤ M * t := Nat.mul_le_mul_left M hle
        rw [Nat.mul_sub, Nat.mul_add, Nat.mul_add, mul_one]; omega
      exact ⟨hle, hcop.dvd_of_dvd_mul_left (hdiff ▸ Nat.dvd_sub hd hd₀)⟩
    rw [← card_range (T / q + 1)]
    apply card_le_card_of_injOn (fun t => (t - t₀) / q)
    · intro t ht
      have hlt : t < T := mem_range.mp (mem_filter.mp ht).1
      exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    · intro a ha b hb heq
      change (a - t₀) / q = (b - t₀) / q at heq
      obtain ⟨hlea, hda⟩ := hdvd_diff a ha
      obtain ⟨hleb, hdb⟩ := hdvd_diff b hb
      have hsub : a - t₀ = b - t₀ := by rw [← Nat.div_mul_cancel hda, heq, Nat.div_mul_cancel hdb]
      omega
  · rw [not_nonempty_iff_eq_empty.mp hne]; simp

private lemma square_quotient_step (X b : ℕ) (hb : 0 < b) :
    X / (b + 1) ^ 2 + X / (b + 1) ≤ X / b := by
  let q := X / (b + 1)
  have hq : q * (b + 1) ≤ X := Nat.div_mul_le_self _ _
  have hs : (q / (b + 1)) * b ≤ q :=
    (Nat.mul_le_mul_left _ (by omega : b ≤ b + 1)).trans (Nat.div_mul_le_self _ _)
  apply (Nat.le_div_iff_mul_le hb).2
  rw [pow_two, ← Nat.div_div_eq_div_mul]
  change (q / (b + 1) + q) * b ≤ X
  rw [Nat.add_mul]
  exact (Nat.add_le_add_right hs _).trans (by rw [show q + q * b = q * (b + 1) by ring]; exact hq)

private lemma square_quotient_tail (X B n : ℕ) (hB : 0 < B) :
    (∑ j ∈ range n, X / (B + j + 1) ^ 2) + X / (B + n) ≤ X / B := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, Nat.add_assoc]
    exact (Nat.add_le_add_left (square_quotient_step X (B + n) (by omega)) _).trans ih

private lemma primeBand_reciprocal (P : Finset ℕ) (T d : ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)) :
    ∑ p ∈ P, (1 : ℚ) / p ≤ 2 := by
  by_cases hne : P.Nonempty
  · let z := P.max' hne
    have hz : z ∈ P := P.max'_mem hne
    have hzpos : 0 < z := (hP z hz).1.pos
    have hsquare (p : ℕ) (hp : p ∈ P) : z < p ^ 2 := by
      by_contra! hle
      have hpow := Nat.pow_le_pow_left hle (d + 1)
      rw [← pow_mul] at hpow
      have hupper : p ^ (d + 2) ≤ p ^ (2 * (d + 1)) :=
        Nat.pow_le_pow_right (hP p hp).1.pos (by omega)
      exact (hP p hp).2.2.not_ge (hupper.trans (hpow.trans (hP z hz).2.1))
    have hunit (a : ℕ) (ha : a < z) : (P.filter fun p => p ∣ a + 1).card ≤ 1 := by
      apply Nat.le_of_lt_succ
      apply OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2.large_prime_divisor_count
        (X := z) (m := a + 1) (by omega) (by omega) ha
      · intro p hp
        obtain ⟨hpP, hdvd⟩ := mem_filter.mp hp
        exact Nat.mem_primeFactors.mpr ⟨(hP p hpP).1, hdvd, by omega⟩
      · exact fun p hp => hsquare p (mem_filter.mp hp).1
    have hcounts : (∑ p ∈ P, z / p) ≤ z := calc
      _ = ∑ a ∈ range z, (P.filter fun p => p ∣ a + 1).card := by
        simp_rw [← Nat.card_multiples z, card_filter]; rw [sum_comm]
      _ ≤ ∑ _a ∈ range z, 1 := sum_le_sum fun a ha => hunit a (mem_range.mp ha)
      _ = z := by simp
    have hfloor (p : ℕ) (hp : p ∈ P) : (1 : ℚ) / p ≤ 2 * (z / p : ℕ) / z := by
      have hppos : 0 < p := (hP p hp).1.pos
      have hq : 1 ≤ z / p := (Nat.le_div_iff_mul_le hppos).2 (by simpa using P.le_max' p hp)
      have hrem := Nat.mod_lt z hppos
      have hsplit := Nat.div_add_mod z p
      have hmul := Nat.mul_le_mul_left p hq
      rw [mul_one] at hmul
      have hn : z ≤ 2 * (z / p) * p := by rw [mul_assoc, mul_comm (z / p)]; omega
      exact (div_le_div_iff₀ (by exact_mod_cast hppos) (by exact_mod_cast hzpos)).2
        (by simpa using (show (z : ℚ) ≤ 2 * (z / p : ℕ) * p by exact_mod_cast hn))
    calc
      _ ≤ ∑ p ∈ P, (2 * (z / p : ℕ) / z : ℚ) := sum_le_sum hfloor
      _ = 2 * (↑(∑ p ∈ P, z / p) : ℚ) / z := by rw [Nat.cast_sum, mul_sum, sum_div]
      _ ≤ 2 := (div_le_iff₀ (by exact_mod_cast hzpos : (0 : ℚ) < z)).2
        (mul_le_mul_of_nonneg_left (by exact_mod_cast hcounts) (by norm_num))
  · simp [not_nonempty_iff_eq_empty.mp hne]

theorem main : H1 → H2 → OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2.H2 := by
  classical
  intro hlocal hshells k A
  rcases Nat.eq_zero_or_pos A with rfl | hA
  · refine ⟨1, by omega, fun M _ D => ⟨0, fun T _ hfirst => ?_⟩⟩
    rw [zero_mul] at hfirst; obtain rfl : T = 0 := by omega
    simp
  obtain ⟨C₀, r, hC₀, hr, htail_budget, hV⟩ := hshells k A hA
  refine ⟨2 * C₀, by omega, fun M hM D => ?_⟩
  by_cases hD : D ≤ 2
  · refine ⟨0, fun T _ _ => ?_⟩
    let S := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
    let W := S.filter fun t => ∀ i ≤ k,
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, M * T < p ^ D → p ^ 2 ≤ m → ∃ j < D, p ≤ 2 * ((m / p / p ^ j) % p)
    change S.card ≤ (2 * C₀) * W.card
    have hsub : S ⊆ W := fun t ht => mem_filter.mpr ⟨ht, fun i _ p hpf hlarge hsq =>
      False.elim (no_prime_small_depth (by omega) (mem_range.mp (mem_filter.mp ht).1)
        hD hpf hlarge hsq)⟩
    exact (by simpa using card_le_card hsub : S.card ≤ 1 * W.card).trans
      (Nat.mul_le_mul_right _ (by omega))
  · obtain ⟨L₀, hL₀⟩ := hV M hM
    let P₀ := 8 * (k + 1) * (A * C₀)
    have hP₀ : 0 < P₀ := by dsimp [P₀]; positivity
    refine ⟨max (max L₀ (M ^ D)) (max (P₀ ^ D) (P₀ ^ 2 * M + 1)), fun T hT hfirst => ?_⟩
    have hTL₀ : L₀ ≤ T := ((le_max_left L₀ _).trans (le_max_left _ _)).trans hT
    have hTM : M ^ D ≤ T := ((le_max_right L₀ _).trans (le_max_left _ _)).trans hT
    have hTP₀ : P₀ ^ D ≤ T := ((le_max_left _ _).trans (le_max_right _ _)).trans hT
    have hTsq : P₀ ^ 2 * M + 1 ≤ T := ((le_max_right _ _).trans (le_max_right _ _)).trans hT
    let S := (range T).filter fun t => ∀ i ≤ k,
      ∀ p ∈ (M * (t + 1) - 1 - i).primeFactors, p ^ 2 ≤ 2 * (M * (t + 1) - 1 - i)
    let Vr := S.filter fun t => ∀ i ≤ k,
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, T < p ^ (r + 1) → p ^ 2 ≤ m → ¬ p ^ 2 ∣ m →
        ∃ j ≤ r, p ≤ 2 * ((m / p / p ^ j) % p)
    let W := S.filter fun t => ∀ i ≤ k,
      let m := M * (t + 1) - 1 - i
      ∀ p ∈ m.primeFactors, M * T < p ^ D → p ^ 2 ≤ m → ∃ j < D, p ≤ 2 * ((m / p / p ^ j) % p)
    change T ≤ A * S.card at hfirst; change S.card ≤ (2 * C₀) * W.card
    have hsecond : S.card ≤ C₀ * Vr.card := hL₀ T hTL₀ hfirst
    let J_sq := (range (Nat.sqrt (M * T))).filter fun j => (P₀ + j + 1).Prime ∧ M < P₀ + j + 1
    let F_sq (i j : ℕ) := (range T).filter fun t => (P₀ + j + 1) ^ 2 ∣ M * (t + 1) - 1 - i
    let E_sq := (range (k + 1)).biUnion fun i => J_sq.biUnion (F_sq i)
    have hsq_row (i : ℕ) (hi : i ∈ range (k + 1)) :
        (J_sq.biUnion (F_sq i)).card ≤ T / P₀ + Nat.sqrt (M * T) := by
      have hiM : i + 1 < M := by have := mem_range.mp hi; omega
      have hterm (j : ℕ) (hj : j ∈ J_sq) : (F_sq i j).card ≤ T / (P₀ + j + 1) ^ 2 + 1 := by
        obtain ⟨_, hpj, hpjM⟩ := mem_filter.mp hj
        have hcop1 : (P₀ + j + 1).Coprime M := hpj.coprime_iff_not_dvd.mpr fun hdvd => by
          have := Nat.le_of_dvd (by omega) hdvd; omega
        exact progression_mod_card hiM (pow_pos (by omega) 2) (Nat.Coprime.pow_left 2 hcop1)
      have htail := square_quotient_tail T P₀ (Nat.sqrt (M * T)) hP₀
      calc
        (J_sq.biUnion (F_sq i)).card ≤ ∑ j ∈ J_sq, (F_sq i j).card := card_biUnion_le
        _ ≤ ∑ j ∈ range (Nat.sqrt (M * T)), (T / (P₀ + j + 1) ^ 2 + 1) :=
          (sum_le_sum hterm).trans (sum_le_sum_of_subset (filter_subset _ _))
        _ = (∑ j ∈ range (Nat.sqrt (M * T)), T / (P₀ + j + 1) ^ 2) + Nat.sqrt (M * T) := by
          rw [sum_add_distrib]; simp
        _ ≤ T / P₀ + Nat.sqrt (M * T) := Nat.add_le_add_right ((Nat.le_add_right _ _).trans htail) _
    have hsqrt : P₀ * Nat.sqrt (M * T) ≤ T := by
      apply (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp
      calc
        (P₀ * Nat.sqrt (M * T)) ^ 2 = P₀ ^ 2 * (Nat.sqrt (M * T) * Nat.sqrt (M * T)) := by ring
        _ ≤ P₀ ^ 2 * (M * T) := Nat.mul_le_mul_left _ (Nat.sqrt_le _)
        _ = (P₀ ^ 2 * M) * T := by ring
        _ ≤ T ^ 2 := (Nat.mul_le_mul_right T (by omega : P₀ ^ 2 * M ≤ T)).trans_eq (pow_two T).symm
    have hbudget_sq : 4 * (A * C₀) * E_sq.card ≤ T := by
      have hcard_sq : E_sq.card ≤ (k + 1) * (T / P₀ + Nat.sqrt (M * T)) := calc
        E_sq.card ≤ ∑ i ∈ range (k + 1), (J_sq.biUnion (F_sq i)).card := card_biUnion_le
        _ ≤ ∑ _i ∈ range (k + 1), (T / P₀ + Nat.sqrt (M * T)) := sum_le_sum hsq_row
        _ = (k + 1) * (T / P₀ + Nat.sqrt (M * T)) := by simp
      apply Nat.le_of_mul_le_mul_left (c := 2) _ (by decide)
      calc
        2 * (4 * (A * C₀) * E_sq.card) ≤ 8 * (A * C₀) * ((k + 1) * (T / P₀ + Nat.sqrt (M * T))) := by
          rw [show 2 * (4 * (A * C₀) * E_sq.card) = 8 * (A * C₀) * E_sq.card by ring]
          exact Nat.mul_le_mul_left _ hcard_sq
        _ = P₀ * (T / P₀) + P₀ * Nat.sqrt (M * T) := by dsimp [P₀]; ring
        _ ≤ 2 * T := by rw [two_mul]; exact Nat.add_le_add (Nat.mul_div_le T P₀) hsqrt
    let P_band (d : ℕ) := (range (T + 1)).filter fun p =>
      p.Prime ∧ M < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2)
    let F_loc (i d p : ℕ) := (range T).filter fun t =>
      let m := M * (t + 1) - 1 - i
      p ∣ m ∧ ∀ j < d, 2 * ((m / p / p ^ j) % p) < p
    let E_tail := (range (k + 1)).biUnion fun i =>
      (Ico r D).biUnion fun d => (P_band d).biUnion (F_loc i d)
    have hband (i d : ℕ) (hi : i ∈ range (k + 1)) :
        (((P_band d).biUnion (F_loc i d)).card : ℚ) ≤ 4 * T * (2 / 3 : ℚ) ^ d := by
      have hiM : i + 1 < M := by have := mem_range.mp hi; omega
      have hpdata (p : ℕ) (hp : p ∈ P_band d) :
          p.Prime ∧ M < p ∧ p ^ (d + 1) ≤ T ∧ T < p ^ (d + 2) := (mem_filter.mp hp).2
      have hrec := primeBand_reciprocal (P_band d) T d fun p hp =>
        ⟨(hpdata p hp).1, (hpdata p hp).2.2⟩
      calc
        (((P_band d).biUnion (F_loc i d)).card : ℚ)
          ≤ ↑(∑ p ∈ P_band d, (F_loc i d p).card) := by exact_mod_cast card_biUnion_le
        _ = ∑ p ∈ P_band d, ((F_loc i d p).card : ℚ) := by norm_cast
        _ ≤ ∑ p ∈ P_band d, (2 * (T : ℚ) * (2 / 3 : ℚ) ^ d * ((1 : ℚ) / p)) := by
          apply sum_le_sum; intro p hp
          obtain ⟨hpPrime, hpM, hpT, _⟩ := hpdata p hp
          have hcop : p.Coprime M := hpPrime.coprime_iff_not_dvd.mpr fun hdvd => by
            have := Nat.le_of_dvd (by omega) hdvd; omega
          have hloc : ((F_loc i d p).card : ℚ) ≤ 2 * T * (2 / 3 : ℚ) ^ d / p :=
            hlocal M T i p d hiM hpPrime hcop hpT
          exact hloc.trans_eq (by ring)
        _ = 2 * (T : ℚ) * (2 / 3 : ℚ) ^ d * ∑ p ∈ P_band d, ((1 : ℚ) / p) := by rw [mul_sum]
        _ ≤ 2 * (T : ℚ) * (2 / 3 : ℚ) ^ d * 2 := mul_le_mul_of_nonneg_left hrec (by positivity)
        _ = 4 * T * (2 / 3 : ℚ) ^ d := by ring
    have htail_row (i : ℕ) (hi : i ∈ range (k + 1)) :
        (((Ico r D).biUnion fun d => (P_band d).biUnion (F_loc i d)).card : ℚ) ≤
          12 * T * (2 / 3 : ℚ) ^ r := by
      have hgeo := geom_sum_Ico_le_of_lt_one (m := r) (n := D)
        (by norm_num : (0 : ℚ) ≤ 2 / 3) (by norm_num : (2 / 3 : ℚ) < 1)
      calc
        _ ≤ ↑(∑ d ∈ Ico r D, ((P_band d).biUnion (F_loc i d)).card) := by
          exact_mod_cast (card_biUnion_le (s := Ico r D) (t := fun d => (P_band d).biUnion (F_loc i d)))
        _ = ∑ d ∈ Ico r D, (((P_band d).biUnion (F_loc i d)).card : ℚ) := by norm_cast
        _ ≤ ∑ d ∈ Ico r D, (4 * (T : ℚ) * (2 / 3 : ℚ) ^ d) := sum_le_sum fun d _ => hband i d hi
        _ = 4 * (T : ℚ) * ∑ d ∈ Ico r D, (2 / 3 : ℚ) ^ d := by rw [mul_sum]
        _ ≤ 4 * (T : ℚ) * ((2 / 3 : ℚ) ^ r / (1 - 2 / 3)) :=
          mul_le_mul_of_nonneg_left hgeo (by positivity)
        _ = 12 * T * (2 / 3 : ℚ) ^ r := by ring
    have hbudget_tail : 4 * (A * C₀) * E_tail.card ≤ T := by
      have hE_Q : (E_tail.card : ℚ) ≤ 12 * (k + 1) * T * (2 / 3 : ℚ) ^ r := calc
        (E_tail.card : ℚ) ≤ ↑(∑ i ∈ range (k + 1),
            ((Ico r D).biUnion fun d => (P_band d).biUnion (F_loc i d)).card) := by
          exact_mod_cast card_biUnion_le
        _ = ∑ i ∈ range (k + 1),
            (((Ico r D).biUnion fun d => (P_band d).biUnion (F_loc i d)).card : ℚ) := by norm_cast
        _ ≤ ∑ _i ∈ range (k + 1), (12 * (T : ℚ) * (2 / 3 : ℚ) ^ r) := sum_le_sum htail_row
        _ = 12 * (k + 1) * T * (2 / 3 : ℚ) ^ r := by
          rw [sum_const, card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]; ring
      have h3pos : (0 : ℚ) < (3 : ℚ) ^ r := by positivity
      have hbud2 : (48 * (k + 1) * A * C₀ : ℚ) * (2 : ℚ) ^ r ≤ (3 : ℚ) ^ r := by
        exact_mod_cast htail_budget
      have hbud1 : (48 * (k + 1) * A * C₀ : ℚ) * (2 / 3 : ℚ) ^ r ≤ 1 := by
        rw [div_pow, show (48 * (k + 1) * A * C₀ : ℚ) * ((2 : ℚ) ^ r / (3 : ℚ) ^ r) =
          ((48 * (k + 1) * A * C₀ : ℚ) * (2 : ℚ) ^ r) / (3 : ℚ) ^ r by ring]
        exact (div_le_one h3pos).mpr hbud2
      have hQ : (4 * (A * C₀) : ℚ) * (E_tail.card : ℚ) ≤ T := calc
        (4 * (A * C₀) : ℚ) * (E_tail.card : ℚ)
          ≤ (4 * (A * C₀) : ℚ) * (12 * (k + 1) * T * (2 / 3 : ℚ) ^ r) :=
            mul_le_mul_of_nonneg_left hE_Q (by positivity)
        _ = ((48 * (k + 1) * A * C₀ : ℚ) * (2 / 3 : ℚ) ^ r) * T := by ring
        _ ≤ 1 * (T : ℚ) := mul_le_mul_of_nonneg_right hbud1 (by positivity)
        _ = T := one_mul _
      exact_mod_cast hQ
    let G := Vr \ (E_sq ∪ E_tail)
    have hG_sub : G ⊆ W := by
      intro t ht
      obtain ⟨htVr, htNotEx⟩ := mem_sdiff.mp ht
      obtain ⟨htS, htDigits⟩ := mem_filter.mp htVr
      have htT : t < T := mem_range.mp (mem_filter.mp htS).1
      refine mem_filter.mpr ⟨htS, fun i hi p hpf hlarge hsq => ?_⟩
      obtain ⟨hp, hdvd, _⟩ := Nat.mem_primeFactors.mp hpf
      have hMT : T ≤ M * T := Nat.le_mul_of_pos_left T (by omega)
      have hm_lt : M * (t + 1) - 1 - i < M * T := by
        have hle : M * (t + 1) ≤ M * T := Nat.mul_le_mul_left M (by omega)
        have hpos : M ≤ M * (t + 1) := Nat.le_mul_of_pos_right M (by omega)
        omega
      have hpM : M < p := by
        by_contra! hle
        exact hlarge.not_ge ((Nat.pow_le_pow_left hle D).trans (hTM.trans hMT))
      have hpP₀ : P₀ < p := by
        by_contra! hle
        exact hlarge.not_ge ((Nat.pow_le_pow_left hle D).trans (hTP₀.trans hMT))
      have hnotsq : ¬ p ^ 2 ∣ M * (t + 1) - 1 - i := by
        intro hp2dvd; apply htNotEx; apply mem_union_left
        have hpsqrt : p ≤ Nat.sqrt (M * T) := Nat.le_sqrt.mpr (by rw [← pow_two]; omega)
        let j₀ := p - P₀ - 1
        have hj₀_eq : P₀ + j₀ + 1 = p := by dsimp [j₀]; omega
        refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr ⟨j₀,
          mem_filter.mpr ⟨mem_range.mpr (by omega), hj₀_eq ▸ hp, hj₀_eq ▸ hpM⟩,
          mem_filter.mpr ⟨mem_range.mpr htT, hj₀_eq ▸ hp2dvd⟩⟩⟩
      by_cases hlong : T < p ^ (r + 1)
      · obtain ⟨j, _, hj⟩ := htDigits i hi p hpf hlong hsq hnotsq
        exact ⟨j, digit_index_lt hp.pos (hm_lt.trans hlarge) hj, hj⟩
      · have hperiod : p ^ (r + 1) ≤ T := le_of_not_gt hlong
        by_contra hno; apply htNotEx; apply mem_union_right
        have hlog : p ^ Nat.log p T ≤ T := Nat.pow_log_le_self p (by omega)
        have hlogNext : T < p ^ (Nat.log p T).succ := Nat.lt_pow_succ_log_self hp.one_lt T
        have hrlog : r + 1 ≤ Nat.log p T := Nat.le_log_of_pow_le hp.one_lt hperiod
        have hlogD : Nat.log p T < D := by
          by_contra! hle
          exact hlarge.not_ge ((Nat.pow_le_pow_right hp.pos hle).trans (hlog.trans hMT))
        let d := Nat.log p T - 1
        have hd1 : d + 1 = Nat.log p T := by dsimp [d]; omega
        have hd2 : d + 2 = (Nat.log p T).succ := by omega
        have hpT : p ≤ T := (show p ≤ p ^ (r + 1) by
          simpa using Nat.pow_le_pow_right hp.pos (by omega : 1 ≤ r + 1)).trans hperiod
        refine mem_biUnion.mpr ⟨i, mem_range.mpr (by omega), mem_biUnion.mpr
          ⟨d, mem_Ico.mpr ⟨by omega, by omega⟩, mem_biUnion.mpr
            ⟨p, mem_filter.mpr ⟨mem_range.mpr (by omega), hp, hpM, hd1 ▸ hlog, hd2 ▸ hlogNext⟩,
              mem_filter.mpr ⟨mem_range.mpr htT, hdvd,
                fun j hj => lt_of_not_ge fun hc => hno ⟨j, by omega, hc⟩⟩⟩⟩⟩
    have hTV : T ≤ (A * C₀) * Vr.card := by
      rw [mul_assoc]; exact hfirst.trans (Nat.mul_le_mul_left A hsecond)
    have hsplit : Vr.card ≤ G.card + (E_sq ∪ E_tail).card := card_le_card_sdiff_add_card
    have hunion : (E_sq ∪ E_tail).card ≤ E_sq.card + E_tail.card := card_union_le _ _
    have hex2 : 2 * (E_sq.card + E_tail.card) ≤ Vr.card := by
      apply Nat.le_of_mul_le_mul_left (c := 2 * (A * C₀)) _ (by positivity)
      calc
        (2 * (A * C₀)) * (2 * (E_sq.card + E_tail.card))
          = 4 * (A * C₀) * E_sq.card + 4 * (A * C₀) * E_tail.card := by ring
        _ ≤ (A * C₀) * Vr.card + (A * C₀) * Vr.card :=
          (Nat.add_le_add hbudget_sq hbudget_tail).trans (Nat.add_le_add hTV hTV)
        _ = (2 * (A * C₀)) * Vr.card := by ring
    have hVr_le : Vr.card ≤ 2 * G.card := by omega
    calc
      S.card ≤ C₀ * (2 * G.card) := hsecond.trans (Nat.mul_le_mul_left C₀ hVr_le)
      _ = (2 * C₀) * G.card := by ring
      _ ≤ (2 * C₀) * W.card := Nat.mul_le_mul_left _ (card_le_card hG_sub)

end OMA.R_Erdos396_erdos_396_R2_H2_R1_H2_R2_H3_R3_H3_R2_H2_R1

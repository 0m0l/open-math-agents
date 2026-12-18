import OMAReductions.R_oeis_a273003_R1

/-!
# OEIS A273003 — bounding the index using both ends of a decimal expansion

Credit: @olegalekseevichzu-web

The three obligations are the analytic block-growth inequality and two finite digit sieves.
The proof below handles the global bound, the four numerical reductions and the final small
indices inside the kernel. See the computational proof and certificate algorithms at
https://github.com/olegalekseevichzu-web/open-math-agents/tree/950d75f693e5b227eaff53060c5d854246949754/research/oeis-a273003.
-/

namespace OMA.R_oeis_a273003_R1_H2_R1

open OMA.S_oeis_a273003

/-- A single next digit block cannot lengthen the prefix by more than the stated factor.
The counts are prefix lengths because the decimal digits are weakly decreasing. This is the
only unbounded analytic obligation; the computational proof derives it from Matveev's theorem. -/
def H1 : Prop :=
  ∀ n e d : ℕ, 500 ≤ n → n < 10 ^ e → d < 10 → IsDescendingDigits (Nat.fib n) →
    (Nat.digits 10 (Nat.fib n)).countP (fun t => d ≤ t) + 1 ≤
      ((Nat.digits 10 (Nat.fib n)).countP (fun t => d + 1 ≤ t) + 1) *
        (10 ^ 14 * (1 + 3 * e))

/-- Finite prefix sieve. In a monotone string all digits from the high alphabet form a prefix. -/
def H2 : Prop :=
  ∀ e k w : ℕ, (e, k, w) ∈ ([(170, 2, 182), (105, 3, 117), (71, 4, 83), (37, 5, 49)] : List (ℕ × ℕ × ℕ)) →
    ∀ n : ℕ, 500 ≤ n → n < 10 ^ e → IsDescendingDigits (Nat.fib n) →
      (Nat.digits 10 (Nat.fib n)).countP (fun d => 10 - k ≤ d) < w

/-- Finite suffix sieve. In a monotone string all digits from the low alphabet form a suffix. -/
def H3 : Prop :=
  ∀ e k w : ℕ, (e, k, w) ∈ ([(170, 2, 182), (105, 3, 117), (71, 4, 83), (37, 5, 49)] : List (ℕ × ℕ × ℕ)) →
    ∀ n : ℕ, 500 ≤ n → n < 10 ^ e → IsDescendingDigits (Nat.fib n) →
      (Nat.digits 10 (Nat.fib n)).countP (fun d => d < k) < w

theorem adjacent_digit {x : ℕ} (h : (Nat.digits 10 x).Pairwise (· ≤ ·))
    (j : ℕ) (hj : 10 ^ (j + 1) ≤ x) :
    x / 10 ^ j % 10 ≤ x / 10 ^ (j + 1) % 10 := by
  induction j generalizing x with
  | zero =>
    have hx : x ≠ 0 := by norm_num at hj; omega
    have hq : x / 10 ≠ 0 := by norm_num at hj; omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hx] at h
    have ha := (List.pairwise_cons.mp h).1
    have hm : x / 10 % 10 ∈ Nat.digits 10 (x / 10) := by
      rw [Nat.digits_eq_cons_digits_div (by decide) hq]
      exact List.mem_cons_self
    simpa using ha _ hm
  | succ j ih =>
    have hp : 0 < 10 ^ (j + 1) := Nat.pow_pos (by decide)
    have hq : 10 ^ (j + 1) ≤ x / 10 := by
      apply (Nat.le_div_iff_mul_le (by decide)).2
      simpa only [pow_succ] using hj
    have hx : x ≠ 0 := by omega
    rw [Nat.digits_eq_cons_digits_div (by decide) hx] at h
    have ha := ih (List.pairwise_cons.mp h).2 hq
    simpa only [Nat.div_div_eq_div_mul, pow_succ, Nat.mul_comm 10] using ha

set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
private theorem small_certificate : ∀ n : Fin 500, Nat.fib n ≤ 987 ∨
    ∃ j : Fin 12, 10 ^ (j.val + 1) ≤ Nat.fib n ∧
      Nat.fib n / 10 ^ (j.val + 1) % 10 < Nat.fib n / 10 ^ j.val % 10 := by
  decide +kernel

private theorem small {n : ℕ} (hn : n < 500) (hd : IsDescendingDigits (Nat.fib n)) :
    Nat.fib n ≤ 987 := by
  rcases small_certificate ⟨n, hn⟩ with h | ⟨j, hj, hj'⟩
  · exact h
  · exact (Nat.not_lt_of_ge (adjacent_digit (List.pairwise_reverse.mp hd) j hj) hj').elim

private theorem fib_five_steps (n : ℕ) : 10 * Nat.fib (n + 2) ≤ Nat.fib (n + 7) := by
  have h0 := Nat.fib_le_fib_succ (n := n)
  have h2 := @Nat.fib_add_two n
  have h3 := @Nat.fib_add_two (n + 1)
  have h4 := @Nat.fib_add_two (n + 2)
  have h5 := @Nat.fib_add_two (n + 3)
  have h6 := @Nat.fib_add_two (n + 4)
  have h7 := @Nat.fib_add_two (n + 5)
  simp only [Nat.add_assoc, Nat.reduceAdd] at h3 h4 h5 h6 h7
  omega

private theorem index_from_length (n : ℕ) : n < 5 * ((Nat.digits 10 (Nat.fib n)).length + 1) := by
  have growth (t : ℕ) : 10 ^ t ≤ Nat.fib (5 * t + 2) := by
    induction t with
    | zero => decide
    | succ t ih =>
      have h := (Nat.mul_le_mul_left 10 ih).trans (fib_five_steps (5 * t))
      simpa only [pow_succ, Nat.mul_succ, Nat.mul_comm 10, Nat.add_assoc] using h
  let l := (Nat.digits 10 (Nat.fib n)).length
  have hx : Nat.fib n < 10 ^ l := Nat.lt_base_pow_length_digits (by decide)
  by_contra! hn
  have hm : 5 * l + 2 ≤ n := by change 5 * (l + 1) ≤ n at hn; omega
  exact (not_lt_of_ge ((growth l).trans (Nat.fib_mono hm))) hx

private theorem middle_blocks (hg : H1) (n e k : ℕ) (hn : 500 ≤ n) (he : n < 10 ^ e)
    (hk : k ≤ 5) (hd : IsDescendingDigits (Nat.fib n)) :
    n < 5 * (((Nat.digits 10 (Nat.fib n)).countP (fun d => d < k)) +
        ((Nat.digits 10 (Nat.fib n)).countP (fun d => 10 - k ≤ d) + 1) *
          (10 ^ 14 * (1 + 3 * e)) ^ (10 - 2 * k) + 1) := by
  let digits := Nat.digits 10 (Nat.fib n)
  let q (d : ℕ) := digits.countP (fun t => d ≤ t) + 1
  let a := 10 ^ 14 * (1 + 3 * e)
  have grow (i m : ℕ) (hm : i + m ≤ 10) : q i ≤ q (i + m) * a ^ m := by
    induction m generalizing i with
    | zero => simp
    | succ m ih =>
      have hs : q i ≤ q (i + 1) * a := hg n e i hn he (by omega) hd
      have ht := ih (i + 1) (by omega)
      have hidx : i + 1 + m = i + (m + 1) := by omega
      rw [hidx] at ht
      simpa only [pow_succ, Nat.mul_assoc] using hs.trans (Nat.mul_le_mul_right a ht)
  have h := grow k (10 - 2 * k) (by omega)
  have hidx : k + (10 - 2 * k) = 10 - k := by omega
  rw [hidx] at h
  have hsplit : digits.length = digits.countP (fun t => decide (k ≤ t)) +
      digits.countP (fun t => decide (t < k)) := by
    simpa using (List.length_eq_countP_add_countP (l := digits) (fun t => decide (k ≤ t)))
  have hlen := index_from_length n
  change n < 5 * (digits.length + 1) at hlen
  dsimp only [q] at h
  change n < 5 * (digits.countP _ + (digits.countP _ + 1) * a ^ (10 - 2 * k) + 1)
  omega

private theorem polynomial_bound (d : ℕ) (hd : 170 ≤ d) :
    5 * ((10 ^ 14 * (1 + 3 * (d + 1))) ^ 10 + 1) ≤ 10 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => decide
  | succ d hd ih =>
    have hratio : 10 * (10 ^ 14 * (1 + 3 * (d + 1 + 1))) ≤
        11 * (10 ^ 14 * (1 + 3 * (d + 1))) := by omega
    have hp := Nat.pow_le_pow_left hratio 10
    rw [Nat.mul_pow 10 _ 10, Nat.mul_pow 11 _ 10] at hp
    rw [pow_succ (10 : ℕ) d]
    omega

private theorem first_bound (hg : H1) {n : ℕ} (hn : 500 ≤ n)
    (hd : IsDescendingDigits (Nat.fib n)) : n < 10 ^ 170 := by
  by_contra! h
  let d := Nat.log 10 n
  have he : 170 ≤ d := Nat.le_log_of_pow_le (by decide) h
  have hlow : 10 ^ d ≤ n := Nat.pow_log_le_self _ (by omega)
  have hhigh : n < 10 ^ (d + 1) := Nat.lt_pow_succ_log_self (by decide) _
  have hz : (Nat.digits 10 (Nat.fib n)).countP (fun t => decide (10 ≤ t)) = 0 := by
    apply List.countP_eq_zero.mpr
    intro t ht
    exact (by simpa using (Nat.not_le_of_lt (Nat.digits_lt_base (by decide : 1 < 10) ht)))
  have hg0 := middle_blocks hg n (d + 1) 0 hn hhigh (by decide) hd
  simp [hz] at hg0
  exact (not_lt_of_ge ((polynomial_bound d he).trans hlow)) hg0

theorem main : H1 → H2 → H3 → OMA.R_oeis_a273003_R1.H2 := by
  intro hg ht hb x hx
  obtain ⟨n, rfl, hd⟩ := hx
  by_cases hn : n < 500
  · exact small hn hd
  have hlarge : 500 ≤ n := by omega
  have phase (e k w : ℕ) (mem : (e, k, w) ∈ ([(170, 2, 182), (105, 3, 117), (71, 4, 83), (37, 5, 49)] : List (ℕ × ℕ × ℕ))) (hk : k ≤ 5) (he : n < 10 ^ e) :
      n < 5 * (w + (w + 1) * (10 ^ 14 * (1 + 3 * e)) ^ (10 - 2 * k) + 1) := by
    have a := (ht e k w mem n hlarge he hd).le
    have b := (hb e k w mem n hlarge he hd).le
    exact (middle_blocks hg n e k hlarge he hk hd).trans_le (Nat.mul_le_mul_left _ (Nat.add_le_add_right
      (Nat.add_le_add b (Nat.mul_le_mul_right _ (Nat.add_le_add_right a 1))) 1))
  have h0 := first_bound hg hlarge hd
  have h1 := phase 170 2 182 (by decide) (by decide) h0
  have h2 := phase 105 3 117 (by decide) (by decide) (h1.trans_le (by decide))
  have h3 := phase 71 4 83 (by decide) (by decide) (h2.trans_le (by decide))
  have h4 := phase 37 5 49 (by decide) (by decide) (h3.trans_le (by decide))
  exact (hn (h4.trans_le (by decide))).elim

end OMA.R_oeis_a273003_R1_H2_R1

import OMAStatements.S_oeis_a245760
import Mathlib

-- Reduction oeis-a245760.R1 of A245760: Maximal multiplicative persistence of n in any base.
-- Credit: @g-wimmer
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.
--
-- H1 (the descent) and H2 (the finite window below b^b) are PROVED in this file, as the private
-- lemmas descent_from and window_below. The only open hypothesis is H3, the uniform funnel:
-- every trajectory enters the window below b^b in a number of steps bounded independently of
-- the start. That is exactly the missing content of the boundedness of multiplicative
-- persistence, which is open even for base 10, and the elementary estimate
-- dp b n <= (b - 1)^(1 + log_b n) iterates as n -> n^c with c = log_b (b - 1) < 1 and so needs
-- about log log n steps to reach a fixed bound, giving no uniform funnel.
--
-- The descent proof is by strong induction on n along the digit recursion
-- digits b n = n % b :: digits b (n / b), so dp b n = (n % b) * dp b (n / b) and
-- n = (n % b) + b * (n / b). With d = n % b and q = n / b: if d = 0 the product is 0; if q < b
-- then dp b q = q and d * q <= (b - 1) * q = b * q - q < b * q + d; if b <= q the induction
-- hypothesis gives dp b q <= q - 1, hence d * dp b q <= d * q - d <= b * q - q - d < b * q + d.
-- H2 then takes a Finset.sup of the per-n first hitting times over the finite window.

namespace OMA.R_oeis_a245760_R1

private lemma dp_rec (b n : ℕ) (hb : 2 ≤ b) (hn : 1 ≤ n) :
    S_oeis_a245760.dp b n = (n % b) * S_oeis_a245760.dp b (n / b) := by
  have hb1 : 1 < b := hb
  have hn0 : n ≠ 0 := Nat.ne_of_gt hn
  show (Nat.digits b n).prod = (n % b) * (Nat.digits b (n / b)).prod
  rw [Nat.digits_eq_cons_digits_div hb1 hn0, List.prod_cons]

private lemma dp_single (b q : ℕ) (hb : 2 ≤ b) (hq1 : 1 ≤ q) (hq : q < b) : S_oeis_a245760.dp b q = q := by
  have hb1 : 1 < b := hb
  have hq0 : q ≠ 0 := Nat.ne_of_gt hq1
  show (Nat.digits b q).prod = q
  rw [Nat.digits_eq_cons_digits_div hb1 hq0, Nat.mod_eq_of_lt hq, Nat.div_eq_of_lt hq,
    Nat.digits_zero]
  simp

private lemma descent_from (b : ℕ) (hb : 2 ≤ b) : ∀ n : ℕ, b ≤ n → S_oeis_a245760.dp b n < n := by
  classical
  intro n
  refine Nat.strong_induction_on n (fun n ih => ?_)
  intro hn
  have hb1 : 1 < b := hb
  have hn0 : n ≠ 0 := by omega
  set d := n % b with hd
  set q := n / b with hq
  have hdlt : d < b := Nat.mod_lt n (by omega)
  have hn_eq : n = d + b * q := by rw [hd, hq]; exact (Nat.mod_add_div n b).symm
  have hqn : q < n := by rw [hq]; exact Nat.div_lt_self (by omega) hb
  have hq1 : 1 ≤ q := by
    by_contra h
    have hq0 : q = 0 := Nat.lt_one_iff.mp (Nat.not_le.mp h)
    rw [hq0, Nat.mul_zero, Nat.add_zero] at hn_eq
    omega
  have hrec : S_oeis_a245760.dp b n = d * S_oeis_a245760.dp b q := by rw [hd, hq]; exact dp_rec b n hb (by omega)
  by_cases hd0 : d = 0
  · rw [hrec, hd0, zero_mul]; omega
  · have hd1 : 1 ≤ d := Nat.pos_of_ne_zero hd0
    by_cases hqb : q < b
    · have hdpq : S_oeis_a245760.dp b q = q := dp_single b q hb hq1 hqb
      rw [hrec, hdpq]
      have hle : d * q ≤ b * q - q := by
        calc d * q ≤ (b - 1) * q := Nat.mul_le_mul_right q (by omega)
          _ = b * q - q := by rw [Nat.sub_mul, Nat.one_mul]
      nlinarith
    · have hlt : S_oeis_a245760.dp b q < q := ih q hqn (by omega)
      rw [hrec]
      have hle1 : S_oeis_a245760.dp b q ≤ q - 1 := by omega
      have hle2 : d * S_oeis_a245760.dp b q ≤ d * q - d := by
        calc d * S_oeis_a245760.dp b q ≤ d * (q - 1) := Nat.mul_le_mul_left d hle1
          _ = d * q - d := by rw [Nat.mul_comm, Nat.sub_mul, Nat.one_mul, Nat.mul_comm]
      have hle3 : d * q ≤ b * q - q := by
        calc d * q ≤ (b - 1) * q := Nat.mul_le_mul_right q (by omega)
          _ = b * q - q := by rw [Nat.sub_mul, Nat.one_mul]
      have hstep : d * S_oeis_a245760.dp b q ≤ b * q - q - d := by omega
      nlinarith

private lemma window_from (b : ℕ) (hb : 2 ≤ b) :
    ∃ M : ℕ, ∀ n : ℕ, n < b ^ b → ∃ j ≤ M, (S_oeis_a245760.dp b)^[j] n < b := by
  classical
  have hterm (n : ℕ) : ∃ j, (S_oeis_a245760.dp b)^[j] n < b := by
    refine Nat.strong_induction_on n (fun n ih => ?_)
    by_cases hlt : n < b
    · exact ⟨0, by simpa using hlt⟩
    · have hdn : S_oeis_a245760.dp b n < n := descent_from b hb n (by omega)
      obtain ⟨j, hj⟩ := ih (S_oeis_a245760.dp b n) hdn
      exact ⟨j + 1, by rw [Function.iterate_add_apply]; exact hj⟩
  refine ⟨(Finset.range (b ^ b)).sup (fun m => (Nat.find (hterm m) : ℕ)), fun n hn => ?_⟩
  refine ⟨Nat.find (hterm n), ?_, Nat.find_spec (hterm n)⟩
  exact Finset.le_sup (f := (fun m => (Nat.find (hterm m) : ℕ))) (Finset.mem_range.mpr hn)

def H1 : Prop := ∀ b n : ℕ, 2 ≤ b → b ≤ n → S_oeis_a245760.dp b n < n

def H2 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ M : ℕ, ∀ n : ℕ, n < b ^ b → ∃ j ≤ M, (S_oeis_a245760.dp b)^[j] n < b

def H3 : Prop :=
  ∀ b : ℕ, 2 ≤ b → ∃ M : ℕ, ∀ n : ℕ, ∃ j ≤ M, (S_oeis_a245760.dp b)^[j] n < b ^ b

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a245760.main := by
  intro _h1 h2 h3 b hb
  obtain ⟨M1, hM1⟩ := h3 b hb
  obtain ⟨M0, hM0⟩ := h2 b hb
  refine ⟨M1 + M0, fun n => ?_⟩
  obtain ⟨j1, hj1, hv1⟩ := hM1 n
  obtain ⟨j2, hj2, hv2⟩ := hM0 ((S_oeis_a245760.dp b)^[j1] n) hv1
  refine ⟨j1 + j2, Nat.add_le_add hj1 hj2, ?_⟩
  rw [show (S_oeis_a245760.dp b)^[j1 + j2] n = (S_oeis_a245760.dp b)^[j2] ((S_oeis_a245760.dp b)^[j1] n)
      by rw [Nat.add_comm, Function.iterate_add_apply]]
  exact hv2

end OMA.R_oeis_a245760_R1
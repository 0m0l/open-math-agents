import OMAReductions.R_mo_509684_R1
import Mathlib.Data.Nat.Choose.Lucas
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Nat.Prime.Factorial

namespace OMA.MO509684H1

open Finset

lemma dvd_choose_iff (q n m : ℕ) [hq : Fact q.Prime] :
    q ∣ n.choose m ↔ q ∣ (n % q).choose (m % q) ∨ q ∣ (n / q).choose (m / q) := by
  have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := n) (k := m) (p := q)
  unfold Nat.ModEq at h
  rw [Nat.dvd_iff_mod_eq_zero, h, ← Nat.dvd_iff_mod_eq_zero, hq.out.dvd_mul]

lemma small {q : ℕ} (hq : q.Prime) (a b : ℕ) (ha : a < q) : q ∣ a.choose b ↔ a < b := by
  constructor
  · intro h
    by_contra hb
    push Not at hb
    have h1 := Nat.choose_mul_factorial_mul_factorial hb
    have h2 : q ∣ a.factorial := h1 ▸ dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _
    rw [Nat.Prime.dvd_factorial hq] at h2
    omega
  · intro h
    rw [Nat.choose_eq_zero_of_lt h]
    exact dvd_zero _

lemma count (q : ℕ) [hF : Fact q.Prime] (n : ℕ) :
    ((range (n + 1)).filter (fun m => ¬ q ∣ n.choose m)).card =
      ((Nat.digits q n).map (· + 1)).prod := by
  have hq := hF.out
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · rw [Finset.range_one, Finset.filter_singleton, if_pos (by simp [hq.not_dvd_one])]; simp
  · rw [Nat.digits_def' hq.one_lt hn, List.map_cons, List.prod_cons,
      ← ih (n / q) (Nat.div_lt_self hn hq.one_lt), ← Finset.card_range (n % q + 1),
      ← Finset.card_product]
    have hnq := Nat.mod_lt n hq.pos
    apply Finset.card_nbij' (fun m => (m % q, m / q)) (fun x => x.1 + q * x.2)
    · intro m hm
      simp only [Finset.mem_coe, mem_filter, mem_range, mem_product] at hm ⊢
      obtain ⟨_, hm2⟩ := hm
      rw [dvd_choose_iff, small hq _ _ hnq] at hm2
      push Not at hm2
      have : m / q ≤ n / q := by
        by_contra h
        exact hm2.2 (by rw [Nat.choose_eq_zero_of_lt (by omega)]; exact dvd_zero _)
      exact ⟨by omega, by omega, hm2.2⟩
    · rintro ⟨r, d⟩ hx
      simp only [Finset.mem_coe, mem_filter, mem_range, mem_product] at hx ⊢
      obtain ⟨hr, hd1, hd2⟩ := hx
      have hrq : r < q := by omega
      have hmod : (r + q * d) % q = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq]
      have hdiv : (r + q * d) / q = d := by
        rw [Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt hrq, zero_add]
      refine ⟨?_, ?_⟩
      · have h1 : q * d ≤ q * (n / q) := Nat.mul_le_mul_left q (by omega)
        have := Nat.mod_add_div n q
        omega
      · rw [dvd_choose_iff, hmod, hdiv, small hq _ _ hnq]
        push Not
        exact ⟨by omega, hd2⟩
    · intro m _
      exact Nat.mod_add_div m q
    · rintro ⟨r, d⟩ hx
      simp only [Finset.mem_coe, mem_filter, mem_range, mem_product] at hx
      have hrq : r < q := by omega
      have hmod : (r + q * d) % q = r := by
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hrq]
      have hdiv : (r + q * d) / q = d := by
        rw [Nat.add_mul_div_left _ _ hq.pos, Nat.div_eq_of_lt hrq, zero_add]
      simp only [hmod, hdiv]

end OMA.MO509684H1

open Finset OMA.MO509684H1 in
theorem OMA.solution : OMA.R_mo_509684_R1.H1 := by
  intro q p hq hp hqp
  have := Fact.mk hq
  have := Fact.mk hp
  have hcop : Nat.Coprime q p := (Nat.coprime_primes hq hp).mpr (by omega)
  have hN : 0 < q * p := Nat.mul_pos hq.pos hp.pos
  have hNp : q * p % p = 0 := by simp
  have hNq : q * p % q = 0 := by simp
  have hA := count p (q * p)
  have hB := count q (q * p)
  rw [Nat.digits_def' hp.one_lt hN, hNp, Nat.mul_div_cancel q hp.pos,
    Nat.digits_of_lt p q hq.ne_zero hqp] at hA
  rw [Nat.digits_def' hq.one_lt hN, hNq, Nat.mul_div_cancel_left p hq.pos] at hB
  simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil] at hA hB
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := range (q * p + 1)) (fun k => q * p ∣ (q * p).choose k)
  have hor : (range (q * p + 1)).filter (fun k => ¬ q * p ∣ (q * p).choose k) =
      (range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k) ∪
        (range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k) := by
    rw [← Finset.filter_or]
    apply Finset.filter_congr
    intro k _
    constructor
    · intro h
      by_contra h'
      push Not at h'
      exact h (hcop.mul_dvd_of_dvd_of_dvd h'.2 h'.1)
    · rintro (h | h) h'
      · exact h (dvd_trans (dvd_mul_left p q) h')
      · exact h (dvd_trans (dvd_mul_right q p) h')
  have hinter : (range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k) ∩
        (range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k) = {0, q * p} := by
    rw [← Finset.filter_and]
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hk, hpk, hqk⟩
      rw [dvd_choose_iff p, hNp, small hp 0 _ hp.pos] at hpk
      rw [dvd_choose_iff q, hNq, small hq 0 _ hq.pos] at hqk
      push Not at hpk hqk
      have h1 : p ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      have h2 : q ∣ k := Nat.dvd_of_mod_eq_zero (by omega)
      obtain ⟨c, rfl⟩ := hcop.mul_dvd_of_dvd_of_dvd h2 h1
      have hc : c ≤ 1 := by
        by_contra h
        have : q * p * 2 ≤ q * p * c := Nat.mul_le_mul_left (q * p) (by omega)
        omega
      interval_cases c <;> simp
    · rintro (rfl | rfl) <;> simp [hq.not_dvd_one, hp.not_dvd_one]
  have hui := Finset.card_union_add_card_inter
    ((range (q * p + 1)).filter (fun k => ¬ p ∣ (q * p).choose k))
    ((range (q * p + 1)).filter (fun k => ¬ q ∣ (q * p).choose k))
  rw [← hor, hinter, Finset.card_pair (by omega)] at hui
  rw [Finset.card_range] at hsplit
  unfold OMA.S_mo_509684.divisibleCount
  omega

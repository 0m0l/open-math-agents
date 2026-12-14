import OMAStatements.S_oeis_a364470

/-!
Robert Israel's conjecture (https://oeis.org/A364470), statement PR #16240.
The first proof in PR #23387 established the doubling criterion below.
Here four initial transitions generate a single comparison sequence. Its
greedy minimality propagates by doubling twice, and induction identifies
each term directly with the sequence defined by the infimum.
-/

namespace OMA.S_oeis_a364470

private lemma omega_mul {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    Omega (x * y) = Omega x + Omega y := by
  simpa only [Omega, List.length_append] using
    (Nat.perm_primeFactorsList_mul hx.ne' hy.ne').length_eq

private lemma omega_double {x : ℕ} (hx : 0 < x) : Omega (2 * x) = 1 + Omega x := by
  rw [omega_mul (by decide) hx, show Omega 2 = 1 by simp [Omega, Nat.primeFactorsList_prime Nat.prime_two]]

private lemma three_pow_length_le_prod (l : List ℕ) (h : ∀ p ∈ l, 3 ≤ p) :
    3 ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simpa [pow_succ, Nat.mul_comm] using Nat.mul_le_mul hp hl

private lemma three_pow_omega_le {k : ℕ} (hk : Odd k) : 3 ^ Omega k ≤ k := by
  have hne : k ≠ 0 := by obtain ⟨m, hm⟩ := hk; omega
  have h : ∀ p ∈ k.primeFactorsList, 3 ≤ p := by
    intro p hp
    by_contra! hsmall
    have ht := (Nat.prime_of_mem_primeFactorsList hp).two_le
    have heq : p = 2 := by omega
    subst p
    have hd := Nat.dvd_of_mem_primeFactorsList hp
    exact (Nat.not_even_iff_odd.mpr hk) (even_iff_two_dvd.mpr hd)
  simpa only [Omega, Nat.prod_primeFactorsList hne] using three_pow_length_le_prod _ h

private def Step (p q n : ℕ) : Prop :=
  p < q ∧ Omega q + Omega (p + q) = n ∧
    ∀ k : Fin q, p < k.val → Omega k.val + Omega (p + k.val) ≠ n

private def Certified (p q n : ℕ) : Prop := Step p q n ∧ q * (p + q) < 3 ^ n

/-- Doubling preserves minimality. Odd candidates have product at least
`3^(n+2)`, while even candidates reduce to the old search interval. -/
private lemma double_certified {p q n : ℕ} (h : Certified p q n) :
    Certified (2 * p) (2 * q) (n + 2) := by
  obtain ⟨⟨hpq, hqn, hmin⟩, hbound⟩ := h
  have hg : (2 * q) * (2 * p + 2 * q) < 3 ^ (n + 2) := by
    rw [pow_add]
    nlinarith
  refine ⟨⟨by omega, ?_, ?_⟩, hg⟩
  · rw [show 2 * p + 2 * q = 2 * (p + q) by ring,
      omega_double (by omega : 0 < q), omega_double (by omega : 0 < p + q)]
    omega
  · rintro ⟨k, hkq⟩ hpk hkn
    change 2 * p < k at hpk
    change Omega k + Omega (2 * p + k) = n + 2 at hkn
    rcases Nat.even_or_odd k with he | ho
    · obtain ⟨j, hj⟩ := he
      have hk : k = 2 * j := by omega
      have hpj : p < j := by omega
      have hslow := hmin ⟨j, by omega⟩ hpj
      rw [hk, show 2 * p + 2 * j = 2 * (p + j) by ring,
        omega_double (by omega : 0 < j), omega_double (by omega : 0 < p + j)] at hkn
      exact hslow (by change Omega j + Omega (p + j) = n; omega)
    · have ha : Odd (2 * p + k) := by
        obtain ⟨j, hj⟩ := ho
        exact ⟨p + j, by omega⟩
      have hlow := three_pow_omega_le (ho.mul ha)
      rw [omega_mul (by omega) (by omega), hkn] at hlow
      have hlt : k * (2 * p + k) < (2 * q) * (2 * p + 2 * q) :=
        (Nat.mul_lt_mul_of_pos_right hkq (by omega)).trans_le
          (Nat.mul_le_mul_left _ (by omega))
      exact hlow.not_gt (hlt.trans hg)

private lemma next_eq {j q : ℕ} (hj : 1 ≤ j) (h : Step (a j) q (j + 1)) :
    a (j + 1) = q := by
  cases j with
  | zero => omega
  | succ j =>
    let S : Set ℕ := {k | a (j + 1) < k ∧ Omega (k * (a (j + 1) + k)) = j + 2}
    change sInf S = q
    have hq : q ∈ S := by
      refine ⟨h.1, ?_⟩
      rw [omega_mul (by have := h.1; omega) (by have := h.1; omega)]
      exact h.2.1
    have hm := Nat.sInf_mem (show S.Nonempty from ⟨q, hq⟩)
    apply le_antisymm (Nat.sInf_le hq)
    by_contra! hlt
    obtain ⟨hpos, hval⟩ := hm
    rw [omega_mul (by omega) (by omega)] at hval
    exact h.2.2 ⟨sInf S, hlt⟩ hpos hval

private def tail : ℕ → ℕ
  | 0 => 32
  | 1 => 56
  | 2 => 80
  | 3 => 120
  | n + 4 => 4 * tail n

set_option maxRecDepth 7000 in
private theorem transitions : ∀ i, Certified (tail i) (tail (i + 1)) (i + 8)
  | 0 | 1 | 2 | 3 => by unfold Certified Step; decide +kernel
  | i + 4 => by
    change Certified (4 * tail i) (4 * tail (i + 1)) (i + 4 + 8)
    convert double_certified (double_certified (transitions i)) using 1 <;> ring

private def model : ℕ → ℕ
  | 0 => 1
  | 1 => 2
  | 2 => 7
  | 3 => 11
  | 4 => 13
  | 5 => 19
  | n + 6 => tail n

set_option maxRecDepth 7000 in
private theorem model_step : ∀ i, Step (model i) (model (i + 1)) (i + 2)
  | 0 | 1 | 2 | 3 | 4 | 5 => by unfold Step; decide +kernel
  | i + 6 => (transitions i).1

private theorem terms (i : ℕ) : a (i + 1) = model i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    apply next_eq (j := i + 1) (by omega)
    rw [ih]
    exact model_step i

end OMA.S_oeis_a364470

open OMA.S_oeis_a364470 in
theorem OMA.solution : type_of% @OMA.S_oeis_a364470.main := by
  intro n hn
  obtain ⟨i, rfl⟩ : ∃ i, n = i + 7 := ⟨n - 7, by omega⟩
  exact (terms (i + 10)).trans (congrArg (4 * ·) (terms (i + 6)).symm)

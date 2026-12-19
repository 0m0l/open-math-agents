import OMAReductions.R_Erdos1052_erdos_1052_R38
import Mathlib

-- Step Erdos1052.erdos_1052.R38.H1: Dedekind psi product formula, the 48 / 17 abundance bound, the
-- odd-part ceiling 32 ∏ p ≤ 17 ∏ (p + 1), and at least five prime factors (for 16 ∣ n).
-- Credit: @faddat

/-!
Termwise `(p ^ e + p ^ (e - 1)) p = p ^ e (p + 1)`. For odd `p`, `(1 + q) p ≤ q (p + 1)` with
`q = p ^ e ≥ p`, so `∏ (1 + q) ∏ p ≤ ∏ q ∏ (p + 1)` over the odd prime factors; with
`(1 + t) ∏ (1 + q) = 2 t ∏ q` (`t = 2 ^ v_2(n) ≥ 16`) this gives `2 t ∏ p ≤ (1 + t) ∏ (p + 1)`, hence
`32 ∏ p ≤ 17 ∏ (p + 1)`, and multiplying by the factor 3 / 2 at 2 gives `48 n ≤ 17 ψ(n)`. Three or fewer
distinct odd primes have `32 ∏ p > 17 ∏ (p + 1)` (the extreme case is `3, 5, 7`).
-/

namespace OMA.E1052R38H1

theorem key1 (x : ℕ) (hx : 3 ≤ x) : 17 * (x + 1) < 32 * x := by omega

theorem key2 (x y : ℕ) (hx : 3 ≤ x) (hy : x + 2 ≤ y) : 17 * ((x + 1) * (y + 1)) < 32 * (x * y) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 3 := ⟨x - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 5 + a := ⟨y - 5 - a, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (a * b), Nat.zero_le (a * a)]

theorem key3 (x y z : ℕ) (hx : 3 ≤ x) (hy : x + 2 ≤ y) (hz : y + 2 ≤ z) :
    17 * ((x + 1) * (y + 1) * (z + 1)) < 32 * (x * y * z) := by
  obtain ⟨a, rfl⟩ : ∃ a, x = a + 3 := ⟨x - 3, by omega⟩
  obtain ⟨b, rfl⟩ : ∃ b, y = b + 5 := ⟨y - 5, by omega⟩
  obtain ⟨c, rfl⟩ : ∃ c, z = c + 7 := ⟨z - 7, by omega⟩
  ring_nf
  nlinarith [Nat.zero_le (a * b * c), Nat.zero_le (a * b), Nat.zero_le (a * c), Nat.zero_le (b * c)]

theorem odd_prime_ge (p : ℕ) (hp : p.Prime) (h2 : p ≠ 2) : 3 ≤ p ∧ p % 2 = 1 := by
  have := hp.two_le
  have ho := Nat.odd_iff.mp (hp.odd_of_ne_two h2)
  omega

theorem sep (x y : ℕ) (hx : x % 2 = 1) (hy : y % 2 = 1) (hxy : x < y) : x + 2 ≤ y := by omega

end OMA.E1052R38H1

open OMA.E1052R38H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R38.H1 := by
  intro n hn ha hprod hsig
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have hA : (∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
      (∏ p ∈ n.primeFactors, p) = n * (∏ p ∈ n.primeFactors, (p + 1)) := by
    have hr : n * (∏ p ∈ n.primeFactors, (p + 1)) =
        (∏ p ∈ n.primeFactors, p ^ n.factorization p) * (∏ p ∈ n.primeFactors, (p + 1)) := by
      rw [hprod]
    rw [hr, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro p hp
    obtain ⟨e, he⟩ : ∃ e, n.factorization p = e + 1 := ⟨n.factorization p - 1, by
      have := hpos p hp; omega⟩
    rw [he, Nat.add_sub_cancel]
    ring
  set O := n.primeFactors.erase 2 with hO
  have hOodd : ∀ p ∈ O, 3 ≤ p ∧ p % 2 = 1 := fun p hp =>
    odd_prime_ge p (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)) (Finset.ne_of_mem_erase hp)
  set t := 2 ^ n.factorization 2 with ht
  have ht16 : 16 ≤ t := by
    rw [ht]
    calc 16 = 2 ^ 4 := by norm_num
      _ ≤ 2 ^ n.factorization 2 := Nat.pow_le_pow_right (by norm_num) ha
  set Q := ∏ p ∈ O, p ^ n.factorization p with hQ
  set Pp := ∏ p ∈ O, (1 + p ^ n.factorization p) with hPp
  set PO := ∏ p ∈ O, p with hPO
  set PS := ∏ p ∈ O, (p + 1) with hPS
  have hn' : t * Q = n := by rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem]
  have hs' : (1 + t) * Pp = 2 * t * Q := by
    rw [mul_assoc, hn', ← hsig, ← Finset.mul_prod_erase _ _ h2mem]
  have hterm : Pp * PO ≤ Q * PS := by
    rw [hPp, hPO, hQ, hPS, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have hle : p ≤ p ^ n.factorization p :=
      Nat.le_self_pow (n := n.factorization p) (by have := hpos p (Finset.mem_of_mem_erase hp); omega) p
    generalize p ^ n.factorization p = q at hle ⊢
    nlinarith
  have hPOpos : 0 < PO := Finset.prod_pos fun p hp => by have := hOodd p hp; omega
  have hQpos : 0 < Q := Finset.prod_pos fun p hp => by
    have := hOodd p hp; exact pow_pos (by omega) _
  -- 2 t PO ≤ (1 + t) PS
  have hC0 : 2 * t * PO ≤ (1 + t) * PS := by
    have e1 : (1 + t) * Pp * PO ≤ (1 + t) * (Q * PS) := by
      rw [mul_assoc]; exact Nat.mul_le_mul_left _ hterm
    rw [hs'] at e1
    have e2 : Q * (2 * t * PO) ≤ Q * ((1 + t) * PS) := by
      calc Q * (2 * t * PO) = 2 * t * Q * PO := by ring
        _ ≤ (1 + t) * (Q * PS) := e1
        _ = Q * ((1 + t) * PS) := by ring
    exact Nat.le_of_mul_le_mul_left e2 hQpos
  have hC : 32 * PO ≤ 17 * PS := by
    have e3 : 2 * t * (32 * PO) ≤ 2 * t * (17 * PS) := by
      calc 2 * t * (32 * PO) = 32 * (2 * t * PO) := by ring
        _ ≤ 32 * ((1 + t) * PS) := Nat.mul_le_mul_left _ hC0
        _ = (32 * (1 + t)) * PS := by ring
        _ ≤ (34 * t) * PS := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * t * (17 * PS) := by ring
    exact Nat.le_of_mul_le_mul_left e3 (by omega)
  have hpf : ∏ p ∈ n.primeFactors, p = 2 * PO := (Finset.mul_prod_erase _ (fun p => p) h2mem).symm
  have hps : ∏ p ∈ n.primeFactors, (p + 1) = 3 * PS :=
    (Finset.mul_prod_erase _ (fun p => p + 1) h2mem).symm
  refine ⟨hA, ?_, hC, ?_⟩
  · rw [hpf, hps] at hA
    have e : 2 * PO * (48 * n) ≤ 2 * PO *
        (17 * ∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) := by
      calc 2 * PO * (48 * n) = 3 * n * (32 * PO) := by ring
        _ ≤ 3 * n * (17 * PS) := Nat.mul_le_mul_left _ hC
        _ = 17 * (n * (3 * PS)) := by ring
        _ = 17 * ((∏ p ∈ n.primeFactors, (p ^ n.factorization p + p ^ (n.factorization p - 1))) *
              (2 * PO)) := by rw [hA]
        _ = _ := by ring
    exact Nat.le_of_mul_le_mul_left e (by omega)
  · have hcard : O.card + 1 = n.primeFactors.card := Finset.card_erase_add_one h2mem
    by_contra hlt
    push_neg at hlt
    have hO3 : O.card ≤ 3 := by omega
    interval_cases hc : O.card
    · rw [Finset.card_eq_zero] at hc
      rw [hPO, hPS, hc] at hC
      simp at hC
    · obtain ⟨x, hx⟩ := Finset.card_eq_one.mp hc
      have := hOodd x (by rw [hx]; simp)
      rw [hPO, hPS, hx] at hC
      simp at hC
      have := key1 x this.1
      omega
    · obtain ⟨x, y, hxy, hxyO⟩ := Finset.card_eq_two.mp hc
      have hx := hOodd x (by rw [hxyO]; simp)
      have hy := hOodd y (by rw [hxyO]; simp)
      rw [hPO, hPS, hxyO, Finset.prod_pair hxy, Finset.prod_pair hxy] at hC
      rcases Nat.lt_or_gt_of_ne hxy with h | h
      · have := key2 x y hx.1 (sep x y hx.2 hy.2 h)
        omega
      · have := key2 y x hy.1 (sep y x hy.2 hx.2 h)
        nlinarith
    · obtain ⟨x, y, z, hxy, hxz, hyz, hO'⟩ := Finset.card_eq_three.mp hc
      have hx := hOodd x (by rw [hO']; simp)
      have hy := hOodd y (by rw [hO']; simp)
      have hz := hOodd z (by rw [hO']; simp)
      have e1 : PO = x * y * z := by
        rw [hPO, hO', Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]; ring
      have e2 : PS = (x + 1) * (y + 1) * (z + 1) := by
        rw [hPS, hO', Finset.prod_insert (by simp [hxy, hxz]), Finset.prod_pair hyz]; ring
      rw [e1, e2] at hC
      rcases Nat.lt_or_gt_of_ne hxy with h1 | h1 <;> rcases Nat.lt_or_gt_of_ne hxz with h2 | h2 <;>
        rcases Nat.lt_or_gt_of_ne hyz with h3 | h3
      · have := key3 x y z hx.1 (sep _ _ hx.2 hy.2 h1) (sep _ _ hy.2 hz.2 h3); linarith
      · have := key3 x z y hx.1 (sep _ _ hx.2 hz.2 h2) (sep _ _ hz.2 hy.2 h3); linarith
      · omega
      · have := key3 z x y hz.1 (sep _ _ hz.2 hx.2 h2) (sep _ _ hx.2 hy.2 h1); linarith
      · have := key3 y x z hy.1 (sep _ _ hy.2 hx.2 h1) (sep _ _ hx.2 hz.2 h2); linarith
      · omega
      · have := key3 y z x hy.1 (sep _ _ hy.2 hz.2 h3) (sep _ _ hz.2 hx.2 h2); linarith
      · have := key3 z y x hz.1 (sep _ _ hz.2 hy.2 h3) (sep _ _ hy.2 hx.2 h1); linarith

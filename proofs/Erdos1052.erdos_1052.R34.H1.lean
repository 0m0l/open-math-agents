import OMAReductions.R_Erdos1052_erdos_1052_R34
import Mathlib

-- Step Erdos1052.erdos_1052.R34.H1: the conjugate product ceiling and totient bounds for
-- numbers with prod (1 + p ^ v_p(n)) = 2 n.
-- Credit: @faddat

/-!
With `q_p = p ^ v_p(n)`, `Q`, `Pm`, `Pp` the products of `q`, `q - 1`, `1 + q` over the odd prime
factors and `t = 2 ^ v_2(n)`: `n = t Q`, `(1 + t) Pp = 2 t Q` and `Pm Pp ≤ Q ^ 2` (termwise
`(q - 1)(q + 1) ≤ q ^ 2`). Then `c Pm < d Q` whenever `c (1 + t) < 2 d t`, which gives every
clause (`c, d = 2 (t - 1), t`; `3, 2`; `15, 8`), with `φ(n) = 2 ^ (a - 1) ∏ p ^ (e - 1) (p - 1)`.
-/

namespace OMA.E1052R34H1

lemma core2 (t Q Pm Pp c d : ℕ) (hQ : 0 < Q) (h1 : Pm * Pp ≤ Q ^ 2)
    (h2 : (1 + t) * Pp = 2 * t * Q) (hcd : c * (1 + t) < 2 * d * t) : c * Pm < d * Q := by
  by_contra h
  push_neg at h
  have e1 : d * Q * ((1 + t) * Pp) ≤ c * Pm * ((1 + t) * Pp) := Nat.mul_le_mul_right _ h
  have e2 : c * Pm * ((1 + t) * Pp) = c * (1 + t) * (Pm * Pp) := by ring
  have e3 : c * (1 + t) * (Pm * Pp) ≤ c * (1 + t) * Q ^ 2 := Nat.mul_le_mul_left _ h1
  have e4 : d * Q * ((1 + t) * Pp) = 2 * d * t * Q ^ 2 := by rw [h2]; ring
  have hQ2 : 0 < Q ^ 2 := by positivity
  have : 2 * d * t * Q ^ 2 ≤ c * (1 + t) * Q ^ 2 := by omega
  have := Nat.le_of_mul_le_mul_right this hQ2
  omega

lemma term_le (q : ℕ) : (q - 1) * (1 + q) ≤ q * q := by
  rcases q with _ | r
  · simp
  · simp only [Nat.add_sub_cancel]
    nlinarith

lemma tot_term (p e : ℕ) (hp : 1 ≤ p) (he : 1 ≤ e) : p ^ (e - 1) * (p - 1) ≤ p ^ e - 1 := by
  obtain ⟨e', rfl⟩ : ∃ e', e = e' + 1 := ⟨e - 1, by omega⟩
  obtain ⟨r, rfl⟩ : ∃ r, p = r + 1 := ⟨p - 1, by omega⟩
  simp only [Nat.add_sub_cancel, pow_succ]
  have hm : 1 ≤ (r + 1) ^ e' := Nat.one_le_pow _ _ (by omega)
  generalize (r + 1) ^ e' = m at hm ⊢
  have : m * (r + 1) = m * r + m := by ring
  omega

end OMA.E1052R34H1

open OMA.E1052R34H1 in
theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R34.H1 := by
  intro n hn ha hprod hsig
  set a := n.factorization 2 with hadef
  have h2mem : 2 ∈ n.primeFactors := by
    rw [← Nat.support_factorization, Finsupp.mem_support_iff]; omega
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := by
    intro p hp
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hp
    omega
  have hp1 : ∀ p ∈ n.primeFactors, 1 ≤ p := fun p hp => (Nat.prime_of_mem_primeFactors hp).one_lt.le
  set P := n.primeFactors.erase 2 with hP
  set Q := ∏ p ∈ P, p ^ n.factorization p with hQdef
  set Pm := ∏ p ∈ P, (p ^ n.factorization p - 1) with hPm
  set Pp := ∏ p ∈ P, (1 + p ^ n.factorization p) with hPp
  set t := 2 ^ a with ht
  have hn' : t * Q = n := by
    rw [← hprod, ← Finset.mul_prod_erase _ _ h2mem]
  have hs' : (1 + t) * Pp = 2 * t * Q := by
    rw [mul_assoc, hn', ← hsig, ← Finset.mul_prod_erase _ _ h2mem]
  have hm' : ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) = (t - 1) * Pm := by
    rw [← Finset.mul_prod_erase _ _ h2mem]
  have hQ : 0 < Q := Finset.prod_pos fun p hp =>
    pow_pos (by have := hp1 p (Finset.mem_of_mem_erase hp); omega) _
  have hMP : Pm * Pp ≤ Q ^ 2 := by
    rw [hPm, hPp, ← Finset.prod_mul_distrib, hQdef, sq, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p _ => term_le _
  have ht2 : 2 ≤ t := by
    rw [ht]
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) ha
  have htot : n.totient = ∏ p ∈ n.primeFactors, p ^ (n.factorization p - 1) * (p - 1) := by
    rw [Nat.totient_eq_prod_factorization hn.ne', Finsupp.prod, Nat.support_factorization]
  have htotle : n.totient ≤ ∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1) := by
    rw [htot]
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      tot_term p _ (hp1 p hp) (hpos p hp)
  have c1 : 2 * (t - 1) * Pm < t * Q := by
    apply core2 t Q Pm Pp _ _ hQ hMP hs'
    obtain ⟨s, hs⟩ : ∃ s, t = s + 1 := ⟨t - 1, by omega⟩
    rw [hs, Nat.add_sub_cancel]
    nlinarith
  have C1 : 2 * (∏ p ∈ n.primeFactors, (p ^ n.factorization p - 1)) < n := by
    rw [hm', ← hn', ← mul_assoc]; exact c1
  -- totient with the factor 2 split off
  set u := 2 ^ (a - 1) with hu
  have htu : t = 2 * u := by
    rw [ht, hu, ← pow_succ']; congr 1; omega
  have hphi' : n.totient ≤ u * Pm := by
    rw [htot, ← Finset.mul_prod_erase _ _ h2mem]
    apply Nat.mul_le_mul (le_of_eq (by norm_num [hu, hadef]))
    exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun p hp =>
      tot_term p _ (hp1 p (Finset.mem_of_mem_erase hp)) (hpos p (Finset.mem_of_mem_erase hp))
  refine ⟨C1, htotle, by omega, fun h2 => ?_, fun h4 => ?_⟩
  · have ht4 : 4 ≤ t := by
      rw [ht]
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h2
    have k := core2 t Q Pm Pp 3 2 hQ hMP hs' (by omega)
    have k' : u * (3 * Pm) < u * (2 * Q) := Nat.mul_lt_mul_of_pos_left k (by positivity)
    have hn2 : n = u * (2 * Q) := by rw [← hn', htu]; ring
    have e1 : 3 * (u * Pm) = u * (3 * Pm) := by ring
    omega
  · have ht16 : 16 ≤ t := by
      rw [ht]
      calc 16 = 2 ^ 4 := by norm_num
        _ ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) h4
    have k := core2 t Q Pm Pp 15 8 hQ hMP hs' (by omega)
    have k' : u * (15 * Pm) < u * (8 * Q) := Nat.mul_lt_mul_of_pos_left k (by positivity)
    have hn2 : 4 * n = u * (8 * Q) := by rw [← hn', htu]; ring
    have e1 : 15 * (u * Pm) = u * (15 * Pm) := by ring
    omega

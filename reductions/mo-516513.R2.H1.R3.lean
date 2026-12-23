import OMAReductions.R_mo_516513_R2
import Mathlib

-- Credit: @bigdegenenergy

/-!
Separate the perfect-cofactor obstruction from the deficient cases. An odd perfect number
divisible by three with at least five prime factors would give a counterexample after
multiplication by a sufficiently large prime. The deficient cases below keep a largest
prime factor and its deficient cofactor explicit. A separate hypothesis covers six prime
factors when 315 divides the number, and a divisor-sum interval closes cases directly.
-/

namespace OMA.R_mo_516513_R2_H1_R3

open OMA.S_mo_516513 Finset

private def HasWindow (n : ℕ) : Prop :=
  ∃ m p e c U : ℕ, p.Prime ∧ ¬ p ∣ m ∧ n = m * p ^ e ∧
    (∀ k, c ≤ k → k ≤ U → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k) ∧ c + p ≤ U + 1 ∧
    ∑ d ∈ m.divisors, d ≤ 4 * U ∧ 16 * c ≤ 3 * ∑ d ∈ m.divisors, d

private theorem rep_layer {n p e a b : ℕ} (positive : 0 < n) (prime : p.Prime)
    (notDvd : ¬ p ∣ n) (ra : ∃ s ⊆ n.divisors, ∑ d ∈ s, d = a)
    (rb : ∃ s ⊆ (n * p ^ e).divisors, ∑ d ∈ s, d = b) :
    ∃ s ⊆ (n * p ^ (e+1)).divisors, ∑ d ∈ s, d = a + p * b := by
  obtain ⟨s, hs, sumS⟩ := ra
  obtain ⟨t, ht, sumT⟩ := rb
  have targetPos : n * p ^ (e + 1) ≠ 0 := (Nat.mul_pos positive (pow_pos prime.pos _)).ne'
  have targetForm : n * p ^ (e+1) = p * (n * p ^ e) := by rw [pow_succ']; ring
  have disjoint : Disjoint s (t.image (fun x => p * x)) := by
    apply Finset.disjoint_left.mpr
    intro d ds dt
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp dt
    exact notDvd ((dvd_mul_right p x).trans (Nat.mem_divisors.mp (hs ds)).1)
  refine ⟨s ∪ t.image (fun x => p * x), ?_, ?_⟩
  · intro d hd
    rcases Finset.mem_union.mp hd with ds | dt
    · exact Nat.mem_divisors.mpr
        ⟨(Nat.mem_divisors.mp (hs ds)).1.trans (dvd_mul_right n _), targetPos⟩
    · obtain ⟨x, xt, rfl⟩ := Finset.mem_image.mp dt
      exact Nat.mem_divisors.mpr ⟨targetForm ▸ Nat.mul_dvd_mul_left p
        (Nat.mem_divisors.mp (ht xt)).1, targetPos⟩
  · rw [Finset.sum_union disjoint, Finset.sum_image, ← Finset.mul_sum, sumS, sumT]
    intro x _ y _ eq
    exact Nat.eq_of_mul_eq_mul_left prime.pos eq

/-- Choice of the `p`-layer: an integer in the scaled window splits as `a + p * b`. -/
private theorem split_window {p c U c' U' k : ℕ} (pp : 0 < p) (len : c + p ≤ U + 1) (h' : c' ≤ U')
    (lo : c + p * c' ≤ k) (hi : k ≤ U + p * U') :
    ∃ a b, c ≤ a ∧ a ≤ U ∧ c' ≤ b ∧ b ≤ U' ∧ k = a + p * b := by
  by_cases low : k ≤ U + p * c'
  · exact ⟨k - p * c', c', by omega, by omega, le_rfl, h', by omega⟩
  · rw [not_le] at low
    have hdiv := Nat.div_add_mod (k - U + p - 1) p
    have hmod := Nat.mod_lt (k - U + p - 1) pp
    set b := (k - U + p - 1) / p with hb
    have b1 : c' ≤ b := by
      rw [hb, Nat.le_div_iff_mul_le pp, mul_comm]; omega
    have b2 : b ≤ U' := by
      rw [hb, ← Nat.lt_succ_iff, Nat.div_lt_iff_lt_mul pp, Nat.succ_mul, mul_comm U' p]; omega
    exact ⟨k - p * b, b, by omega, by omega, b1, b2, by omega⟩

private theorem window_growth {m p c U : ℕ} (mpos : 0 < m) (prime : p.Prime) (nd : ¬ p ∣ m)
    (w : ∀ k, c ≤ k → k ≤ U → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k)
    (len : c + p ≤ U + 1) (e : ℕ) :
    ∀ k, c * ∑ i ∈ range (e+1), p ^ i ≤ k → k ≤ U * ∑ i ∈ range (e+1), p ^ i →
      ∃ s ⊆ (m * p ^ e).divisors, ∑ d ∈ s, d = k := by
  have cU : c ≤ U := by have := prime.pos; omega
  induction e with
  | zero => simpa using w
  | succ e ih =>
    intro k lo hi
    rw [geom_sum_succ] at lo hi
    obtain ⟨a, b, a1, a2, b1, b2, rfl⟩ := split_window (k := k) prime.pos len
      (Nat.mul_le_mul_right (∑ i ∈ range (e+1), p ^ i) cU)
      (le_trans (le_of_eq (by ring)) lo) (le_trans hi (le_of_eq (by ring)))
    exact rep_layer mpos prime nd (w a a1 a2) (ih b b1 b2)

private theorem sigma_component {m p e : ℕ} (prime : p.Prime) (nd : ¬ p ∣ m) :
    ∑ d ∈ (m * p ^ e).divisors, d =
      (∑ d ∈ m.divisors, d) * ∑ i ∈ range (e+1), p ^ i := by
  have cop : Nat.Coprime m (p ^ e) :=
    ((Nat.Prime.coprime_iff_not_dvd prime).mpr nd).symm.pow_right e
  rw [cop.sum_divisors_mul, Nat.sum_divisors_prime_pow prime]

private theorem sigma_three_mul_le (a : ℕ) (apos : 0 < a) :
    ∑ d ∈ (3 * a).divisors, d ≤ 4 * ∑ d ∈ a.divisors, d := by
  have sub : (3 * a).divisors ⊆ a.divisors ∪ a.divisors.image (fun x => 3 * x) := by
    intro d hd
    have dv := (Nat.mem_divisors.mp hd).1
    rw [mem_union, mem_image]
    by_cases h : 3 ∣ d
    · obtain ⟨x, rfl⟩ := h
      exact Or.inr ⟨x, Nat.mem_divisors.mpr
        ⟨Nat.dvd_of_mul_dvd_mul_left (by norm_num) dv, apos.ne'⟩, rfl⟩
    · have cop : Nat.Coprime d 3 :=
        ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h).symm
      exact Or.inl (Nat.mem_divisors.mpr ⟨cop.dvd_of_dvd_mul_left dv, apos.ne'⟩)
  calc ∑ d ∈ (3 * a).divisors, d
      ≤ ∑ d ∈ a.divisors ∪ a.divisors.image (fun x => 3 * x), d :=
        sum_le_sum_of_subset sub
    _ ≤ ∑ d ∈ a.divisors, d + ∑ d ∈ a.divisors.image (fun x => 3 * x), d := by
        rw [← sum_union_inter]; exact Nat.le_add_right _ _
    _ = 4 * ∑ d ∈ a.divisors, d := by
        rw [sum_image (fun x _ y _ h => by simpa using h), ← mul_sum]; ring

private theorem half_of_window {n : ℕ} (ab : IsAbundant n)
    (prim : ∀ d ∈ n.properDivisors, ¬ IsAbundant d) (three : 3 ∣ n)
    (h : ∃ m p e c U : ℕ, p.Prime ∧ ¬ p ∣ m ∧ n = m * p ^ e ∧
      (∀ k, c ≤ k → k ≤ U → ∃ s ⊆ m.divisors, ∑ d ∈ s, d = k) ∧ c + p ≤ U + 1 ∧
      ∑ d ∈ m.divisors, d ≤ 4 * U ∧ 16 * c ≤ 3 * ∑ d ∈ m.divisors, d) :
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2 := by
  obtain ⟨m, p, e, c, U, prime, nd, rfl, w, len, upper, lower⟩ := h
  have npos : 0 < m * p ^ e := by
    rcases Nat.eq_zero_or_pos (m * p ^ e) with h0 | h0
    · rw [h0] at ab; simp [IsAbundant] at ab
    · exact h0
  have mpos : 0 < m := Nat.pos_of_mul_pos_right npos
  have big : 2 * (m * p ^ e) < ∑ d ∈ (m * p ^ e).divisors, d := by
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self]
    unfold IsAbundant at ab; omega
  have small : 3 * ∑ d ∈ (m * p ^ e).divisors, d ≤ 8 * (m * p ^ e) := by
    obtain ⟨a, ha⟩ := three
    have apos : 0 < a := by omega
    have hp := prim a (Nat.mem_properDivisors.mpr ⟨⟨3, by rw [ha]; ring⟩, by omega⟩)
    have h1 := sigma_three_mul_le a apos
    rw [Nat.sum_divisors_eq_sum_properDivisors_add_self (n := a)] at h1
    unfold IsAbundant at hp
    rw [ha]; omega
  have growth := window_growth mpos prime nd w len e
  rw [sigma_component prime nd] at big small
  set S := ∑ i ∈ range (e+1), p ^ i
  have u1 := Nat.mul_le_mul_right S upper
  have l1 := Nat.mul_le_mul_right S lower
  have u2 : 4 * U * S = 4 * (U * S) := by ring
  have l2 : 16 * c * S = 16 * (c * S) := by ring
  have l3 : 3 * (∑ d ∈ m.divisors, d) * S = 3 * ((∑ d ∈ m.divisors, d) * S) := by ring
  exact growth _ (by omega) (by omega)


private theorem deficient_cofactor (h1 : ∀ m : ℕ, Odd m → 3 ∣ m → 5 ≤ m.primeFactors.card → ¬ Nat.Perfect m) {n p : ℕ} (ho : Odd n)
    (hna : ∀ d ∈ n.properDivisors, ¬ IsAbundant d)
    (h3 : 3 ∣ n) (hnc : 6 ≤ n.primeFactors.card)
    (hp : p ∈ n.primeFactors) (hpmax : ∀ q ∈ n.primeFactors, q ≤ p) :
    Nat.Deficient (n / p) := by
  have pprime := Nat.prime_of_mem_primeFactors hp
  have pdvd := Nat.dvd_of_mem_primeFactors hp
  have hne : p ≠ 3 := by
    intro h
    have hsub : n.primeFactors ⊆ {3} := by
      intro q hq
      have hq3 := hpmax q hq
      have hqprime := Nat.prime_of_mem_primeFactors hq
      have hqLower := hqprime.two_le
      have hqne : q ≠ 2 := by
        rintro rfl
        have hr := Nat.mod_eq_zero_of_dvd (Nat.dvd_of_mem_primeFactors hq)
        have ho' := Nat.odd_iff.mp ho
        omega
      exact mem_singleton.mpr (by omega)
    have hle := card_le_card hsub
    simp at hle
    omega
  let m := n / p
  have hfac : m * p = n := Nat.div_mul_cancel pdvd
  have hm : 0 < m := Nat.pos_of_mul_pos_right (hfac ▸ ho.pos)
  have hmo : Odd m := by
    have hrem := Nat.odd_iff.mp ho
    refine Nat.odd_iff.mpr ?_
    by_cases h : m % 2 = 0
    · have hmp := Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left (Nat.dvd_of_mod_eq_zero h) p)
      rw [hfac] at hmp
      omega
    · omega
  have h3m : 3 ∣ m := by
    rw [← hfac] at h3
    rcases Nat.prime_three.dvd_mul.mp h3 with hd | hd
    · exact hd
    · exact (hne ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pprime).mp hd).symm).elim
  have hcard : 5 ≤ m.primeFactors.card := by
    rw [← hfac, Nat.primeFactors_mul hm.ne' pprime.ne_zero, pprime.primeFactors] at hnc
    have hb := card_union_le m.primeFactors ({p} : Finset ℕ)
    rw [card_singleton] at hb
    omega
  have hprop : m ∈ n.properDivisors := by
    rw [← hfac]
    exact Nat.mem_properDivisors.mpr ⟨dvd_mul_right _ _, lt_mul_of_one_lt_right hm pprime.one_lt⟩
  have hnot := hna m hprop
  have hnperfect := h1 m hmo h3m hcard
  exact (Nat.deficient_iff_not_abundant_and_not_perfect hm.ne').mpr ⟨hnot, hnperfect⟩

/-- Nonexistence of the odd perfect cofactors that can occur in this branch. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → 3 ∣ m → 5 ≤ m.primeFactors.card → ¬ Nat.Perfect m

/-- Exactly six distinct prime factors, with 315 dividing the number. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    n.primeFactors.card = 6 → 315 ∣ n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Remaining numbers divisible by fifteen, using a deficient cofactor. -/
def H3 : Prop :=
  ∀ n p : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n → 5 ∣ n →
    p ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ p) → Nat.Deficient (n / p) →
    (n.primeFactors.card ≠ 6 ∨ ¬ 315 ∣ n) → ¬ HasWindow n →
    ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

/-- Remaining numbers divisible by three without five, using a deficient cofactor. -/
def H4 : Prop :=
  ∀ n p : ℕ, Odd n → IsAbundant n → (∀ d ∈ n.properDivisors, ¬ IsAbundant d) →
    6 ≤ n.primeFactors.card → 3 ∣ n → ¬ 5 ∣ n →
    p ∈ n.primeFactors → (∀ q ∈ n.primeFactors, q ≤ p) → Nat.Deficient (n / p) →
    ¬ HasWindow n → ∃ s ⊆ n.divisors, ∑ d ∈ s, d = (n + 1) / 2

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_516513_R2.H1 := by
  intro h1 h2 h3 h4 n odd ab prim many three
  by_cases w : HasWindow n
  · exact half_of_window ab prim three w
  by_cases special : n.primeFactors.card = 6 ∧ 315 ∣ n
  · exact h2 n odd ab prim special.1 special.2
  have hne : n.primeFactors.Nonempty := card_pos.mp (by omega)
  obtain ⟨p, hp, hpmax⟩ := exists_max_image n.primeFactors id hne
  change ∀ q ∈ n.primeFactors, q ≤ p at hpmax
  have hd := deficient_cofactor h1 odd prim three many hp hpmax
  by_cases five : 5 ∣ n
  · exact h3 n p odd ab prim many three five hp hpmax hd (by tauto) w
  · exact h4 n p odd ab prim many three five hp hpmax hd w

end OMA.R_mo_516513_R2_H1_R3

import OMAReductions.R_oeis_a232802_R1

open Finset

namespace OMA.R_oeis_a232802_R1_H1_R1

private theorem factorial_at_shift {n k p : ℕ} [Fact p.Prime]
    (hp : p = n + k + 1) :
    (n.factorial : ZMod p) * (k.factorial : ZMod p) = (-1) ^ (k + 1) := by
  have htail : ((n + 1).ascFactorial k : ZMod p) =
      (-1) ^ k * (k.factorial : ZMod p) := by
    calc
      _ = ∏ i ∈ range k, ((n + 1 + i : ℕ) : ZMod p) := by
        rw [Nat.ascFactorial_eq_prod_range, Nat.cast_prod]
      _ = ∏ i ∈ range k, - ((k - 1 - i + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro i hi
        have hlt := Finset.mem_range.mp hi
        have he : n + 1 + i + (k - 1 - i + 1) = p := by omega
        have hadd : ((n + 1 + i : ℕ) : ZMod p) + ((k - 1 - i + 1 : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, he, ZMod.natCast_self]
        linear_combination hadd
      _ = ∏ i ∈ range k, - ((i + 1 : ℕ) : ZMod p) :=
        Finset.prod_range_reflect (fun i => - ((i + 1 : ℕ) : ZMod p)) k
      _ = ∏ i ∈ range k, (-1 : ZMod p) * ((i + 1 : ℕ) : ZMod p) := by
        apply Finset.prod_congr rfl
        intro i _
        rw [neg_one_mul]
      _ = _ := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hfac := congrArg (fun x : ℕ => (x : ZMod p)) (Nat.factorial_mul_ascFactorial n k)
  have hpre : n + k = p - 1 := by omega
  simp only [Nat.cast_mul, htail, hpre, ZMod.wilsons_lemma] at hfac
  have hs : (-1 : ZMod p) ^ k * (-1) ^ k = 1 := by
    rw [← pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    simp
  calc
    (n.factorial : ZMod p) * k.factorial =
        ((-1 : ZMod p) ^ k * (-1) ^ k) * (n.factorial * k.factorial) := by rw [hs, one_mul]
    _ = (-1 : ZMod p) ^ k * ((n.factorial : ZMod p) * ((-1) ^ k * k.factorial)) := by ring
    _ = _ := by rw [hfac, pow_succ]

/-- Every shifted prime gives a square-residue test for a Brocard solution. -/
theorem shifted_prime_filter {n y p k : ℕ} [Fact p.Prime]
    (hp : p = n + k + 1) (hy : n.factorial + 1 = y ^ 2) :
    IsSquare ((k.factorial : ZMod p) * ((k.factorial : ZMod p) + (-1) ^ (k + 1))) := by
  have hshift := factorial_at_shift hp
  have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hy
  push_cast at hcast
  refine (isSquare_iff_exists_sq _).2 ⟨(k.factorial : ZMod p) * y, ?_⟩
  rw [mul_pow, ← hcast, ← hshift]
  ring

/-- The Wilson-prime obstruction when the first successor is prime.
This special case is recorded at https://mathoverflow.net/q/227792. -/
theorem wilson_prime_condition {n y : ℕ} (hp : (n + 1).Prime)
    (hy : n.factorial + 1 = y ^ 2) : (n + 1) ^ 2 ∣ n.factorial + 1 := by
  letI : Fact (n + 1).Prime := ⟨hp⟩
  have hW : (n.factorial : ZMod (n + 1)) = -1 := by
    simpa using factorial_at_shift (n := n) (k := 0) (p := n + 1) (by omega)
  have hz : ((n.factorial + 1 : ℕ) : ZMod (n + 1)) = 0 := by
    rw [Nat.cast_add, Nat.cast_one, hW, neg_add_cancel]
  have hdiv : n + 1 ∣ n.factorial + 1 := (ZMod.natCast_eq_zero_iff ..).mp hz
  rw [hy] at hdiv ⊢
  exact pow_dvd_pow_of_dvd (hp.dvd_of_dvd_pow hdiv) 2

/-- If the successor is prime, it must be a Wilson prime. Every later prime
also gives a square-residue condition. -/
def H1 : Prop := ∀ n k : ℕ, 65 ≤ n → Odd k → (n + 1).Prime →
    (n + 1) ^ 2 ∣ n.factorial + 1 →
    (∀ j : ℕ, (n + j + 1).Prime →
      IsSquare ((j.factorial : ZMod (n + j + 1)) *
        ((j.factorial : ZMod (n + j + 1)) + (-1) ^ (j + 1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a + 1)

/-- The complementary nonprime-successor branch retains the later tests. -/
def H2 : Prop := ∀ n k : ℕ, 65 ≤ n → Odd k → ¬ (n + 1).Prime →
    (∀ j : ℕ, (n + j + 1).Prime →
      IsSquare ((j.factorial : ZMod (n + j + 1)) *
        ((j.factorial : ZMod (n + j + 1)) + (-1) ^ (j + 1)))) →
    let a := 2 ^ (n.factorial.factorization 2 - 2) * k
    n.factorial ≠ 4 * a * (a + 1)

theorem main : H1 → H2 → OMA.R_oeis_a232802_R1.H1 := by
  intro hOne hTwo n k hn hk a he
  have hs : n.factorial + 1 = (2 * a + 1) ^ 2 := by rw [he]; ring
  have hres (j : ℕ) (hp : (n + j + 1).Prime) :
      IsSquare ((j.factorial : ZMod (n + j + 1)) *
        ((j.factorial : ZMod (n + j + 1)) + (-1) ^ (j + 1))) := by
    letI : Fact (n + j + 1).Prime := ⟨hp⟩
    exact shifted_prime_filter (k := j) rfl hs
  by_cases hp : (n + 1).Prime
  · exact hOne n k hn hk hp (wilson_prime_condition hp hs) hres he
  · exact hTwo n k hn hk hp hres he

end OMA.R_oeis_a232802_R1_H1_R1


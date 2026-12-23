import OMAReductions.R_Erdos393_erdos_393_R1

namespace OMA.R_Erdos393_erdos_393_R1_H2_R2

open Finset
open scoped Nat

/-- Elementary growth estimate, obtainable by comparing successive ratios. -/
def H1 : Prop := ∀ b : ℕ, {n : ℕ | n ! ≤ b ^ n}.Finite

/-- A weak fixed-gap radical conjecture. The exponent may depend on the gap.
The union counts a prime dividing both endpoints only once. -/
def H2 : Prop := ∀ d : ℕ, 0 < d → ∃ k : ℕ, ∀ x : ℕ, 0 < x →
  x + d ≤ (∏ p ∈ x.primeFactors ∪ (x + d).primeFactors, p) ^ k

private lemma primes_bound {n x : ℕ} (h : x ∣ n !) :
    x.primeFactors ⊆ (range (n + 1)).filter Nat.Prime := by
  intro p hp
  obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
  exact mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
    (hprime.dvd_factorial.mp (hdvd.trans h))), hprime⟩

/-- Use the largest shift and any smaller one. Their radical divides the primorial,
so a fixed power bound for this pair gives an exponential bound for the full product. -/
theorem main : H1 → H2 → OMA.R_Erdos393_erdos_393_R1.H2 := by
  intro growth gap T hT
  have ht : T.Nonempty := card_pos.mp (by omega)
  let j := T.max' ht
  have hj : j ∈ T := T.max'_mem ht
  obtain ⟨i, hi, hij⟩ := exists_mem_ne (s := T) (by omega) j
  have hlt : i < j := lt_of_le_of_ne (T.le_max' i hi) hij
  obtain ⟨k, hk⟩ := gap (j - i) (by omega)
  refine (growth ((4 ^ k) ^ T.card)).subset ?_
  rintro n ⟨a, ha⟩
  have hd : ∀ t ∈ T, a + t ∣ n ! := by
    intro t ht'
    rw [← ha]
    exact dvd_prod_of_mem (fun u => a + u) ht'
  have hx : 0 < a + i := Nat.pos_of_dvd_of_pos (hd i hi) (Nat.factorial_pos n)
  have hb := hk (a + i) hx
  rw [show a + i + (j - i) = a + j by omega] at hb
  have hr : (∏ p ∈ (a + i).primeFactors ∪ (a + j).primeFactors, p) ≤ primorial n := by
    apply Nat.le_of_dvd (primorial_pos n)
    exact prod_dvd_prod_of_subset _ _ _ (union_subset (primes_bound (hd i hi))
      (primes_bound (hd j hj)))
  change n ! ≤ ((4 ^ k) ^ T.card) ^ n
  calc
    n ! = ∏ t ∈ T, (a + t) := ha.symm
    _ ≤ ∏ _t ∈ T, (a + j) := by
      exact prod_le_prod' fun t ht' => Nat.add_le_add_left (T.le_max' t ht') a
    _ = (a + j) ^ T.card := prod_const _
    _ ≤ ((4 ^ n) ^ k) ^ T.card :=
      Nat.pow_le_pow_left (hb.trans (Nat.pow_le_pow_left
        (hr.trans (primorial_le_four_pow n)) k)) _
    _ = ((4 ^ k) ^ T.card) ^ n := by
      simp only [← pow_mul]
      ring_nf

end OMA.R_Erdos393_erdos_393_R1_H2_R2

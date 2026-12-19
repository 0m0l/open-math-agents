import OMAReductions.R_oeis_a379441_R1
import Mathlib

/-!
For a previous term `h ≥ 2` and any finite list `L`, the number `m = h · rad(h) · q`, with `q` a
prime larger than `h + sum L`, is admissible: `h ∣ m` so `gcd(m, h) = h ≠ 1`, and
`v_p(m) = v_p(h) + 1` for every `p ∣ h`; it is not in `L` since `m ≥ q > sum L`. Hence the set
defining `next` is nonempty and `next L` lies in it. Admissible values share a factor with `h`,
hence at least 2, so by induction every head of `terms k` is at least 2.
-/

namespace Q25A379441
open OMA.S_oeis_a379441

theorem fact_rad (h p : ℕ) (hp : p ∈ h.primeFactors) :
    (∏ q ∈ h.primeFactors, q).factorization p = 1 := by
  rw [Nat.factorization_prod (fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero),
    Finset.sum_apply']
  rw [Finset.sum_eq_single p]
  · exact (Nat.prime_of_mem_primeFactors hp).factorization_self
  · intro q hq hqp
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply, if_neg hqp]
  · intro h'; exact absurd hp h'

theorem exists_adm (h : ℕ) (h2 : 2 ≤ h) (L : List ℕ) : ∃ m, m ∉ L ∧ Adm h m := by
  obtain ⟨q, hqge, hq⟩ := Nat.exists_infinite_primes (h + L.sum + 1)
  set P := ∏ p ∈ h.primeFactors, p with hP
  have hP0 : P ≠ 0 := Finset.prod_ne_zero_iff.2 fun p hp => (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hq0 : q ≠ 0 := hq.ne_zero
  refine ⟨h * P * q, ?_, ?_, ?_, ?_⟩
  · intro hm
    have h1 := List.le_sum_of_mem hm
    have h2 : q ≤ h * P * q := Nat.le_mul_of_pos_left q (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hP0))
    omega
  · exact Nat.mul_pos (Nat.mul_pos (by omega) (Nat.pos_of_ne_zero hP0)) hq.pos
  · rw [Nat.gcd_eq_right (Dvd.intro _ (mul_assoc h P q).symm)]; omega
  · intro p hp
    have hpq : p ≠ q := by
      have := Nat.le_of_mem_primeFactors hp
      omega
    rw [Nat.factorization_mul (Nat.mul_ne_zero (by omega) hP0) hq0,
      Nat.factorization_mul (by omega) hP0]
    have hr : P.factorization p = 1 := fact_rad h p hp
    simp only [Finsupp.add_apply, hr, hq.factorization, Finsupp.single_apply,
      if_neg (Ne.symm hpq)]
    push_cast
    simp

theorem mem_next (L : List ℕ) (h2 : 2 ≤ L.headD 0) :
    next L ∈ {m : ℕ | m ∉ L ∧ Adm (L.headD 0) m} :=
  Nat.sInf_mem (exists_adm _ h2 L)

theorem head_ge : ∀ k, 2 ≤ (terms k).headD 0
  | 0 => by decide
  | k + 1 => by
    have := mem_next (terms k) (head_ge k)
    obtain ⟨-, hpos, hg, -⟩ := this
    show 2 ≤ next (terms k)
    by_contra hlt
    have : next (terms k) = 1 := by omega
    rw [this, Nat.gcd_one_left] at hg
    exact hg rfl

theorem h1 : ∀ k : ℕ, 0 < next (terms k) ∧ next (terms k) ∉ terms k := by
  intro k
  obtain ⟨hn, hpos, -⟩ := mem_next (terms k) (head_ge k)
  exact ⟨hpos, hn⟩

end Q25A379441

theorem OMA.solution : OMA.R_oeis_a379441_R1.H1 := Q25A379441.h1

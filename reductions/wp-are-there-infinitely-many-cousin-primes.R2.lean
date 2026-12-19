import OMAStatements.S_wp_are_there_infinitely_many_cousin_primes

/-!
Sieve both entries of a shifted pair at height X to the cutoff X^(2/5).
Above this cutoff a composite survivor has precisely two prime factors,
counted with multiplicity. Switching to those ordered factors bounds the
loss by two counts of prime products with a rough translate.
-/

namespace OMA.R_wp_are_there_infinitely_many_cousin_primes_R2

open Finset
open scoped Classical

private lemma factor_survivor {X y m : ℕ} (hcut : 2 * X ≤ y ^ 3)
    (hm : 1 < m) (ht : m ≤ 2 * X) (hr : ∀ p : ℕ, p.Prime → p ∣ m → y < p) (hc : ¬ m.Prime) :
    let products := (Ioc y (2 * X) ×ˢ Ioc y (2 * X)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 ≤ 2 * X
    ∃ z ∈ products, z.1 * z.2 = m := by
  intro products
  let p := m.minFac
  let q := m / p
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hd : p ∣ m := Nat.minFac_dvd m
  have he : p * q = m := Nat.mul_div_cancel' hd
  have hy := hr p hp hd
  have hpq : p ≤ q := by
    apply Nat.le_of_mul_le_mul_left _ hp.pos
    rw [he, ← sq]
    exact Nat.minFac_sq_le_self (by omega) hc
  have hq : q.Prime := by
    by_contra hn
    have hq1 : 1 < q := hp.one_lt.trans_le hpq
    have hdiv : q ∣ m := ⟨p, by rw [mul_comm, he]⟩
    have hlarge := hr q.minFac (Nat.minFac_prime (by omega))
      ((Nat.minFac_dvd q).trans hdiv)
    have hsq : y ^ 2 < q :=
      (Nat.pow_lt_pow_left hlarge (by decide : 2 ≠ 0)).trans_le
        (Nat.minFac_sq_le_self (by omega) hn)
    have hgt : y ^ 3 < m := by
      rw [pow_succ, ← he, mul_comm p q]
      exact Nat.mul_lt_mul_of_lt_of_lt hsq hy
    exact (not_lt_of_ge (ht.trans hcut)) hgt
  have hqt : q ≤ 2 * X := (Nat.le_mul_of_pos_left q hp.pos).trans (he.le.trans ht)
  refine ⟨(p, q), mem_filter.mpr ⟨mem_product.mpr ⟨mem_Ioc.mpr ⟨hy, hpq.trans hqt⟩,
    mem_Ioc.mpr ⟨hy.trans_le hpq, hqt⟩⟩, hp, hq, hpq, he.le.trans ht⟩, he⟩

private lemma sieve_loss {X y : ℕ} (hx : 1 ≤ X) (hcut : 2 * X ≤ y ^ 3) :
    let rough := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → y < p
    let survivors := (Ioc X (2 * X - 4)).filter fun n => rough n ∧ rough (n + 4)
    let products := (Ioc y (2 * X) ×ˢ Ioc y (2 * X)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 ≤ 2 * X
    let lowerFactors := products.filter fun z =>
      X < z.1 * z.2 ∧ z.1 * z.2 + 4 ≤ 2 * X ∧ rough (z.1 * z.2 + 4)
    let upperFactors := products.filter fun z =>
      X + 4 < z.1 * z.2 ∧ rough (z.1 * z.2 - 4)
    lowerFactors.card + upperFactors.card < survivors.card →
    ∃ n > X, n.Prime ∧ (n + 4).Prime := by
  intro rough survivors products lowerFactors upperFactors hsmall
  by_contra! h
  let A := lowerFactors.image fun z => z.1 * z.2
  let B := upperFactors.image fun z => z.1 * z.2 - 4
  have cover : survivors ⊆ A ∪ B := by
    intro n hn
    obtain ⟨hn, hl, hu⟩ := mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := mem_Ioc.mp hn
    have ht : n + 4 ≤ 2 * X := by omega
    by_cases hp : n.Prime
    · obtain ⟨z, hz, he⟩ := factor_survivor hcut (by omega) ht hu (h n hlo hp)
      apply mem_union_right
      refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, ?_⟩, by rw [he, Nat.add_sub_cancel]⟩
      rw [he, Nat.add_sub_cancel]
      exact ⟨by omega, hl⟩
    · obtain ⟨z, hz, he⟩ := factor_survivor hcut (by omega) (by omega) hl hp
      apply mem_union_left
      refine mem_image.mpr ⟨z, mem_filter.mpr ⟨hz, ?_⟩, he⟩
      rw [he]
      exact ⟨hlo, ht, hu⟩
  exact (not_le_of_gt hsmall) ((card_le_card cover).trans
    ((card_union_le A B).trans (Nat.add_le_add card_image_le card_image_le)))

/-- A lower estimate for the simultaneous sieve on arbitrarily high scales. -/
def H1 : Prop :=
  ∀ J : ℕ, ∃ j ≥ J,
    let X : ℕ := 2 ^ (5 * j)
    let y : ℕ := 2 ^ (2 * j)
    let rough := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → y < p
    let survivors := (Ioc X (2 * X - 4)).filter fun n => rough n ∧ rough (n + 4)
    X < 6 * j ^ 2 * survivors.card

/-- An upper estimate for the two shifted product sums on all large scales. -/
def H2 : Prop :=
  ∃ J : ℕ, ∀ j ≥ J,
    let X : ℕ := 2 ^ (5 * j)
    let y : ℕ := 2 ^ (2 * j)
    let rough := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → y < p
    let products := (Ioc y (2 * X) ×ˢ Ioc y (2 * X)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 ≤ 2 * X
    let lowerFactors := products.filter fun z =>
      X < z.1 * z.2 ∧ z.1 * z.2 + 4 ≤ 2 * X ∧ rough (z.1 * z.2 + 4)
    let upperFactors := products.filter fun z =>
      X + 4 < z.1 * z.2 ∧ rough (z.1 * z.2 - 4)
    6 * j ^ 2 * (lowerFactors.card + upperFactors.card) ≤ X

theorem main : H1 → H2 → type_of% @OMA.S_wp_are_there_infinitely_many_cousin_primes.main := by
  rintro hlow ⟨J, hhigh⟩
  apply Set.infinite_of_forall_exists_gt
  intro N
  obtain ⟨j, hj, hl⟩ := hlow (max J (N + 1))
  let X : ℕ := 2 ^ (5 * j)
  let y : ℕ := 2 ^ (2 * j)
  have hX : N < X := lt_of_le_of_lt (by omega : N ≤ 5 * j) (Nat.lt_two_pow_self)
  have hcut : 2 * X ≤ y ^ 3 := by
    unfold X y
    rw [← pow_succ', ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  let rough := fun m : ℕ => ∀ p : ℕ, p.Prime → p ∣ m → y < p
  let survivors := (Ioc X (2 * X - 4)).filter fun n => rough n ∧ rough (n + 4)
  let products := (Ioc y (2 * X) ×ˢ Ioc y (2 * X)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ z.1 * z.2 ≤ 2 * X
  let lowerFactors := products.filter fun z =>
    X < z.1 * z.2 ∧ z.1 * z.2 + 4 ≤ 2 * X ∧ rough (z.1 * z.2 + 4)
  let upperFactors := products.filter fun z =>
    X + 4 < z.1 * z.2 ∧ rough (z.1 * z.2 - 4)
  have hlt : lowerFactors.card + upperFactors.card < survivors.card := by
    by_contra! h
    exact (not_le_of_gt hl) ((Nat.mul_le_mul_left (6 * j ^ 2) h).trans (hhigh j (by omega)))
  obtain ⟨n, hn, hp⟩ := sieve_loss (by omega) hcut hlt
  exact ⟨n, hp, hX.trans hn⟩

end OMA.R_wp_are_there_infinitely_many_cousin_primes_R2

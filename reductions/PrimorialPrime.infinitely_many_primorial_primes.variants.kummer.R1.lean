import FormalConjectures.Wikipedia.PrimorialPrime

-- Reduction PrimorialPrime.infinitely_many_primorial_primes.variants.kummer.R1 of Infinitude of primorial primes — kummer
-- Credit: @UCHAkerman
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Kummer primorial primes

The sieve condition forces every surviving composite to be a product of two primes.
An upper bound on those products leaves an unbounded number of prime survivors.
-/

namespace OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_kummer_R1

open scoped Classical

private theorem primorial_pos (i : ℕ) : 0 < Nat.kthPrimorial i :=
  Finset.prod_pos fun j _ => (Nat.prime_nth_prime j).pos

private theorem kummer_add_one (i : ℕ) : Nat.kthPrimorial i - 1 + 1 = Nat.kthPrimorial i :=
  Nat.sub_add_cancel (primorial_pos i)

private theorem kummer_strictMono : StrictMono (fun i => Nat.kthPrimorial i - 1) := by
  refine strictMono_nat_of_lt_succ fun i => ?_
  apply Nat.lt_of_add_lt_add_right (n := 1)
  rw [kummer_add_one, kummer_add_one, Nat.kthPrimorial_succ]
  exact lt_mul_of_one_lt_right (primorial_pos i) (Nat.prime_nth_prime i).one_lt

private theorem minFac_pair {m : ℕ} (hm : 1 < m) (hnp : ¬ m.Prime)
    (hrough : ∀ p : ℕ, p.Prime → p ∣ m → m < p ^ 3) :
    let p := m.minFac
    let q := m / p
    p ≤ q ∧ p.Prime ∧ q.Prime ∧ p * q = m ∧ m < p ^ 3 := by
  dsimp only
  let p := m.minFac
  let q := m / p
  change p ≤ q ∧ p.Prime ∧ q.Prime ∧ p * q = m ∧ m < p ^ 3
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have hpd : p ∣ m := Nat.minFac_dvd m
  have hmul : p * q = m := Nat.mul_div_cancel' hpd
  have hqd : q ∣ m := ⟨p, by rw [Nat.mul_comm, hmul]⟩
  have hq1 : q ≠ 1 := by
    intro h
    rw [h, mul_one] at hmul
    exact hnp (hmul ▸ hp)
  have hqpos : 0 < q := Nat.pos_of_dvd_of_pos hqd (by omega)
  have hpq : p ≤ q := Nat.minFac_le_of_dvd (by omega) hqd
  have hcube := hrough p hp hpd
  refine ⟨hpq, hp, ?_, hmul, hcube⟩
  by_contra hq
  obtain ⟨a, ha, b, hb⟩ := Nat.exists_prime_and_dvd hq1
  have hb1 : b ≠ 1 := by
    intro h
    rw [h, mul_one] at hb
    exact hq (hb.symm ▸ ha)
  have had : a ∣ m := (show a ∣ q from ⟨b, hb⟩).trans hqd
  have hbd : b ∣ m := (show b ∣ q from ⟨a, by rw [Nat.mul_comm, ← hb]⟩).trans hqd
  have hbpos : 0 < b := Nat.pos_of_dvd_of_pos hbd (by omega)
  have hpa : p ≤ a := Nat.minFac_le_of_dvd ha.two_le had
  have hpb : p ≤ b := Nat.minFac_le_of_dvd (by omega) hbd
  apply (not_le_of_gt hcube)
  calc
    p ^ 3 = p * (p * p) := by ring
    _ ≤ p * (a * b) := Nat.mul_le_mul_left p (Nat.mul_le_mul hpa hpb)
    _ = m := by rw [← hb, hmul]

private theorem sifted_nonprime_card_le {M : ℕ → ℕ} (hmono : StrictMono M) (N : ℕ) :
    let sifted := (Finset.range N).filter fun i =>
      1 < M i ∧ ∀ p : ℕ, p.Prime → p ∣ M i → M i < p ^ 3
    let factors := Finset.range (M N + 1)
    let triples := (Finset.range N ×ˢ (factors ×ˢ factors)).filter fun (i, p, q) =>
      p ≤ q ∧ p.Prime ∧ q.Prime ∧ p * q = M i ∧ M i < p ^ 3
    (sifted.filter fun i => ¬ (M i).Prime).card ≤ triples.card := by
  dsimp only
  refine Finset.card_le_card_of_injOn
    (fun i : ℕ => (i, (M i).minFac, M i / (M i).minFac)) ?_ ?_
  · intro i hi
    obtain ⟨hs, hnp⟩ := Finset.mem_filter.mp hi
    obtain ⟨hir, hm, hrough⟩ := Finset.mem_filter.mp hs
    obtain ⟨hle, hp, hq, hmul, hcube⟩ := minFac_pair hm hnp hrough
    have hbound : M i < M N := hmono (Finset.mem_range.mp hir)
    have hpd := Nat.minFac_dvd (M i)
    have hqd : M i / (M i).minFac ∣ M i :=
      ⟨(M i).minFac, by rw [Nat.mul_comm, hmul]⟩
    have hpbound := Nat.le_of_dvd (Nat.zero_lt_of_lt hm) hpd
    have hqbound := Nat.le_of_dvd (Nat.zero_lt_of_lt hm) hqd
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
      ⟨hir, Finset.mem_product.mpr
        ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hpbound.trans hbound.le)),
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hqbound.trans hbound.le))⟩⟩,
      hle, hp, hq, hmul, hcube⟩
  · intro i _ j _ hij
    exact congrArg Prod.fst hij

/-- The sieve count in initial windows is unbounded. -/
def H1 : Prop :=
  let M (i : ℕ) := Nat.kthPrimorial i - 1
  let sifted (N : ℕ) := (Finset.range N).filter fun i =>
    1 < M i ∧ ∀ p : ℕ, p.Prime → p ∣ M i → M i < p ^ 3
  ∀ L : ℕ, ∃ N : ℕ, L ≤ (sifted N).card

/-- For every desired surplus `r`, there is a threshold `L` such that the shortest
initial window with at least `L` sifted indices has at most `L - r` semiprime triples. -/
def H2 : Prop :=
  let M (i : ℕ) := Nat.kthPrimorial i - 1
  let sifted (N : ℕ) := (Finset.range N).filter fun i =>
    1 < M i ∧ ∀ p : ℕ, p.Prime → p ∣ M i → M i < p ^ 3
  let semiprimeTriples (N : ℕ) :=
    let factors := Finset.range (M N + 1)
    (Finset.range N ×ˢ (factors ×ˢ factors)).filter fun (i, p, q) =>
      p ≤ q ∧ p.Prime ∧ q.Prime ∧ p * q = M i ∧ M i < p ^ 3
  ∀ r : ℕ, ∃ L : ℕ, r ≤ L ∧ ∀ N : ℕ,
    L ≤ (sifted N).card → (∀ n < N, (sifted n).card < L) →
      (semiprimeTriples N).card ≤ L - r

theorem main : H1 → H2 → type_of% @PrimorialPrime.infinitely_many_primorial_primes.variants.kummer := by
  intro h1 h2
  intro hfinite
  let M (i : ℕ) := Nat.kthPrimorial i - 1
  let sifted (N : ℕ) := (Finset.range N).filter fun i =>
    1 < M i ∧ ∀ p : ℕ, p.Prime → p ∣ M i → M i < p ^ 3
  let r := hfinite.toFinset.card + 1
  obtain ⟨L, hrL, hupper⟩ := h2 r
  let N := Nat.find (h1 L)
  have hlower : L ≤ (sifted N).card := Nat.find_spec (h1 L)
  have hmin (n : ℕ) (hn : n < N) : (sifted n).card < L :=
    Nat.lt_of_not_ge (Nat.find_min (h1 L) hn)
  have hcomposite := (sifted_nonprime_card_le kummer_strictMono N).trans (hupper N hlower hmin)
  have hsplit := Finset.card_filter_add_card_filter_not (s := sifted N)
    (fun i => (M i).Prime)
  have hprimes : ((sifted N).filter fun i => (M i).Prime).card ≤
      hfinite.toFinset.card := by
    refine Finset.card_le_card_of_injOn M ?_ kummer_strictMono.injective.injOn
    intro i hi
    exact hfinite.mem_toFinset.mpr ⟨(Finset.mem_filter.mp hi).2, i, kummer_add_one i⟩
  have hL : L ≤ hfinite.toFinset.card + (L - r) :=
    hlower.trans (hsplit.symm.le.trans (Nat.add_le_add hprimes hcomposite))
  change hfinite.toFinset.card + 1 ≤ L at hrL
  change L ≤ hfinite.toFinset.card + (L - (hfinite.toFinset.card + 1)) at hL
  omega

end OMA.R_PrimorialPrime_infinitely_many_primorial_primes_variants_kummer_R1

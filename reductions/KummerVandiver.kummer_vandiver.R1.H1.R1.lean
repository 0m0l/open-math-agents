import OMAReductions.R_KummerVandiver_kummer_vandiver_R1

-- Reduction KummerVandiver.kummer_vandiver.R1.H1.R1 of step KummerVandiver.kummer_vandiver.R1.H1

/-!
# Galois Invariance of the Cyclotomic-Unit `p`-th Power Residue Test

Reduces `KummerVandiver.kummer_vandiver.R1.H1` (the Buhler–Harvey–Hart–Ong cyclotomic-unit test,
which universally quantifies over every primitive `p`-th root of unity `z : ZMod q`) to checking a
single primitive `p`-th root `z : ZMod q` for each split prime `q ≡ 1 (mod p)`:

* `H1`: for any odd prime `n ≥ 5`, even `r` with `2 ≤ r ≤ n - 3`, and prime `q` with `n ∣ q - 1`,
  changing from one primitive `n`-th root `z : ZMod q` to another `w = z ^ a` permutes the index
  set `Icc 1 ((n - 1) / 2)` by `c ↦ ± (a * c) mod n`, scales the `n`-th power residue by the
  invertible exponent `a ^ (-(n - 1 - r)) mod n`, and therefore preserves equality to `1`.
* `H2`: single-root form of `R1.H1`, requiring only `∃ z : ZMod q, IsPrimitiveRoot z n ∧ ... = 1`
  at each split prime `q`.
-/

namespace OMA.R_KummerVandiver_kummer_vandiver_R1_H1_R1

/-- Galois invariance of the cyclotomic-unit `n`-th power residue symbol across primitive `n`-th
roots of unity `z, w : ZMod q`. -/
def H1 : Prop :=
  ∀ (n r q : ℕ), n.Prime → n ≠ 2 → 2 ≤ r → r ≤ n - 3 → Even r → q.Prime → n ∣ q - 1 →
    ∀ (z w : ZMod q), IsPrimitiveRoot z n → IsPrimitiveRoot w n →
      ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
        let d := (c * ((n + 1) / 2)) % n
        (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ ((q - 1) / n) = 1 →
      ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
        let d := (c * ((n + 1) / 2)) % n
        (w ^ d - (w ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ ((q - 1) / n) = 1

/-- Single-root Buhler–Harvey–Hart–Ong cyclotomic-unit criterion: for each split auxiliary prime
`q ≡ 1 (mod p)`, it suffices to witness trivial `p`-th power residue at one primitive root `z`. -/
def H2 : Prop :=
  ∀ (p : ℕ+), p.Prime → p ≠ 2 →
    (p : ℕ) ∣ NumberField.classNumber (NumberField.maximalRealSubfield (CyclotomicField p ℚ)) →
    let n : ℕ := p
    ∃ r : ℕ, 2 ≤ r ∧ r ≤ n - 3 ∧ Even r ∧ (n : ℤ) ∣ (bernoulli r).num ∧
      ∀ (q : ℕ), q.Prime → n ∣ q - 1 → ∃ z : ZMod q, IsPrimitiveRoot z n ∧
        ((Finset.Icc 1 ((n - 1) / 2)).prod fun c =>
          let d := (c * ((n + 1) / 2)) % n
          (z ^ d - (z ^ d)⁻¹) ^ (c ^ (n - 1 - r))) ^ ((q - 1) / n) = 1

theorem main : H1 → H2 → OMA.R_KummerVandiver_kummer_vandiver_R1.H1 := by
  intro hinv hsingle p hp hp2 hdiv
  obtain ⟨r, hr2, hru, hre, hbern, hq⟩ := hsingle p hp hp2 hdiv
  have hn2 : (p : ℕ) ≠ 2 := fun h => hp2 (Subtype.ext h)
  refine ⟨r, hr2, hru, hre, hbern, fun q hqp hnd w hw => ?_⟩
  obtain ⟨z, hz, hz1⟩ := hq q hqp hnd
  exact hinv p r q hp hn2 hr2 hru hre hqp hnd z w hz hw hz1

end OMA.R_KummerVandiver_kummer_vandiver_R1_H1_R1

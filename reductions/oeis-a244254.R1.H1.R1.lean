import OMAReductions.R_oeis_a244254_R1
import Mathlib

-- Credit: @gbkr

/-!
For arbitrarily large k, ask for just one prime tuple in each eligible
residue class modulo k!. The modulus absorbs the original slope Q. CRT
makes the starting class eligible simultaneously at all primes up to k.
Any prime in the chosen starting class must exceed k, so the size condition
on the answer follows for free. The gap-ten pair case and the longer
tuples remain separate prime-distribution problems.
-/

namespace OMA.R_oeis_a244254_R1_H1_R1

/-- Gap ten pairs, one pair per eligible residue class. -/
def H1 : Prop :=
  ∀ L : ℕ, ∃ k ≥ L, ∀ a < k.factorial,
    k.factorial.Coprime a → k.factorial.Coprime (a + 10) →
    ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ x.Prime ∧ (x + 10).Prime

/-- Longer triangular progressions, one tuple per eligible residue class. -/
def H2 : Prop :=
  ∀ m d : ℕ, 2 ≤ m → d = (m + 1).factorial * (2 * (m + 1).factorial + 1) →
    ∀ L : ℕ, ∃ k ≥ L, ∀ a < k.factorial,
      (∀ i ≤ m, k.factorial.Coprime (a + i * d)) →
      ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ ∀ i ≤ m, (x + i * d).Prime

/-- Local admissibility gives a simultaneous lift for any positive
multiple M of the slope. No special form of the offsets is needed. -/
lemma lift_offsets (m Q r M : ℕ) (f : ℕ → ℕ) (hM : 0 < M) (hQ : Q ∣ M)
    (hadm : ∀ p : ℕ, p.Prime → ∃ t : ℕ, ∀ i ≤ m, ¬ p ∣ Q * t + r + f i) :
    ∃ a < M, a ≡ r [MOD Q] ∧ ∀ i ≤ m, M.Coprime (a + f i) := by
  classical
  have atPrime (p : ℕ) : ∃ t : ℕ, p.Prime → ∀ i ≤ m, ¬ p ∣ Q * t + r + f i := by
    by_cases hp : p.Prime
    · obtain ⟨t, ht⟩ := hadm p hp
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun h => (hp h).elim⟩
  choose t ht using atPrime
  let u := Nat.chineseRemainderOfFinset t id M.primeFactors
    (fun _ h => (Nat.prime_of_mem_primeFactors h).ne_zero)
    (fun _ hp _ hq hne => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hne)
  let y := Q * u.val + r
  have rem := Nat.mod_modEq y M
  have hy : y ≡ r [MOD Q] := by simp [Nat.ModEq, y]
  refine ⟨y % M, Nat.mod_lt _ hM, (rem.of_dvd hQ).trans hy, ?_⟩
  intro i hi
  apply Nat.coprime_of_dvd
  intro p hp hd hbad
  have hu : u.val ≡ t p [MOD p] := u.property p (Nat.mem_primeFactors.mpr ⟨hp, hd, hM.ne'⟩)
  have he := ((rem.of_dvd hd).trans ((hu.mul_left Q).add_right r)).add_right (f i)
  exact ht p hp i hi ((he.dvd_iff (dvd_refl p)).mp hbad)

theorem main : H1 → H2 → OMA.R_oeis_a244254_R1.H1 := by
  intro pairs longer m d Q r hm _ hQ hd hadm B
  let L := max Q (Q * B + r)
  have supply : ∃ k ≥ L, ∀ a < k.factorial,
      (∀ i ≤ m, k.factorial.Coprime (a + i * d)) →
      ∃ x : ℕ, x ≡ a [MOD k.factorial] ∧ ∀ i ≤ m, (x + i * d).Prime := by
    by_cases one : m = 1
    · subst m
      have ten : d = 10 := hd.trans (by decide)
      subst d
      obtain ⟨k, hk, good⟩ := pairs L
      refine ⟨k, hk, ?_⟩
      intro a ha h
      obtain ⟨x, hx, h0, h1⟩ := good a ha (by simpa using h 0 (by decide))
        (by simpa using h 1 (by decide))
      refine ⟨x, hx, ?_⟩
      intro i hi
      interval_cases i
      · simpa using h0
      · simpa using h1
    · exact longer m d (by omega) hd L
  obtain ⟨k, hk, good⟩ := supply
  have div := Nat.dvd_factorial hQ ((le_max_left _ _).trans hk)
  obtain ⟨a, ha, har, free⟩ := lift_offsets m Q r k.factorial (fun i => i * d)
    (Nat.factorial_pos _) div hadm
  obtain ⟨x, hx, primes⟩ := good a ha free
  have prime : x.Prime := by simpa using primes 0 (Nat.zero_le m)
  have big : k < x := by
    by_contra! small
    have hxa := (hx.dvd_iff (Nat.dvd_factorial prime.pos small)).mp (dvd_refl x)
    have cop : k.factorial.Coprime a := by simpa using free 0 (Nat.zero_le m)
    exact ((prime.coprime_iff_not_dvd.mp
      (cop.symm.of_dvd_left hxa)) (Nat.dvd_factorial prime.pos small))
  have bound := ((le_max_right _ _).trans hk).trans_lt big
  have hr : r ≡ x [MOD Q] := ((hx.of_dvd div).trans har).symm
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' (show r ≤ x by omega)).mp hr
  have he : Q * t + r = x := by omega
  refine ⟨t, ?_, by rw [he]; exact primes⟩
  by_contra! h
  have := Nat.mul_le_mul_left Q h
  omega

end OMA.R_oeis_a244254_R1_H1_R1

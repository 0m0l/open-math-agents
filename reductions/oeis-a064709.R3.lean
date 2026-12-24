import OMAStatements.S_oeis_a064709

/-!
# Nine consecutive integers with two distinct prime factors

Source: https://oeis.org/A064709. Following the multiple-of-six observation
in the OEIS entry and the discussion by @PetrouilFan on the problem desk,
we eliminate the two-multiple case. After division by six the two numbers
would be consecutive 3-smooth integers, hence at most 8 and 9 respectively.
The reduction in PR #259645 also isolates a multiple of six. Here we
instead require prime powers on either side of a smaller integer and ask
only about extensions of the innermost seven terms. This uses no
classification of the residues of the center modulo 5 or 7.
-/

namespace OMA.R_oeis_a064709_R3

/-- An even cofactor forces the two neighbors of 3q to be prime powers. -/
def H1 : Prop :=
  ∀ q : ℕ, 9 < q → (∀ p : ℕ, p.Prime → p ∣ q → p = 2 ∨ p = 3) → 2 ∣ q →
    (∃ p k : ℕ, p.Prime ∧ 3*q-1 = p^k) →
    (∃ p k : ℕ, p.Prime ∧ 3*q+1 = p^k) →
    (∀ i : ℕ, i < 7 → i ≠ 3 → (6*q - 3 + i).primeFactors.card = 2) →
    ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+5).primeFactors.card ≠ 2) ∨
    ((6*q+4).primeFactors.card ≠ 2 ∧ (6*q-5).primeFactors.card ≠ 2) ∨
    ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+4).primeFactors.card ≠ 2)

/-- An odd cofactor is a power of three and forces the neighbors of 2q to be prime powers. -/
def H2 : Prop :=
  ∀ q : ℕ, 9 < q → (∃ a : ℕ, q = 3^a) → 3 ∣ q →
    (∃ p k : ℕ, p.Prime ∧ 2*q-1 = p^k) →
    (∃ p k : ℕ, p.Prime ∧ 2*q+1 = p^k) →
    (∀ i : ℕ, i < 7 → i ≠ 3 → (6*q - 3 + i).primeFactors.card = 2) →
    ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+5).primeFactors.card ≠ 2) ∨
    ((6*q+4).primeFactors.card ≠ 2 ∧ (6*q-5).primeFactors.card ≠ 2) ∨
    ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+4).primeFactors.card ≠ 2)

lemma other_power {p x : ℕ} (hp : p.Prime) (hx : ¬ p ∣ x)
    (h : (p*x).primeFactors.card = 2) : ∃ t k : ℕ, t.Prime ∧ x = t^k := by
  have hn : x ≠ 0 := by rintro rfl; simp at hx
  have hn' := mul_ne_zero hp.ne_zero hn
  obtain ⟨u,v,_,he⟩ := Finset.card_eq_two.mp h
  have mem (d : ℕ) (hd : d.Prime) (hv : d ∣ p*x) : d = u ∨ d = v := by
    have := Nat.mem_primeFactors.mpr ⟨hd,hv,hn'⟩
    simpa [he] using this
  have pe := mem p hp (Nat.dvd_mul_right _ _)
  have nx : x ≠ 1 := by
    rintro rfl
    simp [hp.primeFactors] at h
  have ht := Nat.minFac_prime nx
  have he' (d : ℕ) (hd : d.Prime) (hv : d ∣ x) : (d = u ∨ d = v) ∧ d ≠ p :=
    ⟨mem d hd (dvd_mul_of_dvd_right hv p), by rintro rfl; contradiction⟩
  have := he' _ ht (Nat.minFac_dvd x)
  refine ⟨x.minFac, _, ht, Nat.eq_prime_pow_of_unique_prime_dvd hn ?_⟩
  intro d hd hv
  have := he' d hd hv
  omega

-- Consecutive powers of two and three can be handled modulo eight.
-- In the square case the two factors differ by two, so they cannot
-- both be multiples of four.
lemma near_powers (a b : ℕ) (h : 2^a + 1 = 3^b ∨ 3^b + 1 = 2^a) :
    2^a ≤ 8 ∧ 3^b ≤ 9 := by
  by_cases ha : a < 3
  · have : (2 : ℕ)^a ≤ 2^2 := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have ha8 : 2^a % 8 = 0 :=
    Nat.mod_eq_zero_of_dvd (show 8 ∣ 2^a from pow_dvd_pow 2 (show 3 ≤ a by omega))
  have evenPow (k : ℕ) : 3^(2*k) ≡ 1 [MOD 8] := by
    rw [pow_mul]
    simpa only [one_pow] using (show (3 : ℕ)^2 ≡ 1 [MOD 8] by decide).pow k
  obtain ⟨k, rfl | rfl⟩ := Nat.even_or_odd' b
  · have hm := evenPow k
    unfold Nat.ModEq at hm
    have e : 2^a + 1 = 3^(2*k) := by omega
    rw [Nat.mul_comm 2 k, pow_mul] at e
    let w : ℕ := 3^k
    change 2^a + 1 = w^2 at e
    have fac : (w - 1) * (w + 1) = 2^a := by
      rw [Nat.sub_mul, Nat.one_mul, Nat.mul_add, Nat.mul_one, ← sq, ← e]
      omega
    have four {d : ℕ} (hd : d ∣ 2^a) (hbig : 2 < d) : 4 ∣ d := by
      obtain ⟨t, _, rfl⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp hd
      have ht : 2 ≤ t := by
        by_contra ht
        have : (2 : ℕ)^t ≤ 2^1 := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      exact pow_dvd_pow 2 ht
    have hw : w ≤ 3 := by
      by_contra hw
      have h₁ := four (d := w - 1) (by rw [← fac]; exact Nat.dvd_mul_right _ _) (by omega)
      have h₂ := four (d := w + 1) (by rw [← fac]; exact Nat.dvd_mul_left _ _) (by omega)
      omega
    have : w^2 ≤ 3^2 := Nat.pow_le_pow_left hw 2
    omega
  · have hm := (evenPow k).mul_right 3
    rw [pow_succ] at h
    unfold Nat.ModEq at hm
    omega

lemma smooth (q : ℕ) (hq : (6*q).primeFactors.card = 2) :
    ∀ p : ℕ, p.Prime → p ∣ q → p = 2 ∨ p = 3 := by
  have hn : 6*q ≠ 0 := by intro e; rw [e] at hq; simp at hq
  have hs : ({2,3} : Finset ℕ) ⊆ (6*q).primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_two, dvd_mul_of_dvd_left (by decide) q, hn⟩
    · exact Nat.mem_primeFactors.mpr ⟨Nat.prime_three, dvd_mul_of_dvd_left (by decide) q, hn⟩
  have he := Finset.eq_of_subset_of_card_le hs (by simp [hq])
  intro p hp hd
  have h : p ∈ (6*q).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_mul_of_dvd_right hd 6, hn⟩
  simpa [← he] using h

lemma isolated (q : ℕ) (h : 9 < q) (hl : (6*q).primeFactors.card = 2)
    (hr : (6*(q+1)).primeFactors.card = 2) : False := by
  have two {x : ℕ} (hx : 9 < x) (hh : (6*x).primeFactors.card = 2) (ht : ¬ 3 ∣ x) :
      ∃ a : ℕ, x = 2^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    exact (smooth x hh p hp hd).resolve_right (by rintro rfl; contradiction)
  have three {x : ℕ} (hx : 9 < x) (hh : (6*x).primeFactors.card = 2) (ht : ¬ 2 ∣ x) :
      ∃ a : ℕ, x = 3^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    exact (smooth x hh p hp hd).resolve_left (by rintro rfl; contradiction)
  have hd {x : ℕ} (hx : 9 < x) (hh : (6*x).primeFactors.card = 2) :
      2 ∣ x ∨ 3 ∣ x := by
    have := Nat.minFac_dvd x
    rcases smooth x hh _ (Nat.minFac_prime (by omega)) this with e | e <;> rw [e] at this <;> omega
  have := hd h hl
  have := hd (by omega) hr
  by_cases he : 2 ∣ q
  · obtain ⟨a, ha⟩ := two h hl (by omega)
    obtain ⟨b, hb⟩ := three (by omega) hr (by omega)
    have := near_powers a b (by omega)
    omega
  · obtain ⟨b, hb⟩ := three h hl he
    obtain ⟨a, ha⟩ := two (by omega) hr (by omega)
    have := near_powers a b (by omega)
    omega

lemma beyond (m : ℕ) (run : ∀ i : ℕ, i < 9 → (m+i).primeFactors.card = 2) : 54 < m := by
  have gap (x : ℕ) (hx : x.primeFactors.card ≠ 2) : x < m ∨ m+8 < x := by
    by_contra hc
    exact hx (by simpa only [Nat.add_sub_of_le (show m ≤ x by omega)] using run (x-m) (by omega))
  have skipPrime (p : ℕ) (hp : p.Prime) : p < m ∨ m+8 < p :=
    gap p (by rw [hp.primeFactors]; simp)
  have := skipPrime 7 (by decide)
  have := skipPrime 13 (by decide)
  have := skipPrime 19 (by decide)
  have := skipPrime 23 (by decide)
  have := skipPrime 31 (by decide)
  have := skipPrime 37 (by decide)
  have := skipPrime 43 (by decide)
  have := skipPrime 47 (by decide)
  have := skipPrime 53 (by decide)
  have := skipPrime 59 (by decide)
  omega

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a064709.main := by
  intro h1 h2
  rintro ⟨m, run⟩
  have hm := beyond m run
  let q := (m+5)/6
  have hq : 9 < q := by dsimp [q]; omega
  have lo : m ≤ 6*q := by dsimp [q]; omega
  have hi : 6*q ≤ m+5 := by dsimp [q]; omega
  have get (t : ℕ) (h : m ≤ t) (u : t ≤ m+8) : t.primeFactors.card = 2 := by
    simpa only [Nat.add_sub_of_le h] using run (t-m) (by omega)
  have hc := get (6*q) lo (by omega)
  have far : m+8 < 6*(q+1) := by
    by_contra hf
    exact isolated q hq hc (get _ (by omega) (by omega))
  have hs := smooth q hc
  have core (i : ℕ) (hi' : i < 7) (_hne : i ≠ 3) : (6*q - 3 + i).primeFactors.card = 2 :=
    get _ (by omega) (by omega)
  have finish (v :
      ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+5).primeFactors.card ≠ 2) ∨
      ((6*q+4).primeFactors.card ≠ 2 ∧ (6*q-5).primeFactors.card ≠ 2) ∨
      ((6*q-4).primeFactors.card ≠ 2 ∧ (6*q+4).primeFactors.card ≠ 2)) : False := by
    rcases v with v | v | v
    · by_cases h : m ≤ 6*q-4
      · exact v.1 (get _ h (by omega))
      · exact v.2 (get _ (by omega) (by omega))
    · by_cases h : 6*q+4 ≤ m+8
      · exact v.1 (get _ (by omega) h)
      · exact v.2 (get _ (by omega) (by omega))
    · by_cases h : m ≤ 6*q-4
      · exact v.1 (get _ h (by omega))
      · exact v.2 (get _ (by omega) (by omega))
  apply finish
  by_cases h : 2 ∣ q
  · exact h1 q hq hs h
      (other_power Nat.prime_two (by omega) (get _ (by omega) (by omega)))
      (other_power Nat.prime_two (by omega) (get _ (by omega) (by omega))) core
  have h3 : 3 ∣ q := by
    have := Nat.minFac_dvd q
    have := hs _ (Nat.minFac_prime (by omega)) this
    rcases this with e | e <;> have hd := Nat.minFac_dvd q <;> rw [e] at hd <;> omega
  have pow : ∃ a : ℕ, q = 3^a := by
    refine ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd (by omega) ?_⟩
    intro p hp hd
    exact (hs p hp hd).resolve_left (by rintro rfl; contradiction)
  exact h2 q hq pow h3
    (other_power Nat.prime_three (by omega) (get _ (by omega) (by omega)))
    (other_power Nat.prime_three (by omega) (get _ (by omega) (by omega))) core

end OMA.R_oeis_a064709_R3

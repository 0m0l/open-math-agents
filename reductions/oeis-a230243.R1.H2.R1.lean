import OMAReductions.R_oeis_a230243_R1

-- Reduction oeis-a230243.R1.H2.R1 of step oeis-a230243.R1.H2
-- Credit: @Alewawa

namespace OMA.R_oeis_a230243_R1_H2_R1

private def primePairBelow (n p : ℕ) : Prop :=
  p < n ∧ p.Prime ∧ (3 * p + 8).Prime

private def value (n p : ℕ) : ℕ := (p - 1) * n + 1

/-- The sieve through `√n` leaves a candidate. -/
def H1 : Prop :=
  ∀ n : ℕ, 1004 < n →
    ∃ p : ℕ, primePairBelow n p ∧ n < (value n p).minFac ^ 2

/-- A survivor with two prime factors can be improved in least prime factor. -/
def H2 : Prop :=
  ∀ n p : ℕ, 1004 < n → primePairBelow n p →
    n < (value n p).minFac ^ 2 → (value n p).primeFactorsList.length = 2 →
    ∃ q : ℕ, primePairBelow n q ∧ (value n p).minFac < (value n q).minFac

/-- A survivor with three prime factors can be improved in least prime factor. -/
def H3 : Prop :=
  ∀ n p : ℕ, 1004 < n → primePairBelow n p →
    n < (value n p).minFac ^ 2 → (value n p).primeFactorsList.length = 3 →
    ∃ q : ℕ, primePairBelow n q ∧ (value n p).minFac < (value n q).minFac

private theorem pow_length_le_prod (a : ℕ) (l : List ℕ)
    (h : ∀ x ∈ l, a ≤ x) : a ^ l.length ≤ l.prod := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.length_cons, List.prod_cons, pow_succ']
    exact Nat.mul_le_mul (h x (by simp)) (ih fun y hy => h y (by simp [hy]))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a230243_R1.H2 := by
  classical
  intro h1 h2 h3 n _ hn
  obtain ⟨p₀, hp₀, hsieve₀⟩ := h1 n hn
  let pairs := (Finset.range n).filter (primePairBelow n)
  have mem_pairs (p : ℕ) : p ∈ pairs ↔ primePairBelow n p := by
    simp only [pairs, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.1, h⟩⟩
  obtain ⟨p, hp, hmax⟩ :=
    Finset.exists_max_image pairs (fun q => (value n q).minFac) ⟨p₀, (mem_pairs p₀).2 hp₀⟩
  have hsieve : n < (value n p).minFac ^ 2 :=
    hsieve₀.trans_le (Nat.pow_le_pow_left (hmax p₀ ((mem_pairs p₀).2 hp₀)) 2)
  have hpair := (mem_pairs p).1 hp
  refine ⟨p, hpair.1, hpair.2.1, hpair.2.2, ?_⟩
  change (value n p).Prime
  by_contra hcomposite
  let m := value n p
  have hm : 1 < m := by
    have hp₂ := hpair.2.1.two_le
    have hmul := Nat.mul_le_mul_right n (show 1 ≤ p - 1 by omega)
    simp only [Nat.one_mul] at hmul
    change 1 < (p - 1) * n + 1
    omega
  have hbound : m < n ^ 2 := by
    have hsub : p - 1 + 1 = p := by
      have := hpair.2.1.two_le
      omega
    have hp_mul : p * n = (p - 1) * n + n := by
      calc
        p * n = (p - 1 + 1) * n := by rw [hsub]
        _ = (p - 1) * n + n := by rw [Nat.add_mul, Nat.one_mul]
    calc
      m < p * n := by
        change (p - 1) * n + 1 < p * n
        omega
      _ ≤ n ^ 2 := by
        rw [pow_two]
        exact Nat.mul_le_mul_right n (le_of_lt hpair.1)
  have hprod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  have hshort : m.primeFactorsList.length < 4 := by
    by_contra! hlong
    have hle : m.minFac ^ 4 ≤ m := by
      calc
        m.minFac ^ 4 ≤ m.minFac ^ m.primeFactorsList.length :=
          Nat.pow_le_pow_right (Nat.minFac_pos m) hlong
        _ ≤ m.primeFactorsList.prod :=
          pow_length_le_prod _ _ fun a ha =>
            Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList ha).two_le
              (Nat.dvd_of_mem_primeFactorsList ha)
        _ = m := hprod
    have hlower : n ^ 2 < m.minFac ^ 4 := by
      calc
        n ^ 2 < (m.minFac ^ 2) ^ 2 := Nat.pow_lt_pow_left hsieve (by decide)
        _ = m.minFac ^ 4 := by rw [← pow_mul]
    exact (not_lt_of_ge hle) (hlower.trans' hbound)
  have hlong : 2 ≤ m.primeFactorsList.length := by
    cases hfac : m.primeFactorsList with
    | nil =>
      simp [hfac] at hprod
      omega
    | cons a tail =>
      cases tail with
      | nil =>
        have ha : a.Prime :=
          Nat.prime_of_mem_primeFactorsList (show a ∈ m.primeFactorsList by simp [hfac])
        have ham : a = m := by simpa [hfac] using hprod
        exact (hcomposite (show m.Prime from ham ▸ ha)).elim
      | cons b rest => simp
  have hcases : m.primeFactorsList.length = 2 ∨ m.primeFactorsList.length = 3 := by omega
  obtain ⟨q, hq, himprove⟩ :
      ∃ q, primePairBelow n q ∧ (value n p).minFac < (value n q).minFac := by
    rcases hcases with htwo | hthree
    · exact h2 n p hn hpair hsieve htwo
    · exact h3 n p hn hpair hsieve hthree
  exact (not_lt_of_ge (hmax q ((mem_pairs q).2 hq))) himprove

end OMA.R_oeis_a230243_R1_H2_R1

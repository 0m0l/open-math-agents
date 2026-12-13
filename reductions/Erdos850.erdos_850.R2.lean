import FormalConjectures.ErdosProblems.«850»

/-!
# Erdős Problem 850: radical-deficient triple and S-smooth congruent predecessor

Any witness `(x, y)` with `x < y` has `5 ≤ x`, at least `4` distinct primes in
`(y * (y + 1) * (y + 2)).primeFactors`, and `rad(y * (y + 1) * (y + 2)) ∣ y - x`, hence
`rad(y * (y + 1) * (y + 2)) + 5 ≤ y` (`H1`). Given such a radical-deficient consecutive triple `y`,
`H2` asks for a congruent predecessor `5 ≤ x < y` modulo `rad(y * (y + 1) * (y + 2))` whose
consecutive triple `x * (x + 1) * (x + 2)` is supported entirely inside
`(y * (y + 1) * (y + 2)).primeFactors`. `main` proves that these conditions force equality of
`primeFactors` at all three shifts `x + i` and `y + i` (`i = 0, 1, 2`).
-/

-- Reduction Erdos850.erdos_850.R2 of Erdős Problem 850
-- Credit: @AndyYuGit
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos850_erdos_850_R2

/-- Existence of a consecutive triple `y ≥ 5` with at least `4` distinct prime factors whose
radical satisfies `rad(y * (y + 1) * (y + 2)) + 5 ≤ y`. -/
def H1 : Prop :=
  ∃ y : ℕ, 5 ≤ y ∧ 4 ≤ (y * (y + 1) * (y + 2)).primeFactors.card ∧
    (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) + 5 ≤ y

/-- Any consecutive triple `y` satisfying the radical and prime-count bounds admits a smaller
`5 ≤ x < y` congruent to `y` modulo `rad(y * (y + 1) * (y + 2))` whose consecutive triple is
supported inside `(y * (y + 1) * (y + 2)).primeFactors`. -/
def H2 : Prop :=
  ∀ y : ℕ, 5 ≤ y → 4 ≤ (y * (y + 1) * (y + 2)).primeFactors.card →
    (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) + 5 ≤ y →
    ∃ x : ℕ, 5 ≤ x ∧ x < y ∧
      (∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p) ∣ y - x ∧
      (x * (x + 1) * (x + 2)).primeFactors ⊆ (y * (y + 1) * (y + 2)).primeFactors

theorem main : H1 → H2 → type_of% @Erdos850.erdos_850 := by
  have shift_primeFactors_eq :
      ∀ a b R : ℕ, 0 < a → 0 < b → a < b →
        (∀ p, p.Prime → p ∣ a → p ∣ R) →
        (∀ p, p.Prime → p ∣ b → p ∣ R) →
        R ∣ b - a → a.primeFactors = b.primeFactors := by
    intro a b R ha hb hab hRa hRb hRdvd
    ext p
    rw [Nat.mem_primeFactors, Nat.mem_primeFactors]
    have hadd : a + (b - a) = b := Nat.add_sub_of_le (le_of_lt hab)
    refine ⟨fun ⟨hp, hpa, _⟩ => ?_, fun ⟨hp, hpb, _⟩ => ?_⟩
    · have hpd : p ∣ b - a := (hRa p hp hpa).trans hRdvd
      exact ⟨hp, hadd ▸ Nat.dvd_add hpa hpd, hb.ne'⟩
    · have hpd : p ∣ b - a := (hRb p hp hpb).trans hRdvd
      exact ⟨hp, (Nat.dvd_add_left hpd).mp (hadd.symm ▸ hpb), ha.ne'⟩
  intro h1 h2
  obtain ⟨y, hy5, hycard, hyrad⟩ := h1
  obtain ⟨x, hx5, hxy, hRdvd, hsub⟩ := h2 y hy5 hycard hyrad
  let R := ∏ p ∈ (y * (y + 1) * (y + 2)).primeFactors, p
  have hy0 : 0 < y := by omega
  have hyProd0 : y * (y + 1) * (y + 2) ≠ 0 := by positivity
  have hxProd0 : x * (x + 1) * (x + 2) ≠ 0 := by positivity
  have hmemR : ∀ p, p ∈ (y * (y + 1) * (y + 2)).primeFactors → p ∣ R := by
    intro p hp
    exact Finset.dvd_prod_of_mem (fun q : ℕ => q) hp
  have hdy : ∀ p, p.Prime → p ∣ y * (y + 1) * (y + 2) → p ∣ R := by
    intro p hp hpd
    exact hmemR p (Nat.mem_primeFactors.mpr ⟨hp, hpd, hyProd0⟩)
  have hdx : ∀ p, p.Prime → p ∣ x * (x + 1) * (x + 2) → p ∣ R := by
    intro p hp hpd
    exact hmemR p (hsub (Nat.mem_primeFactors.mpr ⟨hp, hpd, hxProd0⟩))
  refine ⟨x, y, hxy.ne, ?_, ?_, ?_⟩
  · exact shift_primeFactors_eq x y R (by omega) (by omega) hxy
      (fun p hp hpx => hdx p hp (hpx.trans (dvd_mul_of_dvd_left (dvd_mul_right x (x + 1)) (x + 2))))
      (fun p hp hpy => hdy p hp (hpy.trans (dvd_mul_of_dvd_left (dvd_mul_right y (y + 1)) (y + 2))))
      hRdvd
  · have hsub1 : y + 1 - (x + 1) = y - x := by omega
    exact shift_primeFactors_eq (x + 1) (y + 1) R (by omega) (by omega) (by omega)
      (fun p hp hpx => hdx p hp (hpx.trans (dvd_mul_of_dvd_left (dvd_mul_left (x + 1) x) (x + 2))))
      (fun p hp hpy => hdy p hp (hpy.trans (dvd_mul_of_dvd_left (dvd_mul_left (y + 1) y) (y + 2))))
      (hsub1 ▸ hRdvd)
  · have hsub2 : y + 2 - (x + 2) = y - x := by omega
    exact shift_primeFactors_eq (x + 2) (y + 2) R (by omega) (by omega) (by omega)
      (fun p hp hpx => hdx p hp (hpx.trans (dvd_mul_left (x + 2) (x * (x + 1)))))
      (fun p hp hpy => hdy p hp (hpy.trans (dvd_mul_left (y + 2) (y * (y + 1)))))
      (hsub2 ▸ hRdvd)

end OMA.R_Erdos850_erdos_850_R2

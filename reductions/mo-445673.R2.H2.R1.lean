import OMAReductions.R_mo_445673_R2

/-!
# Symmetry, monicity, degree, and parity split for binomial-matrix characteristic polynomials

Reduction of `OMA.R_mo_445673_R2.H2`:
1. Proves unconditionally that `U n` is symmetric, and that `f n = (U n).charpoly` is monic
   of degree `n + 1` (hence nonzero and not a unit), so irreducibility of `f n` is equivalent
   to having no proper factor `g` with `1 <= g.natDegree` and `2 * g.natDegree <= n + 1`.
2. Splits the remaining obligation (`n >= 4`, `(f n).coeff 0 ≠ 0`) into even `n` (`H1`) and
   odd `n` (`H2`), carrying the degree/factor characterization.
-/

namespace OMA.R_mo_445673_R2_H2_R1

open Polynomial
open OMA.S_mo_445673 (f U)

private lemma U_isSymm (n : ℕ) : (U n).IsSymm := by
  ext l k
  simp [Matrix.transpose_apply, U, add_comm]

private lemma f_monic (n : ℕ) : (f n).Monic := by
  exact Matrix.charpoly_monic (U n)

private lemma f_natDegree (n : ℕ) : (f n).natDegree = n + 1 := by
  simpa [f] using Matrix.charpoly_natDegree_eq_dim (U n)

private lemma irreducible_of_no_small_factor {p : ℚ[X]} (hm : p.Monic) (hd : 1 ≤ p.natDegree)
    (hno : ∀ g : ℚ[X], g ∣ p → 1 ≤ g.natDegree → 2 * g.natDegree ≤ p.natDegree → False) :
    Irreducible p := by
  refine ⟨?_, ?_⟩
  · intro hu
    have := Polynomial.natDegree_eq_zero_of_isUnit hu
    omega
  · intro a b hab
    have ha0 : a ≠ 0 := fun h => hm.ne_zero (by simpa [h] using hab)
    have hb0 : b ≠ 0 := fun h => hm.ne_zero (by simpa [h] using hab)
    have hdeg : p.natDegree = a.natDegree + b.natDegree := by
      rw [hab, Polynomial.natDegree_mul ha0 hb0]
    by_cases ha : a.natDegree = 0
    · left
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree ha0, ha]; rfl)
    by_cases hb : b.natDegree = 0
    · right
      exact Polynomial.isUnit_iff_degree_eq_zero.mpr (by
        rw [Polynomial.degree_eq_natDegree hb0, hb]; rfl)
    exfalso
    by_cases hle : a.natDegree ≤ b.natDegree
    · exact hno a ⟨b, hab⟩ (by omega) (by omega)
    · exact hno b ⟨a, by rw [hab, mul_comm]⟩ (by omega) (by omega)

/-- Even dimension `n >= 4` with nonzero constant term: exclude proper factors of degree at most `(n+1)/2`. -/
def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

/-- Odd dimension `n >= 4` with nonzero constant term: exclude proper factors of degree at most `(n+1)/2`. -/
def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Odd n → (f n).coeff 0 ≠ 0 →
    ∀ g : ℚ[X], g ∣ f n → 1 ≤ g.natDegree → 2 * g.natDegree ≤ n + 1 → False

theorem main : H1 → H2 → OMA.R_mo_445673_R2.H2 := by
  intro h1 h2 n hn hc
  apply irreducible_of_no_small_factor (f_monic n) (by rw [f_natDegree]; omega)
  intro g hg hg1 hg2
  rw [f_natDegree] at hg2
  rcases Nat.even_or_odd n with he | ho
  · exact h1 n hn he hc g hg hg1 hg2
  · exact h2 n hn ho hc g hg hg1 hg2

end OMA.R_mo_445673_R2_H2_R1

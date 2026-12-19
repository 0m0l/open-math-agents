import FormalConjectures.ErdosProblems.«887»

namespace OMA.R_Erdos887_erdos_887_parts_ii_R2

open Filter Finset Real

-- For an upper divisor d and e = n/d the excess of d+e over twice
-- the square root is (d-sqrt(n))^2/d, bounded by C^2. Distinct upper
-- divisors give distinct sums. Pigeonhole seven fixed offsets.
def H1 : Prop :=
  ∀ C > (0 : ℝ),
    (∃ᶠ n : ℕ in atTop,
      6 < #{d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ)/4)⌉₊ | d ∣ n}) →
    ∃ z : Fin 7 → ℕ, StrictMono z ∧ ∃ᶠ n : ℕ in atTop, ∃ h : ℕ,
      ∀ i, ∃ d e : ℕ, n = d*e ∧ d+e = h+z i

-- The remaining Diophantine question concerns integral points on a
-- fixed generalized Buechi surface. The parameter n is unbounded in a
-- forbidden sequence; the exceptional set may depend on the seven offsets.
def H2 : Prop :=
  ∀ z : Fin 7 → ℕ, StrictMono z → ∀ᶠ n : ℕ in atTop,
    ¬ ∃ h : ℕ, ∀ i, ∃ y : ℤ, y^2 + 4*(n : ℤ) = ((h : ℤ) + z i)^2

theorem main : H1 → H2 → type_of% @Erdos887.erdos_887.parts.ii := by
  intro offsets squareBound
  refine ⟨6,?_⟩
  intro C hC
  by_contra h
  have many : ∃ᶠ n : ℕ in atTop,
      6 < #{d ∈ Ioo ⌊√n⌋₊ ⌈√n + C * n^((1 : ℝ)/4)⌉₊ | d ∣ n} := by
    simpa only [Filter.Frequently, not_lt] using h
  obtain ⟨z,hz,hm⟩ := offsets C hC many
  apply hm
  filter_upwards [squareBound z hz] with n hn
  rintro ⟨h,hh⟩
  apply hn
  refine ⟨h,fun i => ?_⟩
  obtain ⟨d,e,rfl,he⟩ := hh i
  refine ⟨(d : ℤ)-e,?_⟩
  have he' : (d : ℤ)+e = (h : ℤ)+z i := by exact_mod_cast he
  rw [← he',Nat.cast_mul]
  ring

end OMA.R_Erdos887_erdos_887_parts_ii_R2

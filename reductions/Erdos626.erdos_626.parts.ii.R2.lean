import FormalConjectures.ErdosProblems.«626»

/-! A parity reduction of Erdős Problem 626(ii), complementary to the coloring/extremal-power
reduction R1.  The odd and even girth parameters have different extremal graph regimes in the
problem literature.  H1 is the odd-parameter exponent-limit core, H2 the even-parameter core,
and H3 the pure parity-case combination producing a limit for every `m`. -/

namespace OMA.R_Erdos626_erdos_626_parts_ii_R2

open Filter
open scoped Topology

/-- Odd-girth core: for every odd parameter `m`, the normalized chromatic exponent has a
limit. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)

/-- Even-girth core: for every even parameter `m`, the normalized chromatic exponent has a
limit. -/
def H2 : Prop :=
  ∀ m : ℕ, Even m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)

/-- Parity combination: the odd and even exponent-limit branches cover every natural girth
parameter. -/
def H3 : Prop :=
  (∀ m : ℕ, Odd m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)) →
  (∀ m : ℕ, Even m → ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)) →
  ∀ m : ℕ, ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ Real.log (Erdos626.h m n : ℝ) / Real.log n) atTop (𝓝 L)

theorem main : H1 → H2 → H3 → type_of% @Erdos626.erdos_626.parts.ii := by
  intro h1 h2 h3
  exact h3 h1 h2

end OMA.R_Erdos626_erdos_626_parts_ii_R2

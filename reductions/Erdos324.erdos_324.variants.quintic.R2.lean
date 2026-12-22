import FormalConjectures.ErdosProblems.«324»
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
import Mathlib.Tactic

/-!
# Erdős 324: equal-sum pairs and the nested remainder

Credit: @bigdegenenergy.
-/

namespace OMA.R_Erdos324_erdos_324_variants_quintic_R2

/-- With the sum fixed, the two outer gaps have the same length. Strict
convexity gives a greater increase in the fifth power across the right gap. -/
private theorem fixed_sum_lt {a b c d : ℕ} (hac : a < c) (hcd : c < d)
    (hs : a + b = c + d) : c ^ 5 + d ^ 5 < a ^ 5 + b ^ 5 := by
  have hdb : d < b := by omega
  have hacR : (a : ℝ) < c := by exact_mod_cast hac
  have hcdR : (c : ℝ) < d := by exact_mod_cast hcd
  have hdbR : (d : ℝ) < b := by exact_mod_cast hdb
  have hsR : (a : ℝ) + b = c + d := by exact_mod_cast hs
  have hgap : (b : ℝ) - d = (c : ℝ) - a := by linarith
  have hconv : StrictConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ 5) :=
    strictConvexOn_pow (by norm_num)
  have ha : (a : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg a)
  have hc : (c : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg c)
  have hd : (d : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg d)
  have hb : (b : ℝ) ∈ Set.Ici (0 : ℝ) := Set.mem_Ici.mpr (Nat.cast_nonneg b)
  have hleft := hconv.slope_strict_mono_adjacent ha hd hacR hcdR
  have hright := hconv.slope_strict_mono_adjacent hc hb hcdR hdbR
  have hslopes : ((c : ℝ) ^ 5 - (a : ℝ) ^ 5) / ((c : ℝ) - a) <
      ((b : ℝ) ^ 5 - (d : ℝ) ^ 5) / ((b : ℝ) - d) := lt_trans hleft hright
  rw [hgap] at hslopes
  have hp := (div_lt_div_iff_of_pos_right (sub_pos.mpr hacR)).mp hslopes
  have hpR : (c : ℝ) ^ 5 + (d : ℝ) ^ 5 < (a : ℝ) ^ 5 + (b : ℝ) ^ 5 := by
    linarith
  exact_mod_cast hpR

private theorem fifth_strictMono : StrictMono (fun x : ℕ => x ^ 5) := by
  intro x y hxy
  exact pow_lt_pow_left₀ hxy (Nat.zero_le x) (by decide)

/-- If the smaller entries differ in one direction, the larger entries
must differ in the opposite direction, by monotonicity of fifth powers. -/
private theorem nested_of_collision {a b c d : ℕ} (hac : a < c)
    (hp : a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5) : d < b := by
  have hpow : a ^ 5 < c ^ 5 := fifth_strictMono hac
  by_contra h
  have hpow' : b ^ 5 ≤ d ^ 5 := fifth_strictMono.monotone (le_of_not_gt h)
  omega

/-- Fifth-power sums distinguish ordered pairs with the same ordinary sum. -/
def H1 : Prop :=
  ∀ a b c d : ℕ, a < b → c < d → a + b = c + d →
    a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 → a = c ∧ b = d

/-- The remaining case: strictly nested pairs with different ordinary sums. -/
def H2 : Prop :=
  ∀ a b c d : ℕ, a < c → c < d → d < b → a + b ≠ c + d →
    a ^ 5 + b ^ 5 ≠ c ^ 5 + d ^ 5

theorem same_sum_case : H1 := by
  intro a b c d hab hcd hs hp
  rcases lt_trichotomy a c with hac | hac | hca
  · exact ((ne_of_lt (fixed_sum_lt hac hcd hs)) hp.symm).elim
  · exact ⟨hac, by omega⟩
  · exact ((ne_of_lt (fixed_sum_lt hca hab hs.symm)) hp).elim

theorem main : H1 → H2 → type_of% @Erdos324.erdos_324.variants.quintic := by
  intro h1 h2
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd hp
  change a < b at hab
  change c < d at hcd
  change a ^ 5 + b ^ 5 = c ^ 5 + d ^ 5 at hp
  by_cases hs : a + b = c + d
  · obtain ⟨hac, hbd⟩ := h1 a b c d hab hcd hs hp
    exact Prod.ext hac hbd
  · rcases lt_trichotomy a c with hac | hac | hca
    · exact (h2 a b c d hac hcd (nested_of_collision hac hp) hs hp).elim
    · have hpow : b ^ 5 = d ^ 5 := by rw [hac] at hp; omega
      have hbd : b = d := fifth_strictMono.injective hpow
      exact (hs (congrArg₂ (· + ·) hac hbd)).elim
    · exact (h2 c d a b hca hab (nested_of_collision hca hp.symm) (Ne.symm hs) hp.symm).elim

end OMA.R_Erdos324_erdos_324_variants_quintic_R2

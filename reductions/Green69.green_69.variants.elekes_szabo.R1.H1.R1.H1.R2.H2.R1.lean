import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2
import Mathlib

/-! Turn the collinear-triple count into the registered affine-line count.
Separate the absolutely irreducible incidence estimate from the finite real locus
of a real irreducible polynomial that becomes reducible over the complex numbers. -/

-- Reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2.R1 of step Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R2.H2
-- Credit: @pRizz

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1

open Green69 MvPolynomial
open scoped Finset

/-- Every affine triple line is the span of the first two entries of some
ordered collinear triple. The counting inequality requires no upper line bound. -/
theorem triple_lines_le_collinear_triples (B : Finset (ℝ × ℝ)) :
    (tripleLines B).ncard ≤
      {t : Fin 3 → ℝ × ℝ | (∀ i, t i ∈ B) ∧ Function.Injective t ∧
        Collinear ℝ (Set.range t)}.ncard := by
  let T : Set (Fin 3 → ℝ × ℝ) :=
    {t | (∀ i, t i ∈ B) ∧ Function.Injective t ∧ Collinear ℝ (Set.range t)}
  let toLine (t : Fin 3 → ℝ × ℝ) : AffineSubspace ℝ (ℝ × ℝ) := line[ℝ, t 0, t 1]
  have finiteT : T.Finite :=
    (Set.Finite.pi' fun _ : Fin 3 => B.finite_toSet).subset fun _ ht => ht.1
  have cover : tripleLines B ⊆ toLine '' T := by
    rintro L ⟨x, hx, y, hy, z, hz, xy, zx, zy, col, rfl⟩
    let t : Fin 3 → ℝ × ℝ := ![x, y, z]
    have points (j : Fin 3) : t j ∈ B := by
      fin_cases j <;> simp [t, hx, hy, hz]
    have injective : Function.Injective t := by
      intro i j same
      fin_cases i <;> fin_cases j
      all_goals first | rfl | simp [t, xy, zx, zy, Ne.symm xy, Ne.symm zx, Ne.symm zy] at same
    have within : Set.range t ⊆ ({z, x, y} : Set (ℝ × ℝ)) := by
      rintro _ ⟨j, rfl⟩
      fin_cases j <;> simp [t]
    exact ⟨t, ⟨points, injective, (collinear_insert_of_mem_affineSpan_pair col).subset within⟩, by
      simp [toLine, t]⟩
  exact (Set.ncard_le_ncard cover (finiteT.image _)).trans (Set.ncard_image_le finiteT)

/-- An inverse-power gap and a positive quadratic density bound the size. -/
private theorem cutoff {c C n L T : ℝ} {k : ℕ} (hn : 0 < n) (hc : 0 < c)
    (hk : 0 < k) (density : c * n ^ 2 ≤ L) (count : L ≤ T)
    (gap : T ^ k ≤ C * n ^ (2 * k - 1)) : n ≤ C / c ^ k := by
  have hpow := (pow_le_pow_left₀ (by positivity : 0 ≤ c * n ^ 2) (density.trans count) k).trans gap
  have split : 2 * k = 2 * k - 1 + 1 := by omega
  have eqPow : n ^ (2 * k) = n * n ^ (2 * k - 1) :=
    (congrArg (fun j : ℕ => n ^ j) split).trans (pow_succ' _ _)
  rw [mul_pow, ← pow_mul, eqPow, ← mul_assoc] at hpow
  have cancel := le_of_mul_le_mul_right hpow (pow_pos hn _)
  exact (le_div_iff₀ (pow_pos hc _)).mpr (by simpa only [mul_comm] using cancel)

/-- The incidence estimate on an absolutely irreducible curve, expressed as
an integer-power inequality. An exponent gap of any fixed positive size suffices. -/
def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → ∃ k : ℕ, 0 < k ∧ ∃ C : ℝ, 0 < C ∧
    ∀ (B : Finset (ℝ × ℝ)) (G : MvPolynomial (Fin 2) ℝ),
      Irreducible (MvPolynomial.map Complex.ofRealHom G) →
      5 ≤ G.totalDegree → G.totalDegree ≤ d →
      (∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
      ({t : Fin 3 → ℝ × ℝ | (∀ i, t i ∈ B) ∧ Function.Injective t ∧
        Collinear ℝ (Set.range t)}.ncard : ℝ) ^ k ≤ C * (#B : ℝ) ^ (2 * k - 1)

/-- A real irreducible polynomial with reducible complexification has a bounded real locus. -/
def H2 : Prop :=
  ∀ (d : ℕ) (B : Finset (ℝ × ℝ)) (G : MvPolynomial (Fin 2) ℝ),
    Irreducible G → ¬ Irreducible (MvPolynomial.map Complex.ofRealHom G) →
    G.totalDegree ≤ d → (∀ a ∈ B, MvPolynomial.eval ![a.1, a.2] G = 0) →
    #B ≤ d ^ 2

theorem main : H1 → H2 → OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2.H2 := by
  intro absolutely finiteLocus d hd c hc
  obtain ⟨k, hk, C, _hC, estimate⟩ := absolutely d hd
  obtain ⟨m, hm⟩ := exists_nat_gt (C / c ^ k)
  refine ⟨max (d ^ 2) m, ?_⟩
  intro B nAbove _atMost contained many
  obtain ⟨G, irreducible, high, bound, zeros⟩ := contained
  have npos : 0 < (#B : ℝ) := by
    exact_mod_cast (Nat.zero_lt_of_lt nAbove : 0 < #B)
  by_cases girr : Irreducible (MvPolynomial.map Complex.ofRealHom G)
  · have count := estimate B G girr high bound zeros
    have bridge := triple_lines_le_collinear_triples B
    have leCutoff : (#B : ℝ) ≤ C / c ^ k :=
      cutoff npos hc hk many (by exact_mod_cast bridge) count
    have mn : m < #B := (le_max_right _ _).trans_lt nAbove
    exact False.elim ((not_lt_of_ge leCutoff) (hm.trans (by exact_mod_cast mn)))
  · have small := finiteLocus d B G irreducible girr bound zeros
    exact False.elim ((not_lt_of_ge small) ((le_max_left _ _).trans_lt nAbove))

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R2_H2_R1

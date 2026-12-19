import OMAReductions.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

-- Reduction Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R1.H2.R1 of step
-- Green69.green_69.variants.elekes_szabo.R1.H1.R1.H1.R1.H2
-- Credit: @josephabickel
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
An irreducible real polynomial of total degree at most one is linear, so its
zero set is a line. Combined with AtMostOnLine 3, a large finite set B cannot
lie on such a curve. This file records that settled degree-1 case and splits
the residual into irreducible conics (total degree 2) versus higher degree
(total degree at least 3).
-/

namespace OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1_H2_R1

open scoped Finset
open Green69 MvPolynomial

/-- Irreducible curves of total degree exactly 2. -/
def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ G.totalDegree = 2 ∧
      ∀ a ∈ B, eval ![a.1, a.2] G = 0) →
    (#B) ^ 2 ≤ k * (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

/-- Allowed total degree at least 3. -/
def H2 : Prop :=
  ∀ d k : ℕ, 3 ≤ d → 1 ≤ k → ∃ n₀ : ℕ, ∀ B : Finset (ℝ × ℝ), n₀ < #B →
    AtMostOnLine 3 B →
    (∃ G : MvPolynomial (Fin 2) ℝ, Irreducible G ∧ 3 ≤ G.totalDegree ∧ G.totalDegree ≤ d ∧
      ∀ a ∈ B, eval ![a.1, a.2] G = 0) →
    (#B) ^ 2 ≤ k * (tripleLines B).ncard → ∃ S ⊆ B, #S = 10 ∧ OnCubic S

lemma eq_C_add_linear (G : MvPolynomial (Fin 2) ℝ) (hdeg : G.totalDegree ≤ 1) :
    G = C (G.coeff 0) +
        C (G.coeff (Finsupp.single 0 1)) * X 0 +
        C (G.coeff (Finsupp.single 1 1)) * X 1 := by
  classical
  apply ext
  intro d
  rw [coeff_add, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X, coeff_X, coeff_C]
  simp only [mul_ite, mul_one, mul_zero]
  by_cases h0 : 0 = d
  · have hx : ¬ Finsupp.single (0 : Fin 2) 1 = d := by
      intro h; subst d; exact Nat.succ_ne_zero 0 (Finsupp.single_eq_zero.mp h)
    have hy : ¬ Finsupp.single (1 : Fin 2) 1 = d := by
      intro h; subst d; exact Nat.succ_ne_zero 0 (Finsupp.single_eq_zero.mp h)
    simp [h0, hx, hy]
  by_cases hx : Finsupp.single (0 : Fin 2) 1 = d
  · have hy : ¬ Finsupp.single (1 : Fin 2) 1 = d := by
      intro h
      have := h.trans hx.symm
      have heq := congrArg (fun f : Fin 2 →₀ ℕ => f 0) this
      simp at heq
    simp [h0, hx, hy]
  by_cases hy : Finsupp.single (1 : Fin 2) 1 = d
  · simp [h0, hx, hy]
  have hlt : G.totalDegree < ∑ i ∈ d.support, d i := by
    have hge : 2 ≤ ∑ i ∈ d.support, d i := by
      have hpos : 0 < ∑ i ∈ d.support, d i := by
        have hdne : d ≠ 0 := fun h => h0 h.symm
        have hi : d.support.Nonempty := Finsupp.support_nonempty_iff.2 hdne
        refine Finset.sum_pos' (fun i _ => Nat.zero_le _) ?_
        obtain ⟨i, hi⟩ := hi
        exact ⟨i, hi, Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi)⟩
      have hne1 : ∑ i ∈ d.support, d i ≠ 1 := by
        intro hs
        have hsc : d.support.card = 1 := by
          have hposc : 0 < d.support.card :=
            Finset.card_pos.2 (Finsupp.support_nonempty_iff.2 (fun h => h0 h.symm))
          have hcard : d.support.card ≤ ∑ i ∈ d.support, d i := by
            rw [Finset.card_eq_sum_ones]
            exact Finset.sum_le_sum fun i hi =>
              Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hi)
          omega
        obtain ⟨i, hrest⟩ := Finset.card_eq_one.mp hsc
        have him : d = Finsupp.single i (d i) := by
          ext j
          by_cases hj : j = i
          · subst hj; simp
          · have hjn : j ∉ d.support := by simp [hrest, hj]
            have hj0 : d j = 0 := Finsupp.notMem_support_iff.1 hjn
            rw [Finsupp.single_eq_of_ne hj, hj0]
        have hdi : d i = 1 := by
          have : ∑ j ∈ d.support, d j = d i := by
            rw [hrest, Finset.sum_singleton]
          omega
        rw [him, hdi] at hx hy
        fin_cases i <;> simp at hx hy
      omega
    omega
  have hz : coeff d G = 0 := coeff_eq_zero_of_totalDegree_lt hlt
  simp [h0, hx, hy, hz]

lemma eval_linear (G : MvPolynomial (Fin 2) ℝ) (hdeg : G.totalDegree ≤ 1) (a : ℝ × ℝ) :
    eval ![a.1, a.2] G =
      G.coeff 0 + G.coeff (Finsupp.single 0 1) * a.1 +
        G.coeff (Finsupp.single 1 1) * a.2 := by
  have hne (i : Fin 2) : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single i 1 := by
    intro h; exact (Finsupp.single_eq_zero.not.2 (by decide)) h.symm
  rw [eq_C_add_linear G hdeg, eval_add, eval_add, eval_mul, eval_mul, eval_C, eval_C, eval_C,
    eval_X, eval_X]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, hne]

lemma irreducible_totalDegree_eq_one {G : MvPolynomial (Fin 2) ℝ}
    (hirr : Irreducible G) (hdeg : G.totalDegree ≤ 1) :
    G.totalDegree = 1 := by
  have hne : G.totalDegree ≠ 0 := by
    intro h0
    have hC : G = C (G.coeff 0) := (totalDegree_eq_zero_iff_eq_C).1 h0
    have hr : G.coeff 0 ≠ 0 := by
      intro hz
      have : G = 0 := by rw [hC, hz, map_zero]
      exact Irreducible.ne_zero hirr this
    have : IsUnit G :=
      (isUnit_iff_eq_C_of_isReduced (P := G)).2 ⟨G.coeff 0, isUnit_iff_ne_zero.2 hr, hC⟩
    exact hirr.not_isUnit this
  omega

lemma vadd_prod (r : ℝ) (v p : ℝ × ℝ) : r • v +ᵥ p = (r * v.1 + p.1, r * v.2 + p.2) := by
  rfl

lemma collinear_of_linear {A B C : ℝ} (hAB : A ≠ 0 ∨ B ≠ 0)
    (S : Finset (ℝ × ℝ))
    (hS : ∀ a ∈ S, A * a.1 + B * a.2 + C = 0) :
    Collinear ℝ (S : Set (ℝ × ℝ)) := by
  refine (collinear_iff_exists_forall_eq_smul_vadd (k := ℝ) (S : Set (ℝ × ℝ))).2 ?_
  rcases hAB with hA | hB
  · refine ⟨(-C / A, (0 : ℝ)), (B, -A), ?_⟩
    intro p hp
    have hp' : A * p.1 + B * p.2 + C = 0 := hS p hp
    refine ⟨-p.2 / A, ?_⟩
    rw [vadd_prod]
    apply Prod.ext <;> simp
    · have : p.1 = -(B * p.2 + C) / A := by
        field_simp [hA]
        linarith
      field_simp [hA]
      linarith
    · field_simp [hA]
  · refine ⟨((0 : ℝ), -C / B), (B, -A), ?_⟩
    intro p hp
    have hp' : A * p.1 + B * p.2 + C = 0 := hS p hp
    refine ⟨p.1 / B, ?_⟩
    rw [vadd_prod]
    apply Prod.ext <;> simp
    · field_simp [hB]
    · have : p.2 = -(A * p.1 + C) / B := by
        field_simp [hB]
        linarith
      field_simp [hB]
      linarith

lemma degree_one_impossible {B : Finset (ℝ × ℝ)} (hcard : 3 < #B)
    (hline : AtMostOnLine 3 B)
    {G : MvPolynomial (Fin 2) ℝ} (hirr : Irreducible G) (hdeg : G.totalDegree ≤ 1)
    (hzero : ∀ a ∈ B, eval ![a.1, a.2] G = 0) : False := by
  have hdeg1 := irreducible_totalDegree_eq_one hirr hdeg
  have hlin : ∀ a ∈ B,
      G.coeff (Finsupp.single 0 1) * a.1 + G.coeff (Finsupp.single 1 1) * a.2 + G.coeff 0 = 0 := by
    intro a ha
    have hz := hzero a ha
    rw [eval_linear G hdeg a] at hz
    linarith
  have hAB : G.coeff (Finsupp.single 0 1) ≠ 0 ∨ G.coeff (Finsupp.single 1 1) ≠ 0 := by
    by_contra h
    simp only [not_or, Decidable.not_not] at h
    have hG : G = C (G.coeff 0) := by
      simpa [h.1, h.2] using (eq_C_add_linear G hdeg)
    have : G.totalDegree = 0 := by
      rw [hG, totalDegree_C]
    omega
  have hcol : Collinear ℝ (B : Set (ℝ × ℝ)) :=
    collinear_of_linear hAB B hlin
  have hle : #B ≤ 3 := hline B (fun _ h => h) hcol
  omega

theorem main : H1 → H2 →
    OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1.H2 := by
  intro hconic hhigh d k hd hk
  rcases le_or_gt d 1 with hd1 | hdg
  · have : d = 1 := by omega
    subst this
    refine ⟨3, ?_⟩
    intro B hB hline hG _hdens
    obtain ⟨G, hirr, hdeg, hzero⟩ := hG
    exact (degree_one_impossible hB hline hirr hdeg hzero).elim
  · rcases le_or_gt d 2 with hd2 | hd3
    · have : d = 2 := by omega
      subst this
      obtain ⟨n1, hn1⟩ := hconic k hk
      refine ⟨max n1 3, ?_⟩
      intro B hB hline hG hdens
      obtain ⟨G, hirr, hdeg, hzero⟩ := hG
      rcases lt_or_ge G.totalDegree 2 with hlt | hge
      · have hcard : 3 < #B := lt_of_le_of_lt (le_max_right n1 3) hB
        have hdeg1 : G.totalDegree ≤ 1 := by omega
        exact (degree_one_impossible hcard hline hirr hdeg1 hzero).elim
      · have hdeg2 : G.totalDegree = 2 := by omega
        exact hn1 B (lt_of_le_of_lt (le_max_left n1 3) hB) hline ⟨G, hirr, hdeg2, hzero⟩ hdens
    · obtain ⟨n1, hn1⟩ := hconic k hk
      obtain ⟨n2, hn2⟩ := hhigh d k (by omega) hk
      refine ⟨max n1 (max n2 3), ?_⟩
      intro B hB hline hG hdens
      obtain ⟨G, hirr, hdeg, hzero⟩ := hG
      rcases lt_or_ge G.totalDegree 2 with hlt | hge
      · have hcard : 3 < #B :=
          lt_of_le_of_lt (le_trans (le_max_right n2 3) (le_max_right n1 (max n2 3))) hB
        have hdeg1 : G.totalDegree ≤ 1 := by omega
        exact (degree_one_impossible hcard hline hirr hdeg1 hzero).elim
      · rcases eq_or_lt_of_le hge with heq | h3
        · exact hn1 B (lt_of_le_of_lt (le_max_left n1 (max n2 3)) hB) hline
            ⟨G, hirr, heq.symm, hzero⟩ hdens
        · have hdeg3 : 3 ≤ G.totalDegree := by omega
          exact hn2 B (lt_of_le_of_lt (le_trans (le_max_left n2 3) (le_max_right n1 (max n2 3))) hB)
            hline ⟨G, hirr, hdeg3, hdeg, hzero⟩ hdens

end OMA.R_Green69_green_69_variants_elekes_szabo_R1_H1_R1_H1_R1_H2_R1

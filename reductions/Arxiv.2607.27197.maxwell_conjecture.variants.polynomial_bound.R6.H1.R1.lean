import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6

/-!
Separate transfer to one viewing direction from the line bound used to
pigeonhole the ranks of the captured sheet maxima.
-/

namespace OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1

open Arxiv.«2607.27197»
open scoped BigOperators InnerProductSpace

/-- A finite Morse sample transfers to vertical sheet maxima before assigning a common rank. -/
def H1 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ T : Finset (EuclideanSpace ℝ (Fin 3)), (∀ x ∈ T, x ∈ nondegenerateEquilibria q a) →
      ∃ (q' : Fin n → ℝ) (a' : Fin n → EuclideanSpace ℝ (Fin 3))
        (e : EuclideanSpace ℝ (Fin 3)) (S : Finset (EuclideanSpace ℝ (Fin 3))),
        Function.Injective a' ∧ (∀ j, q' j ≠ 0) ∧ (∑ j, q' j) ≠ 0 ∧
        (∀ x ∈ equilibria q' a', HasNondegenerateHessianAt (potential q' a') x) ∧
        ‖e‖ = 1 ∧ T.card ≤ 16 * S.card ∧
        ∀ x ∈ S, x ∈ equilibria q' a' ∧
          let h (s : ℝ) := potential q' a' (x + s • e)
          (∀ s : ℝ, x + s • e ∉ Set.range a') ∧
          (∀ s : ℝ, deriv h s = 0 → deriv (deriv h) s ≠ 0) ∧
          0 < deriv (deriv h) 0 ∧
          ∃ (r : ℝ) (g : EuclideanSpace ℝ (Fin 3) → ℝ), 0 < r ∧ g 0 = 0 ∧
            ContinuousOn g (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) r ∩
                {y : EuclideanSpace ℝ (Fin 3) | ⟪e, y⟫_ℝ = 0}) ∧
            ∀ y : EuclideanSpace ℝ (Fin 3), ‖y‖ < r → ⟪e, y⟫_ℝ = 0 →
              x + y + g y • e ∉ Set.range a' ∧
              deriv (fun s : ℝ => potential q' a' (x + y + s • e)) (g y) = 0 ∧
              (y ≠ 0 → potential q' a' (x + y + g y • e) < potential q' a' x)

/-- Bound the number of earlier vertical critical points on each captured line. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ (q : Fin n → ℝ) (a : Fin n → EuclideanSpace ℝ (Fin 3)),
    Function.Injective a → (∀ j, q j ≠ 0) →
    ∀ (x e : EuclideanSpace ℝ (Fin 3)), ‖e‖ = 1 →
      let h (s : ℝ) := potential q a (x + s • e)
      (∀ s : ℝ, x + s • e ∉ Set.range a) →
      (∀ s : ℝ, deriv h s = 0 → deriv (deriv h) s ≠ 0) →
      0 < deriv (deriv h) 0 →
      ({s : ℝ | s < 0 ∧ deriv h s = 0}).encard < ((2 * n : ℕ) : ℕ∞)

theorem main : H1 → H2 →
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6.H1 := by
  classical
  intro hTransfer hLine n hn q a ha hq T hT
  obtain ⟨q', a', e, S, ha', hq', htotal, hmorse, he, hcard, hS⟩ :=
    hTransfer n hn q a ha hq T hT
  let rankE (x : EuclideanSpace ℝ (Fin 3)) :=
    ({s : ℝ | s < 0 ∧ deriv (fun t : ℝ => potential q' a' (x + t • e)) s = 0}).encard
  let rank (x : EuclideanSpace ℝ (Fin 3)) := (rankE x).toNat
  have hrankE (x) (hx : x ∈ S) : rankE x < ((2 * n : ℕ) : ℕ∞) := by
    obtain ⟨_, hpole, hsimple, hpos, _⟩ := hS x hx
    exact hLine n hn q' a' ha' hq' x e he hpole hsimple hpos
  have hrank (x) (hx : x ∈ S) : (rank x : ℕ∞) = rankE x :=
    ENat.natCast_toNat ((hrankE x hx).ne_top)
  have hmaps : (S : Set (EuclideanSpace ℝ (Fin 3))).MapsTo rank (Finset.range (2 * n)) := by
    intro x hx
    apply Finset.mem_range.mpr
    have h := hrankE x hx
    rw [← hrank x hx] at h
    exact_mod_cast h
  let fiber (k : ℕ) := S.filter (fun x => rank x = k)
  have hne : (Finset.range (2 * n)).Nonempty :=
    Finset.nonempty_range_iff.mpr (by omega)
  obtain ⟨k, hk, hmax⟩ := (Finset.range (2 * n)).exists_max_image
    (fun j => (fiber j).card) hne
  have hfiber : S.card ≤ (2 * n) * (fiber k).card := by
    calc
      S.card = ∑ j ∈ Finset.range (2 * n), (fiber j).card :=
        Finset.card_eq_sum_card_fiberwise hmaps
      _ ≤ ∑ _j ∈ Finset.range (2 * n), (fiber k).card :=
        Finset.sum_le_sum (fun j hj => hmax j hj)
      _ = (2 * n) * (fiber k).card := by simp
  have hfinal : T.card ≤ (32 * n) * (fiber k).card := by
    calc
      T.card ≤ 16 * S.card := hcard
      _ ≤ 16 * ((2 * n) * (fiber k).card) := Nat.mul_le_mul_left _ hfiber
      _ = _ := by ring
  refine ⟨q', a', e, k, ha', hq', htotal, hmorse, he, Finset.mem_range.mp hk, ?_⟩
  calc
    (T.card : ℕ∞) ≤ (((32 * n) * (fiber k).card : ℕ) : ℕ∞) := by exact_mod_cast hfinal
    _ = ((32 * n : ℕ) : ℕ∞) * (↑(fiber k) : Set (EuclideanSpace ℝ (Fin 3))).encard := by
      simp only [Nat.cast_mul, Set.encard_coe_eq_coe_finsetCard]
    _ ≤ _ := by
      have h0 : ((32 * n : ℕ) : ℕ∞) ≠ 0 := by
        exact_mod_cast (show 32 * n ≠ 0 by omega)
      have htop : ((32 * n : ℕ) : ℕ∞) ≠ ⊤ := ENat.natCast_ne_top _
      apply (ENat.mul_le_mul_left_iff h0 htop).mpr
      apply Set.encard_le_encard
      intro x hx
      obtain ⟨hxS, hxk⟩ := Finset.mem_filter.mp hx
      obtain ⟨hxEq, hpole, hsimple, hpos, hgraph⟩ := hS x hxS
      have hRank : rankE x = (k : ℕ∞) := by rw [← hrank x hxS, hxk]
      exact ⟨hxEq, he, hpole, hsimple, hRank, hpos, hgraph⟩

end OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R6_H1_R1

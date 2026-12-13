import OMAStatements.S_mo_209995
import Mathlib

/-!
Markov's inequality applied to the counting function of the events (a finite sum of indicators),
and to the number of ordered pairs of distinct events containing a point, which equals c(c-1)
when c events contain it.
-/

open MeasureTheory in
open scoped ENNReal in
theorem OMA.solution : type_of% @OMA.S_mo_209995.main := by
  intro Ω _ μ _ n k A hA α hα hα2 S
  classical
  have markov : ∀ (ι : Type) (T : Finset ι) (B : ι → Set Ω), (∀ i, MeasurableSet (B i)) →
      ∀ ε : ℝ≥0∞, ε * μ {x | ε ≤ ((T.filter (fun i => x ∈ B i)).card : ℝ≥0∞)} ≤
        ∑ i ∈ T, μ (B i) := by
    intro ι T B hB ε
    have hfun : (fun x => ((T.filter (fun i => x ∈ B i)).card : ℝ≥0∞)) =
        fun x => ∑ i ∈ T, (B i).indicator (1 : Ω → ℝ≥0∞) x := by
      funext x
      rw [Finset.natCast_card_filter]
      simp only [Set.indicator_apply, Pi.one_apply]
    have hm : Measurable (fun x => ∑ i ∈ T, (B i).indicator (1 : Ω → ℝ≥0∞) x) :=
      Finset.measurable_fun_sum _ (fun i _ => measurable_one.indicator (hB i))
    calc ε * μ {x | ε ≤ ((T.filter (fun i => x ∈ B i)).card : ℝ≥0∞)}
        ≤ ∫⁻ x, ((T.filter (fun i => x ∈ B i)).card : ℝ≥0∞) ∂μ :=
          mul_meas_ge_le_lintegral₀ (by rw [hfun]; exact hm.aemeasurable) ε
      _ = ∑ i ∈ T, μ (B i) := by
          rw [hfun, lintegral_finsetSum _ (fun i _ => measurable_one.indicator (hB i))]
          exact Finset.sum_congr rfl (fun i _ => lintegral_indicator_one (hB i))
  constructor
  · have h1 := markov (Fin n) Finset.univ A hA (k : ℝ≥0∞)
    refine le_trans (le_trans ?_ h1) ?_
    · gcongr
      intro x hx
      have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
      show (k : ℝ≥0∞) ≤ _
      rw [Nat.cast_le]
      refine le_trans hx' (Finset.card_le_card ?_)
      intro i hi
      simp only [OMA.S_mo_209995.hits, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      exact hi
    · calc ∑ i, μ (A i) ≤ ∑ _i : Fin n, α := Finset.sum_le_sum (fun i _ => hα i)
        _ = n * α := by simp
  · intro _
    have h2 := markov (Fin n × Fin n) (Finset.univ : Finset (Fin n)).offDiag
      (fun p => A p.1 ∩ A p.2) (fun p => (hA p.1).inter (hA p.2)) ((k * (k - 1) : ℕ) : ℝ≥0∞)
    refine le_trans (le_trans ?_ h2) ?_
    · gcongr
      intro x hx
      have hx' : k ≤ (OMA.S_mo_209995.hits A x).card := hx
      show ((k * (k - 1) : ℕ) : ℝ≥0∞) ≤ _
      rw [Nat.cast_le]
      refine le_trans ?_ (Finset.card_le_card (s := (OMA.S_mo_209995.hits A x).offDiag) ?_)
      · rw [Finset.offDiag_card, ← Nat.mul_sub_one]
        exact Nat.mul_le_mul hx' (Nat.sub_le_sub_right hx' 1)
      · intro p hp
        simp only [OMA.S_mo_209995.hits, Finset.mem_filter, Finset.mem_offDiag, Finset.mem_univ,
          true_and, Set.mem_inter_iff] at hp ⊢
        tauto
    · calc ∑ p ∈ (Finset.univ : Finset (Fin n)).offDiag, μ (A p.1 ∩ A p.2)
          ≤ ∑ _p ∈ (Finset.univ : Finset (Fin n)).offDiag, α ^ 2 :=
            Finset.sum_le_sum (fun p hp => hα2 p.1 p.2 (Finset.mem_offDiag.1 hp).2.2)
        _ = ((n * (n - 1) : ℕ) : ℝ≥0∞) * α ^ 2 := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.offDiag_card, Finset.card_univ,
            Fintype.card_fin, Nat.mul_sub_one]

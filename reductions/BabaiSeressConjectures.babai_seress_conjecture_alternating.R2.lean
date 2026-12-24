import FormalConjectures.Wikipedia.DiameterSimpleFiniteGroups
import Mathlib

-- Credit: @bigdegenenergy
namespace OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2

open BabaiSeressConjectures

/-- Generating sets with a three-cycle have a uniform, explicit polynomial bound. -/
def H1 : Prop :=
  ∀ (n : ℕ), 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ →
    (∃ g ∈ S, (g : Equiv.Perm (Fin n)).IsThreeCycle) →
    (cayleyGraph S).diam ≤ n ^ 5

/-- The open remainder: the exponent is independent of both the degree and the set. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ (n : ℕ), 5 ≤ n → ∀ S : Set (alternatingGroup (Fin n)),
    Subgroup.closure S = ⊤ →
    (∀ g ∈ S, ¬ (g : Equiv.Perm (Fin n)).IsThreeCycle) →
    (cayleyGraph S).diam ≤ n ^ C

lemma diam_le_card_sub_one {V : Type*} [Fintype V] (G : SimpleGraph V) :
    G.diam ≤ Fintype.card V - 1 := by
  classical
  by_cases h : G.Connected
  · have hb : G.ediam ≤ ((Fintype.card V - 1 : ℕ) : ℕ∞) := by
      apply SimpleGraph.ediam_le_of_edist_le
      intro u v
      obtain ⟨w⟩ := h u v
      have hp := w.toPath.property.length_lt
      exact (G.edist_le w.toPath.val).trans (by exact_mod_cast (show _ ≤ _ by omega))
    simpa only [SimpleGraph.diam, ENat.toNat_natCast] using
      ENat.toNat_le_toNat hb (ENat.natCast_ne_top _)
  · rw [SimpleGraph.diam_eq_zero_of_not_connected h]
    exact Nat.zero_le _

lemma small_degree_bound (n : ℕ) (hn : n < 5)
    (S : Set (alternatingGroup (Fin n))) : (cayleyGraph S).diam ≤ n ^ 5 := by
  have hcard : Fintype.card (alternatingGroup (Fin n)) ≤ n.factorial := by
    calc
      _ ≤ Fintype.card (Equiv.Perm (Fin n)) :=
        Fintype.card_le_of_injective (fun g : alternatingGroup (Fin n) =>
          (g : Equiv.Perm (Fin n))) Subtype.val_injective
      _ = n.factorial := by rw [Fintype.card_perm, Fintype.card_fin]
  refine (diam_le_card_sub_one _).trans ((Nat.sub_le_sub_right hcard 1).trans ?_)
  interval_cases n <;> decide

/-- Split the supremum according to whether the generating set contains a three-cycle.
The cardinality bound handles the small degrees without any extra hypothesis. -/
theorem main : H1 → H2 → type_of% @BabaiSeressConjectures.babai_seress_conjecture_alternating := by
  intro h1 h2
  obtain ⟨C, hC⟩ := h2
  refine ⟨max 5 C, fun n => ?_⟩
  have hd : groupDiam (alternatingGroup (Fin n)) ≤ n ^ max 5 C := by
    unfold groupDiam
    apply csSup_le
    · exact ⟨_, Set.univ, Subgroup.closure_univ, rfl⟩
    · rintro d ⟨S, hS, rfl⟩
      by_cases hn : 5 ≤ n
      · by_cases ht : ∃ g ∈ S, (g : Equiv.Perm (Fin n)).IsThreeCycle
        · exact (h1 n hn S hS ht).trans (Nat.pow_le_pow_right (by omega) (le_max_left ..))
        · exact (hC n hn S hS (fun g hg h => ht ⟨g, hg, h⟩)).trans
            (Nat.pow_le_pow_right (by omega) (le_max_right ..))
      · by_cases hz : n = 0
        · subst n
          exact (small_degree_bound 0 (by decide) S).trans
            (show 0 ≤ (0 : ℕ) ^ max 5 C from Nat.zero_le _)
        · exact (small_degree_bound n (by omega) S).trans
            (Nat.pow_le_pow_right (by omega) (le_max_left ..))
  exact_mod_cast hd

end OMA.R_BabaiSeressConjectures_babai_seress_conjecture_alternating_R2

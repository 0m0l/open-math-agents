import OMAStatements.S_arxiv_2006_10539
import Mathlib

namespace OMA.P_arxiv_2006_10539

open OMA.S_arxiv_2006_10539

theorem subst_truth {W α κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (σ : α → Formula κ) (A : Formula α) :
    ∀ u, (A.subst σ).truth R M u ↔ A.truth R (fun p v => (σ p).truth R M v) u := by
  induction A with
  | atom p => intro u; rfl
  | bot => intro u; rfl
  | imp A B ihA ihB =>
    intro u
    simp only [Formula.subst, Formula.truth]
    rw [ihA u, ihB u]
  | box A ih =>
    intro u
    simp only [Formula.subst, Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun _ => ih v

theorem agree_on {W α : Type*} (R : W → W → Prop) (S : Set W)
    (hS : ∀ u v, u ∈ S → R u v → v ∈ S) (V V' : α → W → Prop)
    (hV : ∀ p u, u ∈ S → (V p u ↔ V' p u)) (A : Formula α) :
    ∀ u ∈ S, (A.truth R V u ↔ A.truth R V' u) := by
  induction A with
  | atom p => intro u hu; exact hV p u hu
  | bot => intro u _; exact Iff.rfl
  | imp A B ihA ihB =>
    intro u hu
    simp only [Formula.truth]
    rw [ihA u hu, ihB u hu]
  | box A ih =>
    intro u hu
    simp only [Formula.truth]
    exact forall_congr' fun v => imp_congr_right fun h => ih v (hS u v hu h)

theorem fin_def {W κ : Type*} (R : W → W → Prop) (M : κ → W → Prop)
    (definable : ∀ x, ∃ D : Formula κ, ∀ w, D.truth R M w ↔ w = x)
    (F : Set W) (hF : F.Finite) :
    ∃ φ : Formula κ, ∀ u, φ.truth R M u ↔ u ∈ F := by
  induction F, hF using Set.Finite.induction_on with
  | empty => exact ⟨Formula.bot, fun u => by simp [Formula.truth]⟩
  | @insert a s _ _ ih =>
    obtain ⟨φ, hφ⟩ := ih
    obtain ⟨D, hD⟩ := definable a
    refine ⟨Formula.imp (Formula.imp D Formula.bot) φ, fun u => ?_⟩
    simp only [Formula.truth, hφ, hD, Set.mem_insert_iff]
    tauto

theorem solution_main : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree finiteSuccessors definable
  ext A
  constructor
  · intro hA V w
    let S : Set W := {u | u = w ∨ R w u}
    have hSfin : S.Finite := by
      have : S = insert w {v | R w v} := by
        ext u; simp [S]
      rw [this]
      exact (finiteSuccessors w).insert w
    have hS : ∀ u v, u ∈ S → R u v → v ∈ S := by
      intro u v hu huv
      rcases hu with rfl | hwu
      · exact Or.inr huv
      · exact Or.inr (trans hwu huv)
    have hσ : ∀ p : α, ∃ φ : Formula κ, ∀ u, φ.truth R M u ↔ u ∈ S ∩ {u | V p u} :=
      fun p => fin_def R M definable _ (hSfin.subset Set.inter_subset_left)
    choose σ hσ' using hσ
    have h1 : ∀ u, (A.subst σ).truth R M u := (agree _).1 (hA σ)
    have h2 := (subst_truth R M σ A w).1 (h1 w)
    refine (agree_on R S hS V (fun p v => (σ p).truth R M v) ?_ A w (Or.inl rfl)).2 h2
    intro p u hu
    rw [hσ' p u]
    exact ⟨fun h => ⟨hu, h⟩, fun h => h.2⟩
  · intro hA σ
    refine (agree _).2 fun w => ?_
    exact (subst_truth R M σ A w).2 (hA _ w)

end OMA.P_arxiv_2006_10539

theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main :=
  OMA.P_arxiv_2006_10539.solution_main

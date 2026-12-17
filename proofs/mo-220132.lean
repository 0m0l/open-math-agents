import OMAStatements.S_mo_220132
import Mathlib

open OMA.S_mo_220132

theorem OMA.solution : type_of% @OMA.S_mo_220132.main := by
  refine ⟨fun n σ => by simp [Matrix.det_permutation], fun n hn => ⟨⟨Equiv.swap ⟨0, by omega⟩ ⟨1, by omega⟩, ?_⟩, fun K _ _ => ?_⟩⟩
  · rw [Matrix.det_permutation, Equiv.Perm.sign_swap (by simp [Fin.ext_iff])]
    simp
  · have key : ∀ p q : G n × (Fin n → K), Rel n K p q → p.2 ∘ p.1 = q.2 ∘ q.1 := by
      rintro ⟨a, v⟩ ⟨b, w⟩ ⟨h, h1, h2⟩
      simp only at h1 h2
      subst h1 h2
      funext i
      simp
    let F : Quot (Rel n K) → (Fin n → K) := Quot.lift (fun p => p.2 ∘ p.1) key
    have hF : Continuous F := by
      apply continuous_quot_lift
      exact continuous_prod_of_discrete_left.2 fun g => continuous_pi fun i => continuous_apply (g i)
    have hmk : ∀ (g : G n) (v : Fin n → K), Quot.mk (Rel n K) (g, v) = Quot.mk _ (1, v ∘ g) :=
      fun g v => Quot.sound ⟨g⁻¹, by simp, by funext i; simp [Equiv.Perm.inv_def]⟩
    have li : Function.LeftInverse (fun w => Quot.mk (Rel n K) (1, w)) F := by
      intro x
      induction x using Quot.ind with
      | mk p =>
        obtain ⟨g, v⟩ := p
        exact (hmk g v).symm
    have ri : Function.RightInverse (fun w => Quot.mk (Rel n K) (1, w)) F := fun w => rfl
    refine ⟨⟨⟨F, fun w => Quot.mk _ (1, w), li, ri⟩, hF,
      continuous_quot_mk.comp (continuous_const.prodMk continuous_id)⟩,
      fun g => ⟨LinearEquiv.funCongrLeft K K g, fun v => rfl⟩⟩

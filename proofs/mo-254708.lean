import OMAStatements.S_mo_254708

open OMA.S_mo_254708
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

namespace OMA.P_mo_254708

universe u

lemma surj_proj (F : ℕᵒᵖ ⥤ CommRingCat.{u})
    (hF : ∀ n : ℕ, Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op))
    (n : ℕ) : Function.Surjective (limit.π F (op n)) := by
  let h : Monotone (fun k : ℕ => n + k) := fun a b hab => Nat.add_le_add_left hab n
  letI : h.functor.Final := (Monotone.final_functor_iff h).2 (fun k => ⟨k, by omega⟩)
  let G := h.functor.op
  haveI : G.Initial := by dsimp [G]; infer_instance
  have hc : IsLimit ((limit.cone F).whisker G) :=
    (Functor.Initial.isLimitWhiskerEquiv G (limit.cone F)).symm (limit.isLimit F)
  have hs (k : ℕ) : Function.Surjective
      ((G ⋙ F).map (homOfLE (Nat.le_succ k)).op) := by
    change Function.Surjective (F.map (homOfLE (Nat.le_succ (n + k))).op)
    exact hF (n + k)
  have hh := Concrete.surjective_π_app_zero_of_surjective_map hc hs
  change Function.Surjective (limit.π F (op (n + 0))) at hh
  exact hh

end OMA.P_mo_254708

open OMA.P_mo_254708

theorem OMA.solution : type_of% @OMA.S_mo_254708.main := by
  intro X f hf
  constructor
  · rintro ⟨S, i, hS, hi, _⟩ n
    letI := hS
    letI := hi n
    exact (IsClosedImmersion.isAffine_surjective_of_isAffine (i n)).1
  · intro hX
    let F := Functor.ofOpSequence
      (X := fun n => Γ(X n, ⊤)) (fun n => (f n).appTop)
    have hm (n : ℕ) : F.map (homOfLE (Nat.le_succ n)).op = (f n).appTop := by
      exact Functor.ofOpSequence_map_homOfLE_succ _ n
    have hs (n : ℕ) : Function.Surjective (F.map (homOfLE (Nat.le_succ n)).op) := by
      rw [hm n]
      letI := hf n
      letI := hX (n + 1)
      exact (IsClosedImmersion.isAffine_surjective_of_isAffine (f n)).2
    let π (n : ℕ) : limit F ⟶ Γ(X n, ⊤) := limit.π F (op n)
    refine ⟨Spec (limit F), fun n => (X n).toSpecΓ ≫ Spec.map (π n), inferInstance, ?_, ?_⟩
    · intro n
      letI := hX n
      letI : IsClosedImmersion (Spec.map (π n)) :=
        IsClosedImmersion.spec_of_surjective _ (surj_proj F hs n)
      change IsClosedImmersion ((X n).toSpecΓ ≫ Spec.map (π n))
      exact IsClosedImmersion.comp _ _
    · intro n
      have hp : π (n + 1) ≫ (f n).appTop = π n := by
        have hh := limit.w F (homOfLE (Nat.le_succ n)).op
        rw [hm n] at hh
        exact hh
      rw [← Category.assoc, Scheme.toSpecΓ_naturality, Category.assoc, ← Spec.map_comp, hp]

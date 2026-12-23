import OMAStatements.S_mo_285640
import Mathlib.Data.Int.Cast.Lemmas
import Mathlib.Logic.Equiv.Basic

namespace OMA.Mo285640Proof

open OMA.S_mo_285640

private def negIso : CharGroupIso archWeightGroup archWeightGroup where
  toFun := Int.neg
  invFun := Int.neg
  left_inv := Int.neg_neg
  right_inv := Int.neg_neg
  map_mul := by
    change ∀ x y : Int, -(x + y) = -x + -y
    omega

private theorem neg_preserves :
    PreservesInv archLEInv (idCharGroupIso archWeightGroup) negIso.toFun := by
  intro x
  exact Int.natAbs_neg x

private theorem neg_ne_id : negIso.toFun ≠ (fun x => x) := by
  intro h
  have h1 := congrFun h (1 : Int)
  change (-1 : Int) = 1 at h1
  omega

private def archHom (e : CharGroupIso archWeightGroup archWeightGroup) :
    Int →+ Int where
  toFun := e.toFun
  map_zero' := by
    have h := e.map_mul (0 : Int) (0 : Int)
    let a : Int := e.toFun (0 : Int)
    change a = a + a at h
    change a = 0
    omega
  map_add' := e.map_mul

private theorem arch_ext (e f : CharGroupIso archWeightGroup archWeightGroup)
    (h : e.toFun (1 : Int) = f.toFun (1 : Int)) : e.toFun = f.toFun :=
  congrArg (fun g : Int →+ Int => (g : Int → Int))
    (AddMonoidHom.ext_int (f := archHom e) (g := archHom f) h)

end OMA.Mo285640Proof

open OMA.S_mo_285640 OMA.Mo285640Proof in
theorem OMA.solution : type_of% @OMA.S_mo_285640.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro W A dec ψ I
    constructor
    · intro η
      constructor
      · rintro ⟨⟨g, hg, hg'⟩, hη⟩
        refine ⟨fun a => η (ψ.invFun a), ?_, ?_, ?_⟩
        · refine ⟨fun a => ψ.toFun (g a), ?_, ?_⟩
          · intro a
            dsimp
            rw [hg, ψ.right_inv]
          · intro a
            dsimp
            rw [ψ.left_inv, hg']
        · intro a
          simpa only [ψ.right_inv] using hη (ψ.invFun a)
        · funext ρ
          simp only [ψ.left_inv]
      · rintro ⟨σ, ⟨g, hg, hg'⟩, hσ, rfl⟩
        refine ⟨⟨fun a => ψ.invFun (g a), ?_, ?_⟩, ?_⟩
        · intro ρ
          dsimp
          rw [hg, ψ.left_inv]
        · intro a
          dsimp
          rw [ψ.right_inv, hg']
        · intro ρ
          exact hσ (ψ.toFun ρ)
    · constructor
      · intro unique a b hab
        let _ : DecidableEq A.Carrier := dec
        let s := Equiv.swap a b
        have hs (x : A.Carrier) : I.eval (s x) = I.eval x := by
          change I.eval (Equiv.swap a b x) = I.eval x
          rw [Equiv.swap_apply_def]
          split
          · rename_i h
            rw [h]
            exact hab.symm
          · split
            · rename_i h
              rw [h]
              exact hab
            · rfl
        have h := unique (fun ρ => s (ψ.toFun ρ))
          ⟨fun x => ψ.invFun (s.symm x),
            fun ρ => by simp only [Equiv.symm_apply_apply, ψ.left_inv],
            fun x => by simp only [ψ.right_inv, Equiv.apply_symm_apply]⟩
          (fun ρ => hs (ψ.toFun ρ))
        have hh := congrFun h (ψ.invFun a)
        exact (show b = a by
          simpa only [ψ.right_inv, s, Equiv.swap_apply_left] using hh).symm
      · intro injective η _ hη
        funext ρ
        exact injective _ _ (hη ρ)
  · refine ⟨⟨negIso, neg_preserves, neg_ne_id⟩, ?_, ?_⟩
    · intro η hη
      have h := hη (1 : Int)
      change (η.toFun (1 : Int)).natAbs = (1 : Int).natAbs at h
      rcases Int.natAbs_eq_natAbs_iff.mp h with h | h
      · exact Or.inl (arch_ext η (idCharGroupIso _) h)
      · exact Or.inr (arch_ext η negIso h)
    · intro η _ h
      exact arch_ext η (idCharGroupIso _) h
  · intro W A ψ I T separates
    have twist_unique (η : W.Carrier → A.Carrier) (hη : PreservesInv I ψ η)
        (htwist : ∀ t ρ, T t → η (W.mul (ψ.invFun t) ρ) = A.mul t (η ρ)) :
        η = ψ.toFun := by
      funext ρ
      apply separates
      intro t ht
      have h := hη (W.mul (ψ.invFun t) ρ)
      rwa [htwist t ρ ht, ψ.map_mul, ψ.right_inv] at h
    refine ⟨twist_unique, ?_⟩
    intro η hη hmul hagree
    apply twist_unique η hη
    intro t ρ ht
    rw [hmul, hagree t ht]
  · constructor
    · intro S joint η hη
      funext ρ
      apply joint
      intro v
      exact (hη v ρ).trans (S.compat v ρ).symm
    · exact ⟨negIso, fun _ => negIso, neg_ne_id, fun _ => neg_preserves, fun _ _ => rfl⟩

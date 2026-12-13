import OMAStatements.S_mo_470235
import Mathlib.Algebra.Group.Hom.Defs

open OMA.S_mo_470235
open CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_470235.main := by
  intro C _ _ _ X instG natural
  let pre (T' T : C) (f : T' ⟶ T) :=
    letI := instG T
    letI := instG T'
    MonoidHom.mk' (fun g : T ⟶ X => f ≫ g) (natural T' T f)
  let m : X ⨯ X ⟶ X :=
    @Mul.mul _ (instG (X ⨯ X)).toMul prod.fst prod.snd
  let e : ⊤_ C ⟶ X := @One.one _ (instG (⊤_ C)).toOne
  let i : X ⟶ X := @Inv.inv _ (instG X).toInv (𝟙 X)
  have hm (T : C) (g h : T ⟶ X) :
      prod.lift g h ≫ m = @Mul.mul _ (instG T).toMul g h := by
    simpa only [prod.lift_fst, prod.lift_snd] using
      natural T (X ⨯ X) (prod.lift g h) prod.fst prod.snd
  have he (T : C) : terminal.from T ≫ e = @One.one _ (instG T).toOne :=
    (pre T (⊤_ C) (terminal.from T)).map_one
  have hi (T : C) (g : T ⟶ X) :
      g ≫ i = @Inv.inv _ (instG T).toInv g := by
    have h := (pre T X g).map_inv (𝟙 X)
    change g ≫ i = @Inv.inv _ (instG T).toInv (g ≫ 𝟙 X) at h
    simpa only [Category.comp_id] using h
  refine ⟨(m, e, i), ⟨hm, he, hi, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · let A := (X ⨯ X) ⨯ X
    let a : A ⟶ X := prod.fst ≫ prod.fst
    let b : A ⟶ X := prod.fst ≫ prod.snd
    let c : A ⟶ X := prod.snd
    letI := instG A
    have hf : (prod.fst : A ⟶ X ⨯ X) = prod.lift a b := by
      apply prod.hom_ext <;> simp only [prod.lift_fst, prod.lift_snd, a, b]
    have hl : prod.map m (𝟙 X) = prod.lift ((prod.fst : A ⟶ X ⨯ X) ≫ m) c := by
      apply prod.hom_ext <;> simp only [prod.map_fst, prod.map_snd, prod.lift_fst,
        prod.lift_snd, Category.comp_id, c]
    have hr : (prod.associator X X X).hom ≫ prod.map (𝟙 X) m =
        prod.lift a (prod.lift b c ≫ m) := by
      rw [prod.associator_hom, prod.lift_map, Category.comp_id]
    change prod.map m (𝟙 X) ≫ m =
      (prod.associator X X X).hom ≫ prod.map (𝟙 X) m ≫ m
    rw [hl, ← Category.assoc, hr, hf, hm, hm, hm, hm]
    exact mul_assoc a b c
  · letI := instG X
    exact (hm X _ _).trans (by rw [he]; exact one_mul (𝟙 X))
  · letI := instG X
    exact (hm X _ _).trans (by rw [he]; exact mul_one (𝟙 X))
  · letI := instG X
    have hinv : i = (𝟙 X)⁻¹ := rfl
    exact (hm X _ _).trans (by rw [hinv, he]; exact inv_mul_cancel (𝟙 X))
  · letI := instG X
    have hinv : i = (𝟙 X)⁻¹ := rfl
    exact (hm X _ _).trans (by rw [hinv, he]; exact mul_inv_cancel (𝟙 X))
  · rintro ⟨m', e', i'⟩ ⟨hm', he', hi', _⟩
    have hmul : m' = m := by
      simpa only [prod.lift_fst_snd, Category.id_comp] using
        hm' (X ⨯ X) prod.fst prod.snd
    have hunit : e' = e := by
      have hterminal : terminal.from (⊤_ C) = 𝟙 (⊤_ C) := terminal.hom_ext _ _
      simpa only [hterminal, Category.id_comp] using he' (⊤_ C)
    have hinv : i' = i := by
      simpa only [Category.id_comp] using hi' X (𝟙 X)
    rw [hmul, hunit, hinv]

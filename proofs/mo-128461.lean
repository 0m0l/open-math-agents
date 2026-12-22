import OMAStatements.S_mo_128461
import Mathlib

-- Problem: mo-128461
-- Upstream: https://mathoverflow.net/questions/128461
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_128461
open OMA.S_mo_128461 CategoryTheory CategoryTheory.Limits HomologicalComplex HomotopyCategory

universe v u
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]

lemma row (X : ℤ → C) :
    ∃ (M : K C) (i : ∀ j, stalk j (X j) ⟶ M) (r : ∀ j, M ⟶ stalk j (X j)),
      (∀ j, i j ≫ r j = 𝟙 _) ∧ ∀ j k, j ≠ k → i j ≫ r k = 0 := by
  let L : ChainComplex C ℤ := { X := X, d := fun _ _ => 0 }
  let Q := quotient C (.down ℤ)
  let a (j : ℤ) : (single C (.down ℤ) j).obj (X j) ⟶ L :=
    mkHomFromSingle (K := L) (j := j) (𝟙 (X j)) (by simp [L])
  let b (j : ℤ) : L ⟶ (single C (.down ℤ) j).obj (X j) :=
    mkHomToSingle (K := L) (j := j) (𝟙 (X j)) (by simp [L])
  refine ⟨Q.obj L, fun j => Q.map (a j), fun j => Q.map (b j), ?_, ?_⟩
  · intro j
    rw [← Q.map_comp, ← Q.map_id]
    congr 1
    apply from_single_hom_ext
    simp [a, b]
    rw [Category.id_comp, Iso.hom_inv_id]
  · intro j k hjk
    rw [← Q.map_comp, ← Q.map_zero]
    congr 1
    apply from_single_hom_ext
    apply (isZero_single_obj_X (.down ℤ) k (X k) j hjk).eq_of_tgt

lemma fitsAll (X : ℤ × ℤ → C) : Fits X := by
  choose Y a b h g using fun j : ℤ => row (fun k => X (j,k))
  obtain ⟨M, i, r, hi, hr⟩ := row Y
  let F (j : ℤ) := single (K C) (.down ℤ) j ⋙ quotient (K C) (.down ℤ)
  refine ⟨M, fun p => (F p.1).map (a p.1 p.2) ≫ i p.1,
    fun p => r p.1 ≫ (F p.1).map (b p.1 p.2), ?_, ?_⟩
  · rintro ⟨j,k⟩
    dsimp only
    rw [Category.assoc, ← Category.assoc (i j), hi, Category.id_comp,
      ← Functor.map_comp, h, CategoryTheory.Functor.map_id]
    rfl
  · rintro ⟨j,k⟩ ⟨l,m⟩ hp
    dsimp only
    rw [Category.assoc, ← Category.assoc (i j)]
    by_cases e : j = l
    · subst l
      rw [hi, Category.id_comp, ← Functor.map_comp, g j k m (by grind), Functor.map_zero]
    · rw [hr j l e, zero_comp, comp_zero]

lemma finiteHom (B : C) (h : ∀ Z : C, Finite (B ⟶ Z)) (n : ℤ) (M : K C) :
    Finite (stalk n B ⟶ M) := by
  obtain ⟨L, rfl⟩ := quotient_obj_surjective M
  let S := (single C (.down ℤ) n).obj B
  have : Finite (B ⟶ L.X n) := h _
  have : Finite (S ⟶ L) := by
    refine Finite.of_injective (fun f : S ⟶ L =>
      (singleObjXSelf (.down ℤ) n B).inv ≫ f.f n) ?_
    intro f g e
    apply from_single_hom_ext
    exact (cancel_epi (singleObjXSelf (.down ℤ) n B).inv).mp e
  exact Finite.of_surjective (fun f : S ⟶ L => (quotient C (.down ℤ)).map f)
    (fun f => (quotient C (.down ℤ)).map_surjective f)

lemma nonzero (B : C) (h : 𝟙 B ≠ 0) (n : ℤ) : 𝟙 (stalk n B) ≠ 0 := by
  intro e
  let S := (single C (.down ℤ) n).obj B
  obtain ⟨H⟩ := (quotient_map_eq_zero_iff (𝟙 S)).mp (by rw [CategoryTheory.Functor.map_id]; exact e)
  have he := H.comm n
  have hz : 𝟙 (S.X n) = 0 := by
    simpa [S, dNext, prevD] using he
  let I := singleObjXSelf (.down ℤ) n B
  apply h
  calc
    _ = I.inv ≫ 𝟙 (S.X n) ≫ I.hom := by rw [Category.id_comp, Iso.inv_hom_id]
    _ = 0 := by rw [hz, zero_comp, comp_zero]

end OMA.Aux_mo_128461

open OMA.S_mo_128461 OMA.Aux_mo_128461 CategoryTheory CategoryTheory.Limits

theorem OMA.solution : type_of% @OMA.S_mo_128461.main := by
  classical
  intro C _ _ _
  refine ⟨fitsAll, ?_⟩
  intro D _ _ _ T _ B hB n
  let P := {p : ℤ × ℤ | ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)), f ≠ 0}
  have hf : P.Finite := by
    have witnesses : ∀ p : ℤ × ℤ, ∃ (A : C) (f : stalk n B ⟶ T.obj (cell p A)),
        p ∈ P → f ≠ 0 := by
      intro p
      by_cases hp : p ∈ P
      · obtain ⟨A, f, hn⟩ := hp
        exact ⟨A, f, fun _ => hn⟩
      · obtain ⟨Z, _⟩ := HasZeroObject.zero (C := C)
        exact ⟨Z, 0, fun h => (hp h).elim⟩
    choose X f hn using witnesses
    obtain ⟨M, i, r, hi, hr⟩ := fitsAll X
    have : Finite (stalk n B ⟶ T.obj M) := finiteHom B hB n _
    change Finite P
    refine Finite.of_injective (fun p : P => f p ≫ T.map (i p)) ?_
    intro p q e
    apply Subtype.ext
    by_contra hpq
    apply hn p p.property
    have w := congrArg (fun t : stalk n B ⟶ T.obj M => t ≫ T.map (r p)) e
    dsimp only at w
    rw [Category.assoc, Category.assoc, ← T.map_comp, ← T.map_comp,
      hi, hr _ _ (Ne.symm hpq), T.map_id, T.map_zero, Category.comp_id, comp_zero] at w
    exact w
  refine ⟨hf, ?_⟩
  intro hb A ha
  have : Finite P := hf
  have hm (j : ℤ) : (j, n - j) ∈ P := by
    obtain ⟨e⟩ := ha j
    refine ⟨A, e.inv, ?_⟩
    intro he
    apply nonzero B hb n
    rw [← e.inv_hom_id, he, zero_comp]
  have hfint : Finite ℤ := Finite.of_injective (fun j => (⟨(j, n - j), hm j⟩ : P))
    (fun _ _ h => congrArg (fun p : P => p.val.1) h)
  exact not_finite ℤ

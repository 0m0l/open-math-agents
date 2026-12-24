import OMAStatements.S_mo_155282
import Mathlib

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_155282.main := by
  refine ⟨?_, ?_⟩
  · -- Part 1: Strict monoid right action and bar construction
    intro C _ M act hunit hmul
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro p; exact hmul p.1 p.2.1 p.2.2
    · intro _; rfl
    · intro _; rfl
    · intro m; exact hunit m
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · intro _; rfl
    · -- Degree-n bijection between M × (Fin n → C) and composable n-chains in M ⋊ C
      intro n
      let chainObj : M × (Fin n → C) → (Fin (n + 1) → M) := fun ⟨m, c⟩ k =>
        Nat.rec m (fun j prev => if h : j < n then act prev (c ⟨j, h⟩) else prev) k.val
      have hchain_zero : ∀ m c, chainObj (m, c) 0 = m := fun _ _ => rfl
      have hchain_succ : ∀ m c (i : Fin n),
          act (chainObj (m, c) i.castSucc) (c i) = chainObj (m, c) i.succ := by
        intro m c i
        change act (chainObj (m, c) i.castSucc) (c i) =
          (if h : i.val < n then act (chainObj (m, c) i.castSucc) (c ⟨i.val, h⟩) else chainObj (m, c) i.castSucc)
        simp [i.isLt]
      refine ⟨{
        toFun := fun p => ⟨(chainObj p, p.2), fun i => hchain_succ p.1 p.2 i⟩
        invFun := fun ch => (ch.1.1 0, ch.1.2)
        left_inv := fun ⟨m, c⟩ => rfl
        right_inv := fun ⟨⟨f, c⟩, hf⟩ => by
          apply Subtype.ext
          refine Prod.ext ?_ rfl
          ext ⟨k, hk⟩
          induction k with
          | zero => rfl
          | succ j ih =>
            have hj : j < n := Nat.lt_of_succ_lt_succ hk
            have ihj := ih (Nat.lt_of_succ_lt hk)
            change (if h : j < n then act (chainObj (f 0, c) ⟨j, Nat.lt_of_succ_lt hk⟩) (c ⟨j, h⟩)
              else chainObj (f 0, c) ⟨j, Nat.lt_of_succ_lt hk⟩) = f ⟨j + 1, hk⟩
            change chainObj (f 0, c) ⟨j, Nat.lt_of_succ_lt hk⟩ = f ⟨j, Nat.lt_of_succ_lt hk⟩ at ihj
            rw [dif_pos hj, ihj]
            exact hf ⟨j, hj⟩
      }⟩
    · -- Universal property of the coequalizer M / ~
      intro Q f
      constructor
      · intro hf
        let g : Quot (Relation.EqvGen fun x y => ∃ c : C, act x c = y) → Q :=
          Quot.lift f fun x y hxy => by
            induction hxy with
            | rel a b h =>
              rcases h with ⟨c, rfl⟩
              exact (hf (a, c)).symm
            | refl _ => rfl
            | symm _ _ _ ih => exact ih.symm
            | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
        refine ⟨g, fun m => rfl, ?_⟩
        intro g' hg'
        funext q
        induction q using Quot.inductionOn with
        | _ m => exact (hg' m).trans rfl
      · rintro ⟨g, hg, _⟩ ⟨m, c⟩
        have hrel : Relation.EqvGen (fun x y => ∃ c' : C, act x c' = y) m (act m c) :=
          Relation.EqvGen.rel m (act m c) ⟨c, rfl⟩
        rw [← hg (act m c), ← hg m]
        exact congrArg g (Quot.sound hrel).symm
    · -- Equivalence between orbit relation and action-category morphism relation
      intro m₁ m₂
      constructor
      · intro h
        induction h with
        | rel x y hxy =>
          rcases hxy with ⟨c, hc⟩
          exact Relation.EqvGen.rel x y ⟨⟨c, hc⟩⟩
        | refl x => exact Relation.EqvGen.refl x
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
      · intro h
        induction h with
        | rel x y hxy =>
          rcases hxy with ⟨⟨c, hc⟩⟩
          exact Relation.EqvGen.rel x y ⟨c, hc⟩
        | refl x => exact Relation.EqvGen.refl x
        | symm _ _ _ ih => exact Relation.EqvGen.symm _ _ ih
        | trans _ _ _ _ _ ih1 ih2 => exact Relation.EqvGen.trans _ _ _ ih1 ih2
  · -- Part 2: Weak right monoidal category action and coherent bar simplicial identities
    intro M _ D _ _ act ρ α hρ_nat hα_nat htri hpent
    dsimp only
    let s : M × D ⥤ M := act
    let t : M × D ⥤ M := CategoryTheory.Prod.fst M D
    let d0 : (M × D) × D ⥤ M × D :=
      { obj := fun p => (act.obj (p.1.1, p.1.2), p.2)
        map := fun f => (act.map (f.1.1, f.1.2), f.2)
        map_id := fun p => Prod.ext (act.map_id p.1) rfl
        map_comp := fun f g => Prod.ext (act.map_comp f.1 g.1) rfl }
    let d1 : (M × D) × D ⥤ M × D :=
      { obj := fun p => (p.1.1, p.1.2 ⊗ p.2)
        map := fun f => (f.1.1, f.1.2 ⊗ₘ f.2)
        map_id := fun p => by ext <;> simp
        map_comp := fun f g => by ext <;> simp [tensorHom_comp_tensorHom] }
    let d2 : (M × D) × D ⥤ M × D :=
      { obj := fun p => p.1
        map := fun f => f.1
        map_id := fun _ => rfl
        map_comp := fun _ _ => rfl }
    let s0 : M ⥤ M × D :=
      { obj := fun X => (X, 𝟙_ D)
        map := fun f => (f, 𝟙 (𝟙_ D))
        map_id := fun _ => rfl
        map_comp := fun _ _ => by ext <;> simp }
    let ι_d : d0 ⋙ s ≅ d1 ⋙ s :=
      NatIso.ofComponents (fun p => α p.1.1 p.1.2 p.2) fun {p q} f =>
        hα_nat f.1.1 f.1.2 f.2
    let ι_s : s0 ⋙ s ≅ 𝟭 M :=
      NatIso.ofComponents (fun X => ρ X) fun {X Y} f =>
        hρ_nat f
    refine ⟨⟨ι_d, ι_s, ?_, htri⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩, ⟨Iso.refl _⟩⟩
    · -- Pentagon coherence
      intro X A B C
      have hp := hpent X A B C
      change act.map ((α X A B).hom, 𝟙 C) ≫ (α X (A ⊗ B) C).hom ≫
          act.map (𝟙 X, (α_ A B C).hom) ≫ (α X A (B ⊗ C)).inv =
          (α (act.obj (X, A)) B C).hom
      calc act.map ((α X A B).hom, 𝟙 C) ≫ (α X (A ⊗ B) C).hom ≫
            act.map (𝟙 X, (α_ A B C).hom) ≫ (α X A (B ⊗ C)).inv
          = (act.map ((α X A B).hom, 𝟙 C) ≫ (α X (A ⊗ B) C).hom ≫
              act.map (𝟙 X, (α_ A B C).hom)) ≫ (α X A (B ⊗ C)).inv := by
              simp only [Category.assoc]
        _ = ((α (act.obj (X, A)) B C).hom ≫ (α X A (B ⊗ C)).hom) ≫ (α X A (B ⊗ C)).inv := by
              rw [hp]
        _ = (α (act.obj (X, A)) B C).hom := by
              simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]

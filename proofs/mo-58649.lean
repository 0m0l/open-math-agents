import OMAStatements.S_mo_58649

open OMA.S_mo_58649
open FirstOrder

theorem OMA.solution : type_of% @OMA.S_mo_58649.main := by
  classical
  intro L M inst A B C hB hC
  let N := M × Prop
  let : L.Structure N :=
    { funMap := fun s v =>
        let y := FirstOrder.Language.Structure.funMap s (fun i => (v i).1)
        (y, (∃ i, (v i).2) ∧ y ∉ A)
      RelMap := fun s v => FirstOrder.Language.Structure.RelMap s (fun i => (v i).1) }
  let f : L.Embedding B N :=
    { toFun := fun x => (x.val, False)
      inj' := fun x y h => Subtype.ext (congrArg Prod.fst h)
      map_fun' := by
        intro n s v
        apply Prod.ext
        · rfl
        · apply propext
          change False ↔ (∃ _i : Fin n, False) ∧ _
          exact ⟨False.elim, fun ⟨⟨_, h⟩, _⟩ => h⟩
      map_rel' := by
        intros
        rfl }
  let g : L.Embedding C N :=
    { toFun := fun x => (x.val, x.val ∉ A)
      inj' := fun x y h => Subtype.ext (congrArg Prod.fst h)
      map_fun' := by
        intro n s v
        apply Prod.ext
        · rfl
        · apply propext
          change FirstOrder.Language.Structure.funMap s (fun i => (v i).val) ∉ A ↔
            (∃ i, (v i).val ∉ A) ∧
              FirstOrder.Language.Structure.funMap s (fun i => (v i).val) ∉ A
          refine ⟨fun h => ⟨?_, h⟩, And.right⟩
          by_contra hn
          push Not at hn
          exact h (A.fun_mem s (fun i => (v i).val) hn)
      map_rel' := by
        intros
        rfl }
  have hagree (x : A) : f (A.inclusion hB x) = g (A.inclusion hC x) := by
    change (x.val, False) = (x.val, x.val ∉ A)
    exact Prod.ext rfl (propext ⟨False.elim, fun h => h x.property⟩)
  refine ⟨N, inferInstance, f, g, hagree, ?_⟩
  ext z
  constructor
  · rintro ⟨⟨b, hb⟩, ⟨c, hc⟩⟩
    have hbc : (b.val, False) = (c.val, c.val ∉ A) := hb.trans hc.symm
    have he : b.val = c.val := congrArg Prod.fst hbc
    have htag : False = (c.val ∉ A) := congrArg Prod.snd hbc
    have ha : c.val ∈ A := by
      by_contra h
      exact Eq.mpr htag h
    refine ⟨⟨b.val, he.symm ▸ ha⟩, ?_⟩
    exact hb
  · rintro ⟨a, ha⟩
    exact ⟨⟨A.inclusion hB a, ha⟩, ⟨A.inclusion hC a, (hagree a).symm.trans ha⟩⟩

import OMAStatements.S_mo_363312

open OMA.S_mo_363312

private theorem push_id {p : ℕ} (t : Delta p) :
    push (OrderHom.id : OrdinalMap p p) t = t := by
  apply Subtype.ext
  funext j
  simp [push, eq_comm]

private theorem push_comp {p q r : ℕ} (f : OrdinalMap p q) (g : OrdinalMap q r)
    (t : Delta p) : push g (push f t) = push (g.comp f) t := by
  apply Subtype.ext
  funext k
  change (∑ j, if g j = k then ∑ i, if f i = j then t.val i else 0 else 0) =
    ∑ i, if g (f i) = k then t.val i else 0
  calc
    _ = ∑ j, ∑ i, if g j = k then (if f i = j then t.val i else 0) else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      split <;> simp_all
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (f i)]
      · simp
      · intro j _ hj
        simp [Ne.symm hj]
      · simp

private theorem push_continuous {p q : ℕ} (b : OrdinalMap p q) : Continuous (push b) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro j
  apply continuous_finsetSum
  intro i _
  split
  · exact (continuous_apply i).comp continuous_subtype_val
  · exact continuous_const

theorem OMA.solution : type_of% @OMA.S_mo_363312.main := by
  intro X
  let forward : FreeCarrier X → Fat X := fun ⟨_,q,b,x,t⟩ =>
    Quot.mk (FatRel X) ⟨q,x,push b.val t⟩
  let backward : FatCarrier X → FreeReal X := fun ⟨q,x,t⟩ =>
    Quot.mk (FreeRel X) ⟨q,q,⟨OrderHom.id, Function.surjective_id⟩,x,t⟩
  have hf : ∀ a b, FreeRel X a b → forward a = forward b := by
    intro a b h
    cases h with
    | simplex g b hb c hc a ha he x t =>
      change Quot.mk (FatRel X) ⟨_, X.face a ha x, push c t⟩ =
        Quot.mk (FatRel X) ⟨_, x, push b (push g t)⟩
      rw [push_comp g b, he, ← push_comp c a]
      exact Quot.sound (FatRel.face a ha x (push c t))
  have hb : ∀ a b, FatRel X a b → backward a = backward b := by
    intro a b h
    cases h with
    | face a ha x t =>
      exact Quot.sound (FreeRel.simplex a OrderHom.id Function.surjective_id
        OrderHom.id Function.surjective_id a ha (by ext; rfl) x t)
  refine ⟨{
    toFun := Quot.lift forward hf
    invFun := Quot.lift backward hb
    left_inv := ?_
    right_inv := ?_
    continuous_toFun := ?_
    continuous_invFun := ?_ }, fun _ _ _ _ _ _ => rfl⟩
  · intro z
    induction z using Quot.inductionOn with
    | _ v =>
      obtain ⟨p,q,⟨b,hs⟩,x,t⟩ := v
      change backward ⟨q,x,push b t⟩ = Quot.mk (FreeRel X) ⟨p,q,⟨b,hs⟩,x,t⟩
      symm
      have h := FreeRel.simplex (X := X) b OrderHom.id Function.surjective_id b hs
        OrderHom.id Function.injective_id (by ext; rfl) x t
      simpa only [X.ident] using Quot.sound h
  · intro z
    induction z using Quot.inductionOn with
    | _ v =>
      obtain ⟨q,x,t⟩ := v
      change Quot.mk (FatRel X) ⟨q,x,push (OrderHom.id : OrdinalMap q q) t⟩ = _
      rw [push_id]
  · apply continuous_quot_lift
    apply continuous_sigma
    intro p
    apply continuous_sigma
    intro q
    apply continuous_sigma
    intro b
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_fst.prodMk ((push_continuous b.val).comp continuous_snd)))
  · apply continuous_quot_lift
    apply continuous_sigma
    intro q
    change Continuous (fun w : X.X q × Delta q =>
      Quot.mk (FreeRel X) ⟨q,q,⟨OrderHom.id, Function.surjective_id⟩,w⟩)
    exact continuous_quot_mk.comp (continuous_sigmaMk.comp
      (continuous_sigmaMk.comp continuous_sigmaMk))

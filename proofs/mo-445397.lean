import OMAStatements.S_mo_445397

open OMA.S_mo_445397

theorem OMA.solution : type_of% @OMA.S_mo_445397.main := by
  refine ⟨?_, ?_, ?_, by decide, ?_, ?_, ?_, ?_⟩
  · intro I M X Y
    refine ⟨⟨fun f => f.app I.zero, fun f => ⟨fun n => M.comp f (Y.map (I.toZero n)), ?_⟩,
      ?_, ?_⟩⟩
    · intro m n a
      change M.Hom X (Y.obj I.zero) at f
      dsimp [constObj, ev0Obj]
      rw [M.id_comp, M.comp_assoc, ← Y.map_comp, I.toZero_unique (I.comp a (I.toZero n))]
    · rintro ⟨f, h⟩
      dsimp only
      congr
      funext n
      exact (h (I.toZero n)).symm.trans (M.id_comp (f n))
    · intro f
      change M.comp f (Y.map (I.toZero I.zero)) = f
      rw [← I.toZero_unique (I.id I.zero), Y.map_id]
      exact M.comp_id f
  · intro I M
    refine ⟨?_, rfl, fun _ _ => rfl, rfl, fun _ _ _ => rfl, fun _ => rfl⟩
    intros
    simp [constObj, levelwiseTensor, M.tensor_id]
  · exact fun I M => ⟨fun _ => ⟨fun h => h I.zero, fun h _ => h⟩,
      fun _ h => h I.zero, fun _ _ h k n => M.we_tensor (h n) (k n)⟩
  · let U := levelwiseUnit DeltaIndex F2MonoidalCat
    refine ⟨constHom DeltaIndex F2MonoidalCat ⟨true, Or.inl ⟨rfl, rfl⟩⟩,
      constHom DeltaIndex F2MonoidalCat ⟨false, Or.inr rfl⟩, ?_⟩
    intro h
    have he : true = false := congrArg (fun f : SimpHom U U => (f.app DeltaIndex.zero).val) h
    contradiction
  · intro F
    funext n
    unfold ordinalDayConv
    suffices ∀ k, ordinalDayConvAux ordinalDayUnit F k n = F n from this n
    intro k
    induction k <;> simp_all [ordinalDayConvAux, ordinalDayUnit]
  · intro F
    funext n
    have aux (k : Nat) (hk : k < n) : ordinalDayConvAux F ordinalDayUnit k n = false := by
      have z (i : Nat) (hi : 0 < i) : ordinalDayUnit i = false := by
        cases i <;> first | rfl | omega
      induction k with
      | zero => simp [ordinalDayConvAux, z n hk]
      | succ k ih => simp [ordinalDayConvAux, z _ (Nat.sub_pos_of_lt hk), ih (by omega)]
    cases n with
    | zero => simp [ordinalDayConv, ordinalDayConvAux, ordinalDayUnit]
    | succ n => simp [ordinalDayConv, ordinalDayConvAux, aux n (by omega), ordinalDayUnit]
  · exact fun h => Bool.noConfusion (show true = false from congrFun h 1)

import OMAStatements.S_mo_330153

open OMA.S_mo_330153

namespace OMA.P_mo_330153

theorem pt_ext {A : Type*} {o : Ops A} (p q : Point o) (h : p.val = q.val) : p = q := by
  cases p; cases q; cases h; rfl

theorem hat_zero {A : Type*} (o : Ops A) : hat o o.zero = ∅ :=
  Set.eq_empty_of_forall_notMem fun p => p.zero

theorem hat_neg {A : Type*} (o : Ops A) (a : A) : hat o (o.neg a) = (hat o a)ᶜ :=
  Set.ext fun p => p.neg a

theorem hat_join {A : Type*} (o : Ops A) (s : ℕ → A) :
    hat o (o.join s) = ⋃ n, hat o (s n) :=
  Set.ext fun p => (p.join s).trans (Set.mem_iUnion (x := p) (s := fun n => hat o (s n))).symm

theorem hat_meas {A : Type*} (o : Ops A) (a : A) : MeasurableSet (hat o a) :=
  MeasurableSpace.measurableSet_generateFrom ⟨a, rfl⟩

theorem meas_iff {A : Type*} (o : Ops A) (s : Set (Point o)) :
    MeasurableSet s ↔ ∃ a, hat o a = s := by
  constructor
  · intro hs
    induction s, hs using MeasurableSpace.generateFrom_induction with
    | hC t ht _ => exact ht
    | empty => exact ⟨o.zero, hat_zero o⟩
    | compl t _ ih =>
      obtain ⟨a, ha⟩ := ih
      exact ⟨o.neg a, by rw [hat_neg, ha]⟩
    | iUnion f _ ih =>
      refine ⟨o.join (fun n => (ih n).choose), ?_⟩
      rw [hat_join]
      exact Set.iUnion_congr fun n => (ih n).choose_spec
  · rintro ⟨a, rfl⟩
    exact hat_meas o a

end OMA.P_mo_330153

open OMA.P_mo_330153

theorem OMA.solution : type_of% @OMA.S_mo_330153.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro A o X _
    refine ⟨{ toFun := fun h => ⟨fun x =>
                { val := fun a => x ∈ h.val a
                  zero := by rw [h.zero]; exact id
                  neg := fun a => by rw [h.neg]; exact Iff.rfl
                  join := fun s => by rw [h.join]; exact Set.mem_iUnion }, ?_⟩
              invFun := fun f =>
                { val := fun a => f.1 ⁻¹' hat o a
                  meas := fun a => f.2 (hat_meas o a)
                  zero := by rw [hat_zero]; rfl
                  neg := fun a => by rw [hat_neg]; rfl
                  join := fun s => by rw [hat_join, Set.preimage_iUnion] }
              left_inv := ?_
              right_inv := ?_ }, ?_⟩
    · apply measurable_generateFrom
      rintro _ ⟨a, rfl⟩
      exact h.meas a
    · intro h
      cases h
      rfl
    · rintro ⟨f, hf⟩
      apply Subtype.ext
      funext x
      apply pt_ext
      rfl
    · intro h x a
      exact Iff.rfl
  · intro A o
    refine ⟨⟨?_, ?_⟩, meas_iff o⟩
    · intro p q h
      apply pt_ext
      funext a
      exact congrArg (fun φ : Point (eventsOps (Point o)) => φ.val ⟨hat o a, hat_meas o a⟩) h
    · intro φ
      refine ⟨{ val := fun a => φ.val ⟨hat o a, hat_meas o a⟩
                zero := ?_
                neg := ?_
                join := ?_ }, ?_⟩
      · have e : (⟨hat o o.zero, hat_meas o _⟩ : Events (Point o)) = (eventsOps _).zero :=
          Subtype.ext (hat_zero o)
        rw [e]; exact φ.zero
      · intro a
        have e : (⟨hat o (o.neg a), hat_meas o _⟩ : Events (Point o)) =
            (eventsOps _).neg ⟨hat o a, hat_meas o a⟩ := Subtype.ext (hat_neg o a)
        rw [e]; exact φ.neg _
      · intro s
        have e : (⟨hat o (o.join s), hat_meas o _⟩ : Events (Point o)) =
            (eventsOps _).join (fun n => ⟨hat o (s n), hat_meas o (s n)⟩) :=
          Subtype.ext (hat_join o s)
        rw [e]; exact φ.join _
      · apply pt_ext
        funext t
        obtain ⟨t, ht⟩ := t
        obtain ⟨a, rfl⟩ := (meas_iff o t).1 ht
        rfl
  · intro X _
    refine ⟨?_, ?_⟩
    · intro s t h
      apply Subtype.ext
      ext x
      exact Set.ext_iff.1 h (evalPt x)
    · constructor
      · intro hb
        have hm : Measurable (evalPt (X := X)) := by
          apply measurable_generateFrom
          rintro _ ⟨s, rfl⟩
          exact s.2
        let e0 := Equiv.ofBijective _ hb
        refine ⟨{ toEquiv := e0, measurable_toFun := hm, measurable_invFun := ?_ }, fun x => rfl⟩
        intro s hs
        have : e0.symm ⁻¹' s = hat (eventsOps X) ⟨s, hs⟩ := by
          ext p
          obtain ⟨x, rfl⟩ := hb.2 p
          change e0.symm (e0 x) ∈ s ↔ x ∈ s
          rw [Equiv.symm_apply_apply]
        rw [this]
        exact MeasurableSpace.measurableSet_generateFrom ⟨_, rfl⟩
      · rintro ⟨e, he⟩
        have : evalPt (X := X) = e := funext fun x => (he x).symm
        unfold Sober
        rw [this]
        exact e.bijective

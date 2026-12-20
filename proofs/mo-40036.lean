import OMAStatements.S_mo_40036

namespace OMA.S_mo_40036

private def quotLift2 {α β γ : Type} {r : α → α → Prop} {s : β → β → Prop}
    (f : α → β → γ)
    (hr : ∀ a₁ a₂ b, r a₁ a₂ → f a₁ b = f a₂ b)
    (hs : ∀ a b₁ b₂, s b₁ b₂ → f a b₁ = f a b₂) :
    Quot r → Quot s → γ :=
  fun x y =>
    Quot.liftOn x (fun a => Quot.liftOn y (fun b => f a b) (fun b₁ b₂ hb => hs a b₁ b₂ hb))
      (fun a₁ a₂ ha => Quot.inductionOn y (fun b => hr a₁ a₂ b ha))

-- ============================================================
-- Part 0: Abelian Group & DG-Module Basic Helpers
-- ============================================================

private lemma ab_add_zero {G : Type} (A : AbGroup G) (x : G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg {G : Type} (A : AbGroup G) (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_unique {G : Type} (A : AbGroup G) {x y : G} (h : A.add y x = A.zero) :
    y = A.neg x := by
  have h1 : A.add (A.add y x) (A.neg x) = A.add A.zero (A.neg x) := by rw [h]
  rw [A.add_assoc, ab_add_right_neg, ab_add_zero, A.zero_add] at h1
  exact h1

private lemma ab_neg_zero {G : Type} (A : AbGroup G) : A.neg A.zero = A.zero :=
  (ab_neg_unique A (A.zero_add A.zero)).symm

private lemma ab_neg_neg {G : Type} (A : AbGroup G) (x : G) : A.neg (A.neg x) = x :=
  (ab_neg_unique A (ab_add_right_neg A x)).symm

private lemma ab_neg_add {G : Type} (A : AbGroup G) (x y : G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  refine (ab_neg_unique A ?_).symm
  rw [A.add_assoc, ← A.add_assoc (A.neg y) x y, A.add_comm (A.neg y) x,
      A.add_assoc x (A.neg y) y, A.add_left_neg, ab_add_zero, A.add_left_neg]

private lemma ab_map_neg {G H : Type} (AG : AbGroup G) (AH : AbGroup H) (f : G → H)
    (h0 : f AG.zero = AH.zero) (hadd : ∀ x y, f (AG.add x y) = AH.add (f x) (f y))
    (x : G) : f (AG.neg x) = AH.neg (f x) := by
  refine ab_neg_unique AH ?_
  rw [← hadd, AG.add_left_neg, h0]

private lemma ab_add_left_comm {G : Type} (A : AbGroup G) (x y z : G) :
    A.add x (A.add y z) = A.add y (A.add x z) := by
  rw [← A.add_assoc, A.add_comm x y, A.add_assoc]

private lemma rmod_act_zero_left {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) (a : R) :
    MF.act MF.zero a = MF.zero := by
  have h := MF.act_add_left MF.zero MF.zero a
  rw [MF.zero_add] at h
  have h1 : MF.add (MF.neg (MF.act MF.zero a)) (MF.act MF.zero a) =
      MF.add (MF.neg (MF.act MF.zero a)) (MF.add (MF.act MF.zero a) (MF.act MF.zero a)) := by
    rw [← h]
  rw [MF.add_left_neg, ← MF.add_assoc, MF.add_left_neg, MF.zero_add] at h1
  exact h1.symm

private lemma rmod_act_neg_left {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F)
    (x : F) (a : R) : MF.act (MF.neg x) a = MF.neg (MF.act x a) :=
  ab_map_neg MF.toAbGroup MF.toAbGroup (fun u => MF.act u a)
    (rmod_act_zero_left MF a) (fun u v => MF.act_add_left u v a) x

private lemma lmod_act_zero_left {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M) (m : M) :
    MM.act A.zero m = MM.zero := by
  have h := MM.act_add_left A.zero A.zero m
  rw [A.zero_add] at h
  have h1 : MM.add (MM.neg (MM.act A.zero m)) (MM.act A.zero m) =
      MM.add (MM.neg (MM.act A.zero m)) (MM.add (MM.act A.zero m) (MM.act A.zero m)) := by
    rw [← h]
  rw [MM.add_left_neg, ← MM.add_assoc, MM.add_left_neg, MM.zero_add] at h1
  exact h1.symm

private lemma lmod_act_zero_right {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M) (a : R) :
    MM.act a MM.zero = MM.zero := by
  have h := MM.act_add_right a MM.zero MM.zero
  rw [MM.zero_add] at h
  have h1 : MM.add (MM.neg (MM.act a MM.zero)) (MM.act a MM.zero) =
      MM.add (MM.neg (MM.act a MM.zero)) (MM.add (MM.act a MM.zero) (MM.act a MM.zero)) := by
    rw [← h]
  rw [MM.add_left_neg, ← MM.add_assoc, MM.add_left_neg, MM.zero_add] at h1
  exact h1.symm

-- ============================================================
-- Part 1: Tensor Product Quotient Infrastructure
-- ============================================================

private def tensorAbGroup {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) : AbGroup (Quot (TensorRel MF MM)) where
  zero := Quot.mk (TensorRel MF MM) []
  add := quotLift2 (fun L₁ L₂ => Quot.mk (TensorRel MF MM) (L₁ ++ L₂))
    (fun _ _ L₂ h => Quot.sound (TensorRel.cong_append h (TensorRel.refl L₂)))
    (fun L₁ _ _ h => Quot.sound (TensorRel.cong_append (TensorRel.refl L₁) h))
  neg := Quot.lift (fun L => Quot.mk (TensorRel MF MM) (L.map (fun p => (MF.neg p.1, p.2))))
    (fun _ _ h => by
      have hrel : ∀ {L₁ L₂}, TensorRel MF MM L₁ L₂ →
          TensorRel MF MM (L₁.map (fun p => (MF.neg p.1, p.2)))
                          (L₂.map (fun p => (MF.neg p.1, p.2))) := by
        intro L₁ L₂ h'
        induction h' with
        | refl L => exact TensorRel.refl _
        | symm _ ih => exact TensorRel.symm ih
        | trans _ _ ih₁ ih₂ => exact TensorRel.trans ih₁ ih₂
        | cong_append _ _ ih₁ ih₂ =>
            simp only [List.map_append]
            exact TensorRel.cong_append ih₁ ih₂
        | comm L₁ L₂ =>
            simp only [List.map_append]
            exact TensorRel.comm _ _
        | zero_left m =>
            simp only [List.map_cons, List.map_nil, ab_neg_zero MF.toAbGroup]
            exact TensorRel.zero_left m
        | zero_right x =>
            simp only [List.map_cons, List.map_nil]
            exact TensorRel.zero_right (MF.neg x)
        | add_left x₁ x₂ m =>
            simp only [List.map_cons, List.map_nil, ab_neg_add MF.toAbGroup]
            exact TensorRel.add_left (MF.neg x₁) (MF.neg x₂) m
        | add_right x m₁ m₂ =>
            simp only [List.map_cons, List.map_nil]
            exact TensorRel.add_right (MF.neg x) m₁ m₂
        | bal x a m =>
            simp only [List.map_cons, List.map_nil]
            rw [← rmod_act_neg_left]
            exact TensorRel.bal (MF.neg x) a m
      exact Quot.sound (hrel h))
  add_assoc := fun x y z =>
    Quot.inductionOn x (fun L₁ => Quot.inductionOn y (fun L₂ => Quot.inductionOn z (fun L₃ =>
      congrArg (Quot.mk (TensorRel MF MM)) (List.append_assoc L₁ L₂ L₃))))
  add_comm := fun x y =>
    Quot.inductionOn x (fun L₁ => Quot.inductionOn y (fun L₂ => Quot.sound (TensorRel.comm L₁ L₂)))
  zero_add := fun x => Quot.inductionOn x (fun _ => rfl)
  add_left_neg := fun x => Quot.inductionOn x (fun L => by
    induction L with
    | nil => rfl
    | cons p rest ih =>
        have hstep : TensorRel MF MM
            ((MF.neg p.1, p.2) :: rest.map (fun q => (MF.neg q.1, q.2)) ++ (p :: rest))
            ([(MF.neg p.1, p.2), p] ++ (rest.map (fun q => (MF.neg q.1, q.2)) ++ rest)) := by
          have h1 : (MF.neg p.1, p.2) :: rest.map (fun q => (MF.neg q.1, q.2)) ++ (p :: rest) =
              [(MF.neg p.1, p.2)] ++ (rest.map (fun q => (MF.neg q.1, q.2)) ++ ([p] ++ rest)) := by
            simp
          rw [h1]
          have ha := TensorRel.comm (MF := MF) (MM := MM) (rest.map (fun q => (MF.neg q.1, q.2))) [p]
          have hb := TensorRel.cong_append ha (TensorRel.refl rest)
          have hc := TensorRel.cong_append (TensorRel.refl [(MF.neg p.1, p.2)])
            (by simpa [List.append_assoc] using hb)
          simpa [List.append_assoc] using hc
        have hpair : TensorRel MF MM [(MF.neg p.1, p.2), p] [] := by
          have ha := TensorRel.symm (TensorRel.add_left (MF := MF) (MM := MM) (MF.neg p.1) p.1 p.2)
          rw [MF.add_left_neg] at ha
          exact TensorRel.trans ha (TensorRel.zero_left p.2)
        have htr : TensorRel MF MM
            ([(MF.neg p.1, p.2), p] ++ (rest.map (fun q => (MF.neg q.1, q.2)) ++ rest))
            ([] ++ (rest.map (fun q => (MF.neg q.1, q.2)) ++ rest)) :=
          TensorRel.cong_append hpair (TensorRel.refl (rest.map (fun q => (MF.neg q.1, q.2)) ++ rest))
        have hq : Quot.mk (TensorRel MF MM)
            ((MF.neg p.1, p.2) :: rest.map (fun q => (MF.neg q.1, q.2)) ++ (p :: rest)) =
            Quot.mk (TensorRel MF MM) (rest.map (fun q => (MF.neg q.1, q.2)) ++ rest) :=
          Quot.sound (TensorRel.trans hstep htr)
        exact hq.trans ih)

private def tensorLiftRaw {F M Z : Type} (AZ : AbGroup Z) (β : F → M → Z)
    (L : List (F × M)) : Z :=
  L.foldr (fun p acc => AZ.add (β p.1 p.2) acc) AZ.zero

private lemma tensorLiftRaw_append {F M Z : Type} (AZ : AbGroup Z) (β : F → M → Z)
    (L₁ L₂ : List (F × M)) :
    tensorLiftRaw AZ β (L₁ ++ L₂) = AZ.add (tensorLiftRaw AZ β L₁) (tensorLiftRaw AZ β L₂) := by
  induction L₁ with
  | nil => simp [tensorLiftRaw, AZ.zero_add]
  | cons p rest ih =>
      simp only [List.cons_append, tensorLiftRaw, List.foldr_cons] at ih ⊢
      rw [ih, AZ.add_assoc]

private lemma tensorLiftRaw_rel {R F M Z : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (AZ : AbGroup Z) (β : F → M → Z)
    (hzl : ∀ m, β MF.zero m = AZ.zero)
    (hzr : ∀ x, β x MM.zero = AZ.zero)
    (hal : ∀ x₁ x₂ m, β (MF.add x₁ x₂) m = AZ.add (β x₁ m) (β x₂ m))
    (har : ∀ x m₁ m₂, β x (MM.add m₁ m₂) = AZ.add (β x m₁) (β x m₂))
    (hbal : ∀ x a m, β (MF.act x a) m = β x (MM.act a m))
    {L₁ L₂ : List (F × M)} (h : TensorRel MF MM L₁ L₂) :
    tensorLiftRaw AZ β L₁ = tensorLiftRaw AZ β L₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | cong_append _ _ ih₁ ih₂ =>
      rw [tensorLiftRaw_append, tensorLiftRaw_append, ih₁, ih₂]
  | comm L₁ L₂ =>
      rw [tensorLiftRaw_append, tensorLiftRaw_append, AZ.add_comm]
  | zero_left m =>
      simp [tensorLiftRaw, hzl, AZ.zero_add]
  | zero_right x =>
      simp [tensorLiftRaw, hzr, AZ.zero_add]
  | add_left x₁ x₂ m =>
      simp [tensorLiftRaw, hal, ab_add_zero, AZ.add_assoc]
  | add_right x m₁ m₂ =>
      simp [tensorLiftRaw, har, ab_add_zero, AZ.add_assoc]
  | bal x a m =>
      simp [tensorLiftRaw, hbal]

private lemma tensorLiftRaw_eq_of_quot {R F M Z : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (AZ : AbGroup Z) (β : F → M → Z)
    (hzl : ∀ m, β MF.zero m = AZ.zero)
    (hzr : ∀ x, β x MM.zero = AZ.zero)
    (hal : ∀ x₁ x₂ m, β (MF.add x₁ x₂) m = AZ.add (β x₁ m) (β x₂ m))
    (har : ∀ x m₁ m₂, β x (MM.add m₁ m₂) = AZ.add (β x m₁) (β x m₂))
    (hbal : ∀ x a m, β (MF.act x a) m = β x (MM.act a m))
    {L₁ L₂ : List (F × M)}
    (hq : Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂) :
    tensorLiftRaw AZ β L₁ = tensorLiftRaw AZ β L₂ :=
  congrArg (Quot.lift (tensorLiftRaw AZ β)
    (fun _ _ h => tensorLiftRaw_rel MF MM AZ β hzl hzr hal har hbal h)) hq

private lemma tensor_neg_list_rel {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ : List (F × M)}
    (hq : Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂) :
    Quot.mk (TensorRel MF MM) (L₁.map (fun p => (MF.neg p.1, p.2))) =
    Quot.mk (TensorRel MF MM) (L₂.map (fun p => (MF.neg p.1, p.2))) :=
  congrArg (tensorAbGroup MF MM).neg hq

private lemma tensor_neg_invol {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (L : List (F × M)) :
    (L.map (fun p => (MF.neg p.1, p.2))).map (fun p => (MF.neg p.1, p.2)) = L := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, ab_neg_neg MF.toAbGroup]
      exact congrArg (List.cons p) ih

private lemma tensor_neg_rawTensorD {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L : List (F × M)) :
    rawTensorD MF MM (L.map (fun p => (MF.neg p.1, p.2))) =
    (rawTensorD MF MM L).map (fun p => (MF.neg p.1, p.2)) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, rawTensorD, List.flatMap_cons, List.map_append, List.map_nil]
      rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
          ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add]
      exact congrArg (fun t => [(MF.neg (MF.d p.1), p.2), (MF.neg (MF.eps p.1), MM.d p.2)] ++ t) ih

private lemma rawTensorD_quot {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ : List (F × M)}
    (hq : Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂) :
    Quot.mk (TensorRel MF MM) (rawTensorD MF MM L₁) =
    Quot.mk (TensorRel MF MM) (rawTensorD MF MM L₂) := by
  have hβ := tensorLiftRaw_eq_of_quot MF MM (tensorAbGroup MF MM)
    (fun x m => Quot.mk (TensorRel MF MM) [(MF.d x, m), (MF.eps x, MM.d m)])
    (fun m => by
      rw [MF.d_zero, MF.eps_zero]
      exact Quot.sound (TensorRel.cong_append
        (TensorRel.zero_left (MF := MF) (MM := MM) m)
        (TensorRel.zero_left (MF := MF) (MM := MM) (MM.d m))))
    (fun x => by
      rw [MM.d_zero]
      exact Quot.sound (TensorRel.cong_append
        (TensorRel.zero_right (MF := MF) (MM := MM) (MF.d x))
        (TensorRel.zero_right (MF := MF) (MM := MM) (MF.eps x))))
    (fun x₁ x₂ m => by
      rw [MF.d_add, MF.eps_add]
      have h1 := TensorRel.cong_append
        (TensorRel.add_left (MF := MF) (MM := MM) (MF.d x₁) (MF.d x₂) m)
        (TensorRel.add_left (MF := MF) (MM := MM) (MF.eps x₁) (MF.eps x₂) (MM.d m))
      have h2 : TensorRel MF MM
          ([(MF.d x₁, m), (MF.d x₂, m)] ++ [(MF.eps x₁, MM.d m), (MF.eps x₂, MM.d m)])
          ([(MF.d x₁, m), (MF.eps x₁, MM.d m)] ++ [(MF.d x₂, m), (MF.eps x₂, MM.d m)]) := by
        have ha := TensorRel.comm (MF := MF) (MM := MM) [(MF.d x₂, m)] [(MF.eps x₁, MM.d m)]
        have hb := TensorRel.cong_append ha (TensorRel.refl [(MF.eps x₂, MM.d m)])
        have hc := TensorRel.cong_append (TensorRel.refl [(MF.d x₁, m)]) hb
        simpa [List.append_assoc] using hc
      exact Quot.sound (TensorRel.trans h1 h2))
    (fun x m₁ m₂ => by
      rw [MM.d_add]
      have h1 := TensorRel.cong_append
        (TensorRel.add_right (MF := MF) (MM := MM) (MF.d x) m₁ m₂)
        (TensorRel.add_right (MF := MF) (MM := MM) (MF.eps x) (MM.d m₁) (MM.d m₂))
      have h2 : TensorRel MF MM
          ([(MF.d x, m₁), (MF.d x, m₂)] ++ [(MF.eps x, MM.d m₁), (MF.eps x, MM.d m₂)])
          ([(MF.d x, m₁), (MF.eps x, MM.d m₁)] ++ [(MF.d x, m₂), (MF.eps x, MM.d m₂)]) := by
        have ha := TensorRel.comm (MF := MF) (MM := MM) [(MF.d x, m₂)] [(MF.eps x, MM.d m₁)]
        have hb := TensorRel.cong_append ha (TensorRel.refl [(MF.eps x, MM.d m₂)])
        have hc := TensorRel.cong_append (TensorRel.refl [(MF.d x, m₁)]) hb
        simpa [List.append_assoc] using hc
      exact Quot.sound (TensorRel.trans h1 h2))
    (fun x a m => by
      rw [MF.d_act, MF.eps_act, MM.d_act]
      have h1 := TensorRel.cong_append
        (TensorRel.add_left (MF := MF) (MM := MM) (MF.act (MF.d x) a) (MF.act (MF.eps x) (A.d a)) m)
        (TensorRel.bal (MF := MF) (MM := MM) (MF.eps x) (A.eps a) (MM.d m))
      have h2 := TensorRel.cong_append
        (TensorRel.cong_append
          (TensorRel.bal (MF := MF) (MM := MM) (MF.d x) a m)
          (TensorRel.bal (MF := MF) (MM := MM) (MF.eps x) (A.d a) m))
        (TensorRel.refl [(MF.eps x, MM.act (A.eps a) (MM.d m))])
      have h3 : TensorRel MF MM
          ([(MF.d x, MM.act a m), (MF.eps x, MM.act (A.d a) m)] ++ [(MF.eps x, MM.act (A.eps a) (MM.d m))])
          [(MF.d x, MM.act a m), (MF.eps x, MM.add (MM.act (A.d a) m) (MM.act (A.eps a) (MM.d m)))] := by
        have hr := TensorRel.symm (TensorRel.add_right (MF := MF) (MM := MM)
          (MF.eps x) (MM.act (A.d a) m) (MM.act (A.eps a) (MM.d m)))
        have hc := TensorRel.cong_append (TensorRel.refl [(MF.d x, MM.act a m)]) hr
        simpa [List.append_assoc] using hc
      exact Quot.sound (TensorRel.trans h1 (TensorRel.trans h2 h3)))
    hq
  have heval : ∀ L : List (F × M),
      tensorLiftRaw (tensorAbGroup MF MM)
        (fun x m => Quot.mk (TensorRel MF MM) [(MF.d x, m), (MF.eps x, MM.d m)]) L =
      Quot.mk (TensorRel MF MM) (rawTensorD MF MM L) := by
    intro L
    induction L with
    | nil => rfl
    | cons p rest ih =>
        simp only [tensorLiftRaw, List.foldr_cons, rawTensorD, List.flatMap_cons] at ih ⊢
        rw [ih]
        rfl
  rw [← heval L₁, ← heval L₂]
  exact hβ

private lemma tensor_map_left_quot {R F G M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MG : RightDGMod A G) (MM : LeftDGMod A M)
    (φ : F → G)
    (h0 : φ MF.zero = MG.zero)
    (hadd : ∀ x y, φ (MF.add x y) = MG.add (φ x) (φ y))
    (hact : ∀ x a, φ (MF.act x a) = MG.act (φ x) a)
    {L₁ L₂ : List (F × M)}
    (hq : Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂) :
    Quot.mk (TensorRel MG MM) (L₁.map (fun p => (φ p.1, p.2))) =
    Quot.mk (TensorRel MG MM) (L₂.map (fun p => (φ p.1, p.2))) := by
  have hβ := tensorLiftRaw_eq_of_quot MF MM (tensorAbGroup MG MM)
    (fun x m => Quot.mk (TensorRel MG MM) [(φ x, m)])
    (fun m => by rw [h0]; exact Quot.sound (TensorRel.zero_left m))
    (fun x => Quot.sound (TensorRel.zero_right (φ x)))
    (fun x₁ x₂ m => by rw [hadd]; exact Quot.sound (TensorRel.add_left (φ x₁) (φ x₂) m))
    (fun x m₁ m₂ => Quot.sound (TensorRel.add_right (φ x) m₁ m₂))
    (fun x a m => by rw [hact]; exact Quot.sound (TensorRel.bal (φ x) a m))
    hq
  have heval : ∀ L : List (F × M),
      tensorLiftRaw (tensorAbGroup MG MM) (fun x m => Quot.mk (TensorRel MG MM) [(φ x, m)]) L =
      Quot.mk (TensorRel MG MM) (L.map (fun p => (φ p.1, p.2))) := by
    intro L
    induction L with
    | nil => rfl
    | cons p rest ih =>
        simp only [tensorLiftRaw, List.foldr_cons, List.map_cons] at ih ⊢
        rw [ih]
        rfl
  rw [← heval L₁, ← heval L₂]
  exact hβ

private lemma rawTensorD_map_hom {R F G M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MG : RightDGMod A G) (MM : LeftDGMod A M)
    (f : DGModHom MF MG) (L : List (F × M)) :
    rawTensorD MG MM (L.map (fun p => (f.toFun p.1, p.2))) =
    (rawTensorD MF MM L).map (fun p => (f.toFun p.1, p.2)) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [List.map_cons, rawTensorD, List.flatMap_cons, List.map_append, List.map_nil,
                 f.map_d, f.map_eps] at ih ⊢
      exact congrArg (fun t => [(MG.d (f.toFun p.1), p.2), (MG.eps (f.toFun p.1), MM.d p.2)] ++ t) ih

private lemma tensor_add_eq {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L₁ L₂ : List (F × M)) :
    (tensorAbGroup MF MM).add (Quot.mk (TensorRel MF MM) L₁) (Quot.mk (TensorRel MF MM) L₂) =
    Quot.mk (TensorRel MF MM) (L₁ ++ L₂) := rfl

-- ============================================================
-- Part 2: Free Right DG-Module A is h-flat
-- ============================================================

private theorem isHFlat_free {R : Type} (A : DGAlgebra R) : IsHFlat (freeRightDGMod A) := by
  intro M MM hacyc L hL
  let mu : List (R × M) → M := tensorLiftRaw MM.toAbGroup MM.act
  have hmu_quot : ∀ {L₁ L₂},
      Quot.mk (TensorRel (freeRightDGMod A) MM) L₁ = Quot.mk (TensorRel (freeRightDGMod A) MM) L₂ →
      mu L₁ = mu L₂ := fun hq =>
    tensorLiftRaw_eq_of_quot (freeRightDGMod A) MM MM.toAbGroup MM.act
      (lmod_act_zero_left MM) (lmod_act_zero_right MM)
      MM.act_add_left MM.act_add_right MM.act_mul hq
  have hmu_d : ∀ L' : List (R × M), mu (rawTensorD (freeRightDGMod A) MM L') = MM.d (mu L') := by
    intro L'
    induction L' with
    | nil => exact MM.d_zero.symm
    | cons p rest ih =>
        simp only [rawTensorD, List.flatMap_cons, mu, tensorLiftRaw, List.foldr_cons,
                   List.cons_append, List.nil_append, freeRightDGMod]
        rw [MM.d_add, MM.d_act, MM.add_assoc]
        exact congrArg (MM.add (MM.act (A.d p.1) p.2))
          (congrArg (MM.add (MM.act (A.eps p.1) (MM.d p.2))) ih)
  have hmu_inv : ∀ L' : List (R × M),
      Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, mu L')] =
      Quot.mk (TensorRel (freeRightDGMod A) MM) L' := by
    intro L'
    induction L' with
    | nil => exact Quot.sound (TensorRel.zero_right A.one)
    | cons p rest ih =>
        have h1 : Quot.mk (TensorRel (freeRightDGMod A) MM)
            [(A.one, MM.add (MM.act p.1 p.2) (mu rest))] =
            Quot.mk (TensorRel (freeRightDGMod A) MM)
              ([(A.one, MM.act p.1 p.2)] ++ [(A.one, mu rest)]) :=
          Quot.sound (TensorRel.add_right A.one (MM.act p.1 p.2) (mu rest))
        have h2 : Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, MM.act p.1 p.2)] =
            Quot.mk (TensorRel (freeRightDGMod A) MM) [p] := by
          have hb := TensorRel.symm (TensorRel.bal (MF := freeRightDGMod A) (MM := MM) A.one p.1 p.2)
          have hmul : (freeRightDGMod A).act A.one p.1 = p.1 := A.one_mul p.1
          rw [hmul] at hb
          exact Quot.sound hb
        calc Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, mu (p :: rest))]
            = Quot.mk (TensorRel (freeRightDGMod A) MM)
                ([(A.one, MM.act p.1 p.2)] ++ [(A.one, mu rest)]) := h1
          _ = (tensorAbGroup (freeRightDGMod A) MM).add
                (Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, MM.act p.1 p.2)])
                (Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, mu rest)]) := rfl
          _ = (tensorAbGroup (freeRightDGMod A) MM).add
                (Quot.mk (TensorRel (freeRightDGMod A) MM) [p])
                (Quot.mk (TensorRel (freeRightDGMod A) MM) rest) := by rw [h2, ih]
          _ = Quot.mk (TensorRel (freeRightDGMod A) MM) (p :: rest) := rfl
  have hd0 : MM.d (mu L) = MM.zero := by
    rw [← hmu_d L, hmu_quot hL]
    rfl
  rcases hacyc (mu L) hd0 with ⟨y, hy⟩
  refine ⟨[(A.one, y)], ?_⟩
  have hstep : rawTensorD (freeRightDGMod A) MM [(A.one, y)] =
      [(A.zero, y), (A.one, mu L)] := by
    simp [rawTensorD, freeRightDGMod, A.d_one, A.eps_one, hy]
  rw [hstep]
  have hz : Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.zero, y), (A.one, mu L)] =
      Quot.mk (TensorRel (freeRightDGMod A) MM) [(A.one, mu L)] :=
    Quot.sound (TensorRel.cong_append
      (TensorRel.zero_left (MF := freeRightDGMod A) (MM := MM) y)
      (TensorRel.refl [(A.one, mu L)]))
  exact hz.trans (hmu_inv L)

-- ============================================================
-- Part 3: Closure Under Shift F[1]
-- ============================================================

private def mkShift {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) : RightDGMod A F where
  zero := MF.zero
  add := MF.add
  neg := MF.neg
  add_assoc := MF.add_assoc
  add_comm := MF.add_comm
  zero_add := MF.zero_add
  add_left_neg := MF.add_left_neg
  d := fun x => MF.neg (MF.d x)
  d_zero := by rw [MF.d_zero, ab_neg_zero MF.toAbGroup]
  d_add := fun x y => by rw [MF.d_add, ab_neg_add MF.toAbGroup]
  d_comp := fun x => by
    rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
        ab_neg_neg MF.toAbGroup, MF.d_comp]
  act := MF.act
  eps := fun x => MF.neg (MF.eps x)
  act_one := MF.act_one
  act_mul := MF.act_mul
  act_add_left := MF.act_add_left
  act_add_right := MF.act_add_right
  eps_zero := by rw [MF.eps_zero, ab_neg_zero MF.toAbGroup]
  eps_add := fun x y => by rw [MF.eps_add, ab_neg_add MF.toAbGroup]
  eps_act := fun x a => by rw [MF.eps_act, rmod_act_neg_left]
  eps_invol := fun x => by
    rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add,
        ab_neg_neg MF.toAbGroup, MF.eps_invol]
  d_eps := fun x => by
    rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
        ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add,
        ab_neg_neg MF.toAbGroup, ab_neg_neg MF.toAbGroup, MF.d_eps]
  d_act := fun x a => by
    rw [MF.d_act, rmod_act_neg_left, rmod_act_neg_left, ab_neg_add MF.toAbGroup]

private lemma shift_tensor_rel_iff {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ : List (F × M)} :
    Quot.mk (TensorRel (mkShift MF) MM) L₁ = Quot.mk (TensorRel (mkShift MF) MM) L₂ ↔
    Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂ := by
  constructor
  · intro h
    have h1 := tensor_map_left_quot (mkShift MF) MF MM id rfl (fun _ _ => rfl) (fun _ _ => rfl) h
    simpa using h1
  · intro h
    have h1 := tensor_map_left_quot MF (mkShift MF) MM id rfl (fun _ _ => rfl) (fun _ _ => rfl) h
    simpa using h1

private lemma rawTensorD_shift {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L : List (F × M)) :
    rawTensorD (mkShift MF) MM L = (rawTensorD MF MM L).map (fun p => (MF.neg p.1, p.2)) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [rawTensorD, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil, mkShift]
      exact congrArg (fun t => [(MF.neg (MF.d p.1), p.2), (MF.neg (MF.eps p.1), MM.d p.2)] ++ t) ih

private theorem isHFlat_shift {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F)
    (hF : IsHFlat MF) : IsHFlat (mkShift MF) := by
  intro M MM hacyc L hL
  rw [shift_tensor_rel_iff, rawTensorD_shift] at hL
  have hL' : Quot.mk (TensorRel MF MM) (rawTensorD MF MM L) = Quot.mk (TensorRel MF MM) [] := by
    have hneg := tensor_neg_list_rel MF MM hL
    rw [tensor_neg_invol] at hneg
    exact hneg
  rcases hF M MM hacyc L hL' with ⟨K, hK⟩
  refine ⟨K.map (fun p => (MF.neg p.1, p.2)), ?_⟩
  rw [shift_tensor_rel_iff, rawTensorD_shift, tensor_neg_rawTensorD, tensor_neg_invol]
  exact hK

-- ============================================================
-- Part 4: Closure Under Mapping Cone Cone(f)
-- ============================================================

private def mkCone {R F G : Type} {A : DGAlgebra R}
    {MF : RightDGMod A F} {MG : RightDGMod A G} (f : DGModHom MF MG) :
    RightDGMod A (F × G) where
  zero := (MF.zero, MG.zero)
  add := fun p q => (MF.add p.1 q.1, MG.add p.2 q.2)
  neg := fun p => (MF.neg p.1, MG.neg p.2)
  add_assoc := fun p q r => Prod.ext (MF.add_assoc _ _ _) (MG.add_assoc _ _ _)
  add_comm := fun p q => Prod.ext (MF.add_comm _ _) (MG.add_comm _ _)
  zero_add := fun p => Prod.ext (MF.zero_add _) (MG.zero_add _)
  add_left_neg := fun p => Prod.ext (MF.add_left_neg _) (MG.add_left_neg _)
  d := fun p => (MF.neg (MF.d p.1), MG.add (f.toFun p.1) (MG.d p.2))
  d_zero := Prod.ext (by rw [MF.d_zero, ab_neg_zero MF.toAbGroup])
    (by rw [f.map_zero, MG.d_zero, MG.zero_add])
  d_add := fun p q => Prod.ext
    (by rw [MF.d_add, ab_neg_add MF.toAbGroup])
    (by
      rw [f.map_add, MG.d_add, MG.add_assoc, ← MG.add_assoc (f.toFun q.1) (MG.d p.2) (MG.d q.2),
          MG.add_comm (f.toFun q.1) (MG.d p.2), MG.add_assoc (MG.d p.2), ← MG.add_assoc])
  d_comp := fun p => Prod.ext
    (by
      rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
          ab_neg_neg MF.toAbGroup, MF.d_comp])
    (by
      rw [ab_map_neg MF.toAbGroup MG.toAbGroup f.toFun f.map_zero f.map_add,
          MG.d_add, MG.d_comp, ab_add_zero MG.toAbGroup, f.map_d, MG.add_left_neg])
  act := fun p a => (MF.act p.1 a, MG.act p.2 a)
  eps := fun p => (MF.neg (MF.eps p.1), MG.eps p.2)
  act_one := fun p => Prod.ext (MF.act_one _) (MG.act_one _)
  act_mul := fun p a b => Prod.ext (MF.act_mul _ _ _) (MG.act_mul _ _ _)
  act_add_left := fun p q a => Prod.ext (MF.act_add_left _ _ _) (MG.act_add_left _ _ _)
  act_add_right := fun p a b => Prod.ext (MF.act_add_right _ _ _) (MG.act_add_right _ _ _)
  eps_zero := Prod.ext (by rw [MF.eps_zero, ab_neg_zero MF.toAbGroup]) MG.eps_zero
  eps_add := fun p q => Prod.ext (by rw [MF.eps_add, ab_neg_add MF.toAbGroup]) (MG.eps_add _ _)
  eps_act := fun p a => Prod.ext (by rw [MF.eps_act, rmod_act_neg_left]) (MG.eps_act _ _)
  eps_invol := fun p => Prod.ext
    (by
      rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add,
          ab_neg_neg MF.toAbGroup, MF.eps_invol])
    (MG.eps_invol _)
  d_eps := fun p => Prod.ext
    (by
      rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
          ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add,
          ab_neg_neg MF.toAbGroup, ab_neg_neg MF.toAbGroup, MF.d_eps])
    (by
      rw [ab_map_neg MF.toAbGroup MG.toAbGroup f.toFun f.map_zero f.map_add,
          f.map_eps, MG.d_eps, MG.eps_add, ab_neg_add MG.toAbGroup])
  d_act := fun p a => Prod.ext
    (by rw [MF.d_act, rmod_act_neg_left, rmod_act_neg_left, ab_neg_add MF.toAbGroup])
    (by rw [f.map_act, MG.d_act, MG.act_add_left, MG.add_assoc])

private theorem isHFlat_cone {R F G : Type} {A : DGAlgebra R}
    {MF : RightDGMod A F} {MG : RightDGMod A G} (f : DGModHom MF MG)
    (hF : IsHFlat MF) (hG : IsHFlat MG) : IsHFlat (mkCone f) := by
  intro M MM hacyc L hL
  let MC := mkCone f
  let L₁ : List (F × M) := L.map (fun p => (p.1.1, p.2))
  let L₂ : List (G × M) := L.map (fun p => (p.1.2, p.2))
  have hproj1 := tensor_map_left_quot MC MF MM Prod.fst rfl (fun _ _ => rfl) (fun _ _ => rfl) hL
  have hproj2 := tensor_map_left_quot MC MG MM Prod.snd rfl (fun _ _ => rfl) (fun _ _ => rfl) hL
  have hmap1_gen : ∀ Ls : List ((F × G) × M),
      (rawTensorD MC MM Ls).map (fun p => (p.1.1, p.2)) =
      (rawTensorD MF MM (Ls.map (fun p => (p.1.1, p.2)))).map (fun p => (MF.neg p.1, p.2)) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        simp only [rawTensorD, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
                   MC, mkCone] at ih ⊢
        exact congrArg (fun t => [(MF.neg (MF.d p.1.1), p.2), (MF.neg (MF.eps p.1.1), MM.d p.2)] ++ t) ih
  have hmap1 := hmap1_gen L
  rw [hmap1] at hproj1
  have hL1_d0 : Quot.mk (TensorRel MF MM) (rawTensorD MF MM L₁) = Quot.mk (TensorRel MF MM) [] := by
    have hneg := tensor_neg_list_rel MF MM hproj1
    rw [tensor_neg_invol] at hneg
    exact hneg
  rcases hF M MM hacyc L₁ hL1_d0 with ⟨K₁, hK₁⟩
  have hmap2_gen : ∀ Ls : List ((F × G) × M),
      Quot.mk (TensorRel MG MM) ((rawTensorD MC MM Ls).map (fun p => (p.1.2, p.2))) =
      Quot.mk (TensorRel MG MM)
        ((Ls.map (fun p => (p.1.1, p.2))).map (fun p => (f.toFun p.1, p.2)) ++
         rawTensorD MG MM (Ls.map (fun p => (p.1.2, p.2)))) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        have hhead : Quot.mk (TensorRel MG MM)
            [(MG.add (f.toFun p.1.1) (MG.d p.1.2), p.2), (MG.eps p.1.2, MM.d p.2)] =
            Quot.mk (TensorRel MG MM)
              ([(f.toFun p.1.1, p.2)] ++ [(MG.d p.1.2, p.2), (MG.eps p.1.2, MM.d p.2)]) := by
          have ha := TensorRel.add_left (MF := MG) (MM := MM) (f.toFun p.1.1) (MG.d p.1.2) p.2
          have hb := TensorRel.cong_append ha (TensorRel.refl [(MG.eps p.1.2, MM.d p.2)])
          exact Quot.sound hb
        calc Quot.mk (TensorRel MG MM) ((rawTensorD MC MM (p :: rest)).map (fun q => (q.1.2, q.2)))
            = (tensorAbGroup MG MM).add
                (Quot.mk (TensorRel MG MM)
                  [(MG.add (f.toFun p.1.1) (MG.d p.1.2), p.2), (MG.eps p.1.2, MM.d p.2)])
                (Quot.mk (TensorRel MG MM) ((rawTensorD MC MM rest).map (fun q => (q.1.2, q.2)))) := by
                  simp [rawTensorD, List.flatMap_cons, MC, mkCone]; rfl
          _ = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(f.toFun p.1.1, p.2)])
                  (Quot.mk (TensorRel MG MM) [(MG.d p.1.2, p.2), (MG.eps p.1.2, MM.d p.2)]))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) ((rest.map (fun q => (q.1.1, q.2))).map (fun q => (f.toFun q.1, q.2))))
                  (Quot.mk (TensorRel MG MM) (rawTensorD MG MM (rest.map (fun q => (q.1.2, q.2)))))) := by
                  rw [hhead, ih]; rfl
          _ = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(f.toFun p.1.1, p.2)])
                  (Quot.mk (TensorRel MG MM) ((rest.map (fun q => (q.1.1, q.2))).map (fun q => (f.toFun q.1, q.2)))))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(MG.d p.1.2, p.2), (MG.eps p.1.2, MM.d p.2)])
                  (Quot.mk (TensorRel MG MM) (rawTensorD MG MM (rest.map (fun q => (q.1.2, q.2)))))) := by
                  rw [(tensorAbGroup MG MM).add_assoc,
                      ab_add_left_comm (tensorAbGroup MG MM)
                        (Quot.mk (TensorRel MG MM) [(MG.d p.1.2, p.2), (MG.eps p.1.2, MM.d p.2)]),
                      ← (tensorAbGroup MG MM).add_assoc]
          _ = Quot.mk (TensorRel MG MM)
                (((p :: rest).map (fun q => (q.1.1, q.2))).map (fun q => (f.toFun q.1, q.2)) ++
                 rawTensorD MG MM ((p :: rest).map (fun q => (q.1.2, q.2)))) := by
                  simp [rawTensorD, List.flatMap_cons, tensor_add_eq]
  have hmap2 := hmap2_gen L
  have hL2_sum : Quot.mk (TensorRel MG MM)
      (L₁.map (fun p => (f.toFun p.1, p.2)) ++ rawTensorD MG MM L₂) =
      Quot.mk (TensorRel MG MM) [] := hmap2.symm.trans hproj2
  let fK₁ : List (G × M) := K₁.map (fun p => (f.toFun p.1, p.2))
  have hfK1_d : Quot.mk (TensorRel MG MM) (rawTensorD MG MM fK₁) =
      Quot.mk (TensorRel MG MM) (L₁.map (fun p => (f.toFun p.1, p.2))) := by
    rw [rawTensorD_map_hom MF MG MM f K₁]
    exact tensor_map_left_quot MF MG MM f.toFun f.map_zero f.map_add f.map_act hK₁
  have hL2_cyc : Quot.mk (TensorRel MG MM) (rawTensorD MG MM (fK₁ ++ L₂)) =
      Quot.mk (TensorRel MG MM) [] := by
    have hsplit : rawTensorD MG MM (fK₁ ++ L₂) = rawTensorD MG MM fK₁ ++ rawTensorD MG MM L₂ := by
      simp [rawTensorD, List.flatMap_append]
    rw [hsplit, ← tensor_add_eq, hfK1_d, tensor_add_eq]
    exact hL2_sum
  rcases hG M MM hacyc (fK₁ ++ L₂) hL2_cyc with ⟨K₂, hK₂⟩
  let inl : List (F × M) → List ((F × G) × M) :=
    fun Ls => Ls.map (fun p => ((p.1, MG.zero), p.2))
  let inr : List (G × M) → List ((F × G) × M) :=
    fun Ls => Ls.map (fun p => ((MF.zero, p.1), p.2))
  have hinl_quot : ∀ {A₁ A₂ : List (F × M)},
      Quot.mk (TensorRel MF MM) A₁ = Quot.mk (TensorRel MF MM) A₂ →
      Quot.mk (TensorRel MC MM) (inl A₁) = Quot.mk (TensorRel MC MM) (inl A₂) := fun hq =>
    tensor_map_left_quot MF MC MM (fun x => (x, MG.zero)) rfl
      (fun x y => Prod.ext rfl (MG.zero_add MG.zero).symm)
      (fun x a => Prod.ext rfl (rmod_act_zero_left MG a).symm) hq
  have hinr_quot : ∀ {B₁ B₂ : List (G × M)},
      Quot.mk (TensorRel MG MM) B₁ = Quot.mk (TensorRel MG MM) B₂ →
      Quot.mk (TensorRel MC MM) (inr B₁) = Quot.mk (TensorRel MC MM) (inr B₂) := fun hq =>
    tensor_map_left_quot MG MC MM (fun y => (MF.zero, y)) rfl
      (fun x y => Prod.ext (MF.zero_add MF.zero).symm rfl)
      (fun x a => Prod.ext (rmod_act_zero_left MF a).symm rfl) hq
  have hdecomp : ∀ Ls : List ((F × G) × M),
      Quot.mk (TensorRel MC MM) Ls =
      Quot.mk (TensorRel MC MM)
        (inl (Ls.map (fun p => (p.1.1, p.2))) ++ inr (Ls.map (fun p => (p.1.2, p.2)))) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        have hpair : Quot.mk (TensorRel MC MM) [p] =
            Quot.mk (TensorRel MC MM) [((p.1.1, MG.zero), p.2), ((MF.zero, p.1.2), p.2)] := by
          have hadd : (p.1.1, p.1.2) = MC.add (p.1.1, MG.zero) (MF.zero, p.1.2) :=
            Prod.ext (ab_add_zero MF.toAbGroup p.1.1).symm (MG.zero_add p.1.2).symm
          have hp : p = (MC.add (p.1.1, MG.zero) (MF.zero, p.1.2), p.2) :=
            Prod.ext hadd rfl
          have hq : Quot.mk (TensorRel MC MM) [(MC.add (p.1.1, MG.zero) (MF.zero, p.1.2), p.2)] =
              Quot.mk (TensorRel MC MM) [((p.1.1, MG.zero), p.2), ((MF.zero, p.1.2), p.2)] :=
            Quot.sound (TensorRel.add_left (MF := MC) (MM := MM) (p.1.1, MG.zero) (MF.zero, p.1.2) p.2)
          rw [← hp] at hq
          exact hq
        calc Quot.mk (TensorRel MC MM) (p :: rest)
            = (tensorAbGroup MC MM).add (Quot.mk (TensorRel MC MM) [p]) (Quot.mk (TensorRel MC MM) rest) := rfl
          _ = (tensorAbGroup MC MM).add
                ((tensorAbGroup MC MM).add
                  (Quot.mk (TensorRel MC MM) [((p.1.1, MG.zero), p.2)])
                  (Quot.mk (TensorRel MC MM) [((MF.zero, p.1.2), p.2)]))
                ((tensorAbGroup MC MM).add
                  (Quot.mk (TensorRel MC MM) (inl (rest.map (fun q => (q.1.1, q.2)))))
                  (Quot.mk (TensorRel MC MM) (inr (rest.map (fun q => (q.1.2, q.2)))))) := by
                  rw [hpair, ih]; rfl
          _ = (tensorAbGroup MC MM).add
                ((tensorAbGroup MC MM).add
                  (Quot.mk (TensorRel MC MM) [((p.1.1, MG.zero), p.2)])
                  (Quot.mk (TensorRel MC MM) (inl (rest.map (fun q => (q.1.1, q.2))))))
                ((tensorAbGroup MC MM).add
                  (Quot.mk (TensorRel MC MM) [((MF.zero, p.1.2), p.2)])
                  (Quot.mk (TensorRel MC MM) (inr (rest.map (fun q => (q.1.2, q.2)))))) := by
                  rw [(tensorAbGroup MC MM).add_assoc,
                      ab_add_left_comm (tensorAbGroup MC MM)
                        (Quot.mk (TensorRel MC MM) [((MF.zero, p.1.2), p.2)]),
                      ← (tensorAbGroup MC MM).add_assoc]
          _ = Quot.mk (TensorRel MC MM)
                (inl ((p :: rest).map (fun q => (q.1.1, q.2))) ++
                 inr ((p :: rest).map (fun q => (q.1.2, q.2)))) := rfl
  let negK₁ : List (F × M) := K₁.map (fun p => (MF.neg p.1, p.2))
  refine ⟨inl negK₁ ++ inr K₂, ?_⟩
  have hd_inl_gen : ∀ Ks : List (F × M),
      Quot.mk (TensorRel MC MM) (rawTensorD MC MM (inl (Ks.map (fun p => (MF.neg p.1, p.2))))) =
      Quot.mk (TensorRel MC MM)
        (inl (rawTensorD MF MM Ks) ++ inr ((Ks.map (fun p => (f.toFun p.1, p.2))).map (fun p => (MG.neg p.1, p.2)))) := by
    intro Ks
    induction Ks with
    | nil => rfl
    | cons p rest ih =>
        have hstep1 : rawTensorD MC MM [((MF.neg p.1, MG.zero), p.2)] =
            [((MF.d p.1, MG.neg (f.toFun p.1)), p.2), ((MF.eps p.1, MG.zero), MM.d p.2)] := by
          simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil, MC, mkCone]
          rw [ab_map_neg MF.toAbGroup MF.toAbGroup MF.d MF.d_zero MF.d_add,
              ab_neg_neg MF.toAbGroup,
              ab_map_neg MF.toAbGroup MG.toAbGroup f.toFun f.map_zero f.map_add,
              MG.d_zero, ab_add_zero MG.toAbGroup,
              ab_map_neg MF.toAbGroup MF.toAbGroup MF.eps MF.eps_zero MF.eps_add,
              ab_neg_neg MF.toAbGroup, MG.eps_zero]
        have hsplit1 : Quot.mk (TensorRel MC MM) [((MF.d p.1, MG.neg (f.toFun p.1)), p.2)] =
            Quot.mk (TensorRel MC MM)
              [((MF.d p.1, MG.zero), p.2), ((MF.zero, MG.neg (f.toFun p.1)), p.2)] := by
          have ha : (MF.d p.1, MG.neg (f.toFun p.1)) =
              MC.add (MF.d p.1, MG.zero) (MF.zero, MG.neg (f.toFun p.1)) :=
            Prod.ext (ab_add_zero MF.toAbGroup _).symm (MG.zero_add _).symm
          rw [ha]
          exact Quot.sound (TensorRel.add_left (MF := MC) (MM := MM)
            (MF.d p.1, MG.zero) (MF.zero, MG.neg (f.toFun p.1)) p.2)
        have hhead : Quot.mk (TensorRel MC MM) (rawTensorD MC MM [((MF.neg p.1, MG.zero), p.2)]) =
            (tensorAbGroup MC MM).add
              (Quot.mk (TensorRel MC MM) [((MF.d p.1, MG.zero), p.2), ((MF.eps p.1, MG.zero), MM.d p.2)])
              (Quot.mk (TensorRel MC MM) [((MF.zero, MG.neg (f.toFun p.1)), p.2)]) := by
          rw [hstep1]
          change (tensorAbGroup MC MM).add
            (Quot.mk (TensorRel MC MM) [((MF.d p.1, MG.neg (f.toFun p.1)), p.2)])
            (Quot.mk (TensorRel MC MM) [((MF.eps p.1, MG.zero), MM.d p.2)]) = _
          rw [hsplit1]
          change (tensorAbGroup MC MM).add
            ((tensorAbGroup MC MM).add
              (Quot.mk (TensorRel MC MM) [((MF.d p.1, MG.zero), p.2)])
              (Quot.mk (TensorRel MC MM) [((MF.zero, MG.neg (f.toFun p.1)), p.2)]))
            (Quot.mk (TensorRel MC MM) [((MF.eps p.1, MG.zero), MM.d p.2)]) = _
          rw [(tensorAbGroup MC MM).add_assoc,
              (tensorAbGroup MC MM).add_comm
                (Quot.mk (TensorRel MC MM) [((MF.zero, MG.neg (f.toFun p.1)), p.2)]),
              ← (tensorAbGroup MC MM).add_assoc]
          rfl
        have hcons : Quot.mk (TensorRel MC MM)
            (rawTensorD MC MM (inl ((p :: rest).map (fun q => (MF.neg q.1, q.2))))) =
            (tensorAbGroup MC MM).add
              (Quot.mk (TensorRel MC MM) (rawTensorD MC MM [((MF.neg p.1, MG.zero), p.2)]))
              (Quot.mk (TensorRel MC MM) (rawTensorD MC MM (inl (rest.map (fun q => (MF.neg q.1, q.2)))))) := by
          simp [inl, rawTensorD, List.flatMap_cons, tensor_add_eq]
        rw [hcons, hhead, ih]
        change (tensorAbGroup MC MM).add
          ((tensorAbGroup MC MM).add
            (Quot.mk (TensorRel MC MM) [((MF.d p.1, MG.zero), p.2), ((MF.eps p.1, MG.zero), MM.d p.2)])
            (Quot.mk (TensorRel MC MM) [((MF.zero, MG.neg (f.toFun p.1)), p.2)]))
          ((tensorAbGroup MC MM).add
            (Quot.mk (TensorRel MC MM) (inl (rawTensorD MF MM rest)))
            (Quot.mk (TensorRel MC MM) (inr ((rest.map (fun q => (f.toFun q.1, q.2))).map (fun q => (MG.neg q.1, q.2)))))) = _
        rw [(tensorAbGroup MC MM).add_assoc,
            ab_add_left_comm (tensorAbGroup MC MM)
              (Quot.mk (TensorRel MC MM) [((MF.zero, MG.neg (f.toFun p.1)), p.2)]),
            ← (tensorAbGroup MC MM).add_assoc]
        simp [inl, inr, rawTensorD, List.flatMap_cons, tensor_add_eq]
  have hd_inl := hd_inl_gen K₁
  have hd_inr_gen : ∀ Ks : List (G × M), rawTensorD MC MM (inr Ks) = inr (rawTensorD MG MM Ks) := by
    intro Ks
    induction Ks with
    | nil => rfl
    | cons p rest ih =>
        simp only [inr, List.map_cons, rawTensorD, List.flatMap_cons, List.map_append,
                   List.map_nil, MC, mkCone] at ih ⊢
        rw [MF.d_zero, ab_neg_zero MF.toAbGroup, f.map_zero, MG.zero_add,
            MF.eps_zero, ab_neg_zero MF.toAbGroup]
        exact congrArg (fun t => [((MF.zero, MG.d p.1), p.2), ((MF.zero, MG.eps p.1), MM.d p.2)] ++ t) ih
  have hd_inr := hd_inr_gen K₂
  have hsplit_all : rawTensorD MC MM (inl negK₁ ++ inr K₂) =
      rawTensorD MC MM (inl negK₁) ++ rawTensorD MC MM (inr K₂) := by
    simp [rawTensorD, List.flatMap_append]
  rw [hsplit_all, ← tensor_add_eq, hd_inl, hd_inr, hinr_quot hK₂]
  have hcancel : Quot.mk (TensorRel MG MM)
      (fK₁.map (fun p => (MG.neg p.1, p.2)) ++ (fK₁ ++ L₂)) =
      Quot.mk (TensorRel MG MM) L₂ := by
    rw [← List.append_assoc, ← tensor_add_eq, ← tensor_add_eq]
    have hneg_add : (tensorAbGroup MG MM).add
        (Quot.mk (TensorRel MG MM) (fK₁.map (fun p => (MG.neg p.1, p.2))))
        (Quot.mk (TensorRel MG MM) fK₁) = (tensorAbGroup MG MM).zero :=
      (tensorAbGroup MG MM).add_left_neg (Quot.mk (TensorRel MG MM) fK₁)
    rw [hneg_add, (tensorAbGroup MG MM).zero_add]
  calc (tensorAbGroup MC MM).add
        (Quot.mk (TensorRel MC MM) (inl (rawTensorD MF MM K₁) ++ inr (fK₁.map (fun p => (MG.neg p.1, p.2)))))
        (Quot.mk (TensorRel MC MM) (inr (fK₁ ++ L₂)))
      = (tensorAbGroup MC MM).add
          (Quot.mk (TensorRel MC MM) (inl (rawTensorD MF MM K₁)))
          ((tensorAbGroup MC MM).add
            (Quot.mk (TensorRel MC MM) (inr (fK₁.map (fun p => (MG.neg p.1, p.2)))))
            (Quot.mk (TensorRel MC MM) (inr (fK₁ ++ L₂)))) := by
              rw [← tensor_add_eq, (tensorAbGroup MC MM).add_assoc]
    _ = (tensorAbGroup MC MM).add
          (Quot.mk (TensorRel MC MM) (inl L₁))
          (Quot.mk (TensorRel MC MM) (inr (fK₁.map (fun p => (MG.neg p.1, p.2)) ++ (fK₁ ++ L₂)))) := by
              rw [hinl_quot hK₁, tensor_add_eq]; simp [inr, List.map_append]
    _ = (tensorAbGroup MC MM).add
          (Quot.mk (TensorRel MC MM) (inl L₁))
          (Quot.mk (TensorRel MC MM) (inr L₂)) := by rw [hinr_quot hcancel]
    _ = Quot.mk (TensorRel MC MM) (inl L₁ ++ inr L₂) := rfl
    _ = Quot.mk (TensorRel MC MM) L := (hdecomp L).symm

-- ============================================================
-- Part 5: Closure Under DG-Homotopy Equivalence
-- ============================================================

private theorem isHFlat_of_homotopyEquiv {R F G : Type} {A : DGAlgebra R}
    {MF : RightDGMod A F} {MG : RightDGMod A G}
    (E : HomotopyEquiv MF MG) (hF : IsHFlat MF) : IsHFlat MG := by
  intro M MM hacyc L hL
  let LF : List (F × M) := L.map (fun p => (E.invHom.toFun p.1, p.2))
  have hLF_d : Quot.mk (TensorRel MF MM) (rawTensorD MF MM LF) = Quot.mk (TensorRel MF MM) [] := by
    rw [rawTensorD_map_hom MG MF MM E.invHom L]
    exact tensor_map_left_quot MG MF MM E.invHom.toFun E.invHom.map_zero
      E.invHom.map_add E.invHom.map_act hL
  rcases hF M MM hacyc LF hLF_d with ⟨KF, hKF⟩
  let K₁ : List (G × M) := KF.map (fun p => (E.toHom.toFun p.1, p.2))
  have hK₁_d : Quot.mk (TensorRel MG MM) (rawTensorD MG MM K₁) =
      Quot.mk (TensorRel MG MM) (L.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2))) := by
    rw [rawTensorD_map_hom MF MG MM E.toHom KF]
    have h1 := tensor_map_left_quot MF MG MM E.toHom.toFun E.toHom.map_zero
      E.toHom.map_add E.toHom.map_act hKF
    have hcomp_gen : ∀ Ls : List (G × M),
        (Ls.map (fun p => (E.invHom.toFun p.1, p.2))).map (fun p => (E.toHom.toFun p.1, p.2)) =
        Ls.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2)) := by
      intro Ls
      induction Ls with
      | nil => rfl
      | cons q rest ih => simp only [List.map_cons]; exact congrArg (List.cons _) ih
    have hcomp : LF.map (fun p => (E.toHom.toFun p.1, p.2)) =
        L.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2)) := hcomp_gen L
    rw [hcomp] at h1
    exact h1
  let hL_list : List (G × M) := L.map (fun p => (E.hG p.1, p.2))
  have hh_zero : Quot.mk (TensorRel MG MM) ((rawTensorD MG MM L).map (fun p => (E.hG p.1, p.2))) =
      Quot.mk (TensorRel MG MM) [] :=
    tensor_map_left_quot MG MG MM E.hG E.hG_zero E.hG_add E.hG_act hL
  have hhomotopy : ∀ Ls : List (G × M),
      Quot.mk (TensorRel MG MM)
        (rawTensorD MG MM (Ls.map (fun p => (E.hG p.1, p.2))) ++
         (rawTensorD MG MM Ls).map (fun p => (E.hG p.1, p.2))) =
      Quot.mk (TensorRel MG MM)
        (Ls.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2)) ++
         Ls.map (fun p => (MG.neg p.1, p.2))) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        have hpair : Quot.mk (TensorRel MG MM)
            ([(MG.d (E.hG p.1), p.2), (MG.eps (E.hG p.1), MM.d p.2)] ++
             [(E.hG (MG.d p.1), p.2), (E.hG (MG.eps p.1), MM.d p.2)]) =
            Quot.mk (TensorRel MG MM)
              [(E.toHom.toFun (E.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)] := by
          have hcancel_eps : Quot.mk (TensorRel MG MM)
              [(MG.eps (E.hG p.1), MM.d p.2), (E.hG (MG.eps p.1), MM.d p.2)] =
              Quot.mk (TensorRel MG MM) [] := by
            rw [E.hG_eps]
            have ha := TensorRel.symm (TensorRel.add_left (MF := MG) (MM := MM)
              (MG.eps (E.hG p.1)) (MG.neg (MG.eps (E.hG p.1))) (MM.d p.2))
            rw [ab_add_right_neg MG.toAbGroup] at ha
            exact Quot.sound (TensorRel.trans ha (TensorRel.zero_left (MM.d p.2)))
          have hsum_d : Quot.mk (TensorRel MG MM)
              [(MG.d (E.hG p.1), p.2), (E.hG (MG.d p.1), p.2)] =
              Quot.mk (TensorRel MG MM)
                [(E.toHom.toFun (E.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)] := by
            have ha := TensorRel.symm (TensorRel.add_left (MF := MG) (MM := MM)
              (MG.d (E.hG p.1)) (E.hG (MG.d p.1)) p.2)
            rw [← E.hG_eq p.1] at ha
            have hb := TensorRel.add_left (MF := MG) (MM := MM)
              (E.toHom.toFun (E.invHom.toFun p.1)) (MG.neg p.1) p.2
            exact Quot.sound (TensorRel.trans ha hb)
          calc Quot.mk (TensorRel MG MM)
                ([(MG.d (E.hG p.1), p.2), (MG.eps (E.hG p.1), MM.d p.2)] ++
                 [(E.hG (MG.d p.1), p.2), (E.hG (MG.eps p.1), MM.d p.2)])
              = (tensorAbGroup MG MM).add
                  ((tensorAbGroup MG MM).add
                    (Quot.mk (TensorRel MG MM) [(MG.d (E.hG p.1), p.2)])
                    (Quot.mk (TensorRel MG MM) [(MG.eps (E.hG p.1), MM.d p.2)]))
                  ((tensorAbGroup MG MM).add
                    (Quot.mk (TensorRel MG MM) [(E.hG (MG.d p.1), p.2)])
                    (Quot.mk (TensorRel MG MM) [(E.hG (MG.eps p.1), MM.d p.2)])) := rfl
            _ = (tensorAbGroup MG MM).add
                  ((tensorAbGroup MG MM).add
                    (Quot.mk (TensorRel MG MM) [(MG.d (E.hG p.1), p.2)])
                    (Quot.mk (TensorRel MG MM) [(E.hG (MG.d p.1), p.2)]))
                  ((tensorAbGroup MG MM).add
                    (Quot.mk (TensorRel MG MM) [(MG.eps (E.hG p.1), MM.d p.2)])
                    (Quot.mk (TensorRel MG MM) [(E.hG (MG.eps p.1), MM.d p.2)])) := by
                  rw [(tensorAbGroup MG MM).add_assoc,
                      ab_add_left_comm (tensorAbGroup MG MM)
                        (Quot.mk (TensorRel MG MM) [(MG.eps (E.hG p.1), MM.d p.2)]),
                      ← (tensorAbGroup MG MM).add_assoc]
            _ = (tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(E.toHom.toFun (E.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)])
                  (tensorAbGroup MG MM).zero := by
                  rw [tensor_add_eq, tensor_add_eq]
                  dsimp only [List.cons_append, List.nil_append]
                  rw [hsum_d, hcancel_eps]; rfl
            _ = Quot.mk (TensorRel MG MM) [(E.toHom.toFun (E.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)] :=
                  ab_add_zero (tensorAbGroup MG MM) _
        calc Quot.mk (TensorRel MG MM)
              (rawTensorD MG MM ((p :: rest).map (fun q => (E.hG q.1, q.2))) ++
               (rawTensorD MG MM (p :: rest)).map (fun q => (E.hG q.1, q.2)))
            = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(MG.d (E.hG p.1), p.2), (MG.eps (E.hG p.1), MM.d p.2)])
                  (Quot.mk (TensorRel MG MM) (rawTensorD MG MM (rest.map (fun q => (E.hG q.1, q.2))))))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(E.hG (MG.d p.1), p.2), (E.hG (MG.eps p.1), MM.d p.2)])
                  (Quot.mk (TensorRel MG MM) ((rawTensorD MG MM rest).map (fun q => (E.hG q.1, q.2))))) := by
                    simp [rawTensorD, List.flatMap_cons]; rfl
          _ = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(MG.d (E.hG p.1), p.2), (MG.eps (E.hG p.1), MM.d p.2)])
                  (Quot.mk (TensorRel MG MM) [(E.hG (MG.d p.1), p.2), (E.hG (MG.eps p.1), MM.d p.2)]))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) (rawTensorD MG MM (rest.map (fun q => (E.hG q.1, q.2)))))
                  (Quot.mk (TensorRel MG MM) ((rawTensorD MG MM rest).map (fun q => (E.hG q.1, q.2))))) := by
                    rw [(tensorAbGroup MG MM).add_assoc,
                        ab_add_left_comm (tensorAbGroup MG MM)
                          (Quot.mk (TensorRel MG MM) (rawTensorD MG MM (rest.map (fun q => (E.hG q.1, q.2))))),
                        ← (tensorAbGroup MG MM).add_assoc]
          _ = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(E.toHom.toFun (E.invHom.toFun p.1), p.2)])
                  (Quot.mk (TensorRel MG MM) [(MG.neg p.1, p.2)]))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) (rest.map (fun q => (E.toHom.toFun (E.invHom.toFun q.1), q.2))))
                  (Quot.mk (TensorRel MG MM) (rest.map (fun q => (MG.neg q.1, q.2))))) := by
                    rw [tensor_add_eq, hpair, tensor_add_eq, ih]; rfl
          _ = (tensorAbGroup MG MM).add
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(E.toHom.toFun (E.invHom.toFun p.1), p.2)])
                  (Quot.mk (TensorRel MG MM) (rest.map (fun q => (E.toHom.toFun (E.invHom.toFun q.1), q.2)))))
                ((tensorAbGroup MG MM).add
                  (Quot.mk (TensorRel MG MM) [(MG.neg p.1, p.2)])
                  (Quot.mk (TensorRel MG MM) (rest.map (fun q => (MG.neg q.1, q.2))))) := by
                    rw [(tensorAbGroup MG MM).add_assoc,
                        ab_add_left_comm (tensorAbGroup MG MM) (Quot.mk (TensorRel MG MM) [(MG.neg p.1, p.2)]),
                        ← (tensorAbGroup MG MM).add_assoc]
          _ = Quot.mk (TensorRel MG MM)
                ((p :: rest).map (fun q => (E.toHom.toFun (E.invHom.toFun q.1), q.2)) ++
                 (p :: rest).map (fun q => (MG.neg q.1, q.2))) := rfl
  have hh_eq : Quot.mk (TensorRel MG MM) (rawTensorD MG MM hL_list) =
      (tensorAbGroup MG MM).add
        (Quot.mk (TensorRel MG MM) (L.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2))))
        ((tensorAbGroup MG MM).neg (Quot.mk (TensorRel MG MM) L)) := by
    have h1 := hhomotopy L
    rw [← tensor_add_eq, hh_zero] at h1
    have h2 : (tensorAbGroup MG MM).add (Quot.mk (TensorRel MG MM) (rawTensorD MG MM hL_list))
        (tensorAbGroup MG MM).zero = Quot.mk (TensorRel MG MM) (rawTensorD MG MM hL_list) :=
      ab_add_zero (tensorAbGroup MG MM) _
    exact h2.symm.trans h1
  refine ⟨K₁ ++ hL_list.map (fun p => (MG.neg p.1, p.2)), ?_⟩
  have hsplit : rawTensorD MG MM (K₁ ++ hL_list.map (fun p => (MG.neg p.1, p.2))) =
      rawTensorD MG MM K₁ ++ (rawTensorD MG MM hL_list).map (fun p => (MG.neg p.1, p.2)) := by
    rw [← tensor_neg_rawTensorD MG MM hL_list]
    exact List.flatMap_append
  rw [hsplit, ← tensor_add_eq, hK₁_d]
  change (tensorAbGroup MG MM).add
    (Quot.mk (TensorRel MG MM) (L.map (fun p => (E.toHom.toFun (E.invHom.toFun p.1), p.2))))
    ((tensorAbGroup MG MM).neg (Quot.mk (TensorRel MG MM) (rawTensorD MG MM hL_list))) = _
  rw [hh_eq, ab_neg_add (tensorAbGroup MG MM), ab_neg_neg (tensorAbGroup MG MM),
      ← (tensorAbGroup MG MM).add_assoc, ab_add_right_neg (tensorAbGroup MG MM),
      (tensorAbGroup MG MM).zero_add]

-- ============================================================
-- Part 6: Closure Under Sequential Directed Colimits
-- ============================================================

private lemma seqColim_map_rel {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (g : ∀ n, S.carrier n → S.carrier n)
    (hg0 : ∀ n, g n (S.mod n).zero = (S.mod n).zero)
    (hgadd : ∀ n x y, g n ((S.mod n).add x y) = (S.mod n).add (g n x) (g n y))
    (hgstep : ∀ n x, g (n + 1) ((S.step n).toFun x) = (S.step n).toFun (g n x))
    {L₁ L₂ : List (SeqElem S)} (h : SeqColimRel S L₁ L₂) :
    SeqColimRel S (L₁.map (fun e => ⟨e.level, g e.level e.val⟩))
                  (L₂.map (fun e => ⟨e.level, g e.level e.val⟩)) := by
  induction h with
  | refl _ => exact SeqColimRel.refl _
  | symm _ ih => exact SeqColimRel.symm ih
  | trans _ _ ih₁ ih₂ => exact SeqColimRel.trans ih₁ ih₂
  | cong_append _ _ ih₁ ih₂ =>
      simp only [List.map_append]
      exact SeqColimRel.cong_append ih₁ ih₂
  | comm _ _ =>
      simp only [List.map_append]
      exact SeqColimRel.comm _ _
  | zero_at n =>
      simp only [List.map_cons, List.map_nil, hg0]
      exact SeqColimRel.zero_at n
  | add_at n x y =>
      simp only [List.map_cons, List.map_nil, hgadd]
      exact SeqColimRel.add_at n (g n x) (g n y)
  | step_at n x =>
      simp only [List.map_cons, List.map_nil, hgstep]
      exact SeqColimRel.step_at n (g n x)

private def seqColimAdd {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Quot (SeqColimRel S) → Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
  quotLift2 (fun L₁ L₂ => Quot.mk (SeqColimRel S) (L₁ ++ L₂))
    (fun _ _ L₂ h => Quot.sound (SeqColimRel.cong_append h (SeqColimRel.refl L₂)))
    (fun L₁ _ _ h => Quot.sound (SeqColimRel.cong_append (SeqColimRel.refl L₁) h))

private def seqColimNeg {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
  Quot.lift (fun L => Quot.mk (SeqColimRel S) (L.map (fun e => ⟨e.level, (S.mod e.level).neg e.val⟩)))
    (fun _ _ h => Quot.sound (seqColim_map_rel S
      (fun n => (S.mod n).neg)
      (fun n => ab_neg_zero (S.mod n).toAbGroup)
      (fun n x y => ab_neg_add (S.mod n).toAbGroup x y)
      (fun n x => (ab_map_neg (S.mod n).toAbGroup (S.mod (n + 1)).toAbGroup
        (S.step n).toFun (S.step n).map_zero (S.step n).map_add x).symm) h))

private def seqColimD {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
  Quot.lift (fun L => Quot.mk (SeqColimRel S) (L.map (fun e => ⟨e.level, (S.mod e.level).d e.val⟩)))
    (fun _ _ h => Quot.sound (seqColim_map_rel S
      (fun n => (S.mod n).d)
      (fun n => (S.mod n).d_zero)
      (fun n x y => (S.mod n).d_add x y)
      (fun n x => ((S.step n).map_d x).symm) h))

private def seqColimEps {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
  Quot.lift (fun L => Quot.mk (SeqColimRel S) (L.map (fun e => ⟨e.level, (S.mod e.level).eps e.val⟩)))
    (fun _ _ h => Quot.sound (seqColim_map_rel S
      (fun n => (S.mod n).eps)
      (fun n => (S.mod n).eps_zero)
      (fun n x y => (S.mod n).eps_add x y)
      (fun n x => ((S.step n).map_eps x).symm) h))

private def seqColimAct {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Quot (SeqColimRel S) → R → Quot (SeqColimRel S) :=
  fun x a => Quot.lift
    (fun L => Quot.mk (SeqColimRel S) (L.map (fun e => ⟨e.level, (S.mod e.level).act e.val a⟩)))
    (fun _ _ h => Quot.sound (seqColim_map_rel S
      (fun n u => (S.mod n).act u a)
      (fun n => rmod_act_zero_left (S.mod n) a)
      (fun n u v => (S.mod n).act_add_left u v a)
      (fun n u => ((S.step n).map_act u a).symm) h)) x

private def mkSeqColim {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    RightDGMod A (Quot (SeqColimRel S)) where
  zero := Quot.mk (SeqColimRel S) []
  add := seqColimAdd S
  neg := seqColimNeg S
  add_assoc := fun x y z =>
    Quot.inductionOn x (fun L₁ => Quot.inductionOn y (fun L₂ => Quot.inductionOn z (fun L₃ =>
      congrArg (Quot.mk (SeqColimRel S)) (List.append_assoc L₁ L₂ L₃))))
  add_comm := fun x y =>
    Quot.inductionOn x (fun L₁ => Quot.inductionOn y (fun L₂ => Quot.sound (SeqColimRel.comm L₁ L₂)))
  zero_add := fun x => Quot.inductionOn x (fun _ => rfl)
  add_left_neg := fun x => Quot.inductionOn x (fun L => by
    induction L with
    | nil => rfl
    | cons e rest ih =>
        have hstep : SeqColimRel S
            ((⟨e.level, (S.mod e.level).neg e.val⟩ ::
              rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S))) ++ (e :: rest))
            ([⟨e.level, (S.mod e.level).neg e.val⟩, e] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S)) ++ rest)) := by
          have h1 : (⟨e.level, (S.mod e.level).neg e.val⟩ ::
              rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S))) ++ (e :: rest) =
              [⟨e.level, (S.mod e.level).neg e.val⟩] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S)) ++ ([e] ++ rest)) := by
            simp
          rw [h1]
          have ha := SeqColimRel.comm (S := S)
            (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S))) [e]
          have hb := SeqColimRel.cong_append ha (SeqColimRel.refl rest)
          have hc := SeqColimRel.cong_append
            (SeqColimRel.refl [⟨e.level, (S.mod e.level).neg e.val⟩])
            (by simpa [List.append_assoc] using hb)
          simpa [List.append_assoc] using hc
        have hpair : SeqColimRel S [⟨e.level, (S.mod e.level).neg e.val⟩, e] [] := by
          have ha := SeqColimRel.symm (SeqColimRel.add_at (S := S) e.level ((S.mod e.level).neg e.val) e.val)
          rw [(S.mod e.level).add_left_neg] at ha
          exact SeqColimRel.trans ha (SeqColimRel.zero_at e.level)
        have htr : SeqColimRel S
            ([⟨e.level, (S.mod e.level).neg e.val⟩, e] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S)) ++ rest))
            ([] ++ (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).neg p.val⟩ : SeqElem S)) ++ rest)) :=
          SeqColimRel.cong_append hpair (SeqColimRel.refl _)
        exact (Quot.sound (SeqColimRel.trans hstep htr)).trans ih)
  d := seqColimD S
  d_zero := rfl
  d_add := fun x y => Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ =>
    congrArg (Quot.mk (SeqColimRel S)) List.map_append))
  d_comp := fun x => Quot.inductionOn x (fun L => by
    induction L with
    | nil => rfl
    | cons e rest ih =>
        have hhead : SeqColimRel S [⟨e.level, (S.mod e.level).d ((S.mod e.level).d e.val)⟩] [] := by
          rw [(S.mod e.level).d_comp]
          exact SeqColimRel.zero_at e.level
        have htr : SeqColimRel S
            ([⟨e.level, (S.mod e.level).d ((S.mod e.level).d e.val)⟩] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))).map
                (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S)))
            ([] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))).map
                (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))) :=
          SeqColimRel.cong_append hhead (SeqColimRel.refl _)
        exact (Quot.sound htr).trans ih)
  act := seqColimAct S
  eps := seqColimEps S
  act_one := fun x => Quot.inductionOn x (fun L => by
    apply congrArg (Quot.mk (SeqColimRel S))
    induction L with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, (S.mod e.level).act_one]
        exact congrArg (List.cons e) ih)
  act_mul := fun x a b => Quot.inductionOn x (fun L => by
    apply congrArg (Quot.mk (SeqColimRel S))
    induction L with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, (S.mod e.level).act_mul]
        exact congrArg (List.cons _) ih)
  act_add_left := fun x y a => Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ =>
    congrArg (Quot.mk (SeqColimRel S)) List.map_append))
  act_add_right := fun x a b => Quot.inductionOn x (fun L => by
    induction L with
    | nil => rfl
    | cons e rest ih =>
        have hhead : SeqColimRel S
            [⟨e.level, (S.mod e.level).act e.val (A.add a b)⟩]
            [⟨e.level, (S.mod e.level).act e.val a⟩, ⟨e.level, (S.mod e.level).act e.val b⟩] := by
          rw [(S.mod e.level).act_add_right]
          exact SeqColimRel.add_at e.level _ _
        have hstep1 : Quot.mk (SeqColimRel S)
            (⟨e.level, (S.mod e.level).act e.val (A.add a b)⟩ ::
              rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val (A.add a b)⟩ : SeqElem S))) =
            seqColimAdd S
              (Quot.mk (SeqColimRel S) [⟨e.level, (S.mod e.level).act e.val a⟩, ⟨e.level, (S.mod e.level).act e.val b⟩])
              (Quot.mk (SeqColimRel S) (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val (A.add a b)⟩ : SeqElem S)))) :=
          Quot.sound (SeqColimRel.cong_append hhead (SeqColimRel.refl _))
        have hsw : SeqColimRel S
            ([⟨e.level, (S.mod e.level).act e.val a⟩, ⟨e.level, (S.mod e.level).act e.val b⟩] ++
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S)) ++
               rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val b⟩ : SeqElem S))))
            ((⟨e.level, (S.mod e.level).act e.val a⟩ ::
              rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S))) ++
             (⟨e.level, (S.mod e.level).act e.val b⟩ ::
              rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val b⟩ : SeqElem S)))) := by
          have ha := SeqColimRel.comm (S := S)
            [⟨e.level, (S.mod e.level).act e.val b⟩]
            (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S)))
          have hb := SeqColimRel.cong_append ha
            (SeqColimRel.refl (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val b⟩ : SeqElem S))))
          have hc := SeqColimRel.cong_append
            (SeqColimRel.refl [⟨e.level, (S.mod e.level).act e.val a⟩]) hb
          simpa [List.append_assoc] using hc
        exact hstep1.trans ((congrArg (seqColimAdd S _) ih).trans (Quot.sound hsw)))
  eps_zero := rfl
  eps_add := fun x y => Quot.inductionOn x (fun _ => Quot.inductionOn y (fun _ =>
    congrArg (Quot.mk (SeqColimRel S)) List.map_append))
  eps_act := fun x a => Quot.inductionOn x (fun L => by
    apply congrArg (Quot.mk (SeqColimRel S))
    induction L with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, (S.mod e.level).eps_act]
        exact congrArg (List.cons _) ih)
  eps_invol := fun x => Quot.inductionOn x (fun L => by
    apply congrArg (Quot.mk (SeqColimRel S))
    induction L with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, (S.mod e.level).eps_invol]
        exact congrArg (List.cons e) ih)
  d_eps := fun x => Quot.inductionOn x (fun L => by
    apply congrArg (Quot.mk (SeqColimRel S))
    induction L with
    | nil => rfl
    | cons e rest ih =>
        simp only [List.map_cons, (S.mod e.level).d_eps]
        exact congrArg (List.cons _) ih)
  d_act := fun x a => Quot.inductionOn x (fun L => by
    induction L with
    | nil => rfl
    | cons e rest ih =>
        have hhead : SeqColimRel S
            [⟨e.level, (S.mod e.level).d ((S.mod e.level).act e.val a)⟩]
            [⟨e.level, (S.mod e.level).act ((S.mod e.level).d e.val) a⟩,
             ⟨e.level, (S.mod e.level).act ((S.mod e.level).eps e.val) (A.d a)⟩] := by
          rw [(S.mod e.level).d_act]
          exact SeqColimRel.add_at e.level _ _
        have hstep1 : Quot.mk (SeqColimRel S)
            (⟨e.level, (S.mod e.level).d ((S.mod e.level).act e.val a)⟩ ::
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S))).map
                (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))) =
            seqColimAdd S
              (Quot.mk (SeqColimRel S)
                [⟨e.level, (S.mod e.level).act ((S.mod e.level).d e.val) a⟩,
                 ⟨e.level, (S.mod e.level).act ((S.mod e.level).eps e.val) (A.d a)⟩])
              (Quot.mk (SeqColimRel S)
                ((rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S))).map
                  (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S)))) :=
          Quot.sound (SeqColimRel.cong_append hhead (SeqColimRel.refl _))
        have hsw : SeqColimRel S
            ([⟨e.level, (S.mod e.level).act ((S.mod e.level).d e.val) a⟩,
              ⟨e.level, (S.mod e.level).act ((S.mod e.level).eps e.val) (A.d a)⟩] ++
              ((rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))).map
                 (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S)) ++
               (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).eps p.val⟩ : SeqElem S))).map
                 (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val (A.d a)⟩ : SeqElem S))))
            ((⟨e.level, (S.mod e.level).act ((S.mod e.level).d e.val) a⟩ ::
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))).map
                (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S))) ++
             (⟨e.level, (S.mod e.level).act ((S.mod e.level).eps e.val) (A.d a)⟩ ::
              (rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).eps p.val⟩ : SeqElem S))).map
                (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val (A.d a)⟩ : SeqElem S)))) := by
          have ha := SeqColimRel.comm (S := S)
            [⟨e.level, (S.mod e.level).act ((S.mod e.level).eps e.val) (A.d a)⟩]
            ((rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).d p.val⟩ : SeqElem S))).map
              (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val a⟩ : SeqElem S)))
          have hb := SeqColimRel.cong_append ha
            (SeqColimRel.refl ((rest.map (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).eps p.val⟩ : SeqElem S))).map
              (fun (p : SeqElem S) => (⟨p.level, (S.mod p.level).act p.val (A.d a)⟩ : SeqElem S))))
          have hc := SeqColimRel.cong_append
            (SeqColimRel.refl [⟨e.level, (S.mod e.level).act ((S.mod e.level).d e.val) a⟩]) hb
          simpa [List.append_assoc] using hc
        exact hstep1.trans ((congrArg (seqColimAdd S _) ih).trans (Quot.sound hsw)))

/-- Transition map `F_m → F_n` for `m ≤ n` in a sequential directed system. -/
private def transLe {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) {m : Nat} :
    ∀ {n : Nat}, m ≤ n → S.carrier m → S.carrier n
  | 0, h, x =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      hm ▸ x
  | n + 1, h, x =>
      if heq : m = n + 1 then heq ▸ x
      else (S.step n).toFun (transLe S (Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h heq)) x)

private lemma transLe_refl {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (m : Nat) (x : S.carrier m) : transLe S (Nat.le_refl m) x = x := by
  cases m with
  | zero => rfl
  | succ k => simp [transLe]

private lemma transLe_succ {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x : S.carrier m) :
    transLe S (Nat.le_succ_of_le h) x = (S.step n).toFun (transLe S h x) := by
  have hne : m ≠ n + 1 := by omega
  simp [transLe, hne]

private lemma transLe_zero {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) : transLe S h (S.mod m).zero = (S.mod n).zero := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; rw [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle, ih hle, (S.step k).map_zero]

private lemma transLe_add {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x y : S.carrier m) :
    transLe S h ((S.mod m).add x y) = (S.mod n).add (transLe S h x) (transLe S h y) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; simp [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle, transLe_succ S hle, transLe_succ S hle, ih hle, (S.step k).map_add]

private lemma transLe_act {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x : S.carrier m) (a : R) :
    transLe S h ((S.mod m).act x a) = (S.mod n).act (transLe S h x) a := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; simp [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle, transLe_succ S hle, ih hle, (S.step k).map_act]

private lemma transLe_d {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x : S.carrier m) :
    transLe S h ((S.mod m).d x) = (S.mod n).d (transLe S h x) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; simp [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle, transLe_succ S hle, ih hle, (S.step k).map_d]

private lemma transLe_eps {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x : S.carrier m) :
    transLe S h ((S.mod m).eps x) = (S.mod n).eps (transLe S h x) := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; simp [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle, transLe_succ S hle, ih hle, (S.step k).map_eps]

private lemma transLe_trans {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n k : Nat} (h1 : m ≤ n) (h2 : n ≤ k) (x : S.carrier m) :
    transLe S h2 (transLe S h1 x) = transLe S (Nat.le_trans h1 h2) x := by
  induction k with
  | zero =>
      have hn : n = 0 := Nat.eq_zero_of_le_zero h2
      subst hn
      have hm : m = 0 := Nat.eq_zero_of_le_zero h1
      subst hm; rfl
  | succ j ih =>
      by_cases hnj : n = j + 1
      · subst hnj; rw [transLe_refl]
      · have hle : n ≤ j := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h2 hnj)
        rw [transLe_succ S hle, transLe_succ S (Nat.le_trans h1 hle), ih hle]

private lemma seqColim_stage_eq {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {m n : Nat} (h : m ≤ n) (x : S.carrier m) :
    Quot.mk (SeqColimRel S) [⟨n, transLe S h x⟩] = Quot.mk (SeqColimRel S) [⟨m, x⟩] := by
  induction n with
  | zero =>
      have hm : m = 0 := Nat.eq_zero_of_le_zero h
      subst hm; rfl
  | succ k ih =>
      by_cases hmk : m = k + 1
      · subst hmk; rw [transLe_refl]
      · have hle : m ≤ k := Nat.le_of_lt_succ (Nat.lt_of_le_of_ne h hmk)
        rw [transLe_succ S hle]
        exact (Quot.sound (SeqColimRel.symm (SeqColimRel.step_at k (transLe S hle x)))).trans (ih hle)

private structure StageTensor {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) where
  level : Nat
  val : Quot (TensorRel (S.mod level) MM)

private def pushStageTensor {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m n : Nat} (h : m ≤ n) :
    Quot (TensorRel (S.mod m) MM) → Quot (TensorRel (S.mod n) MM) :=
  Quot.lift (fun L => Quot.mk (TensorRel (S.mod n) MM) (L.map (fun p => (transLe S h p.1, p.2))))
    (fun _ _ hr => tensor_map_left_quot (S.mod m) (S.mod n) MM (transLe S h)
      (transLe_zero S h) (transLe_add S h) (transLe_act S h) (Quot.sound hr))

private lemma pushStageTensor_add {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m n : Nat} (h : m ≤ n)
    (u v : Quot (TensorRel (S.mod m) MM)) :
    pushStageTensor S MM h ((tensorAbGroup (S.mod m) MM).add u v) =
    (tensorAbGroup (S.mod n) MM).add (pushStageTensor S MM h u) (pushStageTensor S MM h v) :=
  Quot.inductionOn u (fun _ => Quot.inductionOn v (fun _ =>
    congrArg (Quot.mk (TensorRel (S.mod n) MM)) List.map_append))

private lemma pushStageTensor_refl {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m : Nat}
    (u : Quot (TensorRel (S.mod m) MM)) :
    pushStageTensor S MM (Nat.le_refl m) u = u :=
  Quot.inductionOn u (fun L => by
    apply congrArg (Quot.mk (TensorRel (S.mod m) MM))
    induction L with
    | nil => rfl
    | cons p rest ih =>
        rw [List.map_cons, transLe_refl, ih])

private lemma pushStageTensor_zero {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m n : Nat} (h : m ≤ n) :
    pushStageTensor S MM h (tensorAbGroup (S.mod m) MM).zero =
    (tensorAbGroup (S.mod n) MM).zero := rfl

private lemma pushStageTensor_trans {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m n k : Nat} (h1 : m ≤ n) (h2 : n ≤ k)
    (u : Quot (TensorRel (S.mod m) MM)) :
    pushStageTensor S MM h2 (pushStageTensor S MM h1 u) =
    pushStageTensor S MM (Nat.le_trans h1 h2) u :=
  Quot.inductionOn u (fun L => by
    change Quot.mk (TensorRel (S.mod k) MM) ((L.map (fun p => (transLe S h1 p.1, p.2))).map (fun p => (transLe S h2 p.1, p.2))) =
      Quot.mk (TensorRel (S.mod k) MM) (L.map (fun p => (transLe S (Nat.le_trans h1 h2) p.1, p.2)))
    apply congrArg (Quot.mk (TensorRel (S.mod k) MM))
    induction L with
    | nil => rfl
    | cons p rest ih =>
        simp only [List.map_cons, transLe_trans S h1 h2]
        exact congrArg (List.cons _) ih)

private def StageRel {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M)
    (p q : StageTensor S MM) : Prop :=
  ∃ (N : Nat) (hp : p.level ≤ N) (hq : q.level ≤ N),
    pushStageTensor S MM hp p.val = pushStageTensor S MM hq q.val

private lemma stageRel_refl {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) (p : StageTensor S MM) :
    StageRel S MM p p := ⟨p.level, Nat.le_refl _, Nat.le_refl _, rfl⟩

private lemma stageRel_symm {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {p q : StageTensor S MM}
    (h : StageRel S MM p q) : StageRel S MM q p := by
  rcases h with ⟨N, hp, hq, heq⟩
  exact ⟨N, hq, hp, heq.symm⟩

private lemma stageRel_trans {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {p q r : StageTensor S MM}
    (h1 : StageRel S MM p q) (h2 : StageRel S MM q r) : StageRel S MM p r := by
  rcases h1 with ⟨N₁, hp₁, hq₁, heq₁⟩
  rcases h2 with ⟨N₂, hq₂, hr₂, heq₂⟩
  let N := max N₁ N₂
  have h1N : N₁ ≤ N := Nat.le_max_left N₁ N₂
  have h2N : N₂ ≤ N := Nat.le_max_right N₁ N₂
  refine ⟨N, Nat.le_trans hp₁ h1N, Nat.le_trans hr₂ h2N, ?_⟩
  rw [← pushStageTensor_trans S MM hp₁ h1N, heq₁, pushStageTensor_trans S MM hq₁ h1N,
      ← pushStageTensor_trans S MM hq₂ h2N, heq₂, pushStageTensor_trans S MM hr₂ h2N]

private abbrev stageAdd {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M)
    (p q : StageTensor S MM) : StageTensor S MM :=
  let N := max p.level q.level
  ⟨N, (tensorAbGroup (S.mod N) MM).add
    (pushStageTensor S MM (Nat.le_max_left _ _) p.val)
    (pushStageTensor S MM (Nat.le_max_right _ _) q.val)⟩

private def stageAbGroup {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) : AbGroup (Quot (StageRel S MM)) where
  zero := Quot.mk (StageRel S MM) ⟨0, (tensorAbGroup (S.mod 0) MM).zero⟩
  add := quotLift2 (fun p q => Quot.mk (StageRel S MM) (stageAdd S MM p q))
    (fun p₁ p₂ q h => by
      rcases h with ⟨N, hp₁, hp₂, heq⟩
      let M₀ := max (max p₁.level q.level) (max (max p₂.level q.level) N)
      have h1 : max p₁.level q.level ≤ M₀ := Nat.le_max_left _ _
      have h2 : max p₂.level q.level ≤ M₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN : N ≤ M₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      apply Quot.sound
      refine ⟨M₀, h1, h2, ?_⟩
      simp only [stageAdd, pushStageTensor_add, pushStageTensor_trans]
      have hpeq : pushStageTensor S MM (Nat.le_trans (Nat.le_max_left p₁.level q.level) h1) p₁.val =
                  pushStageTensor S MM (Nat.le_trans (Nat.le_max_left p₂.level q.level) h2) p₂.val := by
        rw [← pushStageTensor_trans S MM hp₁ hN, heq, pushStageTensor_trans S MM hp₂ hN]
      rw [hpeq])
    (fun p q₁ q₂ h => by
      rcases h with ⟨N, hq₁, hq₂, heq⟩
      let M₀ := max (max p.level q₁.level) (max (max p.level q₂.level) N)
      have h1 : max p.level q₁.level ≤ M₀ := Nat.le_max_left _ _
      have h2 : max p.level q₂.level ≤ M₀ := Nat.le_trans (Nat.le_max_left _ _) (Nat.le_max_right _ _)
      have hN : N ≤ M₀ := Nat.le_trans (Nat.le_max_right _ _) (Nat.le_max_right _ _)
      apply Quot.sound
      refine ⟨M₀, h1, h2, ?_⟩
      simp only [stageAdd, pushStageTensor_add, pushStageTensor_trans]
      have hqeq : pushStageTensor S MM (Nat.le_trans (Nat.le_max_right p.level q₁.level) h1) q₁.val =
                  pushStageTensor S MM (Nat.le_trans (Nat.le_max_right p.level q₂.level) h2) q₂.val := by
        rw [← pushStageTensor_trans S MM hq₁ hN, heq, pushStageTensor_trans S MM hq₂ hN]
      rw [hqeq])
  neg := Quot.lift (fun p => Quot.mk (StageRel S MM) ⟨p.level, (tensorAbGroup (S.mod p.level) MM).neg p.val⟩)
    (fun p₁ p₂ h => by
      rcases h with ⟨N, h1, h2, heq⟩
      apply Quot.sound
      refine ⟨N, h1, h2, ?_⟩
      have hpush_neg : ∀ {a b : Nat} (hle : a ≤ b) (u : Quot (TensorRel (S.mod a) MM)),
          pushStageTensor S MM hle ((tensorAbGroup (S.mod a) MM).neg u) =
          (tensorAbGroup (S.mod b) MM).neg (pushStageTensor S MM hle u) := fun hle u =>
        ab_map_neg (tensorAbGroup (S.mod _) MM) (tensorAbGroup (S.mod _) MM)
          (pushStageTensor S MM hle) (pushStageTensor_zero S MM hle)
          (pushStageTensor_add S MM hle) u
      rw [hpush_neg h1, hpush_neg h2, heq])
  add_assoc := fun x y z =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => Quot.inductionOn z (fun r => by
      let N := max (max p.level q.level) (max q.level r.level)
      have h1 : max (max p.level q.level) r.level ≤ N := by omega
      have h2 : max p.level (max q.level r.level) ≤ N := by omega
      apply Quot.sound
      refine ⟨N, h1, h2, ?_⟩
      simp only [stageAdd, pushStageTensor_add, pushStageTensor_trans]
      exact (tensorAbGroup (S.mod N) MM).add_assoc _ _ _)))
  add_comm := fun x y =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => by
      let N := max p.level q.level
      have h1 : max p.level q.level ≤ N := Nat.le_refl _
      have h2 : max q.level p.level ≤ N := by omega
      apply Quot.sound
      refine ⟨N, h1, h2, ?_⟩
      simp only [stageAdd, pushStageTensor_add, pushStageTensor_trans]
      exact (tensorAbGroup (S.mod N) MM).add_comm _ _))
  zero_add := fun x => Quot.inductionOn x (fun p => by
    apply Quot.sound
    refine ⟨max 0 p.level, Nat.le_refl _, Nat.le_max_right 0 p.level, ?_⟩
    dsimp only [stageAdd]
    rw [pushStageTensor_refl, pushStageTensor_zero]
    exact (tensorAbGroup (S.mod (max 0 p.level)) MM).zero_add _)
  add_left_neg := fun x => Quot.inductionOn x (fun p => by
    apply Quot.sound
    refine ⟨p.level, by dsimp only [stageAdd]; omega, Nat.zero_le p.level, ?_⟩
    dsimp only [stageAdd]
    rw [pushStageTensor_add, pushStageTensor_trans, pushStageTensor_trans,
        pushStageTensor_refl, pushStageTensor_refl, pushStageTensor_zero]
    exact (tensorAbGroup (S.mod p.level) MM).add_left_neg _)

private lemma stageRel_of_quot {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {p q : StageTensor S MM}
    (hq : Quot.mk (StageRel S MM) p = Quot.mk (StageRel S MM) q) :
    StageRel S MM p q := by
  have hP : Quot.lift (StageRel S MM p)
      (fun r₁ r₂ hr => propext ⟨fun h => stageRel_trans S MM h hr,
                                fun h => stageRel_trans S MM h (stageRel_symm S MM hr)⟩)
      (Quot.mk (StageRel S MM) p) =
      Quot.lift (StageRel S MM p)
      (fun r₁ r₂ hr => propext ⟨fun h => stageRel_trans S MM h hr,
                                fun h => stageRel_trans S MM h (stageRel_symm S MM hr)⟩)
      (Quot.mk (StageRel S MM) q) := congrArg _ hq
  exact hP.mp (stageRel_refl S MM p)

private lemma pushStageTensor_d {R M : Type} {A : DGAlgebra R}
    (S : SeqDGSystem A) (MM : LeftDGMod A M) {m n : Nat} (h : m ≤ n)
    (L : List (S.carrier m × M)) :
    (rawTensorD (S.mod m) MM L).map (fun p => (transLe S h p.1, p.2)) =
    rawTensorD (S.mod n) MM (L.map (fun p => (transLe S h p.1, p.2))) := by
  induction L with
  | nil => rfl
  | cons p rest ih =>
      simp only [rawTensorD, List.flatMap_cons, List.map_append, List.map_cons, List.map_nil,
                 transLe_d S h, transLe_eps S h]
      exact congrArg (fun t =>
        [((S.mod n).d (transLe S h p.1), p.2), ((S.mod n).eps (transLe S h p.1), MM.d p.2)] ++ t) ih

private theorem isHFlat_seqColim {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (hS : ∀ n, IsHFlat (S.mod n)) : IsHFlat (mkSeqColim S) := by
  intro M MM hacyc L hL
  let ML := mkSeqColim S
  let AZ := stageAbGroup S MM
  let β_elem : SeqElem S → M → Quot (StageRel S MM) :=
    fun e m => Quot.mk (StageRel S MM) ⟨e.level, Quot.mk (TensorRel (S.mod e.level) MM) [(e.val, m)]⟩
  let β_list : List (SeqElem S) → M → Quot (StageRel S MM) :=
    fun Ls m => Ls.foldr (fun e acc => AZ.add (β_elem e m) acc) AZ.zero
  have hβ_list_append : ∀ (Ls₁ Ls₂ : List (SeqElem S)) (m : M),
      β_list (Ls₁ ++ Ls₂) m = AZ.add (β_list Ls₁ m) (β_list Ls₂ m) := by
    intro Ls₁ Ls₂ m
    induction Ls₁ with
    | nil => simp [β_list, AZ.zero_add]
    | cons e rest ih =>
        simp only [List.cons_append, β_list, List.foldr_cons] at ih ⊢
        rw [ih, AZ.add_assoc]
  have hβ_list_rel : ∀ {Ls₁ Ls₂ : List (SeqElem S)} (m : M),
      SeqColimRel S Ls₁ Ls₂ → β_list Ls₁ m = β_list Ls₂ m := by
    intro Ls₁ Ls₂ m h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    | cong_append _ _ ih₁ ih₂ =>
        rw [hβ_list_append, hβ_list_append, ih₁, ih₂]
    | comm _ _ =>
        rw [hβ_list_append, hβ_list_append, AZ.add_comm]
    | zero_at n =>
        simp only [β_list, List.foldr_cons, List.foldr_nil, ab_add_zero AZ]
        apply Quot.sound
        refine ⟨n, Nat.le_refl n, Nat.zero_le n, ?_⟩
        have hz : Quot.mk (TensorRel (S.mod n) MM) [((S.mod n).zero, m)] =
                  (tensorAbGroup (S.mod n) MM).zero :=
          Quot.sound (TensorRel.zero_left m)
        dsimp only [β_elem]
        rw [hz, pushStageTensor_zero, pushStageTensor_zero]
    | add_at n x y =>
        simp only [β_list, List.foldr_cons, List.foldr_nil, ab_add_zero AZ]
        apply Quot.sound
        refine ⟨n, Nat.le_refl n, by dsimp only [β_elem, stageAdd]; omega, ?_⟩
        dsimp only [β_elem, stageAdd]
        rw [pushStageTensor_add, pushStageTensor_trans, pushStageTensor_trans,
            pushStageTensor_refl, pushStageTensor_refl, pushStageTensor_refl]
        exact Quot.sound (TensorRel.add_left x y m)
    | step_at n x =>
        simp only [β_list, List.foldr_cons, List.foldr_nil, ab_add_zero AZ]
        apply Quot.sound
        refine ⟨n + 1, Nat.le_succ n, Nat.le_refl (n + 1), ?_⟩
        dsimp only [β_elem, pushStageTensor]
        simp only [List.map_cons, List.map_nil, transLe_succ S (Nat.le_refl n), transLe_refl]
  let β : Quot (SeqColimRel S) → M → Quot (StageRel S MM) :=
    fun q m => Quot.lift (fun Ls => β_list Ls m) (fun _ _ h => hβ_list_rel m h) q
  have hβ_zl : ∀ m, β ML.zero m = AZ.zero := fun _ => rfl
  have hβ_zr : ∀ q, β q MM.zero = AZ.zero := fun q =>
    Quot.inductionOn q (fun Ls => by
      induction Ls with
      | nil => rfl
      | cons e rest ih =>
          change AZ.add (β_elem e MM.zero) (β_list rest MM.zero) = AZ.zero
          have h0 : β_elem e MM.zero = AZ.zero := by
            apply Quot.sound
            refine ⟨e.level, Nat.le_refl _, Nat.zero_le _, ?_⟩
            have hz : Quot.mk (TensorRel (S.mod e.level) MM) [(e.val, MM.zero)] =
                      (tensorAbGroup (S.mod e.level) MM).zero :=
              Quot.sound (TensorRel.zero_right e.val)
            dsimp only [β_elem]
            rw [hz, pushStageTensor_zero, pushStageTensor_zero]
          rw [h0, AZ.zero_add]
          exact ih)
  have hβ_al : ∀ q₁ q₂ m, β (ML.add q₁ q₂) m = AZ.add (β q₁ m) (β q₂ m) := fun q₁ q₂ m =>
    Quot.inductionOn q₁ (fun Ls₁ => Quot.inductionOn q₂ (fun Ls₂ => hβ_list_append Ls₁ Ls₂ m))
  have hβ_ar : ∀ q m₁ m₂, β q (MM.add m₁ m₂) = AZ.add (β q m₁) (β q m₂) := fun q m₁ m₂ =>
    Quot.inductionOn q (fun Ls => by
      induction Ls with
      | nil => exact (AZ.zero_add AZ.zero).symm
      | cons e rest ih =>
          have he : β_elem e (MM.add m₁ m₂) = AZ.add (β_elem e m₁) (β_elem e m₂) := by
            apply Quot.sound
            refine ⟨e.level, Nat.le_refl _, by dsimp only [β_elem, stageAdd]; omega, ?_⟩
            dsimp only [β_elem, stageAdd]
            rw [pushStageTensor_add, pushStageTensor_trans, pushStageTensor_trans,
                pushStageTensor_refl, pushStageTensor_refl, pushStageTensor_refl]
            exact Quot.sound (TensorRel.add_right e.val m₁ m₂)
          change β_list rest (MM.add m₁ m₂) = AZ.add (β_list rest m₁) (β_list rest m₂) at ih
          change AZ.add (β_elem e (MM.add m₁ m₂)) (β_list rest (MM.add m₁ m₂)) =
            AZ.add (AZ.add (β_elem e m₁) (β_list rest m₁)) (AZ.add (β_elem e m₂) (β_list rest m₂))
          rw [he, ih, AZ.add_assoc, ab_add_left_comm AZ (β_elem e m₂), ← AZ.add_assoc])
  have hβ_bal : ∀ q a m, β (ML.act q a) m = β q (MM.act a m) := fun q a m =>
    Quot.inductionOn q (fun Ls => by
      induction Ls with
      | nil => rfl
      | cons e rest ih =>
          have he : β_elem ⟨e.level, (S.mod e.level).act e.val a⟩ m = β_elem e (MM.act a m) := by
            apply Quot.sound
            refine ⟨e.level, Nat.le_refl _, Nat.le_refl _, ?_⟩
            have hb : Quot.mk (TensorRel (S.mod e.level) MM) [((S.mod e.level).act e.val a, m)] =
                      Quot.mk (TensorRel (S.mod e.level) MM) [(e.val, MM.act a m)] :=
              Quot.sound (TensorRel.bal e.val a m)
            dsimp only [β_elem]; rw [hb]
          change AZ.add (β_elem ⟨e.level, (S.mod e.level).act e.val a⟩ m) _ =
            AZ.add (β_elem e (MM.act a m)) (β_list rest (MM.act a m))
          rw [he]
          exact congrArg (AZ.add _) ih)
  let stageD : Quot (StageRel S MM) → Quot (StageRel S MM) :=
    Quot.lift (fun p =>
      Quot.mk (StageRel S MM) ⟨p.level,
        Quot.lift (fun Lp => Quot.mk (TensorRel (S.mod p.level) MM) (rawTensorD (S.mod p.level) MM Lp))
          (fun _ _ hr => rawTensorD_quot (S.mod p.level) MM (Quot.sound hr)) p.val⟩)
      (fun p₁ p₂ h => by
        rcases h with ⟨N, h1, h2, heq⟩
        apply Quot.sound
        refine ⟨N, h1, h2, ?_⟩
        have hcomm : ∀ {m n : Nat} (hle : m ≤ n) (u : Quot (TensorRel (S.mod m) MM)),
            pushStageTensor S MM hle
              (Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod m) MM) (rawTensorD (S.mod m) MM Lu))
                (fun _ _ hr => rawTensorD_quot (S.mod m) MM (Quot.sound hr)) u) =
            Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod n) MM) (rawTensorD (S.mod n) MM Lu))
              (fun _ _ hr => rawTensorD_quot (S.mod n) MM (Quot.sound hr))
              (pushStageTensor S MM hle u) := fun hle u =>
          Quot.inductionOn u (fun Lu => congrArg (Quot.mk (TensorRel (S.mod _) MM)) (pushStageTensor_d S MM hle Lu))
        rw [hcomm h1, hcomm h2, heq])
  have hstageD_add : ∀ x y, stageD (AZ.add x y) = AZ.add (stageD x) (stageD y) := fun x y =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => by
      apply Quot.sound
      refine ⟨max p.level q.level, Nat.le_refl _, Nat.le_refl _, ?_⟩
      have hcomm : ∀ {m n : Nat} (hle : m ≤ n) (u : Quot (TensorRel (S.mod m) MM)),
          pushStageTensor S MM hle
            (Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod m) MM) (rawTensorD (S.mod m) MM Lu))
              (fun _ _ hr => rawTensorD_quot (S.mod m) MM (Quot.sound hr)) u) =
          Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod n) MM) (rawTensorD (S.mod n) MM Lu))
            (fun _ _ hr => rawTensorD_quot (S.mod n) MM (Quot.sound hr))
            (pushStageTensor S MM hle u) := fun hle u =>
        Quot.inductionOn u (fun Lu => congrArg (Quot.mk (TensorRel (S.mod _) MM)) (pushStageTensor_d S MM hle Lu))
      have hd_add : ∀ (n : Nat) (u v : Quot (TensorRel (S.mod n) MM)),
          Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod n) MM) (rawTensorD (S.mod n) MM Lu))
            (fun _ _ hr => rawTensorD_quot (S.mod n) MM (Quot.sound hr))
            ((tensorAbGroup (S.mod n) MM).add u v) =
          (tensorAbGroup (S.mod n) MM).add
            (Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod n) MM) (rawTensorD (S.mod n) MM Lu))
              (fun _ _ hr => rawTensorD_quot (S.mod n) MM (Quot.sound hr)) u)
            (Quot.lift (fun Lu => Quot.mk (TensorRel (S.mod n) MM) (rawTensorD (S.mod n) MM Lu))
              (fun _ _ hr => rawTensorD_quot (S.mod n) MM (Quot.sound hr)) v) := fun n u v =>
        Quot.inductionOn u (fun _ => Quot.inductionOn v (fun _ =>
          congrArg (Quot.mk (TensorRel (S.mod n) MM)) List.flatMap_append))
      dsimp only [stageAdd]
      rw [pushStageTensor_refl, pushStageTensor_refl, hcomm, hcomm, hd_add]))
  have hPhi_d : ∀ Ls : List (Quot (SeqColimRel S) × M),
      tensorLiftRaw AZ β (rawTensorD ML MM Ls) = stageD (tensorLiftRaw AZ β Ls) := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        simp only [rawTensorD, List.flatMap_cons, tensorLiftRaw, List.foldr_cons,
                   List.cons_append, List.nil_append] at ih ⊢
        rw [hstageD_add, ← ih]
        have hp_d : AZ.add (β (ML.d p.1) p.2) (β (ML.eps p.1) (MM.d p.2)) = stageD (β p.1 p.2) := by
          refine Quot.inductionOn p.1 (fun Es => ?_)
          induction Es with
          | nil => exact AZ.zero_add AZ.zero
          | cons e erest eih =>
              have he_d : AZ.add (β_elem ⟨e.level, (S.mod e.level).d e.val⟩ p.2)
                  (β_elem ⟨e.level, (S.mod e.level).eps e.val⟩ (MM.d p.2)) =
                  stageD (β_elem e p.2) := by
                apply Quot.sound
                refine ⟨e.level, by dsimp only [β_elem, stageAdd]; omega, Nat.le_refl e.level, ?_⟩
                dsimp only [β_elem, stageAdd]
                rw [pushStageTensor_add, pushStageTensor_trans, pushStageTensor_trans,
                    pushStageTensor_refl, pushStageTensor_refl, pushStageTensor_refl]
                rfl
              change AZ.add
                (AZ.add (β_elem ⟨e.level, (S.mod e.level).d e.val⟩ p.2)
                  (β (ML.d (Quot.mk (SeqColimRel S) erest)) p.2))
                (AZ.add (β_elem ⟨e.level, (S.mod e.level).eps e.val⟩ (MM.d p.2))
                  (β (ML.eps (Quot.mk (SeqColimRel S) erest)) (MM.d p.2))) =
                stageD (AZ.add (β_elem e p.2) (β_list erest p.2))
              rw [hstageD_add, ← eih, ← he_d, AZ.add_assoc,
                  ab_add_left_comm AZ (β (ML.d (Quot.mk (SeqColimRel S) erest)) p.2),
                  ← AZ.add_assoc]
        rw [← AZ.add_assoc, hp_d]
  let Psi : Quot (StageRel S MM) → Quot (TensorRel ML MM) :=
    Quot.lift (fun p =>
      Quot.lift (fun Lp => Quot.mk (TensorRel ML MM)
          (Lp.map (fun q => (Quot.mk (SeqColimRel S) [⟨p.level, q.1⟩], q.2))))
        (fun _ _ hr => tensor_map_left_quot (S.mod p.level) ML MM
          (fun x => Quot.mk (SeqColimRel S) [⟨p.level, x⟩])
          (Quot.sound (SeqColimRel.zero_at p.level))
          (fun x y => Quot.sound (SeqColimRel.add_at p.level x y))
          (fun _ _ => rfl) (Quot.sound hr)) p.val)
      (fun p₁ p₂ h => by
        rcases h with ⟨N, h1, h2, heq⟩
        have hpush_psi : ∀ {m n : Nat} (hle : m ≤ n) (u : Quot (TensorRel (S.mod m) MM)),
            Quot.lift (fun Ln => Quot.mk (TensorRel ML MM)
                (Ln.map (fun q => (Quot.mk (SeqColimRel S) [⟨n, q.1⟩], q.2))))
              (fun _ _ hr => tensor_map_left_quot (S.mod n) ML MM
                (fun x => Quot.mk (SeqColimRel S) [⟨n, x⟩])
                (Quot.sound (SeqColimRel.zero_at n))
                (fun x y => Quot.sound (SeqColimRel.add_at n x y))
                (fun _ _ => rfl) (Quot.sound hr))
              (pushStageTensor S MM hle u) =
            Quot.lift (fun Lm => Quot.mk (TensorRel ML MM)
                (Lm.map (fun q => (Quot.mk (SeqColimRel S) [⟨m, q.1⟩], q.2))))
              (fun _ _ hr => tensor_map_left_quot (S.mod m) ML MM
                (fun x => Quot.mk (SeqColimRel S) [⟨m, x⟩])
                (Quot.sound (SeqColimRel.zero_at m))
                (fun x y => Quot.sound (SeqColimRel.add_at m x y))
                (fun _ _ => rfl) (Quot.sound hr)) u := fun hle u =>
          Quot.inductionOn u (fun Lm => by
            apply congrArg (Quot.mk (TensorRel ML MM))
            induction Lm with
            | nil => rfl
            | cons q rest ih =>
                simp only [List.map_cons, seqColim_stage_eq S hle]
                exact congrArg (List.cons _) ih)
        rw [← hpush_psi h1, ← hpush_psi h2, heq])
  have hPsi_add : ∀ x y, Psi (AZ.add x y) = (tensorAbGroup ML MM).add (Psi x) (Psi y) := fun x y =>
    Quot.inductionOn x (fun p => Quot.inductionOn y (fun q => by
      have hpush_psi : ∀ {m n : Nat} (hle : m ≤ n) (u : Quot (TensorRel (S.mod m) MM)),
          Psi (Quot.mk (StageRel S MM) ⟨n, pushStageTensor S MM hle u⟩) =
          Psi (Quot.mk (StageRel S MM) ⟨m, u⟩) := fun hle u =>
        Quot.inductionOn u (fun Lm => by
          apply congrArg (Quot.mk (TensorRel ML MM))
          induction Lm with
          | nil => rfl
          | cons a rest ih =>
              simp only [List.map_cons, seqColim_stage_eq S hle]
              exact congrArg (List.cons _) ih)
      have hpsi_stage_add : ∀ (n : Nat) (u v : Quot (TensorRel (S.mod n) MM)),
          Psi (Quot.mk (StageRel S MM) ⟨n, (tensorAbGroup (S.mod n) MM).add u v⟩) =
          (tensorAbGroup ML MM).add
            (Psi (Quot.mk (StageRel S MM) ⟨n, u⟩))
            (Psi (Quot.mk (StageRel S MM) ⟨n, v⟩)) := fun n u v =>
        Quot.inductionOn u (fun _ => Quot.inductionOn v (fun _ =>
          congrArg (Quot.mk (TensorRel ML MM)) List.map_append))
      change Psi (Quot.mk (StageRel S MM) (stageAdd S MM p q)) = _
      simp only [stageAdd]
      rw [hpsi_stage_add, hpush_psi, hpush_psi]))
  have hPsi_Phi : ∀ Ls : List (Quot (SeqColimRel S) × M),
      Psi (tensorLiftRaw AZ β Ls) = Quot.mk (TensorRel ML MM) Ls := by
    intro Ls
    induction Ls with
    | nil => rfl
    | cons p rest ih =>
        rcases p with ⟨q, m⟩
        simp only [tensorLiftRaw, List.foldr_cons] at ih ⊢
        rw [hPsi_add, ih]
        have hp_inv : Psi (β q m) = Quot.mk (TensorRel ML MM) [(q, m)] := by
          refine Quot.inductionOn q (fun Es => ?_)
          induction Es with
          | nil => exact (Quot.sound (TensorRel.zero_left m)).symm
          | cons e erest eih =>
              change Psi (AZ.add (β_elem e m) (β_list erest m)) = _
              rw [hPsi_add, eih]
              have hadd : Quot.mk (SeqColimRel S) (e :: erest) =
                  ML.add (Quot.mk (SeqColimRel S) [e]) (Quot.mk (SeqColimRel S) erest) := rfl
              rw [hadd]
              exact (Quot.sound (TensorRel.add_left (MF := ML) (MM := MM)
                (Quot.mk (SeqColimRel S) [e]) (Quot.mk (SeqColimRel S) erest) m)).symm
        rw [hp_inv]
        rfl
  -- Now pull `tensorLiftRaw AZ β L` to a concrete stage representative `p₀`
  have hPhi_d0 : stageD (tensorLiftRaw AZ β L) = AZ.zero := by
    rw [← hPhi_d L]
    exact tensorLiftRaw_eq_of_quot ML MM AZ β hβ_zl hβ_zr hβ_al hβ_ar hβ_bal hL
  rcases Quot.exists_rep (tensorLiftRaw AZ β L) with ⟨p₀, hp₀⟩
  rcases Quot.exists_rep p₀.val with ⟨Lp₀, hLp₀⟩
  rw [← hp₀] at hPhi_d0
  have hrel0 : StageRel S MM
      ⟨p₀.level, Quot.mk (TensorRel (S.mod p₀.level) MM) (rawTensorD (S.mod p₀.level) MM Lp₀)⟩
      ⟨0, (tensorAbGroup (S.mod 0) MM).zero⟩ := by
    apply stageRel_of_quot S MM
    simpa [stageD, AZ, stageAbGroup, ← hLp₀] using hPhi_d0
  rcases hrel0 with ⟨N, hN, _, hNeq⟩
  let LN : List (S.carrier N × M) := Lp₀.map (fun q => (transLe S hN q.1, q.2))
  have hLN_d0 : Quot.mk (TensorRel (S.mod N) MM) (rawTensorD (S.mod N) MM LN) =
      Quot.mk (TensorRel (S.mod N) MM) [] := by
    rw [← pushStageTensor_d S MM hN Lp₀]
    exact hNeq
  rcases hS N M MM hacyc LN hLN_d0 with ⟨KN, hKN⟩
  let K : List (Quot (SeqColimRel S) × M) :=
    KN.map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2))
  refine ⟨K, ?_⟩
  have hK_d_gen : ∀ Ks : List (S.carrier N × M),
      rawTensorD ML MM (Ks.map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2))) =
      (rawTensorD (S.mod N) MM Ks).map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2)) := by
    intro Ks
    induction Ks with
    | nil => rfl
    | cons q rest ih =>
        simp only [List.map_cons, rawTensorD, List.flatMap_cons, List.map_append, List.map_nil] at ih ⊢
        exact congrArg (fun t =>
          [(Quot.mk (SeqColimRel S) [⟨N, (S.mod N).d q.1⟩], q.2),
           (Quot.mk (SeqColimRel S) [⟨N, (S.mod N).eps q.1⟩], MM.d q.2)] ++ t) ih
  have hK_d := hK_d_gen KN
  rw [hK_d]
  have hstep1 : Quot.mk (TensorRel ML MM)
      ((rawTensorD (S.mod N) MM KN).map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2))) =
      Quot.mk (TensorRel ML MM) (LN.map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2))) :=
    tensor_map_left_quot (S.mod N) ML MM
      (fun x => Quot.mk (SeqColimRel S) [⟨N, x⟩])
      (Quot.sound (SeqColimRel.zero_at N))
      (fun x y => Quot.sound (SeqColimRel.add_at N x y))
      (fun _ _ => rfl) hKN
  have hstep2 : Quot.mk (TensorRel ML MM) (LN.map (fun q => (Quot.mk (SeqColimRel S) [⟨N, q.1⟩], q.2))) =
      Psi (Quot.mk (StageRel S MM) p₀) := by
    have hN' : p₀.level ≤ N := hN
    have hst : StageRel S MM ⟨N, pushStageTensor S MM hN' p₀.val⟩ p₀ :=
      ⟨N, Nat.le_refl N, hN', pushStageTensor_refl S MM (pushStageTensor S MM hN' p₀.val)⟩
    have hpsi_eq : Psi (Quot.mk (StageRel S MM) ⟨N, pushStageTensor S MM hN' p₀.val⟩) =
        Psi (Quot.mk (StageRel S MM) p₀) :=
      congrArg Psi (Quot.sound hst)
    simpa [Psi, LN, ← hLp₀, pushStageTensor] using hpsi_eq
  rw [hstep1, hstep2, hp₀, hPsi_Phi]

-- ============================================================
-- Part 7: Non-Triviality Witness (ℤ/2ℤ is NOT h-flat over ℤ)
-- ============================================================

/-- The exact sequence `0 → ℤ →[·2] ℤ → ℤ/2ℤ → 0` as an acyclic left `ℤ`-DG-module. -/
private def z2ResMod : LeftDGMod intDGAlgebra (Int × Int × Bool) where
  zero := (0, 0, false)
  add := fun p q => (p.1 + q.1, p.2.1 + q.2.1, xor p.2.2 q.2.2)
  neg := fun p => (-p.1, -p.2.1, p.2.2)
  add_assoc := fun p q r => Prod.ext (Int.add_assoc _ _ _)
    (Prod.ext (Int.add_assoc _ _ _) (by cases p.2.2 <;> cases q.2.2 <;> cases r.2.2 <;> rfl))
  add_comm := fun p q => Prod.ext (Int.add_comm _ _)
    (Prod.ext (Int.add_comm _ _) (by cases p.2.2 <;> cases q.2.2 <;> rfl))
  zero_add := fun p => Prod.ext (Int.zero_add _)
    (Prod.ext (Int.zero_add _) (by cases p.2.2 <;> rfl))
  add_left_neg := fun p => Prod.ext (Int.add_left_neg _)
    (Prod.ext (Int.add_left_neg _) (by cases p.2.2 <;> rfl))
  d := fun p => (0, 2 * p.1, decide (p.2.1 % 2 ≠ 0))
  d_zero := rfl
  d_add := fun p q => Prod.ext rfl (Prod.ext (by dsimp only; omega) (by
    have hadd : (p.2.1 + q.2.1) % 2 = ((p.2.1 % 2) + (q.2.1 % 2)) % 2 := Int.add_emod p.2.1 q.2.1 2
    have ha : p.2.1 % 2 = 0 ∨ p.2.1 % 2 = 1 := by omega
    have hb : q.2.1 % 2 = 0 ∨ q.2.1 % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hadd, ha, hb]))
  d_comp := fun p => Prod.ext rfl (Prod.ext rfl (by
    have h : (2 * p.1) % 2 = 0 := by omega
    simp [h]))
  act := fun a p => (a * p.1, a * p.2.1, if a % 2 = 0 then false else p.2.2)
  act_one := fun p => Prod.ext (Int.one_mul _) (Prod.ext (Int.one_mul _) (by cases p.2.2 <;> rfl))
  act_mul := fun a b p => by
    dsimp only [intDGAlgebra]
    refine Prod.ext (Int.mul_assoc _ _ _) (Prod.ext (Int.mul_assoc _ _ _) ?_)
    have hmul : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmul, ha, hb]
  act_add_left := fun a b p => by
    dsimp only [intDGAlgebra]
    refine Prod.ext (Int.add_mul _ _ _) (Prod.ext (Int.add_mul _ _ _) ?_)
    have hadd : (a + b) % 2 = ((a % 2) + (b % 2)) % 2 := Int.add_emod a b 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases p.2.2 <;> simp [hadd, ha, hb]
  act_add_right := fun a p q => Prod.ext (Int.mul_add _ _ _) (Prod.ext (Int.mul_add _ _ _) (by
    by_cases ha : a % 2 = 0 <;> simp [ha]))
  d_act := fun a p => by
    dsimp only [intDGAlgebra, id]
    refine Prod.ext (by dsimp only; omega) (Prod.ext (by dsimp only; rw [Int.zero_mul, Int.zero_add, ← Int.mul_assoc, Int.mul_comm 2 a, Int.mul_assoc]) ?_)
    have hmul : (a * p.2.1) % 2 = ((a % 2) * (p.2.1 % 2)) % 2 := Int.mul_emod a p.2.1 2
    have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
    have hb : p.2.1 % 2 = 0 ∨ p.2.1 % 2 = 1 := by omega
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmul, ha, hb]

private lemma z2ResMod_acyclic : IsAcyclic z2ResMod.toChainComplex := by
  intro ⟨a, b, c⟩ h
  have ha : a = 0 := by
    have h2 : 2 * a = 0 := congrArg (fun p => p.2.1) h
    omega
  have hb : b % 2 = 0 := by
    have h3 : decide (b % 2 ≠ 0) = false := congrArg (fun p => p.2.2) h
    have : ¬ (b % 2 ≠ 0) := of_decide_eq_false h3
    omega
  refine ⟨(b / 2, if c then 1 else 0, false), ?_⟩
  refine Prod.ext ha.symm (Prod.ext (by dsimp only [z2ResMod]; omega) ?_)
  cases c <;> rfl

private theorem not_isHFlat_zmod2 : ¬ IsHFlat zmod2RightDGMod := by
  intro hf
  let L : List (Bool × (Int × Int × Bool)) := [(true, (1, 0, false))]
  have hL_d0 : Quot.mk (TensorRel zmod2RightDGMod z2ResMod) (rawTensorD zmod2RightDGMod z2ResMod L) =
      Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [] := by
    have h1 : rawTensorD zmod2RightDGMod z2ResMod L =
        [(false, (1, 0, false)), (true, (0, 2, false))] := rfl
    rw [h1]
    have h2 : (0, 2, false) = z2ResMod.act 2 (0, 1, false) := rfl
    have h3 : Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [(true, (0, 2, false))] =
        Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [] := by
      rw [h2]
      have hb := TensorRel.symm (TensorRel.bal (MF := zmod2RightDGMod) (MM := z2ResMod) true 2 (0, 1, false))
      have hz : zmod2RightDGMod.act true 2 = false := rfl
      rw [hz] at hb
      exact Quot.sound (TensorRel.trans hb (TensorRel.zero_left (0, 1, false)))
    calc Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [(false, (1, 0, false)), (true, (0, 2, false))]
        = (tensorAbGroup zmod2RightDGMod z2ResMod).add
            (Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [(false, (1, 0, false))])
            (Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [(true, (0, 2, false))]) := rfl
      _ = (tensorAbGroup zmod2RightDGMod z2ResMod).add
            (Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [])
            (Quot.mk (TensorRel zmod2RightDGMod z2ResMod) []) := by
              have h0 : Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [(false, (1, 0, false))] =
                  Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [] :=
                Quot.sound (TensorRel.zero_left (MF := zmod2RightDGMod) (MM := z2ResMod) (1, 0, false))
              rw [h0, h3]
      _ = Quot.mk (TensorRel zmod2RightDGMod z2ResMod) [] := rfl
  rcases hf (Int × Int × Bool) z2ResMod z2ResMod_acyclic L hL_d0 with ⟨K, hK⟩
  let boolAb : AbGroup Bool :=
    { zero := false, add := xor, neg := id,
      add_assoc := fun x y z => by cases x <;> cases y <;> cases z <;> rfl,
      add_comm := fun x y => by cases x <;> cases y <;> rfl,
      zero_add := fun x => by cases x <;> rfl,
      add_left_neg := fun x => by cases x <;> rfl }
  let ψ : Bool → (Int × Int × Bool) → Bool := fun u p => u && decide (p.1 % 2 ≠ 0)
  have hψ_eq := tensorLiftRaw_eq_of_quot zmod2RightDGMod z2ResMod boolAb ψ
    (fun _ => rfl)
    (fun _ => by simp [ψ, z2ResMod, boolAb])
    (fun x₁ x₂ p => by dsimp only [ψ, zmod2RightDGMod, boolAb]; cases x₁ <;> cases x₂ <;> cases decide (p.1 % 2 ≠ 0) <;> rfl)
    (fun u p q => by
      dsimp only [ψ, z2ResMod, boolAb]
      have hadd : (p.1 + q.1) % 2 = ((p.1 % 2) + (q.1 % 2)) % 2 := Int.add_emod p.1 q.1 2
      have ha : p.1 % 2 = 0 ∨ p.1 % 2 = 1 := by omega
      have hb : q.1 % 2 = 0 ∨ q.1 % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases u <;> simp [hadd, ha, hb])
    (fun u a p => by
      dsimp only [ψ, zmod2RightDGMod, z2ResMod]
      have hmul : (a * p.1) % 2 = ((a % 2) * (p.1 % 2)) % 2 := Int.mul_emod a p.1 2
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hb : p.1 % 2 = 0 ∨ p.1 % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases u <;> simp [hmul, ha, hb])
    hK
  have hψ_d : ∀ Ks : List (Bool × (Int × Int × Bool)),
      tensorLiftRaw boolAb ψ (rawTensorD zmod2RightDGMod z2ResMod Ks) = false := by
    intro Ks
    induction Ks with
    | nil => rfl
    | cons p rest ih =>
        simp only [rawTensorD, List.flatMap_cons, tensorLiftRaw, List.foldr_cons,
                   List.cons_append, List.nil_append, zmod2RightDGMod, z2ResMod, ψ, boolAb] at ih ⊢
        simpa using ih
  rw [hψ_d K] at hψ_eq
  have hψ_L : tensorLiftRaw boolAb ψ L = true := rfl
  rw [hψ_L] at hψ_eq
  cases hψ_eq

-- ============================================================
-- Main Solution
-- ============================================================

end OMA.S_mo_40036

theorem OMA.solution : type_of% @OMA.S_mo_40036.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, OMA.S_mo_40036.not_isHFlat_zmod2⟩
  · intro R A
    exact OMA.S_mo_40036.isHFlat_free A
  · intro R F A MF hF
    exact ⟨OMA.S_mo_40036.mkShift MF, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      OMA.S_mo_40036.isHFlat_shift MF hF⟩
  · intro R F G A MF MG f hF hG
    exact ⟨OMA.S_mo_40036.mkCone f, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      OMA.S_mo_40036.isHFlat_cone f hF hG⟩
  · intro R F G A MF MG E hF
    exact OMA.S_mo_40036.isHFlat_of_homotopyEquiv E hF
  · intro R A S hS
    exact ⟨OMA.S_mo_40036.mkSeqColim S, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      OMA.S_mo_40036.isHFlat_seqColim S hS⟩

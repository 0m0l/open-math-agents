import OMAStatements.S_mo_40036

namespace OMA_mo_40036

open OMA.S_mo_40036

-- Section 1: Elementary AbGroup / DGAlgebra / TensorRel helpers

private lemma ab_add_zero {G : Type} (A : AbGroup G) (x : G) : A.add x A.zero = x := by
  rw [A.add_comm, A.zero_add]

private lemma ab_add_right_neg {G : Type} (A : AbGroup G) (x : G) : A.add x (A.neg x) = A.zero := by
  rw [A.add_comm, A.add_left_neg]

private lemma ab_neg_zero {G : Type} (A : AbGroup G) : A.neg A.zero = A.zero := by
  have h := A.add_left_neg A.zero
  rw [ab_add_zero] at h
  exact h

private lemma ab_neg_neg {G : Type} (A : AbGroup G) (x : G) : A.neg (A.neg x) = x := by
  calc A.neg (A.neg x)
    _ = A.add (A.neg (A.neg x)) A.zero := (ab_add_zero A _).symm
    _ = A.add (A.neg (A.neg x)) (A.add (A.neg x) x) := by rw [A.add_left_neg]
    _ = A.add (A.add (A.neg (A.neg x)) (A.neg x)) x := (A.add_assoc _ _ _).symm
    _ = A.add A.zero x := by rw [A.add_left_neg]
    _ = x := A.zero_add x

private lemma ab_neg_add {G : Type} (A : AbGroup G) (x y : G) :
    A.neg (A.add x y) = A.add (A.neg x) (A.neg y) := by
  have h0 : A.add (A.add x y) (A.add (A.neg x) (A.neg y)) = A.zero := by
    calc A.add (A.add x y) (A.add (A.neg x) (A.neg y))
      _ = A.add (A.add (A.add x y) (A.neg x)) (A.neg y) := (A.add_assoc _ _ _).symm
      _ = A.add (A.add (A.add y x) (A.neg x)) (A.neg y) := by rw [A.add_comm x y]
      _ = A.add (A.add y (A.add x (A.neg x))) (A.neg y) := by rw [A.add_assoc y x]
      _ = A.add (A.add y A.zero) (A.neg y) := by rw [ab_add_right_neg]
      _ = A.add y (A.neg y) := by rw [ab_add_zero]
      _ = A.zero := ab_add_right_neg A y
  calc A.neg (A.add x y)
    _ = A.add (A.neg (A.add x y)) A.zero := (ab_add_zero A _).symm
    _ = A.add (A.neg (A.add x y)) (A.add (A.add x y) (A.add (A.neg x) (A.neg y))) := by rw [h0]
    _ = A.add (A.add (A.neg (A.add x y)) (A.add x y)) (A.add (A.neg x) (A.neg y)) := (A.add_assoc _ _ _).symm
    _ = A.add A.zero (A.add (A.neg x) (A.neg y)) := by rw [A.add_left_neg]
    _ = A.add (A.neg x) (A.neg y) := A.zero_add _

private lemma ab_eq_of_add_neg {G : Type} (A : AbGroup G) (x y : G)
    (h : A.add x (A.neg y) = A.zero) : x = y := by
  calc x = A.add x A.zero := (ab_add_zero A x).symm
    _ = A.add x (A.add (A.neg y) y) := by rw [A.add_left_neg]
    _ = A.add (A.add x (A.neg y)) y := (A.add_assoc _ _ _).symm
    _ = A.add A.zero y := by rw [h]
    _ = y := A.zero_add y

private lemma cc_d_neg {C : Type} (X : ChainComplex C) (x : C) : X.d (X.neg x) = X.neg (X.d x) := by
  have h : X.add (X.d (X.neg x)) (X.d x) = X.zero := by
    rw [← X.d_add, X.add_left_neg, X.d_zero]
  calc X.d (X.neg x)
    _ = X.add (X.d (X.neg x)) X.zero := (ab_add_zero X.toAbGroup _).symm
    _ = X.add (X.d (X.neg x)) (X.add (X.d x) (X.neg (X.d x))) := by rw [ab_add_right_neg X.toAbGroup]
    _ = X.add (X.add (X.d (X.neg x)) (X.d x)) (X.neg (X.d x)) := (X.add_assoc _ _ _).symm
    _ = X.add X.zero (X.neg (X.d x)) := by rw [h]
    _ = X.neg (X.d x) := X.zero_add _

private lemma rdg_eps_neg {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) (x : F) :
    MF.eps (MF.neg x) = MF.neg (MF.eps x) := by
  have h : MF.add (MF.eps (MF.neg x)) (MF.eps x) = MF.zero := by
    rw [← MF.eps_add, MF.add_left_neg, MF.eps_zero]
  calc MF.eps (MF.neg x)
    _ = MF.add (MF.eps (MF.neg x)) MF.zero := (ab_add_zero MF.toAbGroup _).symm
    _ = MF.add (MF.eps (MF.neg x)) (MF.add (MF.eps x) (MF.neg (MF.eps x))) := by rw [ab_add_right_neg MF.toAbGroup]
    _ = MF.add (MF.add (MF.eps (MF.neg x)) (MF.eps x)) (MF.neg (MF.eps x)) := (MF.add_assoc _ _ _).symm
    _ = MF.add MF.zero (MF.neg (MF.eps x)) := by rw [h]
    _ = MF.neg (MF.eps x) := MF.zero_add _

private lemma rdg_act_zero_left {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) (a : R) :
    MF.act MF.zero a = MF.zero := by
  have h : MF.add (MF.act MF.zero a) (MF.act MF.zero a) = MF.act MF.zero a := by
    rw [← MF.act_add_left, MF.zero_add]
  apply ab_eq_of_add_neg MF.toAbGroup
  rw [ab_neg_zero MF.toAbGroup, ab_add_zero MF.toAbGroup]
  calc MF.act MF.zero a
    _ = MF.add (MF.act MF.zero a) MF.zero := (ab_add_zero MF.toAbGroup _).symm
    _ = MF.add (MF.act MF.zero a) (MF.add (MF.act MF.zero a) (MF.neg (MF.act MF.zero a))) := by
          rw [ab_add_right_neg MF.toAbGroup]
    _ = MF.add (MF.add (MF.act MF.zero a) (MF.act MF.zero a)) (MF.neg (MF.act MF.zero a)) :=
          (MF.add_assoc _ _ _).symm
    _ = MF.add (MF.act MF.zero a) (MF.neg (MF.act MF.zero a)) := by rw [h]
    _ = MF.zero := ab_add_right_neg MF.toAbGroup _

private lemma rdg_act_neg_left {R F : Type} {A : DGAlgebra R} (MF : RightDGMod A F) (x : F) (a : R) :
    MF.act (MF.neg x) a = MF.neg (MF.act x a) := by
  have h : MF.add (MF.act (MF.neg x) a) (MF.act x a) = MF.zero := by
    rw [← MF.act_add_left, MF.add_left_neg, rdg_act_zero_left]
  calc MF.act (MF.neg x) a
    _ = MF.add (MF.act (MF.neg x) a) MF.zero := (ab_add_zero MF.toAbGroup _).symm
    _ = MF.add (MF.act (MF.neg x) a) (MF.add (MF.act x a) (MF.neg (MF.act x a))) := by
          rw [ab_add_right_neg MF.toAbGroup]
    _ = MF.add (MF.add (MF.act (MF.neg x) a) (MF.act x a)) (MF.neg (MF.act x a)) :=
          (MF.add_assoc _ _ _).symm
    _ = MF.add MF.zero (MF.neg (MF.act x a)) := by rw [h]
    _ = MF.neg (MF.act x a) := MF.zero_add _

private lemma ldg_act_zero_left {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M) (m : M) :
    MM.act A.zero m = MM.zero := by
  have h : MM.add (MM.act A.zero m) (MM.act A.zero m) = MM.act A.zero m := by
    rw [← MM.act_add_left, A.zero_add]
  calc MM.act A.zero m
    _ = MM.add (MM.act A.zero m) MM.zero := (ab_add_zero MM.toAbGroup _).symm
    _ = MM.add (MM.act A.zero m) (MM.add (MM.act A.zero m) (MM.neg (MM.act A.zero m))) := by
          rw [ab_add_right_neg MM.toAbGroup]
    _ = MM.add (MM.add (MM.act A.zero m) (MM.act A.zero m)) (MM.neg (MM.act A.zero m)) :=
          (MM.add_assoc _ _ _).symm
    _ = MM.add (MM.act A.zero m) (MM.neg (MM.act A.zero m)) := by rw [h]
    _ = MM.zero := ab_add_right_neg MM.toAbGroup _

private lemma ldg_act_zero_right {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M) (a : R) :
    MM.act a MM.zero = MM.zero := by
  have h : MM.add (MM.act a MM.zero) (MM.act a MM.zero) = MM.act a MM.zero := by
    rw [← MM.act_add_right, MM.zero_add]
  calc MM.act a MM.zero
    _ = MM.add (MM.act a MM.zero) MM.zero := (ab_add_zero MM.toAbGroup _).symm
    _ = MM.add (MM.act a MM.zero) (MM.add (MM.act a MM.zero) (MM.neg (MM.act a MM.zero))) := by
          rw [ab_add_right_neg MM.toAbGroup]
    _ = MM.add (MM.add (MM.act a MM.zero) (MM.act a MM.zero)) (MM.neg (MM.act a MM.zero)) :=
          (MM.add_assoc _ _ _).symm
    _ = MM.add (MM.act a MM.zero) (MM.neg (MM.act a MM.zero)) := by rw [h]
    _ = MM.zero := ab_add_right_neg MM.toAbGroup _

private lemma dgHom_map_neg {R F G : Type} {A : DGAlgebra R}
    {MF : RightDGMod A F} {MG : RightDGMod A G} (f : DGModHom MF MG) (x : F) :
    f.toFun (MF.neg x) = MG.neg (f.toFun x) := by
  have h : MG.add (f.toFun (MF.neg x)) (f.toFun x) = MG.zero := by
    rw [← f.map_add, MF.add_left_neg, f.map_zero]
  calc f.toFun (MF.neg x)
    _ = MG.add (f.toFun (MF.neg x)) MG.zero := (ab_add_zero MG.toAbGroup _).symm
    _ = MG.add (f.toFun (MF.neg x)) (MG.add (f.toFun x) (MG.neg (f.toFun x))) := by
          rw [ab_add_right_neg MG.toAbGroup]
    _ = MG.add (MG.add (f.toFun (MF.neg x)) (f.toFun x)) (MG.neg (f.toFun x)) :=
          (MG.add_assoc _ _ _).symm
    _ = MG.add MG.zero (MG.neg (f.toFun x)) := by rw [h]
    _ = MG.neg (f.toFun x) := MG.zero_add _

-- TensorRel equivalence and basic operations
private lemma tensorRel_equiv {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) :
    Equivalence (TensorRel MF MM) :=
  ⟨TensorRel.refl, TensorRel.symm, TensorRel.trans⟩

private lemma tensorRel_iff_quot {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L₁ L₂ : List (F × M)) :
    Quot.mk (TensorRel MF MM) L₁ = Quot.mk (TensorRel MF MM) L₂ ↔ TensorRel MF MM L₁ L₂ := by
  constructor
  · intro h
    let S : Setoid (List (F × M)) := ⟨TensorRel MF MM, tensorRel_equiv MF MM⟩
    exact Quotient.exact (s := S) h
  · exact Quot.sound

private def negTensorList {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (L : List (F × M)) : List (F × M) :=
  L.map (fun p => (MF.neg p.1, p.2))

private lemma tensorRel_append_neg {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L : List (F × M)) :
    TensorRel MF MM (L ++ negTensorList MF L) [] := by
  induction L with
  | nil => exact TensorRel.refl []
  | cons p tl ih =>
    have hpair : TensorRel MF MM [p, (MF.neg p.1, p.2)] [] :=
      TensorRel.trans (TensorRel.symm (TensorRel.add_left p.1 (MF.neg p.1) p.2))
        (by rw [ab_add_right_neg MF.toAbGroup]; exact TensorRel.zero_left p.2)
    have h1 : TensorRel MF MM ((p :: tl) ++ negTensorList MF (p :: tl))
        ([p, (MF.neg p.1, p.2)] ++ (tl ++ negTensorList MF tl)) := by
      simp only [negTensorList, List.map_cons, List.cons_append]
      have hcomm : TensorRel MF MM (tl ++ ((MF.neg p.1, p.2) :: tl.map (fun q => (MF.neg q.1, q.2))))
          ([(MF.neg p.1, p.2)] ++ (tl ++ tl.map (fun q => (MF.neg q.1, q.2)))) :=
        TensorRel.trans (TensorRel.comm tl ((MF.neg p.1, p.2) :: tl.map (fun q => (MF.neg q.1, q.2))))
          (TensorRel.cong_append (TensorRel.refl [(MF.neg p.1, p.2)])
            (TensorRel.comm (tl.map (fun q => (MF.neg q.1, q.2))) tl))
      exact TensorRel.cong_append (TensorRel.refl [p]) hcomm
    exact TensorRel.trans h1 (TensorRel.cong_append hpair ih)

private lemma tensorRel_neg_cong {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ : List (F × M)}
    (h : TensorRel MF MM L₁ L₂) :
    TensorRel MF MM (negTensorList MF L₁) (negTensorList MF L₂) := by
  induction h with
  | refl L => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | cong_append _ _ ih1 ih2 =>
    simp only [negTensorList, List.map_append]
    exact TensorRel.cong_append ih1 ih2
  | comm L₁ L₂ =>
    simp only [negTensorList, List.map_append]
    exact TensorRel.comm _ _
  | zero_left m =>
    simp only [negTensorList, List.map_cons, List.map_nil, ab_neg_zero MF.toAbGroup]
    exact TensorRel.zero_left m
  | zero_right x =>
    simp only [negTensorList, List.map_cons, List.map_nil]
    exact TensorRel.zero_right (MF.neg x)
  | add_left x₁ x₂ m =>
    simp only [negTensorList, List.map_cons, List.map_nil, ab_neg_add MF.toAbGroup]
    exact TensorRel.add_left (MF.neg x₁) (MF.neg x₂) m
  | add_right x m₁ m₂ =>
    simp only [negTensorList, List.map_cons, List.map_nil]
    exact TensorRel.add_right (MF.neg x) m₁ m₂
  | bal x a m =>
    simp only [negTensorList, List.map_cons, List.map_nil]
    rw [← rdg_act_neg_left]
    exact TensorRel.bal (MF.neg x) a m

private lemma tensorRel_cancel_right {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ K : List (F × M)}
    (h : TensorRel MF MM (L₁ ++ K) (L₂ ++ K)) : TensorRel MF MM L₁ L₂ := by
  have h1 := TensorRel.cong_append h (TensorRel.refl (negTensorList MF K))
  have hL1 : TensorRel MF MM L₁ ((L₁ ++ K) ++ negTensorList MF K) := by
    rw [List.append_assoc]
    exact TensorRel.symm (TensorRel.trans (TensorRel.cong_append (TensorRel.refl L₁) (tensorRel_append_neg MF MM K))
      (by rw [List.append_nil]; exact TensorRel.refl L₁))
  have hL2 : TensorRel MF MM ((L₂ ++ K) ++ negTensorList MF K) L₂ := by
    rw [List.append_assoc]
    exact TensorRel.trans (TensorRel.cong_append (TensorRel.refl L₂) (tensorRel_append_neg MF MM K))
      (by rw [List.append_nil]; exact TensorRel.refl L₂)
  exact TensorRel.trans hL1 (TensorRel.trans h1 hL2)

private lemma rawTensorD_append {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L₁ L₂ : List (F × M)) :
    rawTensorD MF MM (L₁ ++ L₂) = rawTensorD MF MM L₁ ++ rawTensorD MF MM L₂ :=
  List.flatMap_append

private lemma rawTensorD_neg {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) (L : List (F × M)) :
    rawTensorD MF MM (negTensorList MF L) = negTensorList MF (rawTensorD MF MM L) := by
  induction L with
  | nil => rfl
  | cons p tl ih =>
    simp only [negTensorList, rawTensorD, List.map_cons, List.flatMap_cons, List.cons_append,
      List.nil_append, cc_d_neg MF.toChainComplex, rdg_eps_neg MF] at ih ⊢
    exact congrArg _ (congrArg _ ih)

private lemma rawTensorD_respects {R F M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MM : LeftDGMod A M) {L₁ L₂ : List (F × M)}
    (h : TensorRel MF MM L₁ L₂) :
    TensorRel MF MM (rawTensorD MF MM L₁) (rawTensorD MF MM L₂) := by
  induction h with
  | refl L => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | cong_append _ _ ih1 ih2 =>
    rw [rawTensorD_append, rawTensorD_append]
    exact TensorRel.cong_append ih1 ih2
  | comm L₁ L₂ =>
    rw [rawTensorD_append, rawTensorD_append]
    exact TensorRel.comm _ _
  | zero_left m =>
    simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MF.d_zero, MF.eps_zero]
    exact TensorRel.cong_append (TensorRel.zero_left m) (TensorRel.zero_left (MM.d m))
  | zero_right x =>
    simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil, MM.d_zero]
    exact TensorRel.cong_append (TensorRel.zero_right (MF.d x)) (TensorRel.zero_right (MF.eps x))
  | add_left x₁ x₂ m =>
    simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MF.d_add, MF.eps_add]
    have h1 : TensorRel MF MM
        ([(MF.add (MF.d x₁) (MF.d x₂), m)] ++ [(MF.add (MF.eps x₁) (MF.eps x₂), MM.d m)])
        ([(MF.d x₁, m), (MF.d x₂, m)] ++ [(MF.eps x₁, MM.d m), (MF.eps x₂, MM.d m)]) :=
      TensorRel.cong_append (TensorRel.add_left (MF.d x₁) (MF.d x₂) m)
        (TensorRel.add_left (MF.eps x₁) (MF.eps x₂) (MM.d m))
    have h2 : TensorRel MF MM
        ([(MF.d x₁, m), (MF.d x₂, m)] ++ [(MF.eps x₁, MM.d m), (MF.eps x₂, MM.d m)])
        ([(MF.d x₁, m), (MF.eps x₁, MM.d m)] ++ [(MF.d x₂, m), (MF.eps x₂, MM.d m)]) := by
      change TensorRel MF MM
        ([(MF.d x₁, m)] ++ ([(MF.d x₂, m)] ++ [(MF.eps x₁, MM.d m)]) ++ [(MF.eps x₂, MM.d m)])
        ([(MF.d x₁, m)] ++ ([(MF.eps x₁, MM.d m)] ++ [(MF.d x₂, m)]) ++ [(MF.eps x₂, MM.d m)])
      exact TensorRel.cong_append
        (TensorRel.cong_append (TensorRel.refl _) (TensorRel.comm [(MF.d x₂, m)] [(MF.eps x₁, MM.d m)]))
        (TensorRel.refl _)
    exact TensorRel.trans h1 h2
  | add_right x m₁ m₂ =>
    simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil, MM.d_add]
    have h1 : TensorRel MF MM
        ([(MF.d x, MM.add m₁ m₂)] ++ [(MF.eps x, MM.add (MM.d m₁) (MM.d m₂))])
        ([(MF.d x, m₁), (MF.d x, m₂)] ++ [(MF.eps x, MM.d m₁), (MF.eps x, MM.d m₂)]) :=
      TensorRel.cong_append (TensorRel.add_right (MF.d x) m₁ m₂)
        (TensorRel.add_right (MF.eps x) (MM.d m₁) (MM.d m₂))
    have h2 : TensorRel MF MM
        ([(MF.d x, m₁), (MF.d x, m₂)] ++ [(MF.eps x, MM.d m₁), (MF.eps x, MM.d m₂)])
        ([(MF.d x, m₁), (MF.eps x, MM.d m₁)] ++ [(MF.d x, m₂), (MF.eps x, MM.d m₂)]) := by
      change TensorRel MF MM
        ([(MF.d x, m₁)] ++ ([(MF.d x, m₂)] ++ [(MF.eps x, MM.d m₁)]) ++ [(MF.eps x, MM.d m₂)])
        ([(MF.d x, m₁)] ++ ([(MF.eps x, MM.d m₁)] ++ [(MF.d x, m₂)]) ++ [(MF.eps x, MM.d m₂)])
      exact TensorRel.cong_append
        (TensorRel.cong_append (TensorRel.refl _) (TensorRel.comm [(MF.d x, m₂)] [(MF.eps x, MM.d m₁)]))
        (TensorRel.refl _)
    exact TensorRel.trans h1 h2
  | bal x a m =>
    simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      MF.d_act, MF.eps_act, MM.d_act]
    have h1 : TensorRel MF MM
        ([(MF.add (MF.act (MF.d x) a) (MF.act (MF.eps x) (A.d a)), m)] ++ [(MF.act (MF.eps x) (A.eps a), MM.d m)])
        ([(MF.act (MF.d x) a, m), (MF.act (MF.eps x) (A.d a), m)] ++ [(MF.eps x, MM.act (A.eps a) (MM.d m))]) :=
      TensorRel.cong_append
        (TensorRel.add_left (MF.act (MF.d x) a) (MF.act (MF.eps x) (A.d a)) m)
        (TensorRel.bal (MF.eps x) (A.eps a) (MM.d m))
    have h2 : TensorRel MF MM
        ([(MF.act (MF.d x) a, m), (MF.act (MF.eps x) (A.d a), m)] ++ [(MF.eps x, MM.act (A.eps a) (MM.d m))])
        ([(MF.d x, MM.act a m), (MF.eps x, MM.act (A.d a) m)] ++ [(MF.eps x, MM.act (A.eps a) (MM.d m))]) :=
      TensorRel.cong_append
        (TensorRel.cong_append (TensorRel.bal (MF.d x) a m) (TensorRel.bal (MF.eps x) (A.d a) m))
        (TensorRel.refl [(MF.eps x, MM.act (A.eps a) (MM.d m))])
    have h3 : TensorRel MF MM
        ([(MF.d x, MM.act a m)] ++ [(MF.eps x, MM.act (A.d a) m), (MF.eps x, MM.act (A.eps a) (MM.d m))])
        ([(MF.d x, MM.act a m)] ++ [(MF.eps x, MM.add (MM.act (A.d a) m) (MM.act (A.eps a) (MM.d m)))]) :=
      TensorRel.cong_append (TensorRel.refl _)
        (TensorRel.symm (TensorRel.add_right (MF.eps x) (MM.act (A.d a) m) (MM.act (A.eps a) (MM.d m))))
    exact TensorRel.trans h1 (TensorRel.trans h2 h3)

private def mapTensorLeft {F G M : Type}
    (f : F → G) (L : List (F × M)) : List (G × M) :=
  L.map (fun p => (f p.1, p.2))

private lemma mapTensorLeft_respects {R F G M : Type} {A : DGAlgebra R}
    (MF : RightDGMod A F) (MG : RightDGMod A G) (MM : LeftDGMod A M)
    (f : F → G)
    (hf0 : f MF.zero = MG.zero)
    (hfadd : ∀ x y, f (MF.add x y) = MG.add (f x) (f y))
    (hfact : ∀ x a, f (MF.act x a) = MG.act (f x) a)
    {L₁ L₂ : List (F × M)} (h : TensorRel MF MM L₁ L₂) :
    TensorRel MG MM (mapTensorLeft f L₁) (mapTensorLeft f L₂) := by
  induction h with
  | refl L => exact TensorRel.refl _
  | symm _ ih => exact TensorRel.symm ih
  | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
  | cong_append _ _ ih1 ih2 =>
    simp only [mapTensorLeft, List.map_append]
    exact TensorRel.cong_append ih1 ih2
  | comm L₁ L₂ =>
    simp only [mapTensorLeft, List.map_append]
    exact TensorRel.comm _ _
  | zero_left m =>
    simp only [mapTensorLeft, List.map_cons, List.map_nil, hf0]
    exact TensorRel.zero_left m
  | zero_right x =>
    simp only [mapTensorLeft, List.map_cons, List.map_nil]
    exact TensorRel.zero_right (f x)
  | add_left x₁ x₂ m =>
    simp only [mapTensorLeft, List.map_cons, List.map_nil, hfadd]
    exact TensorRel.add_left (f x₁) (f x₂) m
  | add_right x m₁ m₂ =>
    simp only [mapTensorLeft, List.map_cons, List.map_nil]
    exact TensorRel.add_right (f x) m₁ m₂
  | bal x a m =>
    simp only [mapTensorLeft, List.map_cons, List.map_nil, hfact]
    exact TensorRel.bal (f x) a m

private lemma mapTensorLeft_rawTensorD {R F G M : Type} {A : DGAlgebra R}
    {MF : RightDGMod A F} {MG : RightDGMod A G} (MM : LeftDGMod A M)
    (f : DGModHom MF MG) (L : List (F × M)) :
    mapTensorLeft f.toFun (rawTensorD MF MM L) = rawTensorD MG MM (mapTensorLeft f.toFun L) := by
  induction L with
  | nil => rfl
  | cons p tl ih =>
    simp only [mapTensorLeft, rawTensorD, List.map_cons, List.map_nil, List.flatMap_cons,
      List.map_append, f.map_d, f.map_eps] at ih ⊢
    exact congrArg _ ih

-- Part 1: Free right DG-module A is h-flat

private def evalFreeTensor {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M) :
    List (R × M) → M
  | [] => MM.zero
  | (a, m) :: tl => MM.add (MM.act a m) (evalFreeTensor MM tl)

private lemma evalFreeTensor_append {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M)
    (L₁ L₂ : List (R × M)) :
    evalFreeTensor MM (L₁ ++ L₂) = MM.add (evalFreeTensor MM L₁) (evalFreeTensor MM L₂) := by
  induction L₁ with
  | nil => simp [evalFreeTensor, MM.zero_add]
  | cons p tl ih =>
    simp only [List.cons_append, evalFreeTensor, ih, MM.add_assoc]

private lemma evalFreeTensor_respects {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M)
    {L₁ L₂ : List (R × M)} (h : TensorRel (freeRightDGMod A) MM L₁ L₂) :
    evalFreeTensor MM L₁ = evalFreeTensor MM L₂ := by
  induction h with
  | refl _ => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cong_append _ _ ih1 ih2 => rw [evalFreeTensor_append, evalFreeTensor_append, ih1, ih2]
  | comm L₁ L₂ => rw [evalFreeTensor_append, evalFreeTensor_append, MM.add_comm]
  | zero_left m =>
    simp only [evalFreeTensor, freeRightDGMod, ldg_act_zero_left, MM.zero_add]
  | zero_right a =>
    simp only [evalFreeTensor, ldg_act_zero_right, MM.zero_add]
  | add_left a₁ a₂ m =>
    simp only [evalFreeTensor, freeRightDGMod, MM.act_add_left, ab_add_zero MM.toAbGroup]
  | add_right a m₁ m₂ =>
    simp only [evalFreeTensor, MM.act_add_right, ab_add_zero MM.toAbGroup]
  | bal x a m =>
    simp only [evalFreeTensor, freeRightDGMod, MM.act_mul]

private lemma evalFreeTensor_rawTensorD {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M)
    (L : List (R × M)) :
    evalFreeTensor MM (rawTensorD (freeRightDGMod A) MM L) = MM.d (evalFreeTensor MM L) := by
  induction L with
  | nil => simp [rawTensorD, evalFreeTensor, MM.d_zero]
  | cons p tl ih =>
    simp only [rawTensorD, List.flatMap_cons, evalFreeTensor_append, evalFreeTensor,
      freeRightDGMod, ab_add_zero MM.toAbGroup, MM.d_add, MM.d_act] at ih ⊢
    exact congrArg _ ih

private lemma tensorRel_free_eq_eval {R M : Type} {A : DGAlgebra R} (MM : LeftDGMod A M)
    (L : List (R × M)) :
    TensorRel (freeRightDGMod A) MM L [(A.one, evalFreeTensor MM L)] := by
  induction L with
  | nil => exact TensorRel.symm (TensorRel.zero_right A.one)
  | cons p tl ih =>
    have hp : TensorRel (freeRightDGMod A) MM [p] [(A.one, MM.act p.1 p.2)] := by
      have h1 : (freeRightDGMod A).act A.one p.1 = p.1 := A.one_mul p.1
      have h2 := TensorRel.bal (MF := freeRightDGMod A) (MM := MM) A.one p.1 p.2
      rw [h1] at h2
      exact h2
    have h2 := TensorRel.cong_append hp ih
    have h3 : TensorRel (freeRightDGMod A) MM
        ([(A.one, MM.act p.1 p.2)] ++ [(A.one, evalFreeTensor MM tl)])
        [(A.one, MM.add (MM.act p.1 p.2) (evalFreeTensor MM tl))] :=
      TensorRel.symm (TensorRel.add_right A.one (MM.act p.1 p.2) (evalFreeTensor MM tl))
    exact TensorRel.trans h2 h3

private lemma part1 (R : Type) (A : DGAlgebra R) : IsHFlat (freeRightDGMod A) := by
  intro M MM hacyc L hcyc
  rw [tensorRel_iff_quot] at hcyc
  have hd0 : MM.d (evalFreeTensor MM L) = MM.zero := by
    rw [← evalFreeTensor_rawTensorD MM L, evalFreeTensor_respects MM hcyc]
    rfl
  obtain ⟨m, hm⟩ := hacyc (evalFreeTensor MM L) hd0
  refine ⟨[(A.one, m)], ?_⟩
  rw [tensorRel_iff_quot]
  simp only [rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
    freeRightDGMod, A.d_one, A.eps_one, hm]
  have h1 : TensorRel (freeRightDGMod A) MM [(A.zero, m), (A.one, evalFreeTensor MM L)]
      [(A.one, evalFreeTensor MM L)] := by
    have := TensorRel.cong_append (TensorRel.zero_left (MF := freeRightDGMod A) (MM := MM) m)
      (TensorRel.refl [(A.one, evalFreeTensor MM L)])
    exact this
  exact TensorRel.trans h1 (TensorRel.symm (tensorRel_free_eq_eval MM L))

-- Part 2: Closure under shift F[1]

private lemma part2 (R F : Type) (A : DGAlgebra R) (MF : RightDGMod A F)
    (hF : IsHFlat MF) :
    ∃ MS : RightDGMod A F,
      MS.zero = MF.zero ∧
      (∀ x y, MS.add x y = MF.add x y) ∧
      (∀ x, MS.d x = MF.neg (MF.d x)) ∧
      (∀ x, MS.eps x = MF.neg (MF.eps x)) ∧
      (∀ x a, MS.act x a = MF.act x a) ∧
      IsHFlat MS := by
  let MS : RightDGMod A F :=
    { zero := MF.zero
      add := MF.add
      neg := MF.neg
      add_assoc := MF.add_assoc
      add_comm := MF.add_comm
      zero_add := MF.zero_add
      add_left_neg := MF.add_left_neg
      d := fun x => MF.neg (MF.d x)
      d_zero := by rw [MF.d_zero, ab_neg_zero MF.toAbGroup]
      d_add := fun x y => by rw [MF.d_add, ab_neg_add MF.toAbGroup]
      d_comp := fun x => by rw [cc_d_neg MF.toChainComplex, MF.d_comp, ab_neg_zero MF.toAbGroup, ab_neg_zero MF.toAbGroup]
      act := MF.act
      eps := fun x => MF.neg (MF.eps x)
      act_one := MF.act_one
      act_mul := MF.act_mul
      act_add_left := MF.act_add_left
      act_add_right := MF.act_add_right
      eps_zero := by rw [MF.eps_zero, ab_neg_zero MF.toAbGroup]
      eps_add := fun x y => by rw [MF.eps_add, ab_neg_add MF.toAbGroup]
      eps_act := fun x a => by rw [MF.eps_act, rdg_act_neg_left]
      eps_invol := fun x => by rw [rdg_eps_neg, MF.eps_invol, ab_neg_neg MF.toAbGroup]
      d_eps := fun x => by rw [cc_d_neg MF.toChainComplex, MF.d_eps, rdg_eps_neg, ab_neg_neg MF.toAbGroup]
      d_act := fun x a => by rw [MF.d_act, ab_neg_add MF.toAbGroup, rdg_act_neg_left, rdg_act_neg_left] }
  refine ⟨MS, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro M MM hacyc L hcyc
  have hrel_iff : ∀ L₁ L₂, TensorRel MS MM L₁ L₂ ↔ TensorRel MF MM L₁ L₂ := by
    intro L₁ L₂
    constructor
    · intro h; induction h with
      | refl _ => exact TensorRel.refl _
      | symm _ ih => exact TensorRel.symm ih
      | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
      | cong_append _ _ ih1 ih2 => exact TensorRel.cong_append ih1 ih2
      | comm _ _ => exact TensorRel.comm _ _
      | zero_left m => exact TensorRel.zero_left m
      | zero_right x => exact TensorRel.zero_right x
      | add_left x₁ x₂ m => exact TensorRel.add_left x₁ x₂ m
      | add_right x m₁ m₂ => exact TensorRel.add_right x m₁ m₂
      | bal x a m => exact TensorRel.bal x a m
    · intro h; induction h with
      | refl _ => exact TensorRel.refl _
      | symm _ ih => exact TensorRel.symm ih
      | trans _ _ ih1 ih2 => exact TensorRel.trans ih1 ih2
      | cong_append _ _ ih1 ih2 => exact TensorRel.cong_append ih1 ih2
      | comm _ _ => exact TensorRel.comm _ _
      | zero_left m => exact TensorRel.zero_left m
      | zero_right x => exact TensorRel.zero_right x
      | add_left x₁ x₂ m => exact TensorRel.add_left x₁ x₂ m
      | add_right x m₁ m₂ => exact TensorRel.add_right x m₁ m₂
      | bal x a m => exact TensorRel.bal x a m
  have hd_eq : ∀ K, rawTensorD MS MM K = negTensorList MF (rawTensorD MF MM K) := by
    intro K
    induction K with
    | nil => rfl
    | cons p tl ih =>
      simp only [rawTensorD, negTensorList, List.flatMap_cons, List.map_append, List.map_cons,
        List.map_nil, MS] at ih ⊢
      exact congrArg _ ih
  rw [tensorRel_iff_quot, hrel_iff, hd_eq] at hcyc
  have hcycF : TensorRel MF MM (rawTensorD MF MM L) [] := by
    have hneg := tensorRel_neg_cong MF MM hcyc
    have hnn : negTensorList MF (negTensorList MF (rawTensorD MF MM L)) = rawTensorD MF MM L := by
      induction rawTensorD MF MM L with
      | nil => rfl
      | cons p tl ih =>
        simp only [negTensorList, List.map_cons, ab_neg_neg MF.toAbGroup]
        exact congrArg (p :: ·) ih
    rw [hnn] at hneg
    exact hneg
  obtain ⟨K, hK⟩ := hF M MM hacyc L ((tensorRel_iff_quot MF MM _ _).mpr hcycF)
  rw [tensorRel_iff_quot] at hK
  refine ⟨negTensorList MF K, ?_⟩
  rw [tensorRel_iff_quot, hrel_iff, hd_eq, rawTensorD_neg]
  have hnn : negTensorList MF (negTensorList MF (rawTensorD MF MM K)) = rawTensorD MF MM K := by
    induction rawTensorD MF MM K with
    | nil => rfl
    | cons p tl ih =>
      simp only [negTensorList, List.map_cons, ab_neg_neg MF.toAbGroup]
      exact congrArg (p :: ·) ih
  rw [hnn]
  exact hK

-- Part 3: Closure under mapping cone Cone(f)

private lemma part3 (R F G : Type) (A : DGAlgebra R) (MF : RightDGMod A F) (MG : RightDGMod A G)
    (f : DGModHom MF MG) (hF : IsHFlat MF) (hG : IsHFlat MG) :
    ∃ MC : RightDGMod A (F × G),
      MC.zero = (MF.zero, MG.zero) ∧
      (∀ p q, MC.add p q = (MF.add p.1 q.1, MG.add p.2 q.2)) ∧
      (∀ p, MC.d p = (MF.neg (MF.d p.1), MG.add (f.toFun p.1) (MG.d p.2))) ∧
      (∀ p, MC.eps p = (MF.neg (MF.eps p.1), MG.eps p.2)) ∧
      (∀ p a, MC.act p a = (MF.act p.1 a, MG.act p.2 a)) ∧
      IsHFlat MC := by
  let MC : RightDGMod A (F × G) :=
    { zero := (MF.zero, MG.zero)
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
          rw [f.map_add, MG.d_add]
          calc MG.add (MG.add (f.toFun p.1) (f.toFun q.1)) (MG.add (MG.d p.2) (MG.d q.2))
            _ = MG.add (f.toFun p.1) (MG.add (f.toFun q.1) (MG.add (MG.d p.2) (MG.d q.2))) := MG.add_assoc _ _ _
            _ = MG.add (f.toFun p.1) (MG.add (MG.add (f.toFun q.1) (MG.d p.2)) (MG.d q.2)) := by rw [MG.add_assoc (f.toFun q.1)]
            _ = MG.add (f.toFun p.1) (MG.add (MG.add (MG.d p.2) (f.toFun q.1)) (MG.d q.2)) := by rw [MG.add_comm (f.toFun q.1)]
            _ = MG.add (f.toFun p.1) (MG.add (MG.d p.2) (MG.add (f.toFun q.1) (MG.d q.2))) := by rw [MG.add_assoc]
            _ = MG.add (MG.add (f.toFun p.1) (MG.d p.2)) (MG.add (f.toFun q.1) (MG.d q.2)) := (MG.add_assoc _ _ _).symm)
      d_comp := fun p => Prod.ext
        (by rw [cc_d_neg MF.toChainComplex, MF.d_comp, ab_neg_zero MF.toAbGroup, ab_neg_zero MF.toAbGroup])
        (by rw [dgHom_map_neg f, f.map_d, MG.d_add, MG.d_comp, ab_add_zero MG.toAbGroup, MG.add_left_neg])
      act := fun p a => (MF.act p.1 a, MG.act p.2 a)
      eps := fun p => (MF.neg (MF.eps p.1), MG.eps p.2)
      act_one := fun p => Prod.ext (MF.act_one _) (MG.act_one _)
      act_mul := fun p a b => Prod.ext (MF.act_mul _ _ _) (MG.act_mul _ _ _)
      act_add_left := fun p q a => Prod.ext (MF.act_add_left _ _ _) (MG.act_add_left _ _ _)
      act_add_right := fun p a b => Prod.ext (MF.act_add_right _ _ _) (MG.act_add_right _ _ _)
      eps_zero := Prod.ext (by rw [MF.eps_zero, ab_neg_zero MF.toAbGroup]) MG.eps_zero
      eps_add := fun p q => Prod.ext (by rw [MF.eps_add, ab_neg_add MF.toAbGroup]) (MG.eps_add _ _)
      eps_act := fun p a => Prod.ext (by rw [MF.eps_act, rdg_act_neg_left]) (MG.eps_act _ _)
      eps_invol := fun p => Prod.ext (by rw [rdg_eps_neg, MF.eps_invol, ab_neg_neg MF.toAbGroup]) (MG.eps_invol _)
      d_eps := fun p => Prod.ext
        (by rw [cc_d_neg MF.toChainComplex, MF.d_eps, rdg_eps_neg, ab_neg_neg MF.toAbGroup])
        (by rw [dgHom_map_neg f, f.map_eps, MG.d_eps, MG.eps_add, ab_neg_add MG.toAbGroup])
      d_act := fun p a => Prod.ext
        (by rw [MF.d_act, ab_neg_add MF.toAbGroup, rdg_act_neg_left, rdg_act_neg_left])
        (by rw [f.map_act, MG.d_act, MG.act_add_left, MG.add_assoc]) }
  refine ⟨MC, rfl, fun _ _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl, ?_⟩
  intro M MM hacyc L hcyc
  rw [tensorRel_iff_quot] at hcyc
  let p1 : List ((F × G) × M) → List (F × M) := mapTensorLeft Prod.fst
  let p2 : List ((F × G) × M) → List (G × M) := mapTensorLeft Prod.snd
  let i1 : List (F × M) → List ((F × G) × M) := mapTensorLeft (fun x => (x, MG.zero))
  let i2 : List (G × M) → List ((F × G) × M) := mapTensorLeft (fun y => (MF.zero, y))
  have hp1_resp : ∀ {L₁ L₂}, TensorRel MC MM L₁ L₂ → TensorRel MF MM (p1 L₁) (p1 L₂) :=
    fun h => mapTensorLeft_respects MC MF MM Prod.fst rfl (fun _ _ => rfl) (fun _ _ => rfl) h
  have hp2_resp : ∀ {L₁ L₂}, TensorRel MC MM L₁ L₂ → TensorRel MG MM (p2 L₁) (p2 L₂) :=
    fun h => mapTensorLeft_respects MC MG MM Prod.snd rfl (fun _ _ => rfl) (fun _ _ => rfl) h
  have hi1_resp : ∀ {L₁ L₂}, TensorRel MF MM L₁ L₂ → TensorRel MC MM (i1 L₁) (i1 L₂) :=
    fun h => mapTensorLeft_respects MF MC MM (fun x => (x, MG.zero)) rfl
      (fun _ _ => Prod.ext rfl (MG.zero_add MG.zero).symm)
      (fun _ a => Prod.ext rfl (rdg_act_zero_left MG a).symm) h
  have hi2_resp : ∀ {L₁ L₂}, TensorRel MG MM L₁ L₂ → TensorRel MC MM (i2 L₁) (i2 L₂) :=
    fun h => mapTensorLeft_respects MG MC MM (fun y => (MF.zero, y)) rfl
      (fun _ _ => Prod.ext (MF.zero_add MF.zero).symm rfl)
      (fun _ a => Prod.ext (rdg_act_zero_left MF a).symm rfl) h
  have hdecomp : ∀ K : List ((F × G) × M), TensorRel MC MM K (i1 (p1 K) ++ i2 (p2 K)) := by
    intro K
    induction K with
    | nil => exact TensorRel.refl []
    | cons q tl ih =>
      have hq : TensorRel MC MM [q] [((q.1.1, MG.zero), q.2), ((MF.zero, q.1.2), q.2)] := by
        have heq : q.1 = MC.add (q.1.1, MG.zero) (MF.zero, q.1.2) :=
          Prod.ext (ab_add_zero MF.toAbGroup _).symm (MG.zero_add _).symm
        conv => lhs; rw [show q = (q.1, q.2) from rfl, heq]
        exact TensorRel.add_left (q.1.1, MG.zero) (MF.zero, q.1.2) q.2
      have h1 := TensorRel.cong_append hq ih
      simp only [i1, i2, p1, p2, mapTensorLeft, List.map_cons]
      have h2 : TensorRel MC MM
          ([((q.1.1, MG.zero), q.2), ((MF.zero, q.1.2), q.2)] ++ (i1 (p1 tl) ++ i2 (p2 tl)))
          ((((q.1.1, MG.zero), q.2) :: i1 (p1 tl)) ++ (((MF.zero, q.1.2), q.2) :: i2 (p2 tl))) := by
        show TensorRel MC MM
          ([((q.1.1, MG.zero), q.2)] ++ ([((MF.zero, q.1.2), q.2)] ++ (i1 (p1 tl) ++ i2 (p2 tl))))
          ([((q.1.1, MG.zero), q.2)] ++ (i1 (p1 tl) ++ ([((MF.zero, q.1.2), q.2)] ++ i2 (p2 tl))))
        exact TensorRel.cong_append (TensorRel.refl _)
          (TensorRel.trans (by rw [← List.append_assoc]; exact TensorRel.cong_append (TensorRel.comm _ _) (TensorRel.refl _))
            (by rw [List.append_assoc]; exact TensorRel.refl _))
      exact TensorRel.trans h1 h2
  have hp1_d : ∀ K, p1 (rawTensorD MC MM K) = negTensorList MF (rawTensorD MF MM (p1 K)) := by
    intro K
    induction K with
    | nil => rfl
    | cons q tl ih =>
      simp only [p1, mapTensorLeft, rawTensorD, negTensorList, List.map_cons, List.flatMap_cons,
        List.map_append, List.map_nil, MC] at ih ⊢
      exact congrArg _ ih
  have hp2_d : ∀ K, TensorRel MG MM (p2 (rawTensorD MC MM K))
      (mapTensorLeft f.toFun (p1 K) ++ rawTensorD MG MM (p2 K)) := by
    intro K
    induction K with
    | nil => exact TensorRel.refl []
    | cons q tl ih =>
      simp only [p2, p1, mapTensorLeft, rawTensorD, List.map_cons, List.flatMap_cons,
        List.map_append, List.map_nil, MC]
      have h1 := TensorRel.cong_append
        (TensorRel.add_left (MF := MG) (MM := MM) (f.toFun q.1.1) (MG.d q.1.2) q.2)
        (TensorRel.refl [(MG.eps q.1.2, MM.d q.2)])
      have h2 := TensorRel.cong_append h1 ih
      have h3 : TensorRel MG MM
          (([(f.toFun q.1.1, q.2), (MG.d q.1.2, q.2)] ++ [(MG.eps q.1.2, MM.d q.2)]) ++
            (mapTensorLeft f.toFun (p1 tl) ++ rawTensorD MG MM (p2 tl)))
          (((f.toFun q.1.1, q.2) :: mapTensorLeft f.toFun (p1 tl)) ++
            ([(MG.d q.1.2, q.2), (MG.eps q.1.2, MM.d q.2)] ++ rawTensorD MG MM (p2 tl))) := by
        show TensorRel MG MM
          ([(f.toFun q.1.1, q.2)] ++ ([(MG.d q.1.2, q.2), (MG.eps q.1.2, MM.d q.2)] ++
            (mapTensorLeft f.toFun (p1 tl) ++ rawTensorD MG MM (p2 tl))))
          ([(f.toFun q.1.1, q.2)] ++ (mapTensorLeft f.toFun (p1 tl) ++
            ([(MG.d q.1.2, q.2), (MG.eps q.1.2, MM.d q.2)] ++ rawTensorD MG MM (p2 tl))))
        exact TensorRel.cong_append (TensorRel.refl _)
          (TensorRel.trans (by rw [← List.append_assoc]; exact TensorRel.cong_append (TensorRel.comm _ _) (TensorRel.refl _))
            (by rw [List.append_assoc]; exact TensorRel.refl _))
      exact TensorRel.trans h2 h3
  -- Step 1: p1 L is a cycle in MF ⊗_A MM
  have hp1_cyc : TensorRel MF MM (rawTensorD MF MM (p1 L)) [] := by
    have h1 := hp1_resp hcyc
    rw [hp1_d] at h1
    have hneg := tensorRel_neg_cong MF MM h1
    have hnn : negTensorList MF (negTensorList MF (rawTensorD MF MM (p1 L))) = rawTensorD MF MM (p1 L) := by
      induction rawTensorD MF MM (p1 L) with
      | nil => rfl
      | cons q tl ih =>
        simp only [negTensorList, List.map_cons, ab_neg_neg MF.toAbGroup]
        exact congrArg (q :: ·) ih
    rw [hnn] at hneg
    exact hneg
  obtain ⟨K₁, hK₁⟩ := hF M MM hacyc (p1 L) ((tensorRel_iff_quot MF MM _ _).mpr hp1_cyc)
  rw [tensorRel_iff_quot] at hK₁
  -- Step 2: p2 L ++ f_tensor K₁ is a cycle in MG ⊗_A MM
  have hcyc2 : TensorRel MG MM (rawTensorD MG MM (p2 L ++ mapTensorLeft f.toFun K₁)) [] := by
    rw [rawTensorD_append, ← mapTensorLeft_rawTensorD MM f K₁]
    have hfK₁ : TensorRel MG MM (mapTensorLeft f.toFun (rawTensorD MF MM K₁)) (mapTensorLeft f.toFun (p1 L)) :=
      mapTensorLeft_respects MF MG MM f.toFun f.map_zero f.map_add f.map_act hK₁
    have h1 := TensorRel.cong_append (TensorRel.refl (rawTensorD MG MM (p2 L))) hfK₁
    have h2 : TensorRel MG MM (rawTensorD MG MM (p2 L) ++ mapTensorLeft f.toFun (p1 L))
        (mapTensorLeft f.toFun (p1 L) ++ rawTensorD MG MM (p2 L)) :=
      TensorRel.comm _ _
    have h3 := TensorRel.symm (hp2_d L)
    have h4 := hp2_resp hcyc
    exact TensorRel.trans h1 (TensorRel.trans h2 (TensorRel.trans h3 h4))
  obtain ⟨K₂, hK₂⟩ := hG M MM hacyc (p2 L ++ mapTensorLeft f.toFun K₁) ((tensorRel_iff_quot MG MM _ _).mpr hcyc2)
  rw [tensorRel_iff_quot] at hK₂
  -- Step 3: K = i1 (neg K₁) ++ i2 K₂ has d(K) = L in MC ⊗_A MM
  let K : List ((F × G) × M) := i1 (negTensorList MF K₁) ++ i2 K₂
  refine ⟨K, ?_⟩
  rw [tensorRel_iff_quot]
  have hp1_dK : TensorRel MF MM (p1 (rawTensorD MC MM K)) (p1 L) := by
    rw [hp1_d]
    have hp1K : TensorRel MF MM (p1 K) (negTensorList MF K₁) := by
      have hzero : ∀ l : List (G × M), TensorRel MF MM (p1 (i2 l)) [] := by
        intro l
        induction l with
        | nil => exact TensorRel.refl []
        | cons q tl ih =>
          exact TensorRel.cong_append (TensorRel.zero_left q.2) ih
      have h1 : p1 (i1 (negTensorList MF K₁)) = negTensorList MF K₁ := by
        induction negTensorList MF K₁ with
        | nil => rfl
        | cons q tl ih => simp [p1, i1, mapTensorLeft] at ih ⊢; exact ih
      have hK_p1 : p1 K = p1 (i1 (negTensorList MF K₁)) ++ p1 (i2 K₂) := by
        simp [K, p1, mapTensorLeft, List.map_append]
      rw [hK_p1, h1]
      exact TensorRel.trans (TensorRel.cong_append (TensorRel.refl _) (hzero K₂))
        (by rw [List.append_nil]; exact TensorRel.refl _)
    have hd1 := tensorRel_neg_cong MF MM (rawTensorD_respects MF MM hp1K)
    rw [rawTensorD_neg] at hd1
    have hnn : negTensorList MF (negTensorList MF (rawTensorD MF MM K₁)) = rawTensorD MF MM K₁ := by
      induction rawTensorD MF MM K₁ with
      | nil => rfl
      | cons q tl ih =>
        simp only [negTensorList, List.map_cons, ab_neg_neg MF.toAbGroup]
        exact congrArg (q :: ·) ih
    rw [hnn] at hd1
    exact TensorRel.trans hd1 hK₁
  have hp2_dK : TensorRel MG MM (p2 (rawTensorD MC MM K)) (p2 L) := by
    have hp1K : TensorRel MF MM (p1 K) (negTensorList MF K₁) := by
      have hzero : ∀ l : List (G × M), TensorRel MF MM (p1 (i2 l)) [] := by
        intro l
        induction l with
        | nil => exact TensorRel.refl []
        | cons q tl ih => exact TensorRel.cong_append (TensorRel.zero_left q.2) ih
      have h1 : p1 (i1 (negTensorList MF K₁)) = negTensorList MF K₁ := by
        induction negTensorList MF K₁ with
        | nil => rfl
        | cons q tl ih => simp [p1, i1, mapTensorLeft] at ih ⊢; exact ih
      have hK_p1 : p1 K = p1 (i1 (negTensorList MF K₁)) ++ p1 (i2 K₂) := by
        simp [K, p1, mapTensorLeft, List.map_append]
      rw [hK_p1, h1]
      exact TensorRel.trans (TensorRel.cong_append (TensorRel.refl _) (hzero K₂))
        (by rw [List.append_nil]; exact TensorRel.refl _)
    have hp2K : TensorRel MG MM (p2 K) K₂ := by
      have hzero : ∀ l : List (F × M), TensorRel MG MM (p2 (i1 l)) [] := by
        intro l
        induction l with
        | nil => exact TensorRel.refl []
        | cons q tl ih => exact TensorRel.cong_append (TensorRel.zero_left q.2) ih
      have h2 : ∀ l : List (G × M), p2 (i2 l) = l := by
        intro l
        induction l with
        | nil => rfl
        | cons q tl ih => simp [p2, i2, mapTensorLeft] at ih ⊢; exact ih
      have hK_p2 : p2 K = p2 (i1 (negTensorList MF K₁)) ++ p2 (i2 K₂) := by
        simp [K, p2, mapTensorLeft, List.map_append]
      rw [hK_p2, h2 K₂]
      exact TensorRel.trans (TensorRel.cong_append (hzero _) (TensorRel.refl _))
        (TensorRel.refl K₂)
    have hf_neg : ∀ l : List (F × M), mapTensorLeft f.toFun (negTensorList MF l) = negTensorList MG (mapTensorLeft f.toFun l) := by
      intro l
      induction l with
      | nil => rfl
      | cons q tl ih =>
        simp only [mapTensorLeft, negTensorList, List.map_cons, dgHom_map_neg f]
        exact congrArg _ ih
    have hstep1 := hp2_d K
    have hstep2 := TensorRel.cong_append
      (mapTensorLeft_respects MF MG MM f.toFun f.map_zero f.map_add f.map_act hp1K)
      (rawTensorD_respects MG MM hp2K)
    rw [hf_neg K₁] at hstep2
    have hstep3 := TensorRel.cong_append (TensorRel.refl (negTensorList MG (mapTensorLeft f.toFun K₁))) hK₂
    have hstep4 : TensorRel MG MM
        (negTensorList MG (mapTensorLeft f.toFun K₁) ++ (p2 L ++ mapTensorLeft f.toFun K₁)) (p2 L) := by
      have hc : TensorRel MG MM (negTensorList MG (mapTensorLeft f.toFun K₁) ++ (p2 L ++ mapTensorLeft f.toFun K₁))
          ((p2 L ++ mapTensorLeft f.toFun K₁) ++ negTensorList MG (mapTensorLeft f.toFun K₁)) :=
        TensorRel.comm _ _
      rw [List.append_assoc] at hc
      exact TensorRel.trans hc
        (TensorRel.trans (TensorRel.cong_append (TensorRel.refl (p2 L))
          (tensorRel_append_neg MG MM (mapTensorLeft f.toFun K₁)))
          (by rw [List.append_nil]; exact TensorRel.refl _))
    exact TensorRel.trans hstep1 (TensorRel.trans hstep2 (TensorRel.trans hstep3 hstep4))
  exact TensorRel.trans (hdecomp (rawTensorD MC MM K))
    (TensorRel.trans (TensorRel.cong_append (hi1_resp hp1_dK) (hi2_resp hp2_dK))
      (TensorRel.symm (hdecomp L)))

-- Part 4: Closure under DG-homotopy equivalence

private lemma part4 (R F G : Type) (A : DGAlgebra R) (MF : RightDGMod A F) (MG : RightDGMod A G)
    (H : HomotopyEquiv MF MG) (hF : IsHFlat MF) : IsHFlat MG := by
  intro M MM hacyc L hcyc
  rw [tensorRel_iff_quot] at hcyc
  let tF := mapTensorLeft (M := M) H.toHom.toFun
  let tG := mapTensorLeft (M := M) H.invHom.toFun
  let th := mapTensorLeft (M := M) H.hG
  have hhtpy : ∀ K : List (G × M),
      TensorRel MG MM (tF (tG K) ++ negTensorList MG K)
        (rawTensorD MG MM (th K) ++ th (rawTensorD MG MM K)) := by
    intro K
    induction K with
    | nil => exact TensorRel.refl []
    | cons p tl ih =>
      simp only [tF, tG, th, mapTensorLeft, negTensorList, rawTensorD, List.map_cons,
        List.flatMap_cons, List.map_append, List.map_nil]
      have hsingle : TensorRel MG MM
          [(H.toHom.toFun (H.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)]
          ([(MG.d (H.hG p.1), p.2), (MG.eps (H.hG p.1), MM.d p.2)] ++
           [(H.hG (MG.d p.1), p.2), (H.hG (MG.eps p.1), MM.d p.2)]) := by
        have h1 : TensorRel MG MM
            [(H.toHom.toFun (H.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)]
            [(MG.add (H.toHom.toFun (H.invHom.toFun p.1)) (MG.neg p.1), p.2)] :=
          TensorRel.symm (TensorRel.add_left _ _ p.2)
        rw [H.hG_eq p.1] at h1
        have h2 : TensorRel MG MM
            [(MG.add (MG.d (H.hG p.1)) (H.hG (MG.d p.1)), p.2)]
            [(MG.d (H.hG p.1), p.2), (H.hG (MG.d p.1), p.2)] :=
          TensorRel.add_left _ _ p.2
        have hcancel : TensorRel MG MM []
            [(MG.eps (H.hG p.1), MM.d p.2), (H.hG (MG.eps p.1), MM.d p.2)] := by
          rw [H.hG_eps p.1]
          exact TensorRel.symm (tensorRel_append_neg MG MM [(MG.eps (H.hG p.1), MM.d p.2)])
        have h3 : TensorRel MG MM
            [(MG.d (H.hG p.1), p.2), (H.hG (MG.d p.1), p.2)]
            ([(MG.d (H.hG p.1), p.2), (MG.eps (H.hG p.1), MM.d p.2)] ++
             [(H.hG (MG.d p.1), p.2), (H.hG (MG.eps p.1), MM.d p.2)]) := by
          have ha := TensorRel.cong_append (TensorRel.refl [(MG.d (H.hG p.1), p.2), (H.hG (MG.d p.1), p.2)]) hcancel
          rw [List.append_nil] at ha
          have hb : TensorRel MG MM
              ([(MG.d (H.hG p.1), p.2)] ++ ([(H.hG (MG.d p.1), p.2)] ++ [(MG.eps (H.hG p.1), MM.d p.2)]) ++
                [(H.hG (MG.eps p.1), MM.d p.2)])
              ([(MG.d (H.hG p.1), p.2)] ++ ([(MG.eps (H.hG p.1), MM.d p.2)] ++ [(H.hG (MG.d p.1), p.2)]) ++
                [(H.hG (MG.eps p.1), MM.d p.2)]) :=
            TensorRel.cong_append
              (TensorRel.cong_append (TensorRel.refl _) (TensorRel.comm _ _))
              (TensorRel.refl _)
          exact TensorRel.trans ha hb
        exact TensorRel.trans h1 (TensorRel.trans h2 h3)
      -- Combine head and tail
      have hlhs : TensorRel MG MM
          (((H.toHom.toFun (H.invHom.toFun p.1), p.2) :: tl.map (fun q => (H.toHom.toFun (H.invHom.toFun q.1), q.2))) ++
            ((MG.neg p.1, p.2) :: tl.map (fun q => (MG.neg q.1, q.2))))
          ([(H.toHom.toFun (H.invHom.toFun p.1), p.2), (MG.neg p.1, p.2)] ++
            (tF (tG tl) ++ negTensorList MG tl)) := by
        have hcomp : tl.map (fun q => (H.toHom.toFun (H.invHom.toFun q.1), q.2)) = tF (tG tl) := by
          simp [tF, tG, mapTensorLeft, List.map_map, Function.comp]
        rw [hcomp]
        show TensorRel MG MM
          ([(H.toHom.toFun (H.invHom.toFun p.1), p.2)] ++ (tF (tG tl) ++ ([(MG.neg p.1, p.2)] ++ negTensorList MG tl)))
          ([(H.toHom.toFun (H.invHom.toFun p.1), p.2)] ++ ([(MG.neg p.1, p.2)] ++ (tF (tG tl) ++ negTensorList MG tl)))
        exact TensorRel.cong_append (TensorRel.refl _)
          (TensorRel.trans (by rw [← List.append_assoc]; exact TensorRel.cong_append (TensorRel.comm _ _) (TensorRel.refl _))
            (by rw [List.append_assoc]; exact TensorRel.refl _))
      have hrhs : TensorRel MG MM
          (([(MG.d (H.hG p.1), p.2), (MG.eps (H.hG p.1), MM.d p.2)] ++
            [(H.hG (MG.d p.1), p.2), (H.hG (MG.eps p.1), MM.d p.2)]) ++
            (rawTensorD MG MM (th tl) ++ th (rawTensorD MG MM tl)))
          (([(MG.d (H.hG p.1), p.2), (MG.eps (H.hG p.1), MM.d p.2)] ++ rawTensorD MG MM (th tl)) ++
            ([(H.hG (MG.d p.1), p.2), (H.hG (MG.eps p.1), MM.d p.2)] ++ th (rawTensorD MG MM tl))) := by
        simp only [List.append_assoc]
        exact TensorRel.cong_append (TensorRel.refl _)
          (TensorRel.trans (by rw [← List.append_assoc]; exact TensorRel.cong_append (TensorRel.comm _ _) (TensorRel.refl _))
            (by rw [List.append_assoc]; exact TensorRel.refl _))
      have hmap_eq : List.map (fun p => (H.toHom.toFun p.1, p.2))
          (List.map (fun p => (H.invHom.toFun p.1, p.2)) tl) =
          List.map (fun q => (H.toHom.toFun (H.invHom.toFun q.1), q.2)) tl := by
        rw [List.map_map]; rfl
      rw [hmap_eq]
      exact TensorRel.trans hlhs (TensorRel.trans (TensorRel.cong_append hsingle ih) hrhs)
  have hcycF : TensorRel MF MM (rawTensorD MF MM (tG L)) [] := by
    rw [← mapTensorLeft_rawTensorD MM H.invHom L]
    exact mapTensorLeft_respects MG MF MM H.invHom.toFun H.invHom.map_zero H.invHom.map_add H.invHom.map_act hcyc
  obtain ⟨K₁, hK₁⟩ := hF M MM hacyc (tG L) ((tensorRel_iff_quot MF MM _ _).mpr hcycF)
  rw [tensorRel_iff_quot] at hK₁
  refine ⟨tF K₁ ++ negTensorList MG (th L), ?_⟩
  rw [tensorRel_iff_quot, rawTensorD_append, ← mapTensorLeft_rawTensorD MM H.toHom K₁, rawTensorD_neg]
  have h1 : TensorRel MG MM (tF (rawTensorD MF MM K₁)) (tF (tG L)) :=
    mapTensorLeft_respects MF MG MM H.toHom.toFun H.toHom.map_zero H.toHom.map_add H.toHom.map_act hK₁
  have h2 : TensorRel MG MM (th (rawTensorD MG MM L)) [] :=
    mapTensorLeft_respects MG MG MM H.hG H.hG_zero H.hG_add H.hG_act hcyc
  have h3 : TensorRel MG MM (tF (tG L) ++ negTensorList MG L) (rawTensorD MG MM (th L)) :=
    TensorRel.trans (hhtpy L)
      (TensorRel.trans (TensorRel.cong_append (TensorRel.refl _) h2)
        (by rw [List.append_nil]; exact TensorRel.refl _))
  -- From tF(tG L) - L ~ d(th L), we get tF(tG L) - d(th L) ~ L
  have h4 := TensorRel.cong_append (TensorRel.refl (tF (tG L)))
    (TensorRel.symm (tensorRel_neg_cong MG MM h3))
  have hneg_app : negTensorList MG (tF (tG L) ++ negTensorList MG L) =
      negTensorList MG (tF (tG L)) ++ L := by
    simp only [negTensorList, List.map_append]
    congr 1
    clear hcyc hcycF hK₁ h1 h2 h3 h4
    induction L with
    | nil => rfl
    | cons p tl ih =>
      simp only [List.map_cons, ab_neg_neg MG.toAbGroup]
      exact congrArg (p :: ·) ih
  rw [hneg_app] at h4
  have h5 : TensorRel MG MM (tF (tG L) ++ (negTensorList MG (tF (tG L)) ++ L)) L := by
    rw [← List.append_assoc]
    exact TensorRel.trans (TensorRel.cong_append (tensorRel_append_neg MG MM (tF (tG L))) (TensorRel.refl L))
      (TensorRel.refl L)
  exact TensorRel.trans (TensorRel.cong_append h1 (TensorRel.refl _)) (TensorRel.trans h4 h5)

-- Part 5: Closure under sequential directed colimits

private def seqLift {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) (n : Nat) :
    (m : Nat) → n ≤ m → S.carrier n → S.carrier m
  | 0, h, x => (Nat.eq_zero_of_le_zero h) ▸ x
  | m + 1, h, x =>
    if heq : n = m + 1 then heq ▸ x
    else (S.step m).toFun (seqLift S n m (by omega) x)

private lemma seqLift_refl {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n : Nat) (x : S.carrier n) : seqLift S n n (Nat.le_refl n) x = x := by
  cases n with
  | zero => rfl
  | succ m => simp [seqLift]

private lemma seqLift_succ {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x : S.carrier n) :
    seqLift S n (m + 1) (Nat.le_succ_of_le h) x = (S.step m).toFun (seqLift S n m h x) := by
  have hne : n ≠ m + 1 := by omega
  simp [seqLift, hne]

private lemma seqLift_trans {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m k : Nat) (h1 : n ≤ m) (h2 : m ≤ k) (x : S.carrier n) :
    seqLift S m k h2 (seqLift S n m h1 x) = seqLift S n k (Nat.le_trans h1 h2) x := by
  induction h2 with
  | refl => exact seqLift_refl S m _
  | @step k' hk' ih =>
    rw [seqLift_succ S m k' hk', ih, seqLift_succ S n k' (Nat.le_trans h1 hk')]

private lemma seqLift_zero {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) : seqLift S n m h (S.mod n).zero = (S.mod m).zero := by
  induction h with
  | refl => exact seqLift_refl S n _
  | @step k hk ih => rw [seqLift_succ S n k hk, ih, (S.step k).map_zero]

private lemma seqLift_add {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x y : S.carrier n) :
    seqLift S n m h ((S.mod n).add x y) = (S.mod m).add (seqLift S n m h x) (seqLift S n m h y) := by
  induction h with
  | refl => rw [seqLift_refl, seqLift_refl, seqLift_refl]
  | @step k hk ih => rw [seqLift_succ S n k hk, seqLift_succ S n k hk, seqLift_succ S n k hk, ih, (S.step k).map_add]

private lemma seqLift_act {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x : S.carrier n) (a : R) :
    seqLift S n m h ((S.mod n).act x a) = (S.mod m).act (seqLift S n m h x) a := by
  induction h with
  | refl => rw [seqLift_refl, seqLift_refl]
  | @step k hk ih => rw [seqLift_succ S n k hk, seqLift_succ S n k hk, ih, (S.step k).map_act]

private lemma seqLift_eps {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x : S.carrier n) :
    seqLift S n m h ((S.mod n).eps x) = (S.mod m).eps (seqLift S n m h x) := by
  induction h with
  | refl => rw [seqLift_refl, seqLift_refl]
  | @step k hk ih => rw [seqLift_succ S n k hk, seqLift_succ S n k hk, ih, (S.step k).map_eps]

private lemma seqLift_d {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x : S.carrier n) :
    seqLift S n m h ((S.mod n).d x) = (S.mod m).d (seqLift S n m h x) := by
  induction h with
  | refl => rw [seqLift_refl, seqLift_refl]
  | @step k hk ih => rw [seqLift_succ S n k hk, seqLift_succ S n k hk, ih, (S.step k).map_d]

private def maxLevel {R : Type} {A : DGAlgebra R} {S : SeqDGSystem A} : List (SeqElem S) → Nat
  | [] => 0
  | e :: tl => max e.level (maxLevel tl)

private def evalAtLevel {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    (L : List (SeqElem S)) → (N : Nat) → maxLevel L ≤ N → S.carrier N
  | [], N, _ => (S.mod N).zero
  | e :: tl, N, h =>
    (S.mod N).add (seqLift S e.level N (Nat.le_trans (Nat.le_max_left _ _) h) e.val)
      (evalAtLevel S tl N (Nat.le_trans (Nat.le_max_right _ _) h))

private lemma evalAtLevel_append {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (L₁ L₂ : List (SeqElem S)) (N : Nat) (h : maxLevel (L₁ ++ L₂) ≤ N) :
    evalAtLevel S (L₁ ++ L₂) N h =
      (S.mod N).add
        (evalAtLevel S L₁ N (Nat.le_trans (by
          clear h
          induction L₁ with
          | nil => exact Nat.zero_le _
          | cons e tl ih => exact Nat.max_le.mpr ⟨Nat.le_max_left _ _, Nat.le_trans ih (Nat.le_max_right _ _)⟩) h))
        (evalAtLevel S L₂ N (Nat.le_trans (by
          clear h
          induction L₁ with
          | nil => exact Nat.le_refl _
          | cons e tl ih => exact Nat.le_trans ih (Nat.le_max_right e.level (maxLevel (tl ++ L₂)))) h)) := by
  induction L₁ with
  | nil => simp [evalAtLevel, (S.mod N).zero_add]
  | cons e tl ih =>
    simp only [List.cons_append, evalAtLevel, ih, (S.mod N).add_assoc]

private lemma evalAtLevel_lift {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (L : List (SeqElem S)) (N M : Nat) (hN : maxLevel L ≤ N) (hNM : N ≤ M) :
    seqLift S N M hNM (evalAtLevel S L N hN) = evalAtLevel S L M (Nat.le_trans hN hNM) := by
  induction L with
  | nil => exact seqLift_zero S N M hNM
  | cons e tl ih =>
    simp only [evalAtLevel, seqLift_add, seqLift_trans, ih]

private lemma seqColimRel_eq_at_stage {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    {L₁ L₂ : List (SeqElem S)} (h : SeqColimRel S L₁ L₂) :
    ∃ N : Nat, ∃ (h1 : maxLevel L₁ ≤ N) (h2 : maxLevel L₂ ≤ N),
      evalAtLevel S L₁ N h1 = evalAtLevel S L₂ N h2 := by
  induction h with
  | refl L => exact ⟨maxLevel L, Nat.le_refl _, Nat.le_refl _, rfl⟩
  | symm _ ih =>
    obtain ⟨N, h1, h2, hEq⟩ := ih
    exact ⟨N, h2, h1, hEq.symm⟩
  | trans _ _ ih1 ih2 =>
    obtain ⟨N₁, h1, h2, hEq1⟩ := ih1
    obtain ⟨N₂, h2', h3, hEq2⟩ := ih2
    let N := max N₁ N₂
    refine ⟨N, Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h3 (Nat.le_max_right _ _), ?_⟩
    have e1 := congrArg (seqLift S N₁ N (Nat.le_max_left _ _)) hEq1
    have e2 := congrArg (seqLift S N₂ N (Nat.le_max_right _ _)) hEq2
    rw [evalAtLevel_lift, evalAtLevel_lift] at e1 e2
    exact e1.trans e2
  | cong_append _ _ ih1 ih2 =>
    obtain ⟨N₁, h1, h1', hEq1⟩ := ih1
    obtain ⟨N₂, h2, h2', hEq2⟩ := ih2
    let N := max N₁ N₂
    have hmax : ∀ (a b : List (SeqElem S)), maxLevel (a ++ b) = max (maxLevel a) (maxLevel b) := by
      intro a b
      induction a with
      | nil => simp [maxLevel]
      | cons e tl ih => simp [maxLevel, ih, Nat.max_assoc]
    refine ⟨N,
      by rw [hmax]; exact Nat.max_le.mpr ⟨Nat.le_trans h1 (Nat.le_max_left _ _), Nat.le_trans h2 (Nat.le_max_right _ _)⟩,
      by rw [hmax]; exact Nat.max_le.mpr ⟨Nat.le_trans h1' (Nat.le_max_left _ _), Nat.le_trans h2' (Nat.le_max_right _ _)⟩,
      ?_⟩
    rw [evalAtLevel_append, evalAtLevel_append]
    have e1 := congrArg (seqLift S N₁ N (Nat.le_max_left _ _)) hEq1
    have e2 := congrArg (seqLift S N₂ N (Nat.le_max_right _ _)) hEq2
    rw [evalAtLevel_lift, evalAtLevel_lift] at e1 e2
    rw [e1, e2]
  | comm L₁ L₂ =>
    have hmax : ∀ (a b : List (SeqElem S)), maxLevel (a ++ b) = max (maxLevel a) (maxLevel b) := by
      intro a b
      induction a with
      | nil => simp [maxLevel]
      | cons e tl ih => simp [maxLevel, ih, Nat.max_assoc]
    let N := max (maxLevel L₁) (maxLevel L₂)
    refine ⟨N, by rw [hmax]; exact Nat.le_refl _, by rw [hmax, Nat.max_comm]; exact Nat.le_refl _, ?_⟩
    rw [evalAtLevel_append, evalAtLevel_append, (S.mod N).add_comm]
  | zero_at n =>
    refine ⟨n, by simp [maxLevel], Nat.zero_le _, ?_⟩
    simp only [evalAtLevel, seqLift_refl, (S.mod n).zero_add]
  | add_at n x y =>
    refine ⟨n, by simp [maxLevel], by simp [maxLevel], ?_⟩
    simp only [evalAtLevel, seqLift_refl, ab_add_zero (S.mod n).toAbGroup]
  | step_at n x =>
    refine ⟨n + 1, by simp [maxLevel], by simp [maxLevel], ?_⟩
    simp only [evalAtLevel, seqLift_succ S n n (Nat.le_refl n), seqLift_refl]

private lemma seqColimRel_equiv {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A) :
    Equivalence (SeqColimRel S) :=
  ⟨SeqColimRel.refl, SeqColimRel.symm, SeqColimRel.trans⟩

private lemma seqColimRel_iff_quot {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (L₁ L₂ : List (SeqElem S)) :
    Quot.mk (SeqColimRel S) L₁ = Quot.mk (SeqColimRel S) L₂ ↔ SeqColimRel S L₁ L₂ := by
  constructor
  · intro h
    let st : Setoid (List (SeqElem S)) := ⟨SeqColimRel S, seqColimRel_equiv S⟩
    exact Quotient.exact (s := st) h
  · exact Quot.sound

private lemma seqColimRel_singleton_lift {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (n m : Nat) (h : n ≤ m) (x : S.carrier n) :
    SeqColimRel S [⟨n, x⟩] [⟨m, seqLift S n m h x⟩] := by
  induction h with
  | refl => rw [seqLift_refl]; exact SeqColimRel.refl _
  | @step k hk ih =>
    rw [seqLift_succ S n k hk]
    exact SeqColimRel.trans ih (SeqColimRel.step_at k _)

private lemma seqColimRel_eq_evalAtLevel {R : Type} {A : DGAlgebra R} (S : SeqDGSystem A)
    (L : List (SeqElem S)) (N : Nat) (h : maxLevel L ≤ N) :
    SeqColimRel S L [⟨N, evalAtLevel S L N h⟩] := by
  induction L with
  | nil => exact SeqColimRel.symm (SeqColimRel.zero_at N)
  | cons e tl ih =>
    have h1 := seqColimRel_singleton_lift S e.level N (Nat.le_trans (Nat.le_max_left _ _) h) e.val
    have h2 := ih (Nat.le_trans (Nat.le_max_right _ _) h)
    exact SeqColimRel.trans (SeqColimRel.cong_append h1 h2)
      (SeqColimRel.symm (SeqColimRel.add_at N _ _))

private lemma part5 (R : Type) (A : DGAlgebra R) (S : SeqDGSystem A)
    (hS : ∀ n, IsHFlat (S.mod n)) :
    ∃ ML : RightDGMod A (Quot (SeqColimRel S)),
      ML.zero = Quot.mk (SeqColimRel S) [] ∧
      (∀ L₁ L₂, ML.add (Quot.mk (SeqColimRel S) L₁) (Quot.mk (SeqColimRel S) L₂) =
                Quot.mk (SeqColimRel S) (L₁ ++ L₂)) ∧
      (∀ n x, ML.d (Quot.mk (SeqColimRel S) [⟨n, x⟩]) =
              Quot.mk (SeqColimRel S) [⟨n, (S.mod n).d x⟩]) ∧
      (∀ n x, ML.eps (Quot.mk (SeqColimRel S) [⟨n, x⟩]) =
              Quot.mk (SeqColimRel S) [⟨n, (S.mod n).eps x⟩]) ∧
      (∀ n x a, ML.act (Quot.mk (SeqColimRel S) [⟨n, x⟩]) a =
                Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act x a⟩]) ∧
      IsHFlat ML := by
  let mapSeq (f : ∀ n, S.carrier n → S.carrier n) (L : List (SeqElem S)) : List (SeqElem S) :=
    L.map (fun e => ⟨e.level, f e.level e.val⟩)
  have mapSeq_resp : ∀ (f : ∀ n, S.carrier n → S.carrier n),
      (∀ n, f n (S.mod n).zero = (S.mod n).zero) →
      (∀ n x y, f n ((S.mod n).add x y) = (S.mod n).add (f n x) (f n y)) →
      (∀ n x, (S.step n).toFun (f n x) = f (n + 1) ((S.step n).toFun x)) →
      ∀ {L₁ L₂}, SeqColimRel S L₁ L₂ → SeqColimRel S (mapSeq f L₁) (mapSeq f L₂) := by
    intro f hf0 hfadd hfstep L₁ L₂ h
    induction h with
    | refl _ => exact SeqColimRel.refl _
    | symm _ ih => exact SeqColimRel.symm ih
    | trans _ _ ih1 ih2 => exact SeqColimRel.trans ih1 ih2
    | cong_append _ _ ih1 ih2 => simp only [mapSeq, List.map_append]; exact SeqColimRel.cong_append ih1 ih2
    | comm _ _ => simp only [mapSeq, List.map_append]; exact SeqColimRel.comm _ _
    | zero_at n => simp only [mapSeq, List.map_cons, List.map_nil, hf0]; exact SeqColimRel.zero_at n
    | add_at n x y => simp only [mapSeq, List.map_cons, List.map_nil, hfadd]; exact SeqColimRel.add_at n _ _
    | step_at n x =>
      simp only [mapSeq, List.map_cons, List.map_nil, ← hfstep]
      exact SeqColimRel.step_at n _
  let qAdd : Quot (SeqColimRel S) → Quot (SeqColimRel S) → Quot (SeqColimRel S) := fun q₁ q₂ =>
    Quot.lift (fun L₁ => Quot.lift (fun L₂ => Quot.mk (SeqColimRel S) (L₁ ++ L₂))
      (fun _ _ h => Quot.sound (SeqColimRel.cong_append (SeqColimRel.refl _) h)) q₂)
      (fun _ _ h => by
        induction q₂ using Quot.ind with
        | _ L₂ => exact Quot.sound (SeqColimRel.cong_append h (SeqColimRel.refl _))) q₁
  let qNeg : Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
    Quot.lift (fun L => Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).neg) L))
      (fun _ _ h => Quot.sound (mapSeq_resp _ (fun n => ab_neg_zero (S.mod n).toAbGroup)
        (fun n => ab_neg_add (S.mod n).toAbGroup) (fun n x => dgHom_map_neg (S.step n) x) h))
  let qD : Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
    Quot.lift (fun L => Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).d) L))
      (fun _ _ h => Quot.sound (mapSeq_resp _ (fun n => (S.mod n).d_zero)
        (fun n => (S.mod n).d_add) (fun n x => (S.step n).map_d x) h))
  let qEps : Quot (SeqColimRel S) → Quot (SeqColimRel S) :=
    Quot.lift (fun L => Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).eps) L))
      (fun _ _ h => Quot.sound (mapSeq_resp _ (fun n => (S.mod n).eps_zero)
        (fun n => (S.mod n).eps_add) (fun n x => (S.step n).map_eps x) h))
  let qAct : Quot (SeqColimRel S) → R → Quot (SeqColimRel S) := fun q a =>
    Quot.lift (fun L => Quot.mk (SeqColimRel S) (mapSeq (fun n x => (S.mod n).act x a) L))
      (fun _ _ h => Quot.sound (mapSeq_resp _ (fun n => rdg_act_zero_left (S.mod n) a)
        (fun n x y => (S.mod n).act_add_left x y a) (fun n x => (S.step n).map_act x a) h)) q
  -- Helper: every element of Quot (SeqColimRel S) is of the form ⟦[⟨n, x⟩]⟧
  have hsingle : ∀ q : Quot (SeqColimRel S), ∃ (n : Nat) (x : S.carrier n), q = Quot.mk (SeqColimRel S) [⟨n, x⟩] := by
    intro q
    induction q using Quot.ind with
    | _ L =>
      exact ⟨maxLevel L, evalAtLevel S L (maxLevel L) (Nat.le_refl _),
        Quot.sound (seqColimRel_eq_evalAtLevel S L (maxLevel L) (Nat.le_refl _))⟩
  let ML : RightDGMod A (Quot (SeqColimRel S)) :=
    { zero := Quot.mk (SeqColimRel S) []
      add := qAdd
      neg := qNeg
      add_assoc := fun a b c => by
        induction a using Quot.ind with | _ L₁ =>
        induction b using Quot.ind with | _ L₂ =>
        induction c using Quot.ind with | _ L₃ =>
        change Quot.mk (SeqColimRel S) ((L₁ ++ L₂) ++ L₃) = Quot.mk (SeqColimRel S) (L₁ ++ (L₂ ++ L₃))
        rw [List.append_assoc]
      add_comm := fun a b => by
        induction a using Quot.ind with | _ L₁ =>
        induction b using Quot.ind with | _ L₂ =>
        exact Quot.sound (SeqColimRel.comm L₁ L₂)
      zero_add := fun a => by
        induction a using Quot.ind with | _ L => rfl
      add_left_neg := fun a => by
        obtain ⟨n, x, rfl⟩ := hsingle a
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).neg x⟩, ⟨n, x⟩] = Quot.mk (SeqColimRel S) []
        exact Quot.sound (SeqColimRel.trans
          (SeqColimRel.symm (SeqColimRel.add_at n ((S.mod n).neg x) x))
          (by rw [(S.mod n).add_left_neg]; exact SeqColimRel.zero_at n))
      d := qD
      d_zero := rfl
      d_add := fun a b => by
        induction a using Quot.ind with | _ L₁ =>
        induction b using Quot.ind with | _ L₂ =>
        change Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).d) (L₁ ++ L₂)) =
          Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).d) L₁ ++ mapSeq (fun n => (S.mod n).d) L₂)
        simp [mapSeq]
      d_comp := fun a => by
        obtain ⟨n, x, rfl⟩ := hsingle a
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).d ((S.mod n).d x)⟩] = Quot.mk (SeqColimRel S) []
        rw [(S.mod n).d_comp]; exact Quot.sound (SeqColimRel.zero_at n)
      act := qAct
      eps := qEps
      act_one := fun a => by
        obtain ⟨n, x, rfl⟩ := hsingle a
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act x A.one⟩] = Quot.mk (SeqColimRel S) [⟨n, x⟩]
        rw [(S.mod n).act_one]
      act_mul := fun x a b => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act v (A.mul a b)⟩] =
          Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act ((S.mod n).act v a) b⟩]
        rw [(S.mod n).act_mul]
      act_add_left := fun x y a => by
        induction x using Quot.ind with | _ L₁ =>
        induction y using Quot.ind with | _ L₂ =>
        change Quot.mk (SeqColimRel S) (mapSeq (fun n x => (S.mod n).act x a) (L₁ ++ L₂)) =
          Quot.mk (SeqColimRel S) (mapSeq (fun n x => (S.mod n).act x a) L₁ ++ mapSeq (fun n x => (S.mod n).act x a) L₂)
        simp [mapSeq]
      act_add_right := fun x a b => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act v (A.add a b)⟩] =
          Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act v a⟩, ⟨n, (S.mod n).act v b⟩]
        rw [(S.mod n).act_add_right]; exact Quot.sound (SeqColimRel.add_at n _ _)
      eps_zero := rfl
      eps_add := fun a b => by
        induction a using Quot.ind with | _ L₁ =>
        induction b using Quot.ind with | _ L₂ =>
        change Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).eps) (L₁ ++ L₂)) =
          Quot.mk (SeqColimRel S) (mapSeq (fun n => (S.mod n).eps) L₁ ++ mapSeq (fun n => (S.mod n).eps) L₂)
        simp [mapSeq]
      eps_act := fun x a => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).eps ((S.mod n).act v a)⟩] =
          Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act ((S.mod n).eps v) (A.eps a)⟩]
        rw [(S.mod n).eps_act]
      eps_invol := fun x => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).eps ((S.mod n).eps v)⟩] = Quot.mk (SeqColimRel S) [⟨n, v⟩]
        rw [(S.mod n).eps_invol]
      d_eps := fun x => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).d ((S.mod n).eps v)⟩] =
          Quot.mk (SeqColimRel S) [⟨n, (S.mod n).neg ((S.mod n).eps ((S.mod n).d v))⟩]
        rw [(S.mod n).d_eps]
      d_act := fun x a => by
        obtain ⟨n, v, rfl⟩ := hsingle x
        change Quot.mk (SeqColimRel S) [⟨n, (S.mod n).d ((S.mod n).act v a)⟩] =
          Quot.mk (SeqColimRel S) [⟨n, (S.mod n).act ((S.mod n).d v) a⟩, ⟨n, (S.mod n).act ((S.mod n).eps v) (A.d a)⟩]
        rw [(S.mod n).d_act]; exact Quot.sound (SeqColimRel.add_at n _ _) }
  refine ⟨ML, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl, ?_⟩
  -- Prove IsHFlat ML via finite-stage lifting of TensorRel ML MM
  intro M MM hacyc L hcyc
  rw [tensorRel_iff_quot] at hcyc
  let incl (n : Nat) : DGModHom (S.mod n) ML :=
    { toFun := fun x => Quot.mk (SeqColimRel S) [⟨n, x⟩]
      map_zero := Quot.sound (SeqColimRel.zero_at n)
      map_add := fun x y => Quot.sound (SeqColimRel.add_at n x y)
      map_act := fun _ _ => rfl
      map_eps := fun _ => rfl
      map_d := fun _ => rfl }
  let hlift_hom : ∀ (n m : Nat) (h : n ≤ m), DGModHom (S.mod n) (S.mod m) := fun n m h =>
    { toFun := seqLift S n m h
      map_zero := seqLift_zero S n m h
      map_add := seqLift_add S n m h
      map_act := seqLift_act S n m h
      map_eps := seqLift_eps S n m h
      map_d := seqLift_d S n m h }
  -- Any list in ML × M lifts to some stage N
  have hlift_list : ∀ (A_list : List (Quot (SeqColimRel S) × M)),
      ∃ (N : Nat) (A_N : List (S.carrier N × M)),
        mapTensorLeft (incl N).toFun A_N = A_list := by
    intro A_list
    induction A_list with
    | nil => exact ⟨0, [], rfl⟩
    | cons p tl ih =>
      obtain ⟨n, x, hx⟩ := hsingle p.1
      obtain ⟨N, tl_N, htl⟩ := ih
      let K := max n N
      refine ⟨K, (seqLift S n K (Nat.le_max_left _ _) x, p.2) ::
          mapTensorLeft (seqLift S N K (Nat.le_max_right _ _)) tl_N, ?_⟩
      simp only [mapTensorLeft, List.map_cons, List.map_map]
      congr 1
      · refine Prod.ext ?_ rfl
        rw [hx]
        exact (Quot.sound (seqColimRel_singleton_lift S n K (Nat.le_max_left _ _) x)).symm
      · rw [← htl]
        clear htl
        induction tl_N with
        | nil => rfl
        | cons q qs ihq =>
          simp only [List.map_cons, Function.comp]
          congr 1
          exact Prod.ext (Quot.sound (seqColimRel_singleton_lift S N K (Nat.le_max_right _ _) q.1)).symm rfl
  -- Key lemma: if two stage-k and stage-l lists have the same image in ML × M, they become equal at some stage N ≥ max k l
  have hlift_eq : ∀ (k l : Nat) (Ak : List (S.carrier k × M)) (Bl : List (S.carrier l × M)),
      mapTensorLeft (incl k).toFun Ak = mapTensorLeft (incl l).toFun Bl →
      ∃ (N : Nat) (hk : k ≤ N) (hl : l ≤ N),
        mapTensorLeft (seqLift S k N hk) Ak = mapTensorLeft (seqLift S l N hl) Bl := by
    intro k l Ak
    induction Ak with
    | nil =>
      intro Bl hEq
      cases Bl with
      | nil => exact ⟨max k l, Nat.le_max_left _ _, Nat.le_max_right _ _, rfl⟩
      | cons _ _ => simp [mapTensorLeft] at hEq
    | cons a as iha =>
      intro Bl hEq
      cases Bl with
      | nil => simp [mapTensorLeft] at hEq
      | cons b bs =>
        simp only [mapTensorLeft, List.map_cons, List.cons.injEq] at hEq
        obtain ⟨N₁, hk1, hl1, htl⟩ := iha bs hEq.2
        have hab1 : Quot.mk (SeqColimRel S) [⟨k, a.1⟩] = Quot.mk (SeqColimRel S) [⟨l, b.1⟩] :=
          congrArg Prod.fst hEq.1
        have hab2 : a.2 = b.2 := congrArg Prod.snd hEq.1
        rw [seqColimRel_iff_quot] at hab1
        obtain ⟨N₂, hk2, hl2, hval⟩ := seqColimRel_eq_at_stage S hab1
        have hk2' : k ≤ N₂ := by simp [maxLevel] at hk2; exact hk2
        have hl2' : l ≤ N₂ := by simp [maxLevel] at hl2; exact hl2
        have hval' : seqLift S k N₂ hk2' a.1 = seqLift S l N₂ hl2' b.1 := by
          simp only [evalAtLevel, ab_add_zero (S.mod N₂).toAbGroup] at hval
          exact hval
        let N := max N₁ N₂
        refine ⟨N, Nat.le_trans hk1 (Nat.le_max_left _ _), Nat.le_trans hl1 (Nat.le_max_left _ _), ?_⟩
        simp only [mapTensorLeft, List.map_cons]
        congr 1
        · refine Prod.ext ?_ hab2
          have := congrArg (seqLift S N₂ N (Nat.le_max_right _ _)) hval'
          rw [seqLift_trans, seqLift_trans] at this
          exact this
        · have := congrArg (mapTensorLeft (M := M) (seqLift S N₁ N (Nat.le_max_left _ _))) htl
          simp only [mapTensorLeft, List.map_map] at this ⊢
          have hcomp : ∀ (u : Nat) (hu1 : u ≤ N₁) (L' : List (S.carrier u × M)),
              List.map ((fun p => (seqLift S N₁ N (Nat.le_max_left _ _) p.1, p.2)) ∘
                (fun p => (seqLift S u N₁ hu1 p.1, p.2))) L' =
              List.map (fun p => (seqLift S u N (Nat.le_trans hu1 (Nat.le_max_left _ _)) p.1, p.2)) L' := by
            intro u hu1 L'
            induction L' with
            | nil => rfl
            | cons p ps ihp =>
              simp only [List.map_cons, Function.comp, seqLift_trans]
              exact congrArg _ ihp
          rw [hcomp k hk1 as, hcomp l hl1 bs] at this
          exact this
  -- Finite-stage induction on TensorRel ML MM
  have hlift_rel : ∀ {A_list B_list : List (Quot (SeqColimRel S) × M)},
      TensorRel ML MM A_list B_list →
      ∀ (k l : Nat) (Ak : List (S.carrier k × M)) (Bl : List (S.carrier l × M)),
        mapTensorLeft (incl k).toFun Ak = A_list →
        mapTensorLeft (incl l).toFun Bl = B_list →
        ∃ (N : Nat) (hk : k ≤ N) (hl : l ≤ N),
          TensorRel (S.mod N) MM
            (mapTensorLeft (seqLift S k N hk) Ak) (mapTensorLeft (seqLift S l N hl) Bl) := by
    intro A_list B_list hrel
    induction hrel with
    | refl _ =>
      intro k l Ak Bl hAk hBl
      obtain ⟨N, hk, hl, hEq⟩ := hlift_eq k l Ak Bl (hAk.trans hBl.symm)
      exact ⟨N, hk, hl, hEq ▸ TensorRel.refl _⟩
    | symm _ ih =>
      intro k l Ak Bl hAk hBl
      obtain ⟨N, hl, hk, h⟩ := ih l k Bl Ak hBl hAk
      exact ⟨N, hk, hl, TensorRel.symm h⟩
    | trans _ _ ih1 ih2 =>
      intro k l Ak Bl hAk hBl
      obtain ⟨m, Cm, hCm⟩ := hlift_list _
      obtain ⟨N₁, hk1, hm1, h1⟩ := ih1 k m Ak Cm hAk hCm
      obtain ⟨N₂, hm2, hl2, h2⟩ := ih2 m l Cm Bl hCm hBl
      let N := max N₁ N₂
      refine ⟨N, Nat.le_trans hk1 (Nat.le_max_left _ _), Nat.le_trans hl2 (Nat.le_max_right _ _), ?_⟩
      have h1' := mapTensorLeft_respects (S.mod N₁) (S.mod N) MM (seqLift S N₁ N (Nat.le_max_left _ _))
        (seqLift_zero _ _ _ _) (seqLift_add _ _ _ _) (seqLift_act _ _ _ _) h1
      have h2' := mapTensorLeft_respects (S.mod N₂) (S.mod N) MM (seqLift S N₂ N (Nat.le_max_right _ _))
        (seqLift_zero _ _ _ _) (seqLift_add _ _ _ _) (seqLift_act _ _ _ _) h2
      have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
        intro u v huv hvN L'
        induction L' with
        | nil => rfl
        | cons p ps ihp =>
          simp only [mapTensorLeft, List.map_cons, seqLift_trans]
          exact congrArg _ ihp
      rw [hcomp k N₁ hk1 _ Ak, hcomp m N₁ hm1 _ Cm] at h1'
      rw [hcomp m N₂ hm2 _ Cm, hcomp l N₂ hl2 _ Bl] at h2'
      exact TensorRel.trans h1' h2'
    | @cong_append A1 A1' A2 A2' _ _ ih1 ih2 =>
      intro k l Ak Bl hAk hBl
      obtain ⟨k1, Ak1, hAk1⟩ := hlift_list A1
      obtain ⟨k2, Ak2, hAk2⟩ := hlift_list A2
      obtain ⟨l1, Bl1, hBl1⟩ := hlift_list A1'
      obtain ⟨l2, Bl2, hBl2⟩ := hlift_list A2'
      obtain ⟨N1, hk1, hl1, h1⟩ := ih1 k1 l1 Ak1 Bl1 hAk1 hBl1
      obtain ⟨N2, hk2, hl2, h2⟩ := ih2 k2 l2 Ak2 Bl2 hAk2 hBl2
      let M0 := max N1 N2
      have hcomp : ∀ (u v w : Nat) (huv : u ≤ v) (hvw : v ≤ w) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v w hvw) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u w (Nat.le_trans huv hvw)) L' := by
        intro u v w huv hvw L'
        induction L' with
        | nil => rfl
        | cons p ps ihp =>
          simp only [mapTensorLeft, List.map_cons, seqLift_trans]
          exact congrArg _ ihp
      let A_M0 := mapTensorLeft (seqLift S k1 M0 (Nat.le_trans hk1 (Nat.le_max_left _ _))) Ak1 ++
                  mapTensorLeft (seqLift S k2 M0 (Nat.le_trans hk2 (Nat.le_max_right _ _))) Ak2
      let B_M0 := mapTensorLeft (seqLift S l1 M0 (Nat.le_trans hl1 (Nat.le_max_left _ _))) Bl1 ++
                  mapTensorLeft (seqLift S l2 M0 (Nat.le_trans hl2 (Nat.le_max_right _ _))) Bl2
      have hA_M0_eq : mapTensorLeft (incl M0).toFun A_M0 = A1 ++ A2 := by
        have hpush : ∀ (u : Nat) (hu : u ≤ M0) (L' : List (S.carrier u × M)),
            mapTensorLeft (incl M0).toFun (mapTensorLeft (seqLift S u M0 hu) L') =
            mapTensorLeft (incl u).toFun L' := by
          intro u hu L'
          induction L' with
          | nil => rfl
          | cons p ps ihp =>
            simp only [mapTensorLeft, List.map_cons]
            congr 1
            exact Prod.ext (Quot.sound (seqColimRel_singleton_lift S u M0 hu p.1)).symm rfl
        simp only [A_M0, mapTensorLeft, List.map_append]
        change mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak1) ++
               mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak2) = A1 ++ A2
        rw [hpush k1 _ Ak1, hpush k2 _ Ak2, hAk1, hAk2]
      have hB_M0_eq : mapTensorLeft (incl M0).toFun B_M0 = A1' ++ A2' := by
        have hpush : ∀ (u : Nat) (hu : u ≤ M0) (L' : List (S.carrier u × M)),
            mapTensorLeft (incl M0).toFun (mapTensorLeft (seqLift S u M0 hu) L') =
            mapTensorLeft (incl u).toFun L' := by
          intro u hu L'
          induction L' with
          | nil => rfl
          | cons p ps ihp =>
            simp only [mapTensorLeft, List.map_cons]
            congr 1
            exact Prod.ext (Quot.sound (seqColimRel_singleton_lift S u M0 hu p.1)).symm rfl
        simp only [B_M0, mapTensorLeft, List.map_append]
        change mapTensorLeft (incl M0).toFun (mapTensorLeft _ Bl1) ++
               mapTensorLeft (incl M0).toFun (mapTensorLeft _ Bl2) = A1' ++ A2'
        rw [hpush l1 _ Bl1, hpush l2 _ Bl2, hBl1, hBl2]
      obtain ⟨Na, hka, hMa, hEqA⟩ := hlift_eq k M0 Ak A_M0 (hAk.trans hA_M0_eq.symm)
      obtain ⟨Nb, hlb, hMb, hEqB⟩ := hlift_eq l M0 Bl B_M0 (hBl.trans hB_M0_eq.symm)
      let N := max Na Nb
      refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _), ?_⟩
      have h1' := mapTensorLeft_respects (S.mod N1) (S.mod N) MM
        (seqLift S N1 N (Nat.le_trans (Nat.le_max_left _ _) (Nat.le_trans hMa (Nat.le_max_left _ _))))
        (seqLift_zero _ _ _ _) (seqLift_add _ _ _ _) (seqLift_act _ _ _ _) h1
      have h2' := mapTensorLeft_respects (S.mod N2) (S.mod N) MM
        (seqLift S N2 N (Nat.le_trans (Nat.le_max_right _ _) (Nat.le_trans hMa (Nat.le_max_left _ _))))
        (seqLift_zero _ _ _ _) (seqLift_add _ _ _ _) (seqLift_act _ _ _ _) h2
      have hAB_M0 : TensorRel (S.mod N) MM
          (mapTensorLeft (seqLift S M0 N (Nat.le_trans hMa (Nat.le_max_left _ _))) A_M0)
          (mapTensorLeft (seqLift S M0 N (Nat.le_trans hMb (Nat.le_max_right _ _))) B_M0) := by
        simp only [A_M0, B_M0, mapTensorLeft, List.map_append]
        change TensorRel (S.mod N) MM
          (mapTensorLeft _ (mapTensorLeft _ Ak1) ++ mapTensorLeft _ (mapTensorLeft _ Ak2))
          (mapTensorLeft _ (mapTensorLeft _ Bl1) ++ mapTensorLeft _ (mapTensorLeft _ Bl2))
        rw [hcomp k1 M0 N _ _ Ak1, hcomp k2 M0 N _ _ Ak2, hcomp l1 M0 N _ _ Bl1, hcomp l2 M0 N _ _ Bl2]
        rw [hcomp k1 N1 N _ _ Ak1, hcomp l1 N1 N _ _ Bl1] at h1'
        rw [hcomp k2 N2 N _ _ Ak2, hcomp l2 N2 N _ _ Bl2] at h2'
        exact TensorRel.cong_append h1' h2'
      have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
      have hB_N := congrArg (mapTensorLeft (M := M) (seqLift S Nb N (Nat.le_max_right _ _))) hEqB
      rw [hcomp k Na N _ _ Ak, hcomp M0 Na N _ _ A_M0] at hA_N
      rw [hcomp l Nb N _ _ Bl, hcomp M0 Nb N _ _ B_M0] at hB_N
      rw [hA_N, hB_N]
      exact hAB_M0
    | comm L1 L2 =>
      intro k l Ak Bl hAk hBl
      obtain ⟨k1, Ak1, hAk1⟩ := hlift_list L1
      obtain ⟨k2, Ak2, hAk2⟩ := hlift_list L2
      let M0 := max k1 k2
      let U1 := mapTensorLeft (seqLift S k1 M0 (Nat.le_max_left _ _)) Ak1
      let U2 := mapTensorLeft (seqLift S k2 M0 (Nat.le_max_right _ _)) Ak2
      have hpush : ∀ (u : Nat) (hu : u ≤ M0) (L' : List (S.carrier u × M)),
          mapTensorLeft (incl M0).toFun (mapTensorLeft (seqLift S u M0 hu) L') =
          mapTensorLeft (incl u).toFun L' := by
        intro u hu L'
        induction L' with
        | nil => rfl
        | cons p ps ihp =>
          simp only [mapTensorLeft, List.map_cons]
          congr 1
          exact Prod.ext (Quot.sound (seqColimRel_singleton_lift S u M0 hu p.1)).symm rfl
      have hU12 : mapTensorLeft (incl M0).toFun (U1 ++ U2) = L1 ++ L2 := by
        simp only [U1, U2, mapTensorLeft, List.map_append]
        change mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak1) ++
               mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak2) = L1 ++ L2
        rw [hpush k1 _ Ak1, hpush k2 _ Ak2, hAk1, hAk2]
      have hU21 : mapTensorLeft (incl M0).toFun (U2 ++ U1) = L2 ++ L1 := by
        simp only [U1, U2, mapTensorLeft, List.map_append]
        change mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak2) ++
               mapTensorLeft (incl M0).toFun (mapTensorLeft _ Ak1) = L2 ++ L1
        rw [hpush k2 _ Ak2, hpush k1 _ Ak1, hAk2, hAk1]
      obtain ⟨Na, hka, hMa, hEqA⟩ := hlift_eq k M0 Ak (U1 ++ U2) (hAk.trans hU12.symm)
      obtain ⟨Nb, hlb, hMb, hEqB⟩ := hlift_eq l M0 Bl (U2 ++ U1) (hBl.trans hU21.symm)
      let N := max Na Nb
      refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _), ?_⟩
      have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
        intro u v huv hvN L'
        induction L' with
        | nil => rfl
        | cons p ps ihp =>
          simp only [mapTensorLeft, List.map_cons, seqLift_trans]
          exact congrArg _ ihp
      have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
      have hB_N := congrArg (mapTensorLeft (M := M) (seqLift S Nb N (Nat.le_max_right _ _))) hEqB
      rw [hcomp k Na _ _ Ak, hcomp M0 Na _ _ (U1 ++ U2)] at hA_N
      rw [hcomp l Nb _ _ Bl, hcomp M0 Nb _ _ (U2 ++ U1)] at hB_N
      rw [hA_N, hB_N]
      simp only [mapTensorLeft, List.map_append]
      exact TensorRel.comm _ _
    | zero_left m =>
      intro k l Ak Bl hAk hBl
      have h0 : mapTensorLeft (incl 0).toFun [((S.mod 0).zero, m)] = [(ML.zero, m)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil]
        exact congrArg (· :: []) (Prod.ext (Quot.sound (SeqColimRel.zero_at 0)) rfl)
      obtain ⟨Na, hka, h0a, hEqA⟩ := hlift_eq k 0 Ak [((S.mod 0).zero, m)] (hAk.trans h0.symm)
      cases Bl with
      | cons _ _ => simp [mapTensorLeft] at hBl
      | nil =>
        let N := max Na l
        refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_max_right _ _, ?_⟩
        have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
            mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
            mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
          intro u v huv hvN L'
          induction L' with
          | nil => rfl
          | cons p ps ihp => simp only [mapTensorLeft, List.map_cons, seqLift_trans]; exact congrArg _ ihp
        have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
        rw [hcomp k Na _ _ Ak, hcomp 0 Na _ _ _] at hA_N
        rw [hA_N]
        simp only [mapTensorLeft, List.map_cons, List.map_nil, seqLift_zero]
        exact TensorRel.zero_left m
    | zero_right x =>
      intro k l Ak Bl hAk hBl
      cases Ak with
      | nil => simp [mapTensorLeft] at hAk
      | cons a as =>
        cases as with
        | cons _ _ => simp [mapTensorLeft] at hAk
        | nil =>
          cases Bl with
          | cons _ _ => simp [mapTensorLeft] at hBl
          | nil =>
            simp only [mapTensorLeft, List.map_cons, List.map_nil, List.cons.injEq, and_true] at hAk
            have hm0 : a.2 = MM.zero := congrArg Prod.snd hAk
            let N := max k l
            refine ⟨N, Nat.le_max_left _ _, Nat.le_max_right _ _, ?_⟩
            simp only [mapTensorLeft, List.map_cons, List.map_nil, hm0]
            exact TensorRel.zero_right _
    | add_left x₁ x₂ m =>
      intro k l Ak Bl hAk hBl
      obtain ⟨n1, v1, hv1⟩ := hsingle x₁
      obtain ⟨n2, v2, hv2⟩ := hsingle x₂
      let M0 := max n1 n2
      let u1 := seqLift S n1 M0 (Nat.le_max_left _ _) v1
      let u2 := seqLift S n2 M0 (Nat.le_max_right _ _) v2
      have hu1 : (incl M0).toFun u1 = x₁ := by
        rw [hv1]; exact (Quot.sound (seqColimRel_singleton_lift S n1 M0 (Nat.le_max_left _ _) v1)).symm
      have hu2 : (incl M0).toFun u2 = x₂ := by
        rw [hv2]; exact (Quot.sound (seqColimRel_singleton_lift S n2 M0 (Nat.le_max_right _ _) v2)).symm
      have hL : mapTensorLeft (incl M0).toFun [((S.mod M0).add u1 u2, m)] = [(ML.add x₁ x₂, m)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil, (incl M0).map_add, hu1, hu2]
      have hR : mapTensorLeft (incl M0).toFun [(u1, m), (u2, m)] = [(x₁, m), (x₂, m)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil, hu1, hu2]
      obtain ⟨Na, hka, hMa, hEqA⟩ := hlift_eq k M0 Ak [((S.mod M0).add u1 u2, m)] (hAk.trans hL.symm)
      obtain ⟨Nb, hlb, hMb, hEqB⟩ := hlift_eq l M0 Bl [(u1, m), (u2, m)] (hBl.trans hR.symm)
      let N := max Na Nb
      refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _), ?_⟩
      have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
        intro u v huv hvN L'
        induction L' with
        | nil => rfl
        | cons p ps ihp => simp only [mapTensorLeft, List.map_cons, seqLift_trans]; exact congrArg _ ihp
      have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
      have hB_N := congrArg (mapTensorLeft (M := M) (seqLift S Nb N (Nat.le_max_right _ _))) hEqB
      rw [hcomp k Na _ _ Ak, hcomp M0 Na _ _ _] at hA_N
      rw [hcomp l Nb _ _ Bl, hcomp M0 Nb _ _ _] at hB_N
      rw [hA_N, hB_N]
      simp only [mapTensorLeft, List.map_cons, List.map_nil, seqLift_add]
      exact TensorRel.add_left _ _ m
    | add_right x m₁ m₂ =>
      intro k l Ak Bl hAk hBl
      obtain ⟨M0, u, hu⟩ := hsingle x
      have hL : mapTensorLeft (incl M0).toFun [(u, MM.add m₁ m₂)] = [(x, MM.add m₁ m₂)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil]; rw [hu]
      have hR : mapTensorLeft (incl M0).toFun [(u, m₁), (u, m₂)] = [(x, m₁), (x, m₂)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil]; rw [hu]
      obtain ⟨Na, hka, hMa, hEqA⟩ := hlift_eq k M0 Ak [(u, MM.add m₁ m₂)] (hAk.trans hL.symm)
      obtain ⟨Nb, hlb, hMb, hEqB⟩ := hlift_eq l M0 Bl [(u, m₁), (u, m₂)] (hBl.trans hR.symm)
      let N := max Na Nb
      refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _), ?_⟩
      have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
        intro u v huv hvN L'
        induction L' with
        | nil => rfl
        | cons p ps ihp => simp only [mapTensorLeft, List.map_cons, seqLift_trans]; exact congrArg _ ihp
      have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
      have hB_N := congrArg (mapTensorLeft (M := M) (seqLift S Nb N (Nat.le_max_right _ _))) hEqB
      rw [hcomp k Na _ _ Ak, hcomp M0 Na _ _ _] at hA_N
      rw [hcomp l Nb _ _ Bl, hcomp M0 Nb _ _ _] at hB_N
      rw [hA_N, hB_N]
      simp only [mapTensorLeft, List.map_cons, List.map_nil]
      exact TensorRel.add_right _ m₁ m₂
    | bal x a m =>
      intro k l Ak Bl hAk hBl
      obtain ⟨M0, u, hu⟩ := hsingle x
      have hL : mapTensorLeft (incl M0).toFun [((S.mod M0).act u a, m)] = [(ML.act x a, m)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil, (incl M0).map_act, hu]; rfl
      have hR : mapTensorLeft (incl M0).toFun [(u, MM.act a m)] = [(x, MM.act a m)] := by
        simp only [mapTensorLeft, List.map_cons, List.map_nil]; rw [hu]
      obtain ⟨Na, hka, hMa, hEqA⟩ := hlift_eq k M0 Ak [((S.mod M0).act u a, m)] (hAk.trans hL.symm)
      obtain ⟨Nb, hlb, hMb, hEqB⟩ := hlift_eq l M0 Bl [(u, MM.act a m)] (hBl.trans hR.symm)
      let N := max Na Nb
      refine ⟨N, Nat.le_trans hka (Nat.le_max_left _ _), Nat.le_trans hlb (Nat.le_max_right _ _), ?_⟩
      have hcomp : ∀ (u v : Nat) (huv : u ≤ v) (hvN : v ≤ N) (L' : List (S.carrier u × M)),
          mapTensorLeft (seqLift S v N hvN) (mapTensorLeft (seqLift S u v huv) L') =
          mapTensorLeft (seqLift S u N (Nat.le_trans huv hvN)) L' := by
        intro u v huv hvN L'
        induction L' with
        | nil => rfl
        | cons p ps ihp => simp only [mapTensorLeft, List.map_cons, seqLift_trans]; exact congrArg _ ihp
      have hA_N := congrArg (mapTensorLeft (M := M) (seqLift S Na N (Nat.le_max_left _ _))) hEqA
      have hB_N := congrArg (mapTensorLeft (M := M) (seqLift S Nb N (Nat.le_max_right _ _))) hEqB
      rw [hcomp k Na _ _ Ak, hcomp M0 Na _ _ _] at hA_N
      rw [hcomp l Nb _ _ Bl, hcomp M0 Nb _ _ _] at hB_N
      rw [hA_N, hB_N]
      simp only [mapTensorLeft, List.map_cons, List.map_nil, seqLift_act]
      exact TensorRel.bal _ a m
  -- Now lift L to stage k, lift the cycle relation to stage N ≥ k, solve in S.mod N, and push forward!
  obtain ⟨k, Lk, hLk⟩ := hlift_list L
  have hdLk : mapTensorLeft (incl k).toFun (rawTensorD (S.mod k) MM Lk) = rawTensorD ML MM L := by
    rw [mapTensorLeft_rawTensorD MM (incl k) Lk, hLk]
  obtain ⟨N, hkN, _, hrelN⟩ := hlift_rel hcyc k 0 (rawTensorD (S.mod k) MM Lk) [] hdLk rfl
  rw [mapTensorLeft_rawTensorD MM (hlift_hom k N hkN) Lk] at hrelN
  obtain ⟨KN, hKN⟩ := hS N M MM hacyc (mapTensorLeft (seqLift S k N hkN) Lk)
    ((tensorRel_iff_quot (S.mod N) MM _ _).mpr hrelN)
  rw [tensorRel_iff_quot] at hKN
  refine ⟨mapTensorLeft (incl N).toFun KN, ?_⟩
  rw [tensorRel_iff_quot, ← mapTensorLeft_rawTensorD MM (incl N) KN]
  have hpush_L : mapTensorLeft (incl N).toFun (mapTensorLeft (seqLift S k N hkN) Lk) = L := by
    rw [← hLk]
    clear hLk hdLk hrelN hKN
    induction Lk with
    | nil => rfl
    | cons p ps ihp =>
      simp only [mapTensorLeft, List.map_cons]
      congr 1
      exact Prod.ext (Quot.sound (seqColimRel_singleton_lift S k N hkN p.1)).symm rfl
  rw [← hpush_L]
  exact mapTensorLeft_respects (S.mod N) ML MM (incl N).toFun (incl N).map_zero (incl N).map_add (incl N).map_act hKN

-- Part 6: Non-triviality: ℤ/2ℤ is not h-flat over ℤ

private lemma part6 : ¬ IsHFlat zmod2RightDGMod := by
  -- Acyclic left ℤ-DG-module M = ℤ × ℤ × Bool with d (a, b, c) = (0, 2 * a, decide (b % 2 ≠ 0))
  let M := Int × Int × Bool
  let MM : LeftDGMod intDGAlgebra M :=
    { zero := (0, 0, false)
      add := fun x y => (x.1 + y.1, x.2.1 + y.2.1, xor x.2.2 y.2.2)
      neg := fun x => (-x.1, -x.2.1, x.2.2)
      add_assoc := fun x y z => Prod.ext (Int.add_assoc _ _ _)
        (Prod.ext (Int.add_assoc _ _ _) (by cases x.2.2 <;> cases y.2.2 <;> cases z.2.2 <;> rfl))
      add_comm := fun x y => Prod.ext (Int.add_comm _ _)
        (Prod.ext (Int.add_comm _ _) (by cases x.2.2 <;> cases y.2.2 <;> rfl))
      zero_add := fun x => Prod.ext (Int.zero_add _)
        (Prod.ext (Int.zero_add _) (by cases x.2.2 <;> rfl))
      add_left_neg := fun x => Prod.ext (Int.add_left_neg _)
        (Prod.ext (Int.add_left_neg _) (by cases x.2.2 <;> rfl))
      d := fun x => (0, 2 * x.1, decide (x.2.1 % 2 ≠ 0))
      d_zero := by decide
      d_add := fun x y => Prod.ext rfl (Prod.ext (Int.mul_add 2 x.1 y.1) (by
        have hadd : (x.2.1 + y.2.1) % 2 = ((x.2.1 % 2) + (y.2.1 % 2)) % 2 := Int.add_emod _ _ 2
        have hx : x.2.1 % 2 = 0 ∨ x.2.1 % 2 = 1 := by omega
        have hy : y.2.1 % 2 = 0 ∨ y.2.1 % 2 = 1 := by omega
        rcases hx with hx | hx <;> rcases hy with hy | hy <;> simp [hadd, hx, hy]))
      d_comp := fun x => Prod.ext rfl (Prod.ext rfl (by
        have : (2 * x.1) % 2 = 0 := by omega
        simp [this]))
      act := fun a x => (a * x.1, a * x.2.1, if a % 2 = 0 then false else x.2.2)
      act_one := fun x => Prod.ext (Int.one_mul _) (Prod.ext (Int.one_mul _) (by simp [intDGAlgebra]))
      act_mul := fun a b x => Prod.ext (Int.mul_assoc _ _ _) (Prod.ext (Int.mul_assoc _ _ _) (by
        dsimp only [intDGAlgebra]
        have hmul : (a * b) % 2 = ((a % 2) * (b % 2)) % 2 := Int.mul_emod a b 2
        have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> simp [hmul, ha, hb]))
      act_add_left := fun a b x => Prod.ext (Int.add_mul _ _ _) (Prod.ext (Int.add_mul _ _ _) (by
        dsimp only [intDGAlgebra]
        have hadd : (a + b) % 2 = ((a % 2) + (b % 2)) % 2 := Int.add_emod a b 2
        have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
        have hb : b % 2 = 0 ∨ b % 2 = 1 := by omega
        rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases x.2.2 <;> simp [hadd, ha, hb]))
      act_add_right := fun a x y => Prod.ext (Int.mul_add _ _ _) (Prod.ext (Int.mul_add _ _ _) (by
        by_cases ha : a % 2 = 0 <;> simp [ha]))
      d_act := fun a x => Prod.ext (by dsimp [intDGAlgebra]; omega)
        (Prod.ext (by dsimp [intDGAlgebra]; rw [Int.mul_left_comm]; simp) (by
          dsimp only [intDGAlgebra]
          have hmul : (a * x.2.1) % 2 = ((a % 2) * (x.2.1 % 2)) % 2 := Int.mul_emod a x.2.1 2
          have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
          have hx : x.2.1 % 2 = 0 ∨ x.2.1 % 2 = 1 := by omega
          rcases ha with ha | ha <;> rcases hx with hx | hx <;> simp [hmul, ha, hx])) }
  have hacyc : IsAcyclic MM.toChainComplex := by
    rintro ⟨a, b, c⟩ h
    have ha : 2 * a = 0 := congrArg (fun p => p.2.1) h
    have ha0 : a = 0 := by omega
    have hb : decide (b % 2 ≠ 0) = false := congrArg (fun p => p.2.2) h
    have hb0 : b % 2 = 0 := by
      by_cases hne : b % 2 = 0
      · exact hne
      · simp [hne] at hb
    refine ⟨(b / 2, if c then 1 else 0, false), ?_⟩
    show ((0 : Int), 2 * (b / 2), decide ((if c then (1 : Int) else 0) % 2 ≠ 0)) = (a, b, c)
    refine Prod.ext ha0.symm (Prod.ext (by dsimp; omega) (by cases c <;> rfl))
  intro hflat
  let L : List (Bool × M) := [(true, (1, 0, false))]
  have hcyc : TensorRel zmod2RightDGMod MM (rawTensorD zmod2RightDGMod MM L) [] := by
    simp only [L, rawTensorD, List.flatMap_cons, List.flatMap_nil, List.append_nil,
      zmod2RightDGMod, MM]
    have h1 : TensorRel zmod2RightDGMod MM [(false, (1, 0, false))] [] :=
      TensorRel.zero_left _
    have h2 : TensorRel zmod2RightDGMod MM [(true, (0, 2, false))] [] := by
      have heq : ((0, 2, false) : M) = MM.act 2 (0, 1, false) := by decide
      rw [heq]
      exact TensorRel.trans (TensorRel.symm (TensorRel.bal true 2 (0, 1, false)))
        (TensorRel.zero_left _)
    exact TensorRel.cong_append h1 h2
  obtain ⟨K, hK⟩ := hflat M MM hacyc L ((tensorRel_iff_quot zmod2RightDGMod MM _ _).mpr hcyc)
  rw [tensorRel_iff_quot] at hK
  -- Invariant φ : List (Bool × M) → Bool
  let φ : List (Bool × M) → Bool := fun ls =>
    ls.foldr (fun p acc => xor (p.1 && decide (p.2.1 % 2 ≠ 0)) acc) false
  have hφ_app : ∀ L₁ L₂, φ (L₁ ++ L₂) = xor (φ L₁) (φ L₂) := by
    intro L₁ L₂
    induction L₁ with
    | nil => simp [φ]
    | cons p tl ih =>
      simp only [φ, List.cons_append, List.foldr_cons] at ih ⊢
      rw [ih, Bool.xor_assoc]
  have hφ_resp : ∀ {L₁ L₂}, TensorRel zmod2RightDGMod MM L₁ L₂ → φ L₁ = φ L₂ := by
    intro L₁ L₂ h
    induction h with
    | refl _ => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih1 ih2 => exact ih1.trans ih2
    | cong_append _ _ ih1 ih2 => rw [hφ_app, hφ_app, ih1, ih2]
    | comm L₁ L₂ =>
      rw [hφ_app, hφ_app]
      cases φ L₁ <;> cases φ L₂ <;> rfl
    | zero_left m => simp [φ, zmod2RightDGMod]
    | zero_right x => simp [φ, MM]
    | add_left x₁ x₂ m =>
      simp only [φ, List.foldr_cons, List.foldr_nil, zmod2RightDGMod]
      cases x₁ <;> cases x₂ <;> cases decide (m.1 % 2 ≠ 0) <;> rfl
    | add_right x m₁ m₂ =>
      simp only [φ, List.foldr_cons, List.foldr_nil, MM]
      have hadd : (m₁.1 + m₂.1) % 2 = ((m₁.1 % 2) + (m₂.1 % 2)) % 2 := Int.add_emod _ _ 2
      have h1 : m₁.1 % 2 = 0 ∨ m₁.1 % 2 = 1 := by omega
      have h2 : m₂.1 % 2 = 0 ∨ m₂.1 % 2 = 1 := by omega
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> cases x <;> simp [hadd, h1, h2]
    | bal x a m =>
      simp only [φ, List.foldr_cons, List.foldr_nil, zmod2RightDGMod, MM]
      have hmul : (a * m.1) % 2 = ((a % 2) * (m.1 % 2)) % 2 := Int.mul_emod a m.1 2
      have ha : a % 2 = 0 ∨ a % 2 = 1 := by omega
      have hm : m.1 % 2 = 0 ∨ m.1 % 2 = 1 := by omega
      rcases ha with ha | ha <;> rcases hm with hm | hm <;> cases x <;> simp [hmul, ha, hm]
  have hφ_d : ∀ ls, φ (rawTensorD zmod2RightDGMod MM ls) = false := by
    intro ls
    induction ls with
    | nil => rfl
    | cons p tl ih =>
      show φ ((fun p => [(zmod2RightDGMod.d p.1, p.2), (zmod2RightDGMod.eps p.1, MM.d p.2)]) p ++
        rawTensorD zmod2RightDGMod MM tl) = false
      rw [hφ_app, ih]
      simp [φ, zmod2RightDGMod, MM]
  have hcontra := hφ_resp hK
  rw [hφ_d K] at hcontra
  have hL : φ L = true := by decide
  rw [hL] at hcontra
  exact Bool.false_ne_true hcontra

end OMA_mo_40036

theorem OMA.solution : type_of% @OMA.S_mo_40036.main :=
  ⟨OMA_mo_40036.part1, OMA_mo_40036.part2, OMA_mo_40036.part3,
   OMA_mo_40036.part4, OMA_mo_40036.part5, OMA_mo_40036.part6⟩

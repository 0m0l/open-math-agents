import OMAStatements.S_mo_239240

namespace OMA.Mo239240Aux

open OMA.S_mo_239240

universe u

private theorem addZero (C : CochainComplex.{u}) (n : Nat) (x : C.X n) :
    C.add n x (C.zero n) = x :=
  (C.add_comm n _ _).trans (C.zero_add n x)

private theorem addNeg (C : CochainComplex.{u}) (n : Nat) (x : C.X n) :
    C.add n x (C.neg n x) = C.zero n :=
  (C.add_comm n _ _).trans (C.neg_add_cancel n x)

private theorem negZero (C : CochainComplex.{u}) (n : Nat) :
    C.neg n (C.zero n) = C.zero n :=
  (addZero C n _).symm.trans (C.neg_add_cancel n _)

private theorem zeroOfAddSelf (C : CochainComplex.{u}) (n : Nat) (x : C.X n)
    (h : x = C.add n x x) : x = C.zero n := by
  have e := congrArg (C.add n (C.neg n x)) h
  rw [← C.add_assoc, C.neg_add_cancel, C.zero_add] at e
  exact e.symm

private theorem dZero (C : CochainComplex.{u}) (n : Nat) :
    C.d n (C.zero n) = C.zero (n + 1) := by
  apply zeroOfAddSelf
  simpa only [C.zero_add] using C.d_add n (C.zero n) (C.zero n)

private theorem mapZero {A C : CochainComplex.{u}} (f : CochainMap A C) (n : Nat) :
    f.toFun n (A.zero n) = C.zero n := by
  apply zeroOfAddSelf
  simpa only [A.zero_add] using f.map_add n (A.zero n) (A.zero n)

private theorem addCross (C : CochainComplex.{u}) (n : Nat) (a b c d : C.X n) :
    C.add n (C.add n a b) (C.add n c d) = C.add n (C.add n a c) (C.add n b d) := by
  simp only [C.add_assoc]
  rw [← C.add_assoc n b c d, C.add_comm n b c, C.add_assoc n c b d]

private def diskX (C : CochainComplex.{u}) : Nat → Type u
  | 0 => C.X 0
  | n + 1 => C.X (n + 1) × C.X n

private def diskHead (C : CochainComplex.{u}) : (n : Nat) → diskX C n → C.X n
  | 0, x => x
  | _ + 1, x => x.1

private def disk (C : CochainComplex.{u}) : CochainComplex.{u} where
  X := diskX C
  zero
    | 0 => C.zero 0
    | n + 1 => (C.zero (n + 1), C.zero n)
  add
    | 0, x, y => C.add 0 x y
    | n + 1, x, y => (C.add (n + 1) x.1 y.1, C.add n x.2 y.2)
  neg
    | 0, x => C.neg 0 x
    | n + 1, x => (C.neg (n + 1) x.1, C.neg n x.2)
  add_assoc n x y z := by
    cases n with
    | zero => exact C.add_assoc _ _ _ _
    | succ n => exact Prod.ext (C.add_assoc _ _ _ _) (C.add_assoc _ _ _ _)
  zero_add n x := by
    cases n with
    | zero => exact C.zero_add _ _
    | succ n => exact Prod.ext (C.zero_add _ _) (C.zero_add _ _)
  add_comm n x y := by
    cases n with
    | zero => exact C.add_comm _ _ _
    | succ n => exact Prod.ext (C.add_comm _ _ _) (C.add_comm _ _ _)
  neg_add_cancel n x := by
    cases n with
    | zero => exact C.neg_add_cancel _ _
    | succ n => exact Prod.ext (C.neg_add_cancel _ _) (C.neg_add_cancel _ _)
  d n x := (C.zero (n + 1), diskHead C n x)
  d_add n x y := by
    cases n <;> exact Prod.ext (C.zero_add _ _).symm rfl
  d_sq _ _ := rfl

private def diskEval (C : CochainComplex.{u}) : CochainMap (disk C) C where
  toFun
    | 0, x => x
    | n + 1, x => C.add (n + 1) x.1 (C.d n x.2)
  map_add n x y := by
    cases n with
    | zero => rfl
    | succ n =>
      change C.add _ (C.add _ x.1 y.1) (C.d n (C.add n x.2 y.2)) = _
      rw [C.d_add]
      exact addCross C _ _ _ _ _
  comm_d n x := by
    cases n with
    | zero => exact (C.zero_add 1 _).symm
    | succ n =>
      change C.d (n + 1) (C.add _ x.1 (C.d n x.2)) =
        C.add (n + 2) (C.zero (n + 2)) (C.d (n + 1) x.1)
      rw [C.d_add, C.d_sq, addZero, C.zero_add]

private theorem diskEvalSurj (C : CochainComplex.{u}) : IsDegreewiseSurj (diskEval C) := by
  intro n c
  cases n with
  | zero => exact ⟨c, rfl⟩
  | succ n =>
    refine ⟨(c, C.zero n), ?_⟩
    change C.add _ c (C.d n (C.zero n)) = c
    rw [dZero, addZero]

private def diskHom (C : CochainComplex.{u}) :
    (n : Nat) → (disk C).X (n + 1) → (disk C).X n
  | 0, x => C.neg 0 x.2
  | n + 1, x => (C.neg (n + 1) x.2, C.zero n)

private theorem diskHomZero (C : CochainComplex.{u}) (n : Nat) :
    diskHom C n ((disk C).zero (n + 1)) = (disk C).zero n := by
  cases n with
  | zero => exact negZero C 0
  | succ n => exact Prod.ext (negZero C (n + 1)) rfl

private theorem diskHomSucc (C : CochainComplex.{u}) (n : Nat) (x : (disk C).X (n + 1)) :
    (disk C).add (n + 1) ((disk C).d n (diskHom C n x))
      (diskHom C (n + 1) ((disk C).d (n + 1) x)) =
    (disk C).add (n + 1) ((disk C).zero (n + 1)) ((disk C).neg (n + 1) x) := by
  cases n <;>
    exact Prod.ext rfl ((addZero C _ _).trans (C.zero_add _ _).symm)

private def prodComplex (A D : CochainComplex.{u}) : CochainComplex.{u} where
  X n := A.X n × D.X n
  zero n := (A.zero n, D.zero n)
  add n x y := (A.add n x.1 y.1, D.add n x.2 y.2)
  neg n x := (A.neg n x.1, D.neg n x.2)
  add_assoc n x y z := Prod.ext (A.add_assoc n _ _ _) (D.add_assoc n _ _ _)
  zero_add n x := Prod.ext (A.zero_add n _) (D.zero_add n _)
  add_comm n x y := Prod.ext (A.add_comm n _ _) (D.add_comm n _ _)
  neg_add_cancel n x := Prod.ext (A.neg_add_cancel n _) (D.neg_add_cancel n _)
  d n x := (A.d n x.1, D.d n x.2)
  d_add n x y := Prod.ext (A.d_add n _ _) (D.d_add n _ _)
  d_sq n x := Prod.ext (A.d_sq n _) (D.d_sq n _)

private def prodIn (A D : CochainComplex.{u}) : CochainMap A (prodComplex A D) where
  toFun n x := (x, D.zero n)
  map_add n x y := Prod.ext rfl (D.zero_add n _).symm
  comm_d n x := Prod.ext rfl (dZero D n)

private def prodFst (A D : CochainComplex.{u}) : CochainMap (prodComplex A D) A where
  toFun _ x := x.1
  map_add _ _ _ := rfl
  comm_d _ _ := rfl

private def sumMap {A D C : CochainComplex.{u}} (f : CochainMap A C) (g : CochainMap D C) :
    CochainMap (prodComplex A D) C where
  toFun n x := C.add n (f.toFun n x.1) (g.toFun n x.2)
  map_add n x y := by
    change C.add n (f.toFun n (A.add n x.1 y.1)) (g.toFun n (D.add n x.2 y.2)) = _
    rw [f.map_add, g.map_add]
    exact addCross C _ _ _ _ _
  comm_d n x := by
    change C.d n (C.add n (f.toFun n x.1) (g.toFun n x.2)) = _
    rw [C.d_add, f.comm_d, g.comm_d]
    rfl

private theorem homOfEq {A B : CochainComplex.{u}} {f g : CochainMap A B}
    (h : MapEq f g) : ChainHomotopic f g := by
  refine ⟨fun n _ => B.zero n, ?_, ?_⟩
  · intro x
    rw [h 0 x, addNeg]
  · intro n x
    rw [h (n + 1) x, addNeg, dZero, B.zero_add]

private theorem mapBoundary {A B : CochainComplex.{u}} (f : CochainMap A B)
    (n : Nat) (x : A.X n) (h : IsCoboundary A n x) : IsCoboundary B n (f.toFun n x) := by
  cases n with
  | zero =>
    change x = A.zero 0 at h
    change f.toFun 0 x = B.zero 0
    rw [h, mapZero]
  | succ n =>
    obtain ⟨z, hz⟩ := h
    exact ⟨f.toFun n z, (f.comm_d n z).trans (congrArg (f.toFun (n + 1)) hz)⟩

private def prodHom (A C : CochainComplex.{u}) (n : Nat)
    (x : (prodComplex A (disk C)).X (n + 1)) : (prodComplex A (disk C)).X n :=
  (A.zero n, diskHom C n x.2)

private theorem prodHomZero (A C : CochainComplex.{u}) (n : Nat) :
    prodHom A C n ((prodComplex A (disk C)).zero (n + 1)) =
      (prodComplex A (disk C)).zero n :=
  Prod.ext rfl (diskHomZero C n)

private theorem prodHomSpec (A C : CochainComplex.{u}) :
    ChainHomotopic (CochainMap.comp (prodIn A (disk C)) (prodFst A (disk C)))
      (CochainMap.id (prodComplex A (disk C))) := by
  refine ⟨prodHom A C, ?_, ?_⟩
  · intro x
    exact Prod.ext (addNeg A 0 _).symm (C.zero_add 0 _).symm
  · intro n x
    apply Prod.ext
    · change A.add (n + 1) (A.d n (A.zero n)) (A.zero (n + 1)) =
        A.add (n + 1) x.1 (A.neg (n + 1) x.1)
      rw [dZero, A.zero_add, addNeg]
    · exact diskHomSucc C n x.2

private theorem prodInQuasi (A C : CochainComplex.{u}) : IsQuasiIso (prodIn A (disk C)) := by
  let P := prodComplex A (disk C)
  let i : CochainMap A P := prodIn A (disk C)
  let r : CochainMap P A := prodFst A (disk C)
  have spec := prodHomSpec A C
  change (∃ h : ∀ n : Nat, P.X (n + 1) → P.X n, _) at spec
  have hz : ∀ y : P.X 0, prodHom A C 0 (P.d 0 y) =
      P.add 0 (i.toFun 0 (r.toFun 0 y)) (P.neg 0 y) :=
    fun y => Prod.ext (addNeg A 0 _).symm (C.zero_add 0 _).symm
  have hs : ∀ (n : Nat) (y : P.X (n + 1)),
      P.add (n + 1) (P.d n (prodHom A C n y)) (prodHom A C (n + 1) (P.d (n + 1) y)) =
        P.add (n + 1) (i.toFun (n + 1) (r.toFun (n + 1) y)) (P.neg (n + 1) y) := by
    intro n y
    apply Prod.ext
    · change A.add (n + 1) (A.d n (A.zero n)) (A.zero (n + 1)) =
        A.add (n + 1) y.1 (A.neg (n + 1) y.1)
      rw [dZero, A.zero_add, addNeg]
    · exact diskHomSucc C n y.2
  intro n
  constructor
  · intro x _ hx
    exact mapBoundary r n (i.toFun n x) hx
  · intro y hy
    change P.d n y = P.zero (n + 1) at hy
    refine ⟨r.toFun n y, ?_, ?_⟩
    · change A.d n (r.toFun n y) = A.zero (n + 1)
      rw [r.comm_d, hy, mapZero]
    · cases n with
      | zero =>
        change P.add 0 (i.toFun 0 (r.toFun 0 y)) (P.neg 0 y) = P.zero 0
        rw [← hz y, hy, prodHomZero]
      | succ n =>
        refine ⟨prodHom A C n y, ?_⟩
        have h := hs n y
        rw [hy, prodHomZero, addZero] at h
        exact h

private theorem factor (A C : CochainComplex.{u}) (f : CochainMap A C) :
    ∃ (P : CochainComplex.{u}) (i : CochainMap A P) (p : CochainMap P C),
      MapEq (CochainMap.comp p i) f ∧ IsChainHomotopyEquiv i ∧
        IsQuasiIso i ∧ IsDegreewiseSurj p := by
  refine ⟨prodComplex A (disk C), prodIn A (disk C), sumMap f (diskEval C), ?_, ?_,
    prodInQuasi A C, ?_⟩
  · intro n x
    change C.add n (f.toFun n x) ((diskEval C).toFun n ((disk C).zero n)) = _
    rw [mapZero, addZero]
  · exact ⟨prodFst A (disk C), homOfEq (fun _ _ => rfl), prodHomSpec A C⟩
  · intro n y
    obtain ⟨z, hz⟩ := diskEvalSurj C n y
    refine ⟨(A.zero n, z), ?_⟩
    change C.add n (f.toFun n (A.zero n)) ((diskEval C).toFun n z) = y
    rw [mapZero, C.zero_add, hz]

private def pairMap {A B C D : CochainComplex.{u}} {f : CochainMap A C} {g : CochainMap B C}
    (a : CochainMap D A) (b : CochainMap D B)
    (h : MapEq (CochainMap.comp f a) (CochainMap.comp g b)) :
    CochainMap D (strictPullback f g) where
  toFun n x := ⟨(a.toFun n x, b.toFun n x), h n x⟩
  map_add n x y := Subtype.ext (Prod.ext (a.map_add n x y) (b.map_add n x y))
  comm_d n x := Subtype.ext (Prod.ext (a.comm_d n x) (b.comm_d n x))

end OMA.Mo239240Aux

open OMA.S_mo_239240 OMA.Mo239240Aux in
theorem OMA.solution : type_of% @OMA.S_mo_239240.main := by
  refine ⟨factor, ?_, ?_⟩
  · intro A B C D₁ D₂ f g u₁ v₁ u₂ v₂ h₁ h₂
    obtain ⟨A', iA, f', eA, hA, _, sA⟩ := factor A C f
    obtain ⟨B', iB, g', eB, hB, _, sB⟩ := factor B C g
    let P := strictPullback f' g'
    let lift (D : CochainComplex) (a : CochainMap D A) (b : CochainMap D B)
        (h : MapEq (CochainMap.comp f a) (CochainMap.comp g b)) : CochainMap D P :=
      pairMap (CochainMap.comp iA a) (CochainMap.comp iB b)
        (fun n x => (eA n (a.toFun n x)).trans ((h n x).trans (eB n (b.toFun n x)).symm))
    obtain ⟨D₁', i₁, w₁, e₁, k₁, _, s₁⟩ := factor D₁ P (lift D₁ u₁ v₁ h₁)
    obtain ⟨D₂', i₂, w₂, e₂, k₂, _, s₂⟩ := factor D₂ P (lift D₂ u₂ v₂ h₂)
    exact ⟨A', B', iA, f', iB, g', D₁', D₂', i₁, w₁, i₂, w₂,
      eA, eB, hA, hB, sA, sB, k₁, k₂, s₁, s₂,
      fun n x => congrArg (fun p : P.X n => p.val.1) (e₁ n x),
      fun n x => congrArg (fun p : P.X n => p.val.2) (e₁ n x),
      fun n x => congrArg (fun p : P.X n => p.val.1) (e₂ n x),
      fun n x => congrArg (fun p : P.X n => p.val.2) (e₂ n x)⟩
  · intro A B C f g _
    let P := strictPullback f g
    refine ⟨P, strictPullbackFst f g, strictPullbackSnd f g, CochainMap.id P,
      homOfEq (fun _ p => p.property), fun _ _ => rfl, fun _ _ => rfl, ?_⟩
    intro n
    constructor
    · exact fun _ _ h => h
    · intro y hy
      refine ⟨y, hy, ?_⟩
      change IsCoboundary P n (P.add n y (P.neg n y))
      rw [addNeg]
      cases n with
      | zero => rfl
      | succ n => exact ⟨P.zero n, dZero P n⟩

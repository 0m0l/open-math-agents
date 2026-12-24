import OMAStatements.S_mo_234456

open OMA.S_mo_234456

namespace OMA.MeshProof

variable {A B C : Ring0}

lemma cancel (R : Ring0) {x y : R.Carrier} (h : R.add x y = y) : x = R.zero := by
  have e := congrArg (R.add (R.neg y)) h
  rw [R.add_comm x y, ← R.add_assoc, R.neg_add_cancel, R.zero_add] at e
  exact e

lemma zm (R : Ring0) (x : R.Carrier) : R.mul R.zero x = R.zero := by
  apply cancel R (y := R.mul R.zero x)
  rw [← R.right_distrib, R.zero_add]

lemma mz (R : Ring0) (x : R.Carrier) : R.mul x R.zero = R.zero := by
  apply cancel R (y := R.mul x R.zero)
  rw [← R.left_distrib, R.zero_add]

lemma negEq (R : Ring0) {x y : R.Carrier} (h : R.add x y = R.zero) : x = R.neg y := by
  have e := congrArg (R.add (R.neg y)) h
  rw [R.add_comm x y, ← R.add_assoc, R.neg_add_cancel, R.zero_add,
    R.add_comm, R.zero_add] at e
  exact e

lemma mn (R : Ring0) (x y : R.Carrier) : R.mul x (R.neg y) = R.neg (R.mul x y) := by
  apply negEq
  rw [← R.left_distrib, R.neg_add_cancel, mz]

lemma nm (R : Ring0) (x y : R.Carrier) : R.mul (R.neg x) y = R.neg (R.mul x y) := by
  apply negEq
  rw [← R.right_distrib, R.neg_add_cancel, zm]

lemma mapZ (f : RingHom A B) : f.toFun A.zero = B.zero := by
  apply cancel B (y := f.toFun A.zero)
  rw [← f.map_add, A.zero_add]

lemma mapN (f : RingHom A B) (x : A.Carrier) : f.toFun (A.neg x) = B.neg (f.toFun x) := by
  apply negEq
  rw [← f.map_add, A.neg_add_cancel, mapZ]

section Paths

variable (Q : FinQuiver)

def p (x : PathExpr Q) : (doublePathAlg Q).Carrier := Quotient.mk (pathAlgSetoid Q) x

def localEq (v : Q.V) (x : (doublePathAlg Q).Carrier) : Prop :=
  (doublePathAlg Q).mul ((doublePathAlg Q).mul (p Q (.idemp v)) x) (p Q (.idemp v)) =
    (doublePathAlg Q).mul (p Q (.idemp v)) x

lemma localAdd (v : Q.V) {x y} (hx : localEq Q v x) (hy : localEq Q v y) :
    localEq Q v ((doublePathAlg Q).add x y) := by
  unfold localEq at *
  rw [(doublePathAlg Q).left_distrib, (doublePathAlg Q).right_distrib, hx, hy]

lemma localNeg (v : Q.V) {x} (hx : localEq Q v x) :
    localEq Q v ((doublePathAlg Q).neg x) := by
  unfold localEq at *
  rw [mn, nm, hx]

lemma loopEq (v : Q.V) (a b : DoubleArrow Q) (h : dSrc Q b = dTgt Q a) :
    localEq Q v (p Q (.mul (.arrow a) (.arrow b))) := by
  let R := doublePathAlg Q
  let x := p Q (.mul (.arrow a) (.arrow b))
  have hl : R.mul (p Q (.idemp (dTgt Q a))) x = x :=
    Quotient.sound (PathAlgRel.trans (PathAlgRel.mul_assoc _ _ _).symm
      (.mul_cong (.arrow_left_idemp a) (.refl _)))
  have hr : R.mul x (p Q (.idemp (dTgt Q a))) = x := by
    rw [← h]
    exact Quotient.sound (PathAlgRel.trans (.mul_assoc _ _ _)
      (.mul_cong (.refl _) (.arrow_right_idemp b)))
  change R.mul (R.mul (p Q (.idemp v)) x) (p Q (.idemp v)) = R.mul (p Q (.idemp v)) x
  by_cases hv : v = dTgt Q a
  · rw [hv, hl, hr]
  · have he : R.mul (p Q (.idemp v)) (p Q (.idemp (dTgt Q a))) = R.zero :=
      Quotient.sound (PathAlgRel.idemp_mul_diff _ _ hv)
    have hz : R.mul (p Q (.idemp v)) x = R.zero := by
      rw [← hl, ← R.mul_assoc, he, zm]
    rw [hz, zm]

lemma meshLocal (v : Q.V) : localEq Q v (rhoElem Q) := by
  change localEq Q v (p Q (rhoExpr Q))
  unfold rhoExpr
  induction Q.arrows with
  | nil =>
    change localEq Q v (doublePathAlg Q).zero
    unfold localEq
    rw [mz, zm]
  | cons a l ih =>
    exact localAdd Q v (localAdd Q v (loopEq Q v (.inl a) (.inr a) rfl)
      (localNeg Q v (loopEq Q v (.inr a) (.inl a) rfl))) ih

lemma decomp : rhoElem Q = ringSumList (doublePathAlg Q) (Q.verts.map (rhoVertexElem Q)) := by
  let R := doublePathAlg Q
  have aux (l : List Q.V) :
      R.mul (p Q (PathExpr.sumList (l.map PathExpr.idemp))) (rhoElem Q) =
        ringSumList R (l.map (rhoVertexElem Q)) := by
    induction l with
    | nil => exact zm R _
    | cons v l ih =>
      change R.mul (R.add (p Q (.idemp v)) (p Q (PathExpr.sumList (l.map PathExpr.idemp))))
        (rhoElem Q) = R.add (rhoVertexElem Q v) (ringSumList R (l.map (rhoVertexElem Q)))
      rw [R.right_distrib, ih]
      exact congrArg (fun t => R.add t _) (meshLocal Q v).symm
  have e : p Q (PathExpr.sumList (Q.verts.map PathExpr.idemp)) = R.one :=
    Quotient.sound PathAlgRel.idemp_sum_one
  have t := aux Q.verts
  rw [e, R.one_mul] at t
  exact t

lemma meshZero (R : Ring0) (f : RingHom (doublePathAlg Q) R) :
    f.toFun (rhoElem Q) = R.zero ↔ ∀ v ∈ Q.verts, f.toFun (rhoVertexElem Q v) = R.zero := by
  constructor
  · intro h v _
    have e : rhoVertexElem Q v = (doublePathAlg Q).mul (p Q (.idemp v)) (rhoElem Q) :=
      meshLocal Q v
    rw [e, f.map_mul, h, mz]
  · rw [decomp]
    induction Q.verts with
    | nil => exact fun _ => mapZ f
    | cons v l ih =>
      intro h
      rw [List.map_cons, ringSumList, f.map_add, h v (.head _), R.zero_add]
      exact ih fun w hw => h w (.tail _ hw)

def flipA : DoubleArrow Q → DoubleArrow Q
  | .inl a => .inr a
  | .inr a => .inl a

def rev : PathExpr Q → PathExpr Q
  | .zero => .zero
  | .one => .one
  | .idemp v => .idemp v
  | .arrow a => .arrow (flipA Q a)
  | .add x y => .add (rev x) (rev y)
  | .neg x => .neg (rev x)
  | .mul x y => .mul (rev y) (rev x)

lemma twice (x : PathExpr Q) : rev Q (rev Q x) = x := by
  induction x <;> simp_all [rev]
  case arrow a => cases a <;> rfl

lemma revSum {X : Type} (l : List X) (f : X → PathExpr Q) (h : ∀ a, rev Q (f a) = f a) :
    rev Q (PathExpr.sumList (l.map f)) = PathExpr.sumList (l.map f) := by
  induction l <;> simp_all [PathExpr.sumList, rev]

lemma revPath {x y} (h : PathAlgRel Q x y) : PathAlgRel Q (rev Q x) (rev Q y) := by
  induction h with
  | refl => exact .refl _
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | add_cong _ _ i j => exact .add_cong i j
  | neg_cong _ i => exact .neg_cong i
  | mul_cong _ _ i j => exact .mul_cong j i
  | add_assoc => exact .add_assoc _ _ _
  | zero_add => exact .zero_add _
  | add_comm => exact .add_comm _ _
  | neg_add_cancel => exact .neg_add_cancel _
  | mul_assoc => exact .symm (.mul_assoc _ _ _)
  | one_mul => exact .mul_one _
  | mul_one => exact .one_mul _
  | left_distrib => exact .right_distrib _ _ _
  | right_distrib => exact .left_distrib _ _ _
  | idemp_mul_same v => exact .idemp_mul_same v
  | idemp_mul_diff v w ne => exact .idemp_mul_diff w v ne.symm
  | idemp_sum_one =>
    rw [revSum Q _ _ (fun _ => rfl)]
    exact .idemp_sum_one
  | arrow_left_idemp a =>
    cases a with
    | inl b => exact PathAlgRel.arrow_right_idemp (Q := Q) (.inr b)
    | inr b => exact PathAlgRel.arrow_right_idemp (Q := Q) (.inl b)
  | arrow_right_idemp a =>
    cases a with
    | inl b => exact PathAlgRel.arrow_left_idemp (Q := Q) (.inr b)
    | inr b => exact PathAlgRel.arrow_left_idemp (Q := Q) (.inl b)

lemma revRel {x y} (h : PreprojRel Q x y) : PreprojRel Q (rev Q x) (rev Q y) := by
  induction h with
  | of_path p => exact .of_path (revPath Q p)
  | rho_zero =>
    have e : rev Q (rhoExpr Q) = rhoExpr Q := by
      unfold rhoExpr
      exact revSum Q _ _ (fun _ => rfl)
    rw [e]
    exact .rho_zero
  | symm _ i => exact .symm i
  | trans _ _ i j => exact .trans i j
  | add_cong _ _ i j => exact .add_cong i j
  | neg_cong _ i => exact .neg_cong i
  | mul_cong _ _ i j => exact .mul_cong j i

def opposite : RingIso (preprojAlg Q) (oppositeRing (preprojAlg Q)) :=
  let f : (preprojAlg Q).Carrier → (preprojAlg Q).Carrier :=
    Quotient.lift (fun x => Quotient.mk (preprojSetoid Q) (rev Q x))
      (fun _ _ h => Quotient.sound (revRel Q h))
  have inv : ∀ a, f (f a) = a := fun a => Quotient.inductionOn a fun x =>
    congrArg (Quotient.mk (preprojSetoid Q)) (twice Q x)
  ⟨⟨f, rfl, fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl),
      fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)⟩,
   ⟨f, rfl, fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl),
      fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)⟩, inv, inv⟩

end Paths

section Tensor

variable {M : Bimod A} {N : Bimod B}

def comp (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

def ident (R : Ring0) : RingHom R R := ⟨id, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

def cls (x : TensorExpr A M) : (tensorAlg A M).Carrier := Quotient.mk (tensorSetoid A M) x

lemma agree (u v : RingHom (tensorAlg A M) B)
    (ha : ∀ a, u.toFun ((tensorInA A M).toFun a) = v.toFun ((tensorInA A M).toFun a))
    (hm : ∀ m, u.toFun (tensorInM A M m) = v.toFun (tensorInM A M m))
    (z : (tensorAlg A M).Carrier) : u.toFun z = v.toFun z := by
  refine Quotient.inductionOn z fun x => ?_
  change u.toFun (cls x) = v.toFun (cls x)
  induction x with
  | ofA a => exact ha a
  | ofM m => exact hm m
  | add x y i j =>
    exact (u.map_add (cls x) (cls y)).trans ((congrArg₂ B.add i j).trans
      (v.map_add (cls x) (cls y)).symm)
  | neg x i =>
    exact (mapN u (cls x)).trans ((congrArg B.neg i).trans (mapN v (cls x)).symm)
  | mul x y i j =>
    exact (u.map_mul (cls x) (cls y)).trans ((congrArg₂ B.mul i j).trans
      (v.map_mul (cls x) (cls y)).symm)

def ev (f : RingHom A B) (g : M.Carrier → B.Carrier) : TensorExpr A M → B.Carrier
  | .ofA a => f.toFun a
  | .ofM m => g m
  | .add x y => B.add (ev f g x) (ev f g y)
  | .neg x => B.neg (ev f g x)
  | .mul x y => B.mul (ev f g x) (ev f g y)

lemma universal (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (ga : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (gl : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (gr : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) :
    ∃ h : RingHom (tensorAlg A M) B,
      ((∀ a, h.toFun ((tensorInA A M).toFun a) = f.toFun a) ∧
       (∀ m, h.toFun (tensorInM A M m) = g m)) ∧
      ∀ k : RingHom (tensorAlg A M) B,
        (∀ a, k.toFun ((tensorInA A M).toFun a) = f.toFun a) →
        (∀ m, k.toFun (tensorInM A M m) = g m) → k = h := by
  have sound (x y : TensorExpr A M) (r : TensorRel A M x y) : ev f g x = ev f g y := by
    induction r with
    | refl => rfl
    | symm _ i => exact i.symm
    | trans _ _ i j => exact i.trans j
    | add_cong _ _ i j => exact congrArg₂ B.add i j
    | mul_cong _ _ i j => exact congrArg₂ B.mul i j
    | neg_cong _ i => exact congrArg B.neg i
    | add_assoc => exact B.add_assoc _ _ _
    | add_comm => exact B.add_comm _ _
    | zero_add => simp only [ev, mapZ, B.zero_add]
    | neg_add_cancel => simp only [ev, mapZ, B.neg_add_cancel]
    | mul_assoc => exact B.mul_assoc _ _ _
    | one_mul => simp only [ev, f.map_one, B.one_mul]
    | mul_one => simp only [ev, f.map_one, B.mul_one]
    | left_distrib => exact B.left_distrib _ _ _
    | right_distrib => exact B.right_distrib _ _ _
    | ofA_add a b => exact f.map_add a b
    | ofA_mul a b => exact f.map_mul a b
    | ofM_add x y => exact ga x y
    | ofM_lsmul a x => exact gl a x
    | ofM_rsmul x a => exact gr x a
  let h : RingHom (tensorAlg A M) B :=
    ⟨Quotient.lift (ev f g) sound, f.map_one,
      fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl),
      fun a b => Quotient.inductionOn₂ a b (fun _ _ => rfl)⟩
  refine ⟨h, ⟨fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro k ka km
  have e := funext (agree k h ka km)
  cases k
  exact congrArgFun e
where
  congrArgFun {X Y : Ring0} {u v : RingHom X Y} (e : u.toFun = v.toFun) : u = v := by
    cases u
    cases v
    cases e
    rfl

def reverseIso (φ : RingIso A B) : RingIso B A :=
  ⟨φ.invHom, φ.toHom, φ.right_inv, φ.left_inv⟩

def reverseMod {φ : RingIso A B} (ψ : BimodIsoAlong φ M N) :
    BimodIsoAlong (reverseIso φ) N M where
  toFun := ψ.invFun
  invFun := ψ.toFun
  left_inv := ψ.right_inv
  right_inv := ψ.left_inv
  map_add x y := by
    rw [← ψ.left_inv (M.add _ _), ψ.map_add, ψ.right_inv, ψ.right_inv]
  map_lsmul b y := by
    dsimp [reverseIso]
    rw [← ψ.left_inv (M.lsmul _ _), ψ.map_lsmul, φ.right_inv, ψ.right_inv]
  map_rsmul y b := by
    dsimp [reverseIso]
    rw [← ψ.left_inv (M.rsmul _ _), ψ.map_rsmul, φ.right_inv, ψ.right_inv]

lemma transport {φ : RingIso A B} (ψ : BimodIsoAlong φ M N) :
    ∃ u : RingHom (tensorAlg A M) (tensorAlg B N),
      (∀ a, u.toFun ((tensorInA A M).toFun a) = (tensorInA B N).toFun (φ.toHom.toFun a)) ∧
      (∀ m, u.toFun (tensorInM A M m) = tensorInM B N (ψ.toFun m)) := by
  obtain ⟨u, hu, _⟩ := universal A (tensorAlg B N) M (comp (tensorInA B N) φ.toHom)
    (fun m => tensorInM B N (ψ.toFun m))
    (fun x y => by rw [ψ.map_add]; exact Quotient.sound (TensorRel.ofM_add _ _))
    (fun a x => by rw [ψ.map_lsmul]; exact Quotient.sound (TensorRel.ofM_lsmul _ _))
    (fun x a => by rw [ψ.map_rsmul]; exact Quotient.sound (TensorRel.ofM_rsmul _ _))
  exact ⟨u, hu⟩

lemma invariant (φ : RingIso A B) (M : Bimod A) (N : Bimod B) (ψ : BimodIsoAlong φ M N) :
    Nonempty (RingIso (tensorAlg A M) (tensorAlg B N)) := by
  obtain ⟨u, ua, um⟩ := transport ψ
  obtain ⟨v, vb, vn⟩ := transport (reverseMod ψ)
  dsimp [reverseMod, reverseIso] at vb vn
  refine ⟨⟨u, v, agree (comp v u) (ident _) ?_ ?_, agree (comp u v) (ident _) ?_ ?_⟩⟩
  · intro a
    simp only [comp, ident, id, ua, vb, φ.left_inv]
  · intro m
    simp only [comp, ident, id, um, vn, ψ.left_inv]
  · intro b
    simp only [comp, ident, id, vb, ua, φ.right_inv]
  · intro n
    simp only [comp, ident, id, vn, um, ψ.right_inv]

lemma collapse (A : Ring0) : Nonempty (RingIso (tensorAlg A (zeroBimod A)) A) := by
  let Z := zeroBimod A
  obtain ⟨u, ⟨ua, um⟩, _⟩ := universal A A Z (ident A) (fun _ => A.zero)
    (fun _ _ => (A.zero_add _).symm) (fun a _ => (mz A a).symm) (fun _ a => (zm A a).symm)
  refine ⟨⟨u, tensorInA A Z, agree (comp (tensorInA A Z) u) (ident _) ?_ ?_, ua⟩⟩
  · intro a
    exact congrArg (tensorInA A Z).toFun (ua a)
  · intro m
    have e : tensorInM A Z m = (tensorAlg A Z).add (tensorInM A Z m) (tensorInM A Z m) :=
      Quotient.sound (TensorRel.ofM_add (M := Z) m m)
    exact (congrArg (tensorInA A Z).toFun (um m)).trans (cancel _ e.symm).symm

end Tensor

def swap (x : Bound4) : Bound4 := ⟨x.c1, x.cy, x.cx, x.csq⟩

def boundIso : RingIso boundAlgI boundAlgJ :=
  ⟨⟨swap, rfl, fun _ _ => rfl, fun _ _ => rfl⟩,
   ⟨swap, rfl, fun _ _ => rfl, fun _ _ => rfl⟩, fun _ => rfl, fun _ => rfl⟩

lemma projective (P : LeftMod A) (e : P.Carrier) (j : P.Carrier → A.Carrier)
    (ja : ∀ x y, j (P.add x y) = A.add (j x) (j y))
    (js : ∀ a x, j (P.smul a x) = A.mul a (j x))
    (hj : ∀ x, P.smul (j x) e = x) : IsProjectiveMod P := by
  intro L M ses
  obtain ⟨y, hy⟩ := ses.p_surj e
  refine ⟨⟨fun x => M.smul (j x) y, ?_, ?_⟩, ?_⟩
  · intro x z
    rw [ja, M.add_smul]
  · intro a x
    rw [js, M.mul_smul]
  · intro x
    exact (ses.p.map_smul (j x) y).trans ((congrArg (P.smul (j x)) hy).trans (hj x))

def coeff : dualNumDualMod.Carrier := ⟨fun x => x.2, fun _ _ => rfl⟩

def pairing : ModHom dualNumRegMod dualNumDualMod :=
  ⟨fun x => dualNumDualMod.smul x coeff, fun x y => dualNumDualMod.add_smul x y coeff,
    fun a x => dualNumDualMod.mul_smul a x coeff⟩

def coords (f : DualFuncA) : Bool × Bool := (f.toFun (false, true), f.toFun (true, false))

lemma recover (x : dualNumRegMod.Carrier) : coords (pairing.toFun x) = x := by
  rcases x with ⟨a,b⟩
  cases a <;> cases b <;> rfl

lemma expandDual (f : DualFuncA) : pairing.toFun (coords f) = f := by
  have hz : f.toFun (false, false) = false :=
    (f.map_add (false, false) (false, false)).trans (Bool.xor_self _)
  have he : ∀ x, (pairing.toFun (coords f)).toFun x = f.toFun x := by
    rintro ⟨a,b⟩
    change xor (a && f.toFun (true, false)) (b && f.toFun (false, true)) = f.toFun (a,b)
    cases a <;> cases b
    · exact hz.symm
    · simp
    · simp
    · simpa using (show xor (f.toFun (true, false)) (f.toFun (false, true)) =
        f.toFun (true, true) from (f.map_add (true, false) (false, true)).symm)
  exact dualExt _ _ (funext he)
where
  dualExt (a b : DualFuncA) (h : a.toFun = b.toFun) : a = b := by
    cases a
    cases b
    cases h
    rfl

def dualIso : ModIso dualNumRegMod dualNumDualMod := by
  have inj : Function.Injective pairing.toFun := fun x y h =>
    (recover x).symm.trans ((congrArg coords h).trans (recover y))
  refine ⟨pairing, ⟨coords, fun _ _ => rfl, ?_⟩, recover, expandDual⟩
  intro a f
  apply inj
  exact (expandDual _).trans ((congrArg (dualNumDualMod.smul a) (expandDual f).symm).trans
    (pairing.map_smul a (coords f)).symm)

lemma projDual : IsProjectiveMod dualNumDualMod :=
  projective dualNumDualMod coeff dualIso.invHom.toFun dualIso.invHom.map_add
    dualIso.invHom.map_smul dualIso.right_inv

lemma proj1 : IsProjectiveMod a3P1 := by
  apply projective a3P1 (true, false) (fun u => ⟨u.1, false, false, u.2, false⟩)
  · intros; rfl
  · intro a u
    simp [a3P1, boundA3Ring]
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> rfl

lemma proj2 : IsProjectiveMod a3P2 := by
  apply projective a3P2 (true, false) (fun u => ⟨false, u.1, false, false, u.2⟩)
  · intros; rfl
  · intro a u
    simp [a3P2, boundA3Ring]
  · rintro ⟨x,y⟩
    cases x <;> cases y <;> rfl

lemma proj3 : IsProjectiveMod a3P3 := by
  apply projective a3P3 true (fun u => ⟨false, false, u, false, false⟩)
  · intros; rfl
  · intro a u
    simp [a3P3, boundA3Ring]
  · intro x
    cases x <;> rfl

lemma nonsplitDual : ¬ dualNumNonSplitSES.Splits := by
  rintro ⟨s, hs⟩
  have h : (s.toFun true).1 = true := hs true
  have e := (s.map_smul (false, true) true).symm.trans (s.map_smul (false, false) true)
  have b := congrArg Prod.snd e
  change xor (false && (s.toFun true).2) (true && (s.toFun true).1) =
    xor (false && (s.toFun true).2) (false && (s.toFun true).1) at b
  simp [h] at b

lemma nonsplitA3 : ¬ a3ResSES2.Splits := by
  rintro ⟨s, hs⟩
  have h : (s.toFun true).1 = true := hs true
  have e := (s.map_smul ⟨false, false, false, false, true⟩ true).symm.trans
    (s.map_smul boundA3Ring.zero true)
  have b := congrArg Prod.snd e
  change xor (false && (s.toFun true).2) (true && (s.toFun true).1) =
    xor (false && (s.toFun true).2) (false && (s.toFun true).1) at b
  simp [h] at b

end OMA.MeshProof

open OMA.MeshProof

theorem OMA.solution : type_of% @OMA.S_mo_234456.main := by
  refine ⟨fun Q => ⟨decomp Q, meshZero Q, ⟨opposite Q⟩⟩, universal, @invariant, collapse,
    ⟨⟨⟨false, false, false, true, false, false, false⟩, rfl, ?_⟩, ?_, ?_, ⟨boundIso⟩⟩,
    ⟨⟨dualIso⟩, projDual, nonsplitDual⟩,
    ⟨proj1, proj2, proj3, a3ResSES1.exact, nonsplitA3⟩⟩
  · intro h
    exact Bool.noConfusion (show true = false from congrArg Bound4.csq h)
  · intro u h
    exact ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩
  · intro u h
    exact ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩

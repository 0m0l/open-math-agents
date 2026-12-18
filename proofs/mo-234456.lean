import OMAStatements.S_mo_234456

open OMA.S_mo_234456

/-! General `Ring0` facts -/

theorem w25_add_zero (R : Ring0) (a : R.Carrier) : R.add a R.zero = a := by
  rw [R.add_comm]; exact R.zero_add a

theorem w25_add_left_cancel (R : Ring0) {a b c : R.Carrier} (h : R.add a b = R.add a c) :
    b = c := by
  have h2 := congrArg (R.add (R.neg a)) h
  rw [← R.add_assoc, ← R.add_assoc, R.neg_add_cancel, R.zero_add, R.zero_add] at h2
  exact h2

theorem w25_add_right_cancel (R : Ring0) {a b c : R.Carrier} (h : R.add b a = R.add c a) :
    b = c := by
  rw [R.add_comm b, R.add_comm c] at h; exact w25_add_left_cancel R h

theorem w25_eq_zero_of_add_self (R : Ring0) {a : R.Carrier} (h : R.add a a = a) : a = R.zero := by
  apply w25_add_left_cancel R (a := a)
  rw [h, w25_add_zero]

theorem w25_mul_zero (R : Ring0) (a : R.Carrier) : R.mul a R.zero = R.zero := by
  apply w25_eq_zero_of_add_self
  rw [← R.left_distrib, R.zero_add]

theorem w25_zero_mul (R : Ring0) (a : R.Carrier) : R.mul R.zero a = R.zero := by
  apply w25_eq_zero_of_add_self
  rw [← R.right_distrib, R.zero_add]

theorem w25_map_zero {A B : Ring0} (f : RingHom A B) : f.toFun A.zero = B.zero := by
  apply w25_eq_zero_of_add_self
  rw [← f.map_add, A.zero_add]

theorem w25_map_neg {A B : Ring0} (f : RingHom A B) (a : A.Carrier) :
    f.toFun (A.neg a) = B.neg (f.toFun a) := by
  apply w25_add_right_cancel B (a := f.toFun a)
  rw [← f.map_add, A.neg_add_cancel, B.neg_add_cancel, w25_map_zero]

theorem w25_ringHom_ext {A B : Ring0} {h1 h2 : RingHom A B} (h : ∀ x, h1.toFun x = h2.toFun x) :
    h1 = h2 := by
  obtain ⟨f1, _, _, _⟩ := h1
  obtain ⟨f2, _, _, _⟩ := h2
  have hf : f1 = f2 := funext h
  subst hf
  rfl

theorem w25_map_sum {A B : Ring0} (f : RingHom A B) {ι : Type} (g : ι → A.Carrier) :
    ∀ l : List ι, f.toFun (ringSumList A (l.map g)) = ringSumList B (l.map (fun v => f.toFun (g v)))
  | [] => w25_map_zero f
  | v :: l => by
    show f.toFun (A.add (g v) (ringSumList A (l.map g))) =
      B.add (f.toFun (g v)) (ringSumList B (l.map (fun v => f.toFun (g v))))
    rw [f.map_add, w25_map_sum f g l]

theorem w25_sum_zero (B : Ring0) {ι : Type} (h : ι → B.Carrier) :
    ∀ l : List ι, (∀ v ∈ l, h v = B.zero) → ringSumList B (l.map h) = B.zero
  | [], _ => rfl
  | v :: l, hl => by
    show B.add (h v) (ringSumList B (l.map h)) = B.zero
    rw [hl v (List.mem_cons_self), w25_sum_zero B h l (fun w hw => hl w (List.mem_cons_of_mem _ hw)),
      B.zero_add]

theorem w25_sum_mul (R : Ring0) {ι : Type} (e : ι → R.Carrier) (x : R.Carrier) :
    ∀ l : List ι, ringSumList R (l.map (fun v => R.mul (e v) x)) =
      R.mul (ringSumList R (l.map e)) x
  | [] => (w25_zero_mul R x).symm
  | v :: l => by
    show R.add (R.mul (e v) x) (ringSumList R (l.map (fun v => R.mul (e v) x))) =
      R.mul (R.add (e v) (ringSumList R (l.map e))) x
    rw [R.right_distrib, w25_sum_mul R e x l]

/-! Part 1 -/

section P1
variable {Q : FinQuiver}

def w25e (Q : FinQuiver) (v : Q.V) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) (.idemp v)

def w25arr (Q : FinQuiver) (a : DoubleArrow Q) : (doublePathAlg Q).Carrier :=
  Quotient.mk (pathAlgSetoid Q) (.arrow a)

theorem w25e_diff {v w : Q.V} (h : v ≠ w) :
    (doublePathAlg Q).mul (w25e Q v) (w25e Q w) = (doublePathAlg Q).zero :=
  Quotient.sound (PathAlgRel.idemp_mul_diff v w h)

theorem w25e_left (a : DoubleArrow Q) :
    (doublePathAlg Q).mul (w25e Q (dTgt Q a)) (w25arr Q a) = w25arr Q a :=
  Quotient.sound (PathAlgRel.arrow_left_idemp a)

theorem w25e_right (a : DoubleArrow Q) :
    (doublePathAlg Q).mul (w25arr Q a) (w25e Q (dSrc Q a)) = w25arr Q a :=
  Quotient.sound (PathAlgRel.arrow_right_idemp a)

theorem w25e_sum_aux : ∀ l : List Q.V,
    ringSumList (doublePathAlg Q) (l.map (w25e Q)) =
      Quotient.mk (pathAlgSetoid Q) (PathExpr.sumList (l.map PathExpr.idemp))
  | [] => rfl
  | v :: l => by
    show (doublePathAlg Q).add (w25e Q v) (ringSumList (doublePathAlg Q) (l.map (w25e Q))) = _
    rw [w25e_sum_aux l]
    rfl

theorem w25e_sum : ringSumList (doublePathAlg Q) (Q.verts.map (w25e Q)) = (doublePathAlg Q).one := by
  rw [w25e_sum_aux]
  exact Quotient.sound PathAlgRel.idemp_sum_one

/-- The localization property. -/
def w25P (Q : FinQuiver) (x : (doublePathAlg Q).Carrier) : Prop :=
  ∀ v, (doublePathAlg Q).mul ((doublePathAlg Q).mul (w25e Q v) x) (w25e Q v) =
    (doublePathAlg Q).mul (w25e Q v) x

theorem w25P_zero : w25P Q (doublePathAlg Q).zero := by
  intro v
  rw [w25_mul_zero, w25_zero_mul]

theorem w25P_add {x y : (doublePathAlg Q).Carrier} (hx : w25P Q x) (hy : w25P Q y) :
    w25P Q ((doublePathAlg Q).add x y) := by
  intro v
  rw [(doublePathAlg Q).left_distrib, (doublePathAlg Q).right_distrib, hx v, hy v]

theorem w25P_neg {x : (doublePathAlg Q).Carrier} (hx : w25P Q x) :
    w25P Q ((doublePathAlg Q).neg x) := by
  intro v
  have h0 : (doublePathAlg Q).add
      ((doublePathAlg Q).mul ((doublePathAlg Q).mul (w25e Q v) ((doublePathAlg Q).neg x)) (w25e Q v))
      ((doublePathAlg Q).mul ((doublePathAlg Q).mul (w25e Q v) x) (w25e Q v)) =
      (doublePathAlg Q).zero := by
    rw [← (doublePathAlg Q).right_distrib, ← (doublePathAlg Q).left_distrib,
      (doublePathAlg Q).neg_add_cancel, w25_mul_zero, w25_zero_mul]
  have h1 : (doublePathAlg Q).add
      ((doublePathAlg Q).mul (w25e Q v) ((doublePathAlg Q).neg x))
      ((doublePathAlg Q).mul (w25e Q v) x) = (doublePathAlg Q).zero := by
    rw [← (doublePathAlg Q).left_distrib, (doublePathAlg Q).neg_add_cancel, w25_mul_zero]
  rw [hx v] at h0
  exact w25_add_right_cancel _ (h0.trans h1.symm)

theorem w25P_loc (u : Q.V) (t : (doublePathAlg Q).Carrier)
    (h1 : (doublePathAlg Q).mul (w25e Q u) t = t) (h2 : (doublePathAlg Q).mul t (w25e Q u) = t) :
    w25P Q t := by
  intro v
  rcases Classical.em (v = u) with hv | hv
  · subst hv
    rw [(doublePathAlg Q).mul_assoc, h2]
  · have h3 : (doublePathAlg Q).mul (w25e Q v) t = (doublePathAlg Q).zero := by
      rw [← h1, ← (doublePathAlg Q).mul_assoc, w25e_diff hv, w25_zero_mul]
    rw [h3, w25_zero_mul]

theorem w25P_aa (α : Q.E) :
    w25P Q ((doublePathAlg Q).mul (w25arr Q (Sum.inl α)) (w25arr Q (Sum.inr α))) := by
  apply w25P_loc (Q.tgt α)
  · rw [← (doublePathAlg Q).mul_assoc]
    exact congrArg (fun z => (doublePathAlg Q).mul z (w25arr Q (Sum.inr α))) (w25e_left (Sum.inl α))
  · rw [(doublePathAlg Q).mul_assoc]
    exact congrArg (fun z => (doublePathAlg Q).mul (w25arr Q (Sum.inl α)) z) (w25e_right (Sum.inr α))

theorem w25P_bb (α : Q.E) :
    w25P Q ((doublePathAlg Q).mul (w25arr Q (Sum.inr α)) (w25arr Q (Sum.inl α))) := by
  apply w25P_loc (Q.src α)
  · rw [← (doublePathAlg Q).mul_assoc]
    exact congrArg (fun z => (doublePathAlg Q).mul z (w25arr Q (Sum.inl α))) (w25e_left (Sum.inr α))
  · rw [(doublePathAlg Q).mul_assoc]
    exact congrArg (fun z => (doublePathAlg Q).mul (w25arr Q (Sum.inr α)) z) (w25e_right (Sum.inl α))

theorem w25P_rho_aux : ∀ l : List Q.E,
    w25P Q (Quotient.mk (pathAlgSetoid Q) (PathExpr.sumList (l.map (fun α =>
    PathExpr.add
      (PathExpr.mul (PathExpr.arrow (Sum.inl α)) (PathExpr.arrow (Sum.inr α)))
      (PathExpr.neg (PathExpr.mul (PathExpr.arrow (Sum.inr α)) (PathExpr.arrow (Sum.inl α))))))))
  | [] => w25P_zero
  | α :: l => w25P_add (w25P_add (w25P_aa α) (w25P_neg (w25P_bb α))) (w25P_rho_aux l)

theorem w25P_rho : w25P Q (rhoElem Q) := w25P_rho_aux Q.arrows

theorem w25_part1a : rhoElem Q = ringSumList (doublePathAlg Q) (Q.verts.map (rhoVertexElem Q)) := by
  have hf : rhoVertexElem Q = fun v => (doublePathAlg Q).mul (w25e Q v) (rhoElem Q) := by
    funext v
    exact w25P_rho v
  rw [hf, w25_sum_mul, w25e_sum, (doublePathAlg Q).one_mul]

theorem w25_part1b (R : Ring0) (f : RingHom (doublePathAlg Q) R) :
    f.toFun (rhoElem Q) = R.zero ↔ ∀ v ∈ Q.verts, f.toFun (rhoVertexElem Q v) = R.zero := by
  constructor
  · intro h v _
    show f.toFun ((doublePathAlg Q).mul ((doublePathAlg Q).mul (w25e Q v) (rhoElem Q)) (w25e Q v)) = _
    rw [f.map_mul, f.map_mul, h, w25_mul_zero, w25_zero_mul]
  · intro h
    rw [w25_part1a, w25_map_sum]
    exact w25_sum_zero R _ Q.verts h

end P1

/-! Part 1c: anti-involution -/

def w25sig {Q : FinQuiver} : PathExpr Q → PathExpr Q
  | .zero => .zero
  | .one => .one
  | .idemp v => .idemp v
  | .arrow (Sum.inl α) => .arrow (Sum.inr α)
  | .arrow (Sum.inr α) => .arrow (Sum.inl α)
  | .add x y => .add (w25sig x) (w25sig y)
  | .neg x => .neg (w25sig x)
  | .mul x y => .mul (w25sig y) (w25sig x)

theorem w25sig_sig {Q : FinQuiver} : ∀ x : PathExpr Q, w25sig (w25sig x) = x
  | .zero => rfl
  | .one => rfl
  | .idemp _ => rfl
  | .arrow (Sum.inl _) => rfl
  | .arrow (Sum.inr _) => rfl
  | .add x y => by simp only [w25sig, w25sig_sig x, w25sig_sig y]
  | .neg x => by simp only [w25sig, w25sig_sig x]
  | .mul x y => by simp only [w25sig, w25sig_sig x, w25sig_sig y]

theorem w25sig_idsum {Q : FinQuiver} : ∀ l : List Q.V,
    w25sig (PathExpr.sumList (l.map PathExpr.idemp)) = PathExpr.sumList (l.map PathExpr.idemp)
  | [] => rfl
  | v :: l => by
    show PathExpr.add (PathExpr.idemp v) (w25sig (PathExpr.sumList (l.map PathExpr.idemp))) = _
    rw [w25sig_idsum l]
    rfl

theorem w25sig_rho_aux {Q : FinQuiver} : ∀ l : List Q.E,
    w25sig (PathExpr.sumList (l.map (fun α =>
    PathExpr.add
      (PathExpr.mul (PathExpr.arrow (Sum.inl α)) (PathExpr.arrow (Sum.inr α)))
      (PathExpr.neg (PathExpr.mul (PathExpr.arrow (Sum.inr α)) (PathExpr.arrow (Sum.inl α))))))) =
    PathExpr.sumList (l.map (fun α =>
    PathExpr.add
      (PathExpr.mul (PathExpr.arrow (Sum.inl α)) (PathExpr.arrow (Sum.inr α)))
      (PathExpr.neg (PathExpr.mul (PathExpr.arrow (Sum.inr α)) (PathExpr.arrow (Sum.inl α))))))
  | [] => rfl
  | α :: l => by
    show PathExpr.add _ (w25sig (PathExpr.sumList _)) = _
    rw [w25sig_rho_aux l]
    rfl

theorem w25sig_rho {Q : FinQuiver} : w25sig (rhoExpr Q) = rhoExpr Q := w25sig_rho_aux Q.arrows

theorem w25sig_path {Q : FinQuiver} {x y : PathExpr Q} (h : PathAlgRel Q x y) :
    PathAlgRel Q (w25sig x) (w25sig y) := by
  induction h with
  | refl x => exact PathAlgRel.refl _
  | symm _ ih => exact PathAlgRel.symm ih
  | trans _ _ ih1 ih2 => exact PathAlgRel.trans ih1 ih2
  | add_cong _ _ ih1 ih2 => exact PathAlgRel.add_cong ih1 ih2
  | neg_cong _ ih => exact PathAlgRel.neg_cong ih
  | mul_cong _ _ ih1 ih2 => exact PathAlgRel.mul_cong ih2 ih1
  | add_assoc x y z => exact PathAlgRel.add_assoc _ _ _
  | zero_add x => exact PathAlgRel.zero_add _
  | add_comm x y => exact PathAlgRel.add_comm _ _
  | neg_add_cancel x => exact PathAlgRel.neg_add_cancel _
  | mul_assoc x y z => exact PathAlgRel.symm (PathAlgRel.mul_assoc _ _ _)
  | one_mul x => exact PathAlgRel.mul_one _
  | mul_one x => exact PathAlgRel.one_mul _
  | left_distrib x y z => exact PathAlgRel.right_distrib _ _ _
  | right_distrib x y z => exact PathAlgRel.left_distrib _ _ _
  | idemp_mul_same v => exact PathAlgRel.idemp_mul_same v
  | idemp_mul_diff v w h => exact PathAlgRel.idemp_mul_diff w v (fun e => h e.symm)
  | idemp_sum_one =>
    show PathAlgRel Q (w25sig (PathExpr.sumList (Q.verts.map PathExpr.idemp))) PathExpr.one
    rw [w25sig_idsum]
    exact PathAlgRel.idemp_sum_one
  | arrow_left_idemp a =>
    cases a with
    | inl α => exact PathAlgRel.arrow_right_idemp (Sum.inr α)
    | inr α => exact PathAlgRel.arrow_right_idemp (Sum.inl α)
  | arrow_right_idemp a =>
    cases a with
    | inl α => exact PathAlgRel.arrow_left_idemp (Sum.inr α)
    | inr α => exact PathAlgRel.arrow_left_idemp (Sum.inl α)

theorem w25sig_pre {Q : FinQuiver} {x y : PathExpr Q} (h : PreprojRel Q x y) :
    PreprojRel Q (w25sig x) (w25sig y) := by
  induction h with
  | of_path h => exact PreprojRel.of_path (w25sig_path h)
  | rho_zero =>
    show PreprojRel Q (w25sig (rhoExpr Q)) PathExpr.zero
    rw [w25sig_rho]
    exact PreprojRel.rho_zero
  | symm _ ih => exact PreprojRel.symm ih
  | trans _ _ ih1 ih2 => exact PreprojRel.trans ih1 ih2
  | add_cong _ _ ih1 ih2 => exact PreprojRel.add_cong ih1 ih2
  | neg_cong _ ih => exact PreprojRel.neg_cong ih
  | mul_cong _ _ ih1 ih2 => exact PreprojRel.mul_cong ih2 ih1

def w25F (Q : FinQuiver) : (preprojAlg Q).Carrier → (preprojAlg Q).Carrier :=
  Quotient.lift (fun x => Quotient.mk (preprojSetoid Q) (w25sig x))
    (fun _ _ h => Quotient.sound (w25sig_pre h))

theorem w25F_F (Q : FinQuiver) (x : (preprojAlg Q).Carrier) : w25F Q (w25F Q x) = x := by
  induction x using Quotient.inductionOn with
  | h a => exact congrArg (Quotient.mk (preprojSetoid Q)) (w25sig_sig a)

def w25FHom (Q : FinQuiver) : RingHom (preprojAlg Q) (oppositeRing (preprojAlg Q)) where
  toFun := w25F Q
  map_one := rfl
  map_add x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl
  map_mul x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl

def w25FInv (Q : FinQuiver) : RingHom (oppositeRing (preprojAlg Q)) (preprojAlg Q) where
  toFun := w25F Q
  map_one := rfl
  map_add x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl
  map_mul x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl

theorem w25_part1c (Q : FinQuiver) : Nonempty (RingIso (preprojAlg Q) (oppositeRing (preprojAlg Q))) :=
  ⟨⟨w25FHom Q, w25FInv Q, w25F_F Q, w25F_F Q⟩⟩

/-! Part 2: tensor algebra -/

def w25tl (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier) :
    TensorExpr A M → B.Carrier
  | .ofA a => f.toFun a
  | .ofM m => g m
  | .add x y => B.add (w25tl A B M f g x) (w25tl A B M f g y)
  | .neg x => B.neg (w25tl A B M f g x)
  | .mul x y => B.mul (w25tl A B M f g x) (w25tl A B M f g y)

theorem w25tl_resp (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hadd : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hl : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hr : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a))
    {x y : TensorExpr A M} (h : TensorRel A M x y) : w25tl A B M f g x = w25tl A B M f g y := by
  induction h with
  | refl x => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | add_cong _ _ ih1 ih2 => simp only [w25tl, ih1, ih2]
  | neg_cong _ ih => simp only [w25tl, ih]
  | mul_cong _ _ ih1 ih2 => simp only [w25tl, ih1, ih2]
  | add_assoc x y z => exact B.add_assoc _ _ _
  | zero_add x =>
    show B.add (f.toFun A.zero) _ = _
    rw [w25_map_zero]; exact B.zero_add _
  | add_comm x y => exact B.add_comm _ _
  | neg_add_cancel x =>
    show _ = f.toFun A.zero
    rw [w25_map_zero]; exact B.neg_add_cancel _
  | mul_assoc x y z => exact B.mul_assoc _ _ _
  | one_mul x =>
    show B.mul (f.toFun A.one) _ = _
    rw [f.map_one]; exact B.one_mul _
  | mul_one x =>
    show B.mul _ (f.toFun A.one) = _
    rw [f.map_one]; exact B.mul_one _
  | left_distrib x y z => exact B.left_distrib _ _ _
  | right_distrib x y z => exact B.right_distrib _ _ _
  | ofA_add a b => exact f.map_add a b
  | ofA_mul a b => exact f.map_mul a b
  | ofM_add m n => exact hadd m n
  | ofM_lsmul a m => exact hl a m
  | ofM_rsmul m a => exact hr m a

def w25lift (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hadd : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hl : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hr : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) : RingHom (tensorAlg A M) B where
  toFun := Quotient.lift (w25tl A B M f g) (fun _ _ h => w25tl_resp A B M f g hadd hl hr h)
  map_one := f.map_one
  map_add x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl
  map_mul x y := by
    induction x using Quotient.inductionOn with
    | h a => induction y using Quotient.inductionOn with
      | h b => rfl

theorem w25_congr_add (B : Ring0) {a b c d : B.Carrier} (h1 : a = c) (h2 : b = d) :
    B.add a b = B.add c d := by rw [h1, h2]

theorem w25_congr_mul (B : Ring0) {a b c d : B.Carrier} (h1 : a = c) (h2 : b = d) :
    B.mul a b = B.mul c d := by rw [h1, h2]

theorem w25mk_add {A : Ring0} {M : Bimod A} (x y : TensorExpr A M) :
    Quotient.mk (tensorSetoid A M) (TensorExpr.add x y) =
      (tensorAlg A M).add (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y) := rfl

theorem w25mk_neg {A : Ring0} {M : Bimod A} (x : TensorExpr A M) :
    Quotient.mk (tensorSetoid A M) (TensorExpr.neg x) =
      (tensorAlg A M).neg (Quotient.mk (tensorSetoid A M) x) := rfl

theorem w25mk_mul {A : Ring0} {M : Bimod A} (x y : TensorExpr A M) :
    Quotient.mk (tensorSetoid A M) (TensorExpr.mul x y) =
      (tensorAlg A M).mul (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y) := rfl

theorem w25lift_unique (A B : Ring0) (M : Bimod A) (h1 h2 : RingHom (tensorAlg A M) B)
    (hA : ∀ a, h1.toFun ((tensorInA A M).toFun a) = h2.toFun ((tensorInA A M).toFun a))
    (hM : ∀ m, h1.toFun (tensorInM A M m) = h2.toFun (tensorInM A M m)) : h1 = h2 := by
  apply w25_ringHom_ext
  intro q
  induction q using Quotient.inductionOn with
  | h e =>
    induction e with
    | ofA a => exact hA a
    | ofM m => exact hM m
    | add x y ihx ihy =>
      exact (h1.map_add (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y)).trans
        ((w25_congr_add B ihx ihy).trans
          (h2.map_add (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y)).symm)
    | neg x ihx =>
      exact (w25_map_neg h1 (Quotient.mk (tensorSetoid A M) x)).trans
        ((congrArg B.neg ihx).trans (w25_map_neg h2 (Quotient.mk (tensorSetoid A M) x)).symm)
    | mul x y ihx ihy =>
      exact (h1.map_mul (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y)).trans
        ((w25_congr_mul B ihx ihy).trans
          (h2.map_mul (Quotient.mk (tensorSetoid A M) x) (Quotient.mk (tensorSetoid A M) y)).symm)

theorem w25_part2a (A B : Ring0) (M : Bimod A) (f : RingHom A B) (g : M.Carrier → B.Carrier)
    (hadd : ∀ x y, g (M.add x y) = B.add (g x) (g y))
    (hl : ∀ a x, g (M.lsmul a x) = B.mul (f.toFun a) (g x))
    (hr : ∀ x a, g (M.rsmul x a) = B.mul (g x) (f.toFun a)) :
    ∃ h : RingHom (tensorAlg A M) B,
        ((∀ a, h.toFun ((tensorInA A M).toFun a) = f.toFun a) ∧
         (∀ m, h.toFun (tensorInM A M m) = g m)) ∧
        ∀ h' : RingHom (tensorAlg A M) B,
          (∀ a, h'.toFun ((tensorInA A M).toFun a) = f.toFun a) →
          (∀ m, h'.toFun (tensorInM A M m) = g m) →
          h' = h := by
  refine ⟨w25lift A B M f g hadd hl hr, ⟨fun a => rfl, fun m => rfl⟩, ?_⟩
  intro h' hA hM
  exact w25lift_unique A B M h' _ (fun a => (hA a).trans rfl) (fun m => (hM m).trans rfl)

def w25comp {A B C : Ring0} (g : RingHom B C) (f : RingHom A B) : RingHom A C where
  toFun x := g.toFun (f.toFun x)
  map_one := by rw [f.map_one, g.map_one]
  map_add x y := by rw [f.map_add, g.map_add]
  map_mul x y := by rw [f.map_mul, g.map_mul]

/-- functorial map of tensor algebras -/
def w25tmap {A B : Ring0} (M : Bimod A) (N : Bimod B) (f : RingHom A B) (g : M.Carrier → N.Carrier)
    (hadd : ∀ x y, g (M.add x y) = N.add (g x) (g y))
    (hl : ∀ a x, g (M.lsmul a x) = N.lsmul (f.toFun a) (g x))
    (hr : ∀ x a, g (M.rsmul x a) = N.rsmul (g x) (f.toFun a)) :
    RingHom (tensorAlg A M) (tensorAlg B N) :=
  w25lift A (tensorAlg B N) M (w25comp (tensorInA B N) f) (fun m => tensorInM B N (g m))
    (fun x y => by
      show Quotient.mk _ (TensorExpr.ofM (g (M.add x y))) = Quotient.mk _ (TensorExpr.add _ _)
      rw [hadd]; exact Quotient.sound (TensorRel.ofM_add _ _))
    (fun a x => by
      show Quotient.mk _ (TensorExpr.ofM (g (M.lsmul a x))) = Quotient.mk _ (TensorExpr.mul _ _)
      rw [hl]; exact Quotient.sound (TensorRel.ofM_lsmul _ _))
    (fun x a => by
      show Quotient.mk _ (TensorExpr.ofM (g (M.rsmul x a))) = Quotient.mk _ (TensorExpr.mul _ _)
      rw [hr]; exact Quotient.sound (TensorRel.ofM_rsmul _ _))

theorem w25tmap_comp {A B : Ring0} (M : Bimod A) (N : Bimod B)
    (f1 : RingHom A B) (g1 : M.Carrier → N.Carrier)
    (hadd1 : ∀ x y, g1 (M.add x y) = N.add (g1 x) (g1 y))
    (hl1 : ∀ a x, g1 (M.lsmul a x) = N.lsmul (f1.toFun a) (g1 x))
    (hr1 : ∀ x a, g1 (M.rsmul x a) = N.rsmul (g1 x) (f1.toFun a))
    (f2 : RingHom B A) (g2 : N.Carrier → M.Carrier)
    (hadd2 : ∀ x y, g2 (N.add x y) = M.add (g2 x) (g2 y))
    (hl2 : ∀ a x, g2 (N.lsmul a x) = M.lsmul (f2.toFun a) (g2 x))
    (hr2 : ∀ x a, g2 (N.rsmul x a) = M.rsmul (g2 x) (f2.toFun a))
    (hf : ∀ a, f2.toFun (f1.toFun a) = a) (hg : ∀ m, g2 (g1 m) = m) :
    ∀ q, (w25tmap N M f2 g2 hadd2 hl2 hr2).toFun ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun q) = q := by
  intro q
  induction q using Quotient.inductionOn with
  | h e =>
    induction e with
    | ofA a =>
      show Quotient.mk _ (TensorExpr.ofA (f2.toFun (f1.toFun a))) = _
      rw [hf]
    | ofM m =>
      show Quotient.mk _ (TensorExpr.ofM (g2 (g1 m))) = _
      rw [hg]
    | add x y ihx ihy =>
      exact ((w25tmap N M f2 g2 hadd2 hl2 hr2).map_add
        ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun (Quotient.mk (tensorSetoid A M) x))
        ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun (Quotient.mk (tensorSetoid A M) y))).trans
        (w25_congr_add _ ihx ihy)
    | neg x ihx =>
      exact (w25_map_neg (w25tmap N M f2 g2 hadd2 hl2 hr2)
        ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun (Quotient.mk (tensorSetoid A M) x))).trans
        (congrArg (tensorAlg A M).neg ihx)
    | mul x y ihx ihy =>
      exact ((w25tmap N M f2 g2 hadd2 hl2 hr2).map_mul
        ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun (Quotient.mk (tensorSetoid A M) x))
        ((w25tmap M N f1 g1 hadd1 hl1 hr1).toFun (Quotient.mk (tensorSetoid A M) y))).trans
        (w25_congr_mul _ ihx ihy)

theorem w25_part2b {A B : Ring0} (φ : RingIso A B) (M : Bimod A) (N : Bimod B)
    (ψ : BimodIsoAlong φ M N) : Nonempty (RingIso (tensorAlg A M) (tensorAlg B N)) := by
  have hadd2 : ∀ x y, ψ.invFun (N.add x y) = M.add (ψ.invFun x) (ψ.invFun y) := by
    intro x y
    have := ψ.map_add (ψ.invFun x) (ψ.invFun y)
    rw [ψ.right_inv, ψ.right_inv] at this
    rw [← this, ψ.left_inv]
  have hl2 : ∀ a x, ψ.invFun (N.lsmul a x) = M.lsmul (φ.invHom.toFun a) (ψ.invFun x) := by
    intro a x
    have := ψ.map_lsmul (φ.invHom.toFun a) (ψ.invFun x)
    rw [ψ.right_inv, φ.right_inv] at this
    rw [← this, ψ.left_inv]
  have hr2 : ∀ x a, ψ.invFun (N.rsmul x a) = M.rsmul (ψ.invFun x) (φ.invHom.toFun a) := by
    intro x a
    have := ψ.map_rsmul (ψ.invFun x) (φ.invHom.toFun a)
    rw [ψ.right_inv, φ.right_inv] at this
    rw [← this, ψ.left_inv]
  exact ⟨⟨w25tmap M N φ.toHom ψ.toFun ψ.map_add ψ.map_lsmul ψ.map_rsmul,
    w25tmap N M φ.invHom ψ.invFun hadd2 hl2 hr2,
    w25tmap_comp M N φ.toHom ψ.toFun ψ.map_add ψ.map_lsmul ψ.map_rsmul φ.invHom ψ.invFun
      hadd2 hl2 hr2 φ.left_inv ψ.left_inv,
    w25tmap_comp N M φ.invHom ψ.invFun hadd2 hl2 hr2 φ.toHom ψ.toFun ψ.map_add ψ.map_lsmul
      ψ.map_rsmul φ.right_inv ψ.right_inv⟩⟩

def w25id (A : Ring0) : RingHom A A where
  toFun x := x
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem w25_part2c (A : Ring0) : Nonempty (RingIso (tensorAlg A (zeroBimod A)) A) := by
  refine ⟨⟨w25lift A A (zeroBimod A) (w25id A) (fun _ => A.zero)
    (fun _ _ => (A.zero_add _).symm) (fun _ _ => (w25_mul_zero A _).symm)
    (fun _ _ => (w25_zero_mul A _).symm), tensorInA A (zeroBimod A), ?_, fun _ => rfl⟩⟩
  intro q
  induction q using Quotient.inductionOn with
  | h e =>
    induction e with
    | ofA a => rfl
    | ofM m =>
      show Quotient.mk _ (TensorExpr.ofA A.zero) = Quotient.mk _ (TensorExpr.ofM m)
      symm
      apply w25_eq_zero_of_add_self (tensorAlg A (zeroBimod A))
      exact (Quotient.sound (TensorRel.ofM_add m m)).symm
    | add x y ihx ihy =>
      exact ((tensorInA A (zeroBimod A)).map_add _ _).trans (w25_congr_add _ ihx ihy)
    | neg x ihx =>
      exact (w25_map_neg (tensorInA A (zeroBimod A)) _).trans
        (congrArg (tensorAlg A (zeroBimod A)).neg ihx)
    | mul x y ihx ihy =>
      exact ((tensorInA A (zeroBimod A)).map_mul _ _).trans (w25_congr_mul _ ihx ihy)

/-! Part 3 -/

def w25swap : Bound4 → Bound4 := fun a => ⟨a.c1, a.cy, a.cx, a.csq⟩

def w25swapIJ : RingHom boundAlgI boundAlgJ where
  toFun := w25swap
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

def w25swapJI : RingHom boundAlgJ boundAlgI where
  toFun := w25swap
  map_one := rfl
  map_add _ _ := rfl
  map_mul _ _ := rfl

theorem w25_part3 :
    (∃ u : TwoLoop7,
        projBoundI.toFun u = boundAlgI.zero ∧ projBoundJ.toFun u ≠ boundAlgJ.zero) ∧
      (∀ u : TwoLoop7, projBoundI.toFun u = boundAlgI.zero → inArrowSq u) ∧
      (∀ u : TwoLoop7, projBoundJ.toFun u = boundAlgJ.zero → inArrowSq u) ∧
      Nonempty (RingIso boundAlgI boundAlgJ) := by
  refine ⟨⟨⟨false, false, false, true, false, false, false⟩, rfl, fun h => absurd (congrArg Bound4.csq h) (by decide)⟩, ?_, ?_,
    ⟨⟨w25swapIJ, w25swapJI, fun _ => rfl, fun _ => rfl⟩⟩⟩
  · intro u h
    exact ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩
  · intro u h
    exact ⟨congrArg Bound4.c1 h, congrArg Bound4.cx h, congrArg Bound4.cy h⟩

/-! Part 4 -/

theorem w25proj {A : Ring0} (P : LeftMod A) (a : P.Carrier → A.Carrier) (g : P.Carrier)
    (hg : ∀ u, P.smul (a u) g = u)
    (hadd : ∀ u v, a (P.add u v) = A.add (a u) (a v))
    (hsmul : ∀ r u, a (P.smul r u) = A.mul r (a u)) : IsProjectiveMod P := by
  intro L M ses
  obtain ⟨y, hy⟩ := ses.p_surj g
  refine ⟨⟨fun u => M.smul (a u) y, ?_, ?_⟩, ?_⟩
  · intro u v
    show M.smul (a (P.add u v)) y = M.add (M.smul (a u) y) (M.smul (a v) y)
    rw [hadd, M.add_smul]
  · intro r u
    show M.smul (a (P.smul r u)) y = M.smul r (M.smul (a u) y)
    rw [hsmul, M.mul_smul]
  · intro u
    show ses.p.toFun (M.smul (a u) y) = u
    rw [ses.p.map_smul, hy, hg]

theorem w25dfa_ext {φ ψ : DualFuncA} (h : ∀ s, φ.toFun s = ψ.toFun s) : φ = ψ := by
  obtain ⟨f, hf⟩ := φ
  obtain ⟨g, hg⟩ := ψ
  have hfg : f = g := funext h
  subst hfg
  rfl

theorem w25dfa_FF (φ : DualFuncA) : φ.toFun (false, false) = false := by
  have h := φ.map_add (false, false) (false, false)
  change φ.toFun (false, false) = xor (φ.toFun (false, false)) (φ.toFun (false, false)) at h
  rw [Bool.xor_self] at h
  exact h

theorem w25dfa_TT (φ : DualFuncA) :
    φ.toFun (true, true) = xor (φ.toFun (true, false)) (φ.toFun (false, true)) :=
  φ.map_add (true, false) (false, true)

theorem w25dfa_val (φ : DualFuncA) (x : Bool × Bool) :
    φ.toFun x = xor (x.1 && φ.toFun (true, false)) (x.2 && φ.toFun (false, true)) := by
  obtain ⟨a, b⟩ := x
  cases a <;> cases b
  · simp [w25dfa_FF]
  · simp
  · simp
  · simp [w25dfa_TT]

def w25T (r : Bool × Bool) : DualFuncA :=
  ⟨fun s => xor (s.1 && r.2) (s.2 && r.1), fun x y => by
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain ⟨r1, r2⟩ := r
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases r1 <;> cases r2 <;> rfl⟩

def w25U (φ : DualFuncA) : Bool × Bool := (φ.toFun (false, true), φ.toFun (true, false))

theorem w25U_smul (r : Bool × Bool) (φ : DualFuncA) :
    w25U (dualNumDualMod.smul r φ) = dualNumRing.mul r (w25U φ) := by
  obtain ⟨r1, r2⟩ := r
  show (φ.toFun (dualNumRing.mul (false, true) (r1, r2)), φ.toFun (dualNumRing.mul (true, false) (r1, r2))) =
    dualNumRing.mul (r1, r2) (φ.toFun (false, true), φ.toFun (true, false))
  cases r1 <;> cases r2
  · simp [dualNumRing, w25dfa_FF]
  · simp [dualNumRing, w25dfa_FF]
  · simp [dualNumRing]
  · simp [dualNumRing, w25dfa_TT]

def w25THom : ModHom dualNumRegMod dualNumDualMod where
  toFun := w25T
  map_add x y := by
    apply w25dfa_ext
    intro s
    obtain ⟨x1, x2⟩ := x
    obtain ⟨y1, y2⟩ := y
    obtain ⟨s1, s2⟩ := s
    cases x1 <;> cases x2 <;> cases y1 <;> cases y2 <;> cases s1 <;> cases s2 <;> rfl
  map_smul a x := by
    apply w25dfa_ext
    intro s
    obtain ⟨x1, x2⟩ := x
    obtain ⟨a1, a2⟩ := a
    obtain ⟨s1, s2⟩ := s
    cases x1 <;> cases x2 <;> cases a1 <;> cases a2 <;> cases s1 <;> cases s2 <;> rfl

def w25UHom : ModHom dualNumDualMod dualNumRegMod where
  toFun := w25U
  map_add _ _ := rfl
  map_smul a φ := w25U_smul a φ

theorem w25_part4a :
    Nonempty (ModIso dualNumRegMod dualNumDualMod) ∧
      IsProjectiveMod dualNumDualMod ∧
      ¬ dualNumNonSplitSES.Splits := by
  refine ⟨⟨⟨w25THom, w25UHom, ?_, ?_⟩⟩, ?_, ?_⟩
  · intro x
    obtain ⟨x1, x2⟩ := x
    cases x1 <;> cases x2 <;> rfl
  · intro φ
    apply w25dfa_ext
    intro s
    show xor (s.1 && φ.toFun (true, false)) (s.2 && φ.toFun (false, true)) = φ.toFun s
    rw [w25dfa_val φ s]
  · refine w25proj dualNumDualMod w25U (w25T (true, false)) ?_ (fun _ _ => rfl) w25U_smul
    intro φ
    apply w25dfa_ext
    intro s
    show xor ((dualNumRing.mul s (w25U φ)).1 && false) ((dualNumRing.mul s (w25U φ)).2 && true) = φ.toFun s
    rw [w25dfa_val φ s]
    obtain ⟨s1, s2⟩ := s
    show xor ((s1 && φ.toFun (false, true)) && false)
      ((xor (s1 && φ.toFun (true, false)) (s2 && φ.toFun (false, true))) && true) = _
    simp
  · rintro ⟨s, hs⟩
    have h0 := s.map_add false false
    have h1 := s.map_smul (false, true) true
    have h2 := hs true
    change s.toFun false = (xor (s.toFun false).1 (s.toFun false).1,
      xor (s.toFun false).2 (s.toFun false).2) at h0
    rw [Bool.xor_self, Bool.xor_self] at h0
    change s.toFun false = dualNumRing.mul (false, true) (s.toFun true) at h1
    change (s.toFun true).1 = true at h2
    rw [h0] at h1
    revert h1 h2
    generalize s.toFun true = st
    obtain ⟨a, b⟩ := st
    intro h1 h2
    change a = true at h2
    subst h2
    cases b <;> exact absurd (congrArg Prod.snd h1) (by decide)

theorem w25_part4b :
    IsProjectiveMod a3P1 ∧
      IsProjectiveMod a3P2 ∧
      IsProjectiveMod a3P3 ∧
      (∀ y : a3P1.Carrier, a3ResSES1.p.toFun y = a3S1.zero ↔ ∃ x, a3ResSES1.i.toFun x = y) ∧
      ¬ a3ResSES2.Splits := by
  refine ⟨?_, ?_, ?_, a3ResSES1.exact, ?_⟩
  · refine w25proj a3P1 (fun u => (⟨u.1, false, false, u.2, false⟩ : BoundA3)) (true, false) ?_ ?_ ?_
    · intro u; obtain ⟨u1, u2⟩ := u; cases u1 <;> cases u2 <;> rfl
    · intro u v; rfl
    · intro r u
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      obtain ⟨u1, u2⟩ := u
      cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases r5 <;> cases u1 <;> cases u2 <;> rfl
  · refine w25proj a3P2 (fun u => (⟨false, u.1, false, false, u.2⟩ : BoundA3)) (true, false) ?_ ?_ ?_
    · intro u; obtain ⟨u1, u2⟩ := u; cases u1 <;> cases u2 <;> rfl
    · intro u v; rfl
    · intro r u
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      obtain ⟨u1, u2⟩ := u
      cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases r5 <;> cases u1 <;> cases u2 <;> rfl
  · refine w25proj a3P3 (fun u => (⟨false, false, u, false, false⟩ : BoundA3)) true ?_ ?_ ?_
    · intro u; cases u <;> rfl
    · intro u v; rfl
    · intro r u
      obtain ⟨r1, r2, r3, r4, r5⟩ := r
      cases r1 <;> cases r2 <;> cases r3 <;> cases r4 <;> cases r5 <;> cases u <;> rfl
  · rintro ⟨s, hs⟩
    have h0 := s.map_add false false
    have h1 := s.map_smul ⟨false, false, false, false, true⟩ true
    have h2 := hs true
    change s.toFun false = (xor (s.toFun false).1 (s.toFun false).1,
      xor (s.toFun false).2 (s.toFun false).2) at h0
    rw [Bool.xor_self, Bool.xor_self] at h0
    change s.toFun false = a3P2.smul ⟨false, false, false, false, true⟩ (s.toFun true) at h1
    change (s.toFun true).1 = true at h2
    rw [h0] at h1
    revert h1 h2
    generalize s.toFun true = st
    obtain ⟨a, b⟩ := st
    intro h1 h2
    change a = true at h2
    subst h2
    cases b <;> exact absurd (congrArg Prod.snd h1) (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_234456.main := by
  refine ⟨fun Q => ⟨w25_part1a, w25_part1b, w25_part1c Q⟩, w25_part2a, ?_, w25_part2c,
    w25_part3, w25_part4a, w25_part4b⟩
  intro A B φ M N ψ
  exact w25_part2b φ M N ψ

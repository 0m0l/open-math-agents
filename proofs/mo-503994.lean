import OMAStatements.S_mo_503994
import Mathlib
-- Credit: @pankajarm

namespace X211w2G
open OMA.S_mo_503994

theorem comp_nil {Q : Quiver} {v w : Q.V} (q : Path Q v w) : q.comp (Path.nil v) = q := by
  induction q with
  | nil => rfl
  | cons a q ih => show Path.cons a (q.comp _) = _; rw [ih]

theorem comp_assoc {Q : Quiver} {u v w x : Q.V} (r : Path Q w x) (q : Path Q v w) (p : Path Q u v) :
    (r.comp q).comp p = r.comp (q.comp p) := by
  induction r with
  | nil => rfl
  | cons a r ih => show Path.cons a ((r.comp q).comp p) = Path.cons a (r.comp (q.comp p)); rw [ih]

theorem rev_comp {Q : Quiver} {u v w : Q.V} (q : Path Q v w) (p : Path Q u v) :
    (q.comp p).rev = p.rev.comp q.rev := by
  induction q with
  | nil => simp only [Path.rev, Path.comp]; rw [comp_nil]
  | cons a q ih =>
    simp only [Path.rev, Path.comp]
    rw [ih, comp_assoc]

theorem sumR_eq {R : Type} [AddCommMonoid R] (l : List R) : sumR l = l.sum := by
  induction l with
  | nil => rfl
  | cons r t ih => simp [sumR, ih]

theorem evalCoeff_eq {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (x : PathLin Q R) (p : AnyPath Q) :
    evalCoeff x p = (x.map (fun t => if pathEqBool t.2.2.2 p.2.2 then t.1 else 0)).sum := by
  simp [evalCoeff, sumR_eq]

theorem ec_append {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (l₁ l₂ : PathLin Q R) (p : AnyPath Q) : evalCoeff (l₁ ++ l₂) p = evalCoeff l₁ p + evalCoeff l₂ p := by
  simp [evalCoeff_eq]

theorem ec_flatMap {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A] {α : Type*}
    (l : List α) (g : α → PathLin Q R) (p : AnyPath Q) :
    evalCoeff (l.flatMap g) p = (l.map (fun t => evalCoeff (g t) p)).sum := by
  induction l with
  | nil => simp [evalCoeff_eq]
  | cons t l ih => rw [List.flatMap_cons, ec_append, ih, List.map_cons, List.sum_cons]

theorem sum_swap {R : Type} [AddCommMonoid R] {α β : Type*} (l₁ : List α) (l₂ : List β) (f : α → β → R) :
    (l₁.map (fun a => (l₂.map (f a)).sum)).sum = (l₂.map (fun b => (l₁.map (fun a => f a b)).sum)).sum := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp [ih, List.sum_map_add]

def opT {Q : Quiver} {R : Type} (t : R × AnyPath Q) : R × AnyPath Q.op := (t.1, opAnyPath t.2)

theorem termMul {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (t₁ t₂ : R × AnyPath Q) (p : AnyPath Q.op) :
    evalCoeff ((mulTerm t₁ t₂).map opT) p = evalCoeff (mulTerm (opT t₂) (opT t₁)) p := by
  obtain ⟨r₁, u₁, v₁, p₁⟩ := t₁
  obtain ⟨r₂, u₂, v₂, p₂⟩ := t₂
  by_cases h : v₂ = u₁
  · subst h
    simp only [mulTerm, opT, opAnyPath, dif_pos, List.map_cons, List.map_nil]
    simp [evalCoeff_eq, rev_comp, mul_comm]
  · have h' : ¬ u₁ = v₂ := fun e => h e.symm
    simp [mulTerm, opT, opAnyPath, h, h', evalCoeff_eq]

theorem part1 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (x y : PathLin Q R) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (mulPathLin x y)) p = evalCoeff (mulPathLin (opPathLin y) (opPathLin x)) p := by
  have e1 : opPathLin (mulPathLin x y) =
      x.flatMap (fun t₁ => y.flatMap (fun t₂ => (mulTerm t₁ t₂).map opT)) := by
    simp only [opPathLin, mulPathLin, List.map_flatMap]; rfl
  have e2 : mulPathLin (opPathLin y) (opPathLin x) =
      y.flatMap (fun t₂ => x.flatMap (fun t₁ => mulTerm (opT t₂) (opT t₁))) := by
    simp only [opPathLin, mulPathLin, List.flatMap_map]; rfl
  rw [e1, e2, ec_flatMap, ec_flatMap]
  simp only [ec_flatMap]
  rw [sum_swap]
  congr 1
  apply List.map_congr_left
  intro t₂ _
  congr 1
  apply List.map_congr_left
  intro t₁ _
  exact termMul t₁ t₂ p

theorem auxComp {Q : Quiver} {R : Type} [DecidableEq Q.A] (c : R) (a : Q.A) {x y w : Q.V}
    (S : Path Q x y) (R' : Path Q y w) (P : Path Q w x) :
    cyclicDerivAux c a (R'.comp S) P = cyclicDerivAux c a R' (S.comp P) ++ cyclicDerivAux c a S (P.comp R') := by
  induction R' with
  | nil => simp only [Path.comp, comp_nil, cyclicDerivAux, List.nil_append]
  | cons b R'' ih =>
    simp only [Path.comp, cyclicDerivAux]
    rw [ih]
    have e1 : (R''.comp S).comp P = R''.comp (S.comp P) := comp_assoc _ _ _
    have e2 : S.comp (P.comp (Path.cons b (Path.nil (Q.src b)))) =
        (S.comp P).comp (Path.cons b (Path.nil (Q.src b))) := (comp_assoc _ _ _).symm
    have e3 : (P.comp (Path.cons b (Path.nil (Q.src b)))).comp R'' = P.comp (Path.cons b R'') := by
      rw [comp_assoc]; rfl
    rw [e1, e2, e3]
    split_ifs <;> simp

theorem auxOp {Q : Quiver} {R : Type} [DecidableEq Q.A] (c : R) (a : Q.A) {u v : Q.V}
    (q : Path Q u v) (P : Path Q v u) :
    (cyclicDerivAux c a q P).map opT = (cyclicDerivAux (Q := Q.op) c a q.rev P.rev).reverse := by
  induction q with
  | nil => simp [Path.rev, cyclicDerivAux]
  | cons b q ih =>
    simp only [Path.rev]
    rw [auxComp]
    simp only [cyclicDerivAux]
    rw [List.reverse_append]
    have hr : (P.comp (Path.cons b (Path.nil (Q.src b)))).rev =
        (Path.cons (Q := Q.op) b (Path.nil (Q := Q.op) (Q.tgt b))).comp P.rev := by
      rw [rev_comp]; simp [Path.rev, Path.comp]
    by_cases hb : b = a
    · simp only [hb, if_true, List.map_cons, List.reverse_cons, List.reverse_nil, List.nil_append]
      rw [ih, hr]
      simp only [List.singleton_append, List.cons.injEq, and_true]
      simp [opT, opAnyPath, rev_comp, Path.comp]
    · simp only [hb, if_false, List.reverse_nil, List.nil_append]
      rw [ih, hr]

theorem ec_reverse {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (l : PathLin Q R) (p : AnyPath Q) : evalCoeff l.reverse p = evalCoeff l p := by
  simp [evalCoeff_eq, List.map_reverse, List.sum_reverse]

theorem part2 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (a : Q.A) (p : AnyPath Q.op) :
    evalCoeff (opPathLin (cyclicDerivPot a W)) p =
      evalCoeff (cyclicDerivPot (Q := Q.op) a (opPotential W)) p := by
  have e1 : opPathLin (cyclicDerivPot a W) =
      W.flatMap (fun t => (cyclicDerivAux (Q := Q.op) t.1 a t.2.2.rev (Path.nil (Q := Q.op) t.2.1)).reverse) := by
    simp only [opPathLin, cyclicDerivPot, List.map_flatMap]
    congr 1; funext t
    have := auxOp t.1 a t.2.2 (Path.nil t.2.1)
    simp only [Path.rev] at this
    rw [← this]; rfl
  have e2 : cyclicDerivPot (Q := Q.op) a (opPotential W) =
      W.flatMap (fun t => cyclicDerivAux (Q := Q.op) t.1 a t.2.2.rev (Path.nil (Q := Q.op) t.2.1)) := by
    simp only [cyclicDerivPot, opPotential, List.flatMap_map]
  rw [e1, e2, ec_flatMap, ec_flatMap]
  simp only [ec_reverse]

theorem permL {Q : Quiver} {R : Type} [DecidableEq Q.A] (W : Potential Q R) (a : Q.A) :
    List.Perm ((cyclicDerivPot a W).map opT) (cyclicDerivPot (Q := Q.op) a (opPotential W)) := by
  have e1 : (cyclicDerivPot a W).map opT =
      W.flatMap (fun t => (cyclicDerivAux (Q := Q.op) t.1 a t.2.2.rev (Path.nil (Q := Q.op) t.2.1)).reverse) := by
    simp only [cyclicDerivPot, List.map_flatMap]
    congr 1; funext t
    have := auxOp t.1 a t.2.2 (Path.nil t.2.1)
    simp only [Path.rev] at this
    rw [← this]
  have e2 : cyclicDerivPot (Q := Q.op) a (opPotential W) =
      W.flatMap (fun t => cyclicDerivAux (Q := Q.op) t.1 a t.2.2.rev (Path.nil (Q := Q.op) t.2.1)) := by
    simp only [cyclicDerivPot, opPotential, List.flatMap_map]
  rw [e1, e2]
  exact List.Perm.flatMap_left _ (fun t _ => List.reverse_perm _)

instance rmZero {R : Type} [CommRing R] (M : RMod R) : Zero M.carrier := ⟨M.zero⟩
instance rmAdd {R : Type} [CommRing R] (M : RMod R) : Add M.carrier := ⟨M.add⟩
instance rmNeg {R : Type} [CommRing R] (M : RMod R) : Neg M.carrier := ⟨M.neg⟩
instance rmACG {R : Type} [CommRing R] (M : RMod R) : AddCommGroup M.carrier where
  add_assoc := M.add_assoc
  zero_add := M.zero_add
  add_zero := M.add_zero
  add_comm := M.add_comm
  neg_add_cancel := M.neg_add_cancel
  nsmul := nsmulRec
  zsmul := zsmulRec

theorem foldr_sum {α M : Type*} [AddCommMonoid M] (F : α → M → M) (g : α → M)
    (hF : ∀ t acc, F t acc = g t + acc) (L : List α) : L.foldr F 0 = (L.map g).sum := by
  induction L with
  | nil => rfl
  | cons t L ih => simp [List.foldr_cons, hF, ih]

theorem evalPath_comp {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {x y z : Q.V} (A : Path Q y z) (B : Path Q x y) (val : (S x).carrier) :
    N.evalPath (A.comp B) val = N.evalPath A (N.evalPath B val) := by
  induction A with
  | nil => simp only [Path.comp, Rep.evalPath]
  | cons a A ih => simp only [Path.comp, Rep.evalPath]; rw [ih]

theorem evalPath_add {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {x y : Q.V} (A : Path Q x y) (v w : (S x).carrier) :
    N.evalPath A ((S x).add v w) = (S y).add (N.evalPath A v) (N.evalPath A w) := by
  induction A with
  | nil => simp only [Rep.evalPath]
  | cons a A ih => simp only [Rep.evalPath]; rw [ih, N.arrMap_add]

theorem evalPath_smul {Q : Quiver} {R : Type} [CommRing R] {S : Q.V → RMod R} (N : Rep Q R S)
    {x y : Q.V} (A : Path Q x y) (r : R) (v : (S x).carrier) :
    N.evalPath A ((S x).smul r v) = (S y).smul r (N.evalPath A v) := by
  induction A with
  | nil => simp only [Rep.evalPath]
  | cons a A ih => simp only [Rep.evalPath]; rw [ih, N.arrMap_smul]

theorem evalPath_rev {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) {u v : Q.V} (q : Path Q u v)
    (x : (S v).carrier) : (rightJacModToOpRep M).evalPath q.rev x = M.actR q x := by
  induction q with
  | nil => simp only [Path.rev, Rep.evalPath]; rw [M.actR_nil]
  | cons b q ih =>
    simp only [Path.rev]
    rw [evalPath_comp, ih]
    simp only [Rep.evalPath, rightJacModToOpRep]
    rw [← M.actR_comp]; rfl

theorem jacSum {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R)
    (act : ∀ {u v : Q.V}, Path Q u v → (S v).carrier → (S u).carrier)
    (N : Rep Q.op R S) (hN : ∀ {u v : Q.V} (q : Path Q u v) (x : (S v).carrier), N.evalPath q.rev x = act q x)
    (a : Q.A) (x : (S (Q.src a)).carrier) :
    (cyclicDerivPot a W).foldr
      (fun t acc =>
        if h₁ : t.2.1 = Q.tgt a then
          if h₂ : t.2.2.1 = Q.src a then
            (S (Q.tgt a)).add
              ((S (Q.tgt a)).smul t.1 (h₁ ▸ act t.2.2.2 (h₂ ▸ x)))
              acc
          else acc
        else acc)
      (S (Q.tgt a)).zero =
    N.evalLinAt (Q.op.tgt a) (Q.op.src a) (cyclicDerivPot (Q := Q.op) a (opPotential W)) x := by
  let TN : R × AnyPath Q.op → (S (Q.tgt a)).carrier := fun t =>
    if h₁ : t.2.1 = Q.op.tgt a then
      if h₂ : t.2.2.1 = Q.op.src a then
        (S (Q.op.src a)).smul t.1 (h₂ ▸ N.evalPath t.2.2.2 (h₁ ▸ x))
      else 0
    else 0
  let TM : R × AnyPath Q → (S (Q.tgt a)).carrier := fun t =>
    if h₁ : t.2.1 = Q.tgt a then
      if h₂ : t.2.2.1 = Q.src a then
        (S (Q.tgt a)).smul t.1 (h₁ ▸ act t.2.2.2 (h₂ ▸ x))
      else 0
    else 0
  have hL : (cyclicDerivPot a W).foldr
      (fun t acc =>
        if h₁ : t.2.1 = Q.tgt a then
          if h₂ : t.2.2.1 = Q.src a then
            (S (Q.tgt a)).add
              ((S (Q.tgt a)).smul t.1 (h₁ ▸ act t.2.2.2 (h₂ ▸ x)))
              acc
          else acc
        else acc)
      (S (Q.tgt a)).zero = ((cyclicDerivPot a W).map TM).sum := by
    apply foldr_sum
    intro t acc
    simp only [TM]
    split_ifs <;> first | rfl | exact (zero_add _).symm
  have hR : N.evalLinAt (Q.op.tgt a) (Q.op.src a) (cyclicDerivPot (Q := Q.op) a (opPotential W)) x =
      ((cyclicDerivPot (Q := Q.op) a (opPotential W)).map TN).sum := by
    apply foldr_sum
    intro t acc
    simp only [TN]
    split_ifs <;> first | rfl | exact (zero_add _).symm
  rw [hL, hR, ← (List.Perm.map TN (permL W a)).sum_eq, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  obtain ⟨r, u', v', q⟩ := t
  simp only [Function.comp, TM, TN, opT, opAnyPath]
  by_cases h1 : u' = Q.tgt a
  · subst h1
    by_cases h2 : v' = Q.src a
    · subst h2
      simp only [dif_pos]
      rw [hN]
    · simp [h2]
  · by_cases h2 : v' = Q.src a
    · simp [h1, h2]
    · simp [h1, h2]

def toOpD {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (M : RightJacMod Q R W S) : JacRep Q.op R (opPotential W) S where
  toRep := rightJacModToOpRep M
  jac_zero a x := by
    rw [← jacSum W S M.actR (rightJacModToOpRep M) (fun q x => evalPath_rev M q x) a x]
    exact M.jac_zero a x

def ofOpD {Q : Quiver} {R : Type} [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    {W : Potential Q R} {S : Q.V → RMod R} (N : JacRep Q.op R (opPotential W) S) : RightJacMod Q R W S where
  actR p x := N.toRep.evalPath p.rev x
  actR_add p x y := evalPath_add _ _ _ _
  actR_smul p r x := evalPath_smul _ _ _ _
  actR_nil v x := by simp [Path.rev, Rep.evalPath]
  actR_comp q p x := by rw [rev_comp, evalPath_comp]
  jac_zero a x := by
    rw [jacSum W S (fun p x => N.toRep.evalPath p.rev x) N.toRep (fun q x => rfl) a x]
    exact N.jac_zero a x

theorem part3 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (S : Q.V → RMod R) :
      ∃ (toOp : RightJacMod Q R W S → JacRep Q.op R (opPotential W) S)
        (ofOp : JacRep Q.op R (opPotential W) S → RightJacMod Q R W S),
        (∀ M, (toOp M).toRep = rightJacModToOpRep M) ∧
        (∀ N u v (p : Path Q u v) x, (ofOp N).actR p x = opRepActR N.toRep p x) ∧
        (∀ M, ofOp (toOp M) = M) ∧
        (∀ N, toOp (ofOp N) = N) := by
  refine ⟨toOpD, ofOpD, fun M => rfl, fun N u v p x => rfl, fun M => ?_, fun N => ?_⟩
  · have h : ∀ {u v : Q.V} (p : Path Q u v) (x : (S v).carrier), (ofOpD (toOpD M)).actR p x = M.actR p x :=
      fun p x => evalPath_rev M p x
    cases M
    simp only [ofOpD, toOpD] at h ⊢
    congr
    funext u v p x
    exact h p x
  · obtain ⟨⟨arr, h1, h2⟩, hj⟩ := N
    simp only [toOpD, ofOpD, rightJacModToOpRep]
    congr
    funext a x
    simp [Path.rev, Path.comp, Rep.evalPath]

theorem compEval {Q : Quiver} {R : Type} [CommRing R] (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) {X : C.Obj} {u v w : Q.V}
    (q : Path Q v w) (p : Path Q u v) (g : (C.Hom (T w) X).carrier) :
    C.comp g (evalEndPath C T phi (q.comp p)) =
      C.comp (C.comp g (evalEndPath C T phi q)) (evalEndPath C T phi p) := by
  induction q with
  | nil => simp only [Path.comp, evalEndPath]; rw [C.comp_id]
  | cons b q ih =>
    simp only [Path.comp, evalEndPath]
    rw [C.comp_assoc, ih, C.comp_assoc]

theorem compZero {R : Type} [CommRing R] (C : LinCat R) {X Y Z : C.Obj} (g : (C.Hom Y Z).carrier) :
    C.comp g (C.Hom X Y).zero = (C.Hom X Z).zero := by
  have h := C.comp_add_right g (C.Hom X Y).zero (C.Hom X Y).zero
  rw [(C.Hom X Y).zero_add] at h
  have h' : C.comp g (C.Hom X Y).zero = C.comp g (C.Hom X Y).zero + C.comp g (C.Hom X Y).zero := h
  show C.comp g (C.Hom X Y).zero = 0
  calc C.comp g (C.Hom X Y).zero
      = (C.comp g (C.Hom X Y).zero + C.comp g (C.Hom X Y).zero) - C.comp g (C.Hom X Y).zero := by abel
    _ = 0 := by rw [← h']; abel

theorem part4 (Q : Quiver) (R : Type) [CommRing R] [DecidableEq Q.V] [DecidableEq Q.A]
    (W : Potential Q R) (C : LinCat R) (T : Q.V → C.Obj)
    (phi : ∀ a : Q.A, (C.Hom (T (Q.src a)) (T (Q.tgt a))).carrier) :
      (∀ a : Q.A,
        evalEndLin C T phi (Q.tgt a) (Q.src a) (cyclicDerivPot a W) =
          (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) →
      ∀ X : C.Obj,
        ∃ M : RightJacMod Q R W (fun v => C.Hom (T v) X),
          ∀ (a : Q.A) (g : (C.Hom (T (Q.tgt a)) X).carrier),
            (rightJacModToOpRep M).arrMap a g = C.comp g (phi a) := by
  intro hjac X
  have key : ∀ (a : Q.A) (x : (C.Hom (T (Q.src a)) X).carrier) (L : PathLin Q R),
      C.comp x (L.foldr
        (fun t acc =>
          if h₁ : t.2.1 = Q.tgt a then
            if h₂ : t.2.2.1 = Q.src a then
              (C.Hom (T (Q.tgt a)) (T (Q.src a))).add
                ((C.Hom (T (Q.tgt a)) (T (Q.src a))).smul t.1 (h₂ ▸ h₁ ▸ evalEndPath C T phi t.2.2.2))
                acc
            else acc
          else acc)
        (C.Hom (T (Q.tgt a)) (T (Q.src a))).zero) =
      L.foldr
        (fun t acc =>
          if h₁ : t.2.1 = Q.tgt a then
            if h₂ : t.2.2.1 = Q.src a then
              (C.Hom (T (Q.tgt a)) X).add
                ((C.Hom (T (Q.tgt a)) X).smul t.1
                  (h₁ ▸ C.comp (h₂ ▸ x) (evalEndPath C T phi t.2.2.2)))
                acc
            else acc
          else acc)
        (C.Hom (T (Q.tgt a)) X).zero := by
    intro a x L
    induction L with
    | nil => exact compZero C x
    | cons t L ih =>
      obtain ⟨r, u', v', q⟩ := t
      simp only [List.foldr_cons]
      by_cases h1 : u' = Q.tgt a
      · subst h1
        by_cases h2 : v' = Q.src a
        · subst h2
          simp only [dif_pos]
          rw [C.comp_add_right, C.comp_smul_right, ih]
        · simp only [dif_pos, h2, dif_neg, not_false_eq_true]; exact ih
      · simp only [h1, dif_neg, not_false_eq_true]; exact ih
  refine ⟨{ actR := fun p g => C.comp g (evalEndPath C T phi p)
            actR_add := fun p g₁ g₂ => C.comp_add_left g₁ g₂ _
            actR_smul := fun p r g => C.comp_smul_left r g _
            actR_nil := fun v g => by simp only [evalEndPath]; exact C.comp_id g
            actR_comp := fun q p g => compEval C T phi q p g
            jac_zero := fun a x => by
              rw [← key a x]; exact (congrArg (C.comp x) (hjac a)).trans (compZero C x) }, fun a g => ?_⟩
  simp only [rightJacModToOpRep, evalEndPath]
  rw [C.comp_id]

theorem d_alpha (R : Type) [CommRing R] : cyclicDerivPot A3.alpha (pot3 R) = [(1, pathGammaBeta)] := by
  simp [cyclicDerivPot, pot3, cycle3, cyclicDerivAux, Path.comp, pathGammaBeta]

theorem d_beta (R : Type) [CommRing R] : cyclicDerivPot A3.beta (pot3 R) = [(1, pathAlphaGamma)] := by
  simp [cyclicDerivPot, pot3, cycle3, cyclicDerivAux, Path.comp, pathAlphaGamma]

theorem d_gamma (R : Type) [CommRing R] : cyclicDerivPot A3.gamma (pot3 R) = [(1, pathBetaAlpha)] := by
  simp [cyclicDerivPot, pot3, cycle3, cyclicDerivAux, Path.comp, pathBetaAlpha]

def arr3 (R : Type) [CommRing R] :
    ∀ a : A3, (space3 R (quiver3.op.src a)).carrier → (space3 R (quiver3.op.tgt a)).carrier
  | .alpha => fun x => (x : R)
  | .beta => fun _ => (0 : R)
  | .gamma => fun _ => PUnit.unit

def rep3 (R : Type) [CommRing R] : Rep quiver3.op R (space3 R) where
  arrMap := arr3 R
  arrMap_add a x y := by
    cases a
    · rfl
    · show (0 : R) = 0 + 0; simp
    · rfl
  arrMap_smul a r x := by
    cases a
    · rfl
    · show (0 : R) = r * 0; simp
    · rfl

def jrep3 (R : Type) [CommRing R] : JacRep quiver3.op R (opPotential (pot3 R)) (space3 R) where
  toRep := rep3 R
  jac_zero a x := by
    cases a
    · simp [cyclicDerivPot, opPotential, pot3, cycle3, cyclicDerivAux, Path.comp, Path.rev,
        Rep.evalLinAt, Rep.evalPath, rep3, arr3, space3, regRMod]
    · rfl
    · simp [cyclicDerivPot, opPotential, pot3, cycle3, cyclicDerivAux, Path.comp, Path.rev,
        Rep.evalLinAt, Rep.evalPath, rep3, arr3, space3, regRMod]

end X211w2G

theorem OMA.solution : type_of% @OMA.S_mo_503994.main :=
  ⟨X211w2G.part1, X211w2G.part2, X211w2G.part3, X211w2G.part4,
    fun R _ => ⟨X211w2G.d_alpha R, X211w2G.d_beta R, X211w2G.d_gamma R,
      X211w2G.jrep3 R, fun _ => rfl⟩⟩

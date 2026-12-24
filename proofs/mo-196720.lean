import OMAStatements.S_mo_196720
import Mathlib

open OMA.S_mo_196720

namespace OMA.P_mo_196720

variable {C : CutPasteCategory}

abbrev Raw (C : CutPasteCategory) := List (ℤ × C.Obj)
abbrev mk (l : Raw C) : K0 C := Quot.mk (K0Rel C) l

lemma permRel {l r : Raw C} (h : l.Perm r) : K0Rel C l r := by
  induction h with
  | nil => exact .refl _
  | cons a _ ih => exact K0Rel.append_cong (.refl [a]) ih
  | swap a b l => exact .swap b a l
  | trans _ _ ih ih' => exact .trans ih ih'

instance : Zero (K0 C) := ⟨mk []⟩
instance : Add (K0 C) := ⟨fun x y => Quot.liftOn₂ x y (fun l r => mk (l ++ r))
  (fun l _ _ h => Quot.sound (.append_cong (.refl l) h))
  (fun _ _ l h => Quot.sound (.append_cong h (.refl l)))⟩

def negRaw (l : Raw C) : Raw C := l.map fun (n, X) => (-n, X)

lemma negRel {l r : Raw C} (h : K0Rel C l r) : K0Rel C (negRaw l) (negRaw r) := by
  induction h with
  | refl => exact .refl _
  | symm _ ih => exact .symm ih
  | trans _ _ ih ih' => exact .trans ih ih'
  | append_cong _ _ ih ih' => simpa only [negRaw, List.map_append] using K0Rel.append_cong ih ih'
  | swap => exact .swap _ _ _
  | coeff_add a b X l =>
    simpa only [negRaw, List.map_cons, neg_add] using K0Rel.coeff_add (-a) (-b) X (negRaw l)
  | coeff_zero => simpa only [negRaw, List.map_cons, neg_zero] using K0Rel.coeff_zero _ _
  | empty_zero => exact .empty_zero _ _
  | scissor n h l => exact .scissor (-n) h (negRaw l)

instance : Neg (K0 C) := ⟨fun x => Quot.liftOn x (fun l => mk (negRaw l))
  (fun _ _ h => Quot.sound (negRel h))⟩

lemma cancelRaw (l : Raw C) : K0Rel C (negRaw l ++ l) [] := by
  induction l with
  | nil => exact .refl _
  | cons a l ih =>
    rcases a with ⟨n, X⟩
    have h := (List.perm_middle (l₁ := negRaw l) (l₂ := l) (a := (n, X)))
    apply K0Rel.trans (K0Rel.append_cong (.refl [(-n, X)]) (permRel h))
    exact .trans (.coeff_add _ _ _ _) (by simpa using K0Rel.trans (.coeff_zero X _) ih)

instance : AddCommGroup (K0 C) :=
  { AddGroup.ofLeftAxioms
      (fun a b c => by
        induction a using Quot.inductionOn
        induction b using Quot.inductionOn
        induction c using Quot.inductionOn
        exact congrArg mk (List.append_assoc _ _ _))
      (fun a => by induction a using Quot.inductionOn; rfl)
      (fun a => by induction a using Quot.inductionOn; exact Quot.sound (cancelRaw _)) with
    add_comm := fun a b => by
      induction a using Quot.inductionOn
      induction b using Quot.inductionOn
      exact Quot.sound (permRel (List.perm_append_comm)) }

def coeffHom (X : C.Obj) : ℤ →+ K0 C where
  toFun n := mk [(n, X)]
  map_zero' := Quot.sound (.coeff_zero _ [])
  map_add' a b := (Quot.sound (.coeff_add a b X [])).symm

lemma mk_cons (n : ℤ) (X : C.Obj) (l : Raw C) :
    mk ((n, X) :: l) = n • k0Class X + mk l := by
  change coeffHom X n + mk l = _
  have h := map_zsmul (coeffHom X) n (1 : ℤ)
  rw [zsmul_one] at h
  exact congrArg (· + mk l) h

lemma emptyClass : k0Class C.empty = (0 : K0 C) := Quot.sound (.empty_zero 1 [])
lemma cutClass {X Z U : C.Obj} (h : C.CutRel X Z U) :
    k0Class X = k0Class Z + k0Class U := Quot.sound (.scissor 1 h [])

section Lift

variable {A : Type} [AddCommGroup A] (f : C.Obj → A)

def evalRaw : Raw C → A
  | [] => 0
  | (n, X) :: l => n • f X + evalRaw l

lemma eval_append (l r : Raw C) : evalRaw f (l ++ r) = evalRaw f l + evalRaw f r := by
  induction l with
  | nil => simp [evalRaw]
  | cons a l ih => obtain ⟨n, X⟩ := a; simp [evalRaw, ih, add_assoc]

def lift (he : f C.empty = 0) (hc : ∀ X Z U, C.CutRel X Z U → f X = f Z + f U) :
    K0 C →+ A where
  toFun x := Quot.liftOn x (evalRaw f) (by
    intro l r h
    induction h with
    | refl => rfl
    | symm _ ih => exact ih.symm
    | trans _ _ ih ih' => exact ih.trans ih'
    | append_cong _ _ ih ih' => simp only [eval_append, ih, ih']
    | swap a b l => obtain ⟨_, _⟩ := a; obtain ⟨_, _⟩ := b; simp [evalRaw, add_left_comm]
    | coeff_add => simp [evalRaw, add_zsmul, add_assoc]
    | coeff_zero => simp [evalRaw]
    | empty_zero => simp [evalRaw, he]
    | scissor n h l => simp [evalRaw, hc _ _ _ h, zsmul_add, add_assoc])
  map_zero' := rfl
  map_add' x y := by induction x using Quot.inductionOn; induction y using Quot.inductionOn; exact eval_append _ _ _

@[simp] lemma lift_class (he : f C.empty = 0)
    (hc : ∀ X Z U, C.CutRel X Z U → f X = f Z + f U) (X : C.Obj) :
    lift f he hc (k0Class X) = f X := by change (1 : ℤ) • f X + 0 = _; simp

lemma homExt {f g : K0 C →+ A} (h : ∀ X, f (k0Class X) = g (k0Class X)) : f = g := by
  ext x
  induction x using Quot.inductionOn with
  | _ l =>
    induction l with
    | nil => exact (map_zero f).trans (map_zero g).symm
    | cons a l ih =>
      obtain ⟨n, X⟩ := a
      change f (mk ((n, X) :: l)) = g (mk ((n, X) :: l))
      simp only [mk_cons, map_add, map_zsmul, h, ih]

end Lift

def action (X : C.Obj) : K0 C →+ K0 C :=
  lift (fun Y => k0Class (C.prod Y X)) (by rw [C.empty_prod, emptyClass])
    (fun Y Z U h => cutClass (C.cut_prod_left Y Z U X h))

@[simp] lemma action_class (X Y : C.Obj) :
    action X (k0Class Y) = k0Class (C.prod Y X) := lift_class _ _ _ _

def product (C : CutPasteCategory) : K0 C →+ K0 C →+ K0 C :=
  lift action
    (by apply homExt; intro X; simp [C.prod_comm X C.empty, C.empty_prod, emptyClass])
    (by
      intro X Z U h
      apply homExt
      intro Y
      simp only [AddMonoidHom.add_apply, action_class]
      simp only [C.prod_comm Y]
      exact cutClass (C.cut_prod_left X Z U Y h))

@[simp] lemma product_class (X : C.Obj) : product C (k0Class X) = action X := lift_class _ _ _ _

lemma product_comm (a b : K0 C) : product C a b = product C b a := by
  have h : product C = (product C).flip := by
    apply homExt
    intro X
    apply homExt
    intro Y
    simp [AddMonoidHom.flip_apply, C.prod_comm Y X]
  exact DFunLike.congr_fun (DFunLike.congr_fun h a) b

def data (C : CutPasteCategory) : CommRingData (K0 C) where
  zero := 0
  one := k0Class C.pt
  add := (· + ·)
  neg := Neg.neg
  mul := fun a b => product C a b
  add_assoc := add_assoc
  add_comm := add_comm
  zero_add := zero_add
  add_left_neg := neg_add_cancel
  mul_assoc a b c := by
    have h : (product C).comp (product C a) = (product C).compr₂ (product C a) := by
      apply homExt
      intro X
      apply homExt
      intro Y
      have hx (k : K0 C) (Z : C.Obj) : product C k (k0Class Z) = action Z k :=
        (product_comm k (k0Class Z)).trans (DFunLike.congr_fun (product_class Z) k)
      change product C (product C a (k0Class X)) (k0Class Y) =
        product C a (product C (k0Class X) (k0Class Y))
      rw [hx, hx, product_class, action_class, hx]
      exact DFunLike.congr_fun (show (action Y).comp (action X) = action (C.prod Y X) from by
        apply homExt
        intro Z
        change action Y (action X (k0Class Z)) = _
        simp [C.prod_assoc, C.prod_comm Y X]) a
    exact DFunLike.congr_fun (DFunLike.congr_fun h b) c
  mul_comm := product_comm
  one_mul a := by
    have h : action C.pt = AddMonoidHom.id (K0 C) := by
      apply homExt
      intro X
      simp [C.prod_comm X C.pt, C.pt_prod]
    exact (DFunLike.congr_fun (product_class C.pt) a).trans (DFunLike.congr_fun h a)
  left_distrib a := map_add (product C a)

abbrev asRing {R : Type} (D : CommRingData R) : CommRing R :=
  let _ : Zero R := ⟨D.zero⟩
  let _ : One R := ⟨D.one⟩
  let _ : Add R := ⟨D.add⟩
  let _ : Neg R := ⟨D.neg⟩
  let _ : Mul R := ⟨D.mul⟩
  CommRing.ofMinimalAxioms D.add_assoc D.zero_add D.add_left_neg D.mul_assoc D.mul_comm D.one_mul D.left_distrib


lemma universal (C : CutPasteCategory) {R : Type} (D : CommRingData R) (f : C.Obj → R)
    (he : f C.empty = D.zero) (ho : f C.pt = D.one)
    (hm : ∀ X Y, f (C.prod X Y) = D.mul (f X) (f Y))
    (hc : ∀ X Z U, C.CutRel X Z U → f X = D.add (f Z) (f U)) :
    ∃ F : RingHom (data C) D, ∀ X, F.toFun (k0Class X) = f X := by
  letI := asRing D
  let F : K0 C →+ R := lift f he hc
  have h : (product C).compr₂ F = (AddMonoidHom.mul.comp F).compl₂ F := by
    apply homExt
    intro X
    apply homExt
    intro Y
    change F (product C (k0Class X) (k0Class Y)) = F (k0Class X) * F (k0Class Y)
    simp only [product_class, action_class, F, lift_class]
    exact (hm Y X).trans (D.mul_comm _ _)
  exact ⟨⟨F, map_zero F, by simpa [F, data] using ho, map_add F,
    fun a b => DFunLike.congr_fun (DFunLike.congr_fun h a) b⟩, lift_class _ _ _⟩

lemma pillarOne : Pillar1GrothendieckRingAndPointCounting := by
  intro C
  refine ⟨data C, emptyClass.symm, rfl, ?_, fun _ _ _ => cutClass, ?_, ?_⟩
  · intro X Y
    change product C (k0Class X) (k0Class Y) = _
    simp [C.prod_comm Y X]
  · intro R D f he ho hm hc
    refine ⟨universal C D f he ho hm hc, ?_⟩
    intro F G hF hG a
    letI := asRing D
    let F' : K0 C →+ R := { toFun := F.toFun, map_zero' := F.map_zero, map_add' := F.map_add }
    let G' : K0 C →+ R := { toFun := G.toFun, map_zero' := G.map_zero, map_add' := G.map_add }
    exact DFunLike.congr_fun (homExt (f := F') (g := G') fun X => (hF X).trans (hG X).symm) a
  · exact universal C pcfRing C.ptCount C.ptCount_empty C.ptCount_pt C.ptCount_prod C.ptCount_cut

open Polynomial

noncomputable def polynomial : IntPoly → Polynomial ℤ
  | [] => 0
  | n :: l => Polynomial.C n + X * polynomial l

@[simp] lemma polynomial_coeff (p : IntPoly) (i : ℕ) :
    (polynomial p).coeff i = polyCoeff p i := by
  induction p generalizing i with
  | nil => simp [polynomial, polyCoeff]
  | cons a p ih =>
    cases i <;> simp only [polynomial, polyCoeff, coeff_add, coeff_C_zero, coeff_C_succ,
      coeff_X_mul_zero, coeff_X_mul, add_zero, zero_add, ih]

@[simp] lemma polynomial_eval (p : IntPoly) (x : ℤ) :
    (polynomial p).eval x = polyEval p x := by
  induction p with
  | nil => simp [polynomial, polyEval]
  | cons a p ih => simp [polynomial, polyEval, ih]

def twoPower (n : ℕ) : PrimePower :=
  ⟨2, n + 1, ⟨by decide, fun d hd hlt => by omega⟩, by omega⟩

lemma polynomial_eq (p q : Polynomial ℤ)
    (h : ∀ n, p.eval (↑(twoPower n).val) = q.eval (↑(twoPower n).val)) : p = q := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_range_of_injective (f := fun n => (↑(twoPower n).val : ℤ)) ?_).mono
  · rintro _ ⟨n, rfl⟩
    exact h n
  · intro a b hab
    have hpow : (2 : ℕ) ^ (a+1) = 2 ^ (b+1) := Int.ofNat_inj.mp hab
    exact Nat.succ.inj ((pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective hpow)

lemma smulNat {R : Type} (D : CommRingData R) (n : ℕ) (x : R) :
    letI := asRing D
    ringNMul D n x = n • x := by
  letI := asRing D
  induction n with
  | zero => rfl
  | succ n ih =>
    change ringNMul D n x + x = (n + 1) • x
    rw [ih, succ_nsmul]

lemma smulInt {R : Type} (D : CommRingData R) (n : ℤ) (x : R) :
    letI := asRing D
    ringZMul D n x = n • x := by
  letI := asRing D
  cases n with
  | ofNat n => exact smulNat D n x
  | negSucc n =>
    change -(ringNMul D (n+1) x) = (Int.negSucc n) • x
    rw [smulNat D, negSucc_zsmul]

lemma evalBridge {R : Type} (D : CommRingData R) (p : IntPoly) (x : R) :
    letI := asRing D
    polyEvalRing D p x = (polynomial p).eval₂ (Int.castRingHom R) x := by
  letI := asRing D
  induction p with
  | nil => exact (eval₂_zero _ _).symm
  | cons a p ih =>
    change ringZMul D a (1 : R) + x * polyEvalRing D p x = _
    rw [polynomial, eval₂_add, eval₂_C, eval₂_X_mul, smulInt D, zsmul_one, ih, mul_comm x]
    rfl

def pointHom {R : Type} (D : CommRingData R) (χ : RingHom D pcfRing) (q : PrimePower) :
    letI := asRing D
    R →+* ℤ := by
  letI := asRing D
  exact
    { toFun := fun x => χ.toFun x q
      map_zero' := congrFun χ.map_zero q
      map_one' := congrFun χ.map_one q
      map_add' := fun a b => congrFun (χ.map_add a b) q
      map_mul' := fun a b => congrFun (χ.map_mul a b) q }

lemma point_eval {R : Type} (D : CommRingData R) (χ : RingHom D pcfRing) (L : R)
    (h : ∀ q, χ.toFun L q = (↑q.val : ℤ)) (p : IntPoly) (q : PrimePower) :
    χ.toFun (polyEvalRing D p L) q = polyEval p (↑q.val) := by
  letI := asRing D
  let F := pointHom D χ q
  change F (polyEvalRing D p L) = _
  induction p with
  | nil => exact map_zero F
  | cons a p ih =>
    change F (ringZMul D a (1 : R) + L * polyEvalRing D p L) = _
    simp [polyEval, map_add, map_mul, smulInt D, ih, show F L = ↑q.val from h q]

lemma pillarTwo : Pillar2TatePolynomialInjectivityAndArtinBoundary := by
  refine ⟨?_, ?_, ?_⟩
  · intro P h i
    have hp : polynomial P = 0 := polynomial_eq _ _ fun n => by
      rw [polynomial_eval, eval_zero]
      exact h (twoPower n)
    simpa [polyCoeff] using congrArg (fun p : Polynomial ℤ => p.coeff i) hp
  · intro R D χ L h P Q
    have forward (he : χ.toFun (polyEvalRing D P L) = χ.toFun (polyEvalRing D Q L)) :
        PolyEq P Q := by
      have hp := polynomial_eq (polynomial P) (polynomial Q) fun n => by
        simpa only [polynomial_eval, ← point_eval D χ L h] using congrFun he (twoPower n)
      intro i
      simpa using congrArg (fun p : Polynomial ℤ => p.coeff i) hp
    have backward (he : PolyEq P Q) : polyEvalRing D P L = polyEvalRing D Q L := by
      have hp : polynomial P = polynomial Q := Polynomial.ext fun i => by simpa using he i
      rw [evalBridge D, evalBridge D, hp]
    exact ⟨⟨forward, fun he => congrArg χ.toFun (backward he)⟩,
      ⟨fun he => forward (congrArg χ.toFun he), backward⟩⟩
  · rintro ⟨P, h⟩
    have hp : polynomial P = 1 := polynomial_eq _ _ fun n => by
      rw [polynomial_eval, eval_one]
      have h₂ := h (twoPower n)
      change polyEval P (↑(twoPower n).val) = _ at h₂
      rw [h₂]
      simp [gaussPtCount, twoPower, PrimePower.val, Nat.pow_mod 2 (n + 1) 2]
    let q : PrimePower := ⟨3, 2, ⟨by decide, fun d hd hl => by
      have : d = 2 := by omega
      subst d
      decide⟩, by decide⟩
    have hh := h q
    rw [← polynomial_eval, hp, eval_one] at hh
    norm_num [q, gaussPtCount, PrimePower.val] at hh

lemma eval_pos (p : IntPoly) (x : ℤ) (hx : 0 < x) (hn : ∀ i, 0 ≤ polyCoeff p i) :
    0 ≤ polyEval p x ∧ ((∃ i, 0 < polyCoeff p i) → 0 < polyEval p x) := by
  induction p with
  | nil => simp [polyEval, polyCoeff]
  | cons a p ih =>
    have ha : 0 ≤ a := hn 0
    obtain ⟨hn', hp'⟩ := ih fun i => hn (i + 1)
    refine ⟨add_nonneg ha (mul_nonneg hx.le hn'), ?_⟩
    rintro ⟨i, hi⟩
    cases i with
    | zero => exact add_pos_of_pos_of_nonneg hi (mul_nonneg hx.le hn')
    | succ i => exact add_pos_of_nonneg_of_pos ha (mul_pos hx (hp' ⟨i, hi⟩))

lemma pillarThree : Pillar3KernelNilradicalAndLefschetzTorsion := by
  intro R D χ L h
  letI := asRing D
  have powMap (a : R) (q : PrimePower) (n : ℕ) :
      pointHom D χ q (ringPow D a n) = (pointHom D χ q a) ^ n := by
    induction n with
    | zero => rw [pow_zero]; exact map_one (pointHom D χ q)
    | succ n ih =>
      change pointHom D χ q (a * ringPow D a n) = _
      rw [map_mul, ih, pow_succ']
  have positive (q : PrimePower) : 0 < (↑q.val : ℤ) := by
    have hp := q.p_prime.1
    exact Int.natCast_pos.mpr (pow_pos (by omega : 0 < q.p) q.r)
  have projPos (q : PrimePower) (n : ℕ) : 0 < pointHom D χ q (projClass D L n) := by
    induction n with
    | zero => change 0 < pointHom D χ q 1; simp
    | succ n ih =>
      change 0 < pointHom D χ q (projClass D L n + ringPow D L (n+1))
      rw [map_add, powMap, show pointHom D χ q L = ↑q.val from h q]
      exact add_pos ih (pow_pos (positive q) _)
  have torsion (b a : R) (hb : ∀ q, 0 < pointHom D χ q b) (he : D.mul b a = D.zero) :
      χ.toFun a = pcfRing.zero := by
    funext q
    have hh : pointHom D χ q b * pointHom D χ q a = 0 := by
      rw [← map_mul]
      exact (congrArg (pointHom D χ q) he).trans (map_zero _)
    exact (mul_eq_zero.mp hh).resolve_left (hb q).ne'
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a n he
    funext q
    have hh : (pointHom D χ q a) ^ n = 0 := by
      rw [← powMap, he]
      exact map_zero _
    exact eq_zero_of_pow_eq_zero hh
  · intro a n
    apply torsion
    intro q
    rw [powMap, show pointHom D χ q L = ↑q.val from h q]
    exact pow_pos (positive q) _
  · intro a n
    exact torsion _ _ fun q => projPos q n
  · intro p a hp
    apply torsion
    intro q
    change 0 < χ.toFun (polyEvalRing D p L) q
    rw [point_eval D χ L h]
    exact (eval_pos p _ (positive q) hp.1).2 hp.2

end OMA.P_mo_196720

theorem OMA.solution : type_of% @OMA.S_mo_196720.main := by
  exact ⟨OMA.P_mo_196720.pillarOne, OMA.P_mo_196720.pillarTwo, OMA.P_mo_196720.pillarThree⟩

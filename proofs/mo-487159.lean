import OMAStatements.S_mo_487159
import Mathlib
-- Credit: @pankajarm

namespace OMA.X224W4E
open OMA.S_mo_487159

section gen
variable {k : Type} [Field k]

instance vAdd (V : VecSpace k) : Add V.carrier := ⟨V.add⟩
instance vZero (V : VecSpace k) : Zero V.carrier := ⟨V.zero⟩
instance vNeg (V : VecSpace k) : Neg V.carrier := ⟨V.neg⟩
instance vSMul (V : VecSpace k) : SMul k V.carrier := ⟨V.smul⟩

instance vACG (V : VecSpace k) : AddCommGroup V.carrier where
  add_assoc := V.add_assoc
  zero_add := V.zero_add
  add_zero := V.add_zero
  add_comm := V.add_comm
  neg_add_cancel := V.neg_add_cancel
  nsmul := nsmulRec
  nsmul_zero _ := rfl
  nsmul_succ _ _ := rfl
  zsmul := zsmulRec
  zsmul_zero' _ := rfl
  zsmul_succ' _ _ := rfl
  zsmul_neg' _ _ := rfl
  sub_eq_add_neg _ _ := rfl

theorem v_smul_zero (V : VecSpace k) (c : k) : V.smul c V.zero = V.zero := by
  have h0 : V.add (V.smul c V.zero) (V.smul c V.zero) = V.smul c V.zero := by
    rw [← V.smul_add, V.add_zero]
  have h1 := congrArg (fun z => V.add (V.neg (V.smul c V.zero)) z) h0

  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
  exact h1

theorem v_zero_smul (V : VecSpace k) (a : V.carrier) : V.smul 0 a = V.zero := by
  have h0 : V.add (V.smul 0 a) (V.smul 0 a) = V.smul 0 a := by
    rw [← V.add_smul, add_zero]
  have h1 := congrArg (fun z => V.add (V.neg (V.smul 0 a)) z) h0

  rw [← V.add_assoc, V.neg_add_cancel, V.zero_add] at h1
  exact h1

instance vMod (V : VecSpace k) : Module k V.carrier where
  one_smul := V.one_smul
  mul_smul := V.mul_smul
  smul_zero := v_smul_zero V
  smul_add := V.smul_add
  add_smul := V.add_smul
  zero_smul := v_zero_smul V

def toL {V W : VecSpace k} (f : LinMap V W) : V.carrier →ₗ[k] W.carrier where
  toFun := f.fn
  map_add' := f.map_add
  map_smul' := f.map_smul

def ofL {V W : VecSpace k} (L : V.carrier →ₗ[k] W.carrier) : LinMap V W where
  fn := L
  map_add := L.map_add
  map_smul := L.map_smul

theorem fn_zero {V W : VecSpace k} (f : LinMap V W) : f.fn V.zero = W.zero := (toL f).map_zero
theorem fn_add {V W : VecSpace k} (f : LinMap V W) (a b : V.carrier) :
    f.fn (a + b) = f.fn a + f.fn b := f.map_add a b
theorem fn_sub {V W : VecSpace k} (f : LinMap V W) (a b : V.carrier) :
    f.fn (a - b) = f.fn a - f.fn b := (toL f).map_sub a b
theorem fn_neg {V W : VecSpace k} (f : LinMap V W) (a : V.carrier) :
    f.fn (-a) = -f.fn a := (toL f).map_neg a
theorem fn_smul {V W : VecSpace k} (f : LinMap V W) (c : k) (a : V.carrier) :
    f.fn (c • a) = c • f.fn a := f.map_smul c a

def VS (M : Type) [AddCommGroup M] [Module k M] : VecSpace k where
  carrier := M
  zero := 0
  add := (· + ·)
  neg := Neg.neg
  smul := (· • ·)
  add_assoc := add_assoc
  zero_add := zero_add
  add_zero := add_zero
  neg_add_cancel := neg_add_cancel
  add_comm := add_comm
  smul_add := smul_add
  add_smul := add_smul
  mul_smul := mul_smul
  one_smul := one_smul k

end gen

theorem part2 {k : Type} [Field k] (g : LieAlg k) (M : LieMod g) (x y : g.space.carrier)
    (m : M.space.carrier) :
    M.space.add
        (M.space.add (M.act x (M.act y m)) (M.space.neg (M.act y (M.act x m))))
        (M.space.neg (M.act (g.bracket x y) m)) = M.space.zero := by
  rw [M.act_bracket]
  exact add_neg_cancel (M.act x (M.act y m) + -M.act y (M.act x m))

section p3
variable {k : Type} [Field k] (P Q : AugChainComplex k)

structure FStage (n : ℕ) where
  f0 : LinMap (P.C n) (Q.C n)
  f1 : LinMap (P.C (n + 1)) (Q.C (n + 1))
  comm : ∀ x, f0.fn ((P.d n).fn x) = (Q.d n).fn (f1.fn x)

noncomputable def fstage (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) : ∀ n, FStage P Q n
  | 0 =>
    let F := L.lift_aug (linComp φ P.aug)
    let H := L.lift_d0 1 (linComp F.1 (P.d 0)) (fun x => by
      show Q.aug.fn (F.1.fn ((P.d 0).fn x)) = _
      rw [F.2]
      show φ.fn (P.aug.fn ((P.d 0).fn x)) = _
      rw [P.aug_d, fn_zero])
    ⟨F.1, H.1, fun x => (H.2 x).symm⟩
  | n + 1 =>
    let st := fstage L φ n
    let H := L.lift_d_succ (n + 2) n (linComp st.f1 (P.d (n + 1))) (fun x => by
      show (Q.d n).fn (st.f1.fn ((P.d (n + 1)).fn x)) = _
      rw [← st.comm, P.d_sq, fn_zero])
    ⟨st.f1, H.1, fun x => (H.2 x).symm⟩

theorem fstage_succ (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) (n : ℕ) :
    (fstage P Q L φ (n + 1)).f0 = (fstage P Q L φ n).f1 := rfl

theorem fstage_zero_aug (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) (x : (P.C 0).carrier) :
    Q.aug.fn ((fstage P Q L φ 0).f0.fn x) = φ.fn (P.aug.fn x) :=
  (L.lift_aug (linComp φ P.aug)).2 x

noncomputable def liftMap (L : ProjectiveLiftData P Q) (φ : LinMap P.V Q.V) : ChainMap P Q where
  f n := (fstage P Q L φ n).f0
  comm_d n x := by
    rw [fstage_succ]; exact (fstage P Q L φ n).comm x
  fV := φ
  comm_aug x := (fstage_zero_aug P Q L φ x).symm

variable (f g : ChainMap P Q)

structure HStage (n : ℕ) where
  s : LinMap (P.C n) (Q.C (n + 1))
  s' : LinMap (P.C (n + 1)) (Q.C (n + 2))
  spec : ∀ x, (Q.d (n + 1)).fn (s'.fn x) + s.fn ((P.d n).fn x) =
    (f.f (n + 1)).fn x - (g.f (n + 1)).fn x

noncomputable def hs0 (L : ProjectiveLiftData P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    Σ' s : LinMap (P.C 0) (Q.C 1), ∀ x, (Q.d 0).fn (s.fn x) = (f.f 0).fn x - (g.f 0).fn x :=
  L.lift_d0 0 (ofL (toL (f.f 0) - toL (g.f 0))) (fun x => by
    show Q.aug.fn ((f.f 0).fn x - (g.f 0).fn x) = _
    rw [fn_sub, ← f.comm_aug, ← g.comm_aug, hfg, sub_self]; rfl)

noncomputable def hstage (L : ProjectiveLiftData P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) :
    ∀ n, HStage P Q f g n
  | 0 =>
    let S0 := hs0 P Q f g L hfg
    let u : LinMap (P.C 1) (Q.C 1) :=
      ofL (toL (f.f 1) - toL (g.f 1) - toL S0.1 ∘ₗ toL (P.d 0))
    let H := L.lift_d_succ 1 0 u (fun x => by
      show (Q.d 0).fn ((f.f 1).fn x - (g.f 1).fn x - S0.1.fn ((P.d 0).fn x)) = _
      rw [fn_sub, fn_sub, S0.2, ← f.comm_d, ← g.comm_d, sub_self]; rfl)
    ⟨S0.1, H.1, fun x => by
      rw [H.2]
      show (f.f 1).fn x - (g.f 1).fn x - S0.1.fn ((P.d 0).fn x) + S0.1.fn ((P.d 0).fn x) = _
      abel⟩
  | n + 1 =>
    let st := hstage L hfg n
    let u : LinMap (P.C (n + 2)) (Q.C (n + 2)) :=
      ofL (toL (f.f (n + 2)) - toL (g.f (n + 2)) - toL st.s' ∘ₗ toL (P.d (n + 1)))
    let H := L.lift_d_succ (n + 2) (n + 1) u (fun x => by
      show (Q.d (n + 1)).fn ((f.f (n + 2)).fn x - (g.f (n + 2)).fn x -
        st.s'.fn ((P.d (n + 1)).fn x)) = _
      have e := st.spec ((P.d (n + 1)).fn x)
      rw [P.d_sq, fn_zero] at e
      rw [fn_sub, fn_sub, ← f.comm_d, ← g.comm_d, ← e]
      exact add_sub_cancel_left _ _)
    ⟨st.s', H.1, fun x => by
      rw [H.2]
      show (f.f (n + 2)).fn x - (g.f (n + 2)).fn x - st.s'.fn ((P.d (n + 1)).fn x) +
        st.s'.fn ((P.d (n + 1)).fn x) = _
      abel⟩

theorem hstage_succ (L : ProjectiveLiftData P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v) (n : ℕ) :
    (hstage P Q f g L hfg (n + 1)).s = (hstage P Q f g L hfg n).s' := rfl

theorem hstage_zero (L : ProjectiveLiftData P Q) (hfg : ∀ v, f.fV.fn v = g.fV.fn v)
    (x : (P.C 0).carrier) :
    (Q.d 0).fn ((hstage P Q f g L hfg 0).s.fn x) = (f.f 0).fn x - (g.f 0).fn x :=
  (hs0 P Q f g L hfg).2 x

end p3

theorem part3 {k : Type} [Field k] (P Q : AugChainComplex k) (L : ProjectiveLiftData P Q) :
      (∀ (φ : LinMap P.V Q.V),
        ∃ f : ChainMap P Q, ∀ v, f.fV.fn v = φ.fn v) ∧
      (∀ (f g : ChainMap P Q),
        (∀ v, f.fV.fn v = g.fV.fn v) →
        ∃ s : ∀ n, LinMap (P.C n) (Q.C (n + 1)),
          (∀ x, (Q.C 0).add ((f.f 0).fn x) ((Q.C 0).neg ((g.f 0).fn x)) =
            (Q.d 0).fn ((s 0).fn x)) ∧
          (∀ n x, (Q.C (n + 1)).add ((f.f (n + 1)).fn x) ((Q.C (n + 1)).neg ((g.f (n + 1)).fn x)) =
            (Q.C (n + 1)).add ((Q.d (n + 1)).fn ((s (n + 1)).fn x))
              ((s n).fn ((P.d n).fn x)))) := by
  refine ⟨fun φ => ⟨liftMap P Q L φ, fun _ => rfl⟩, fun f g hfg => ?_⟩
  refine ⟨fun n => (hstage P Q f g L hfg n).s, fun x => ?_, fun n x => ?_⟩
  · rw [hstage_zero]; rfl
  · show (f.f (n + 1)).fn x - (g.f (n + 1)).fn x =
      (Q.d (n + 1)).fn ((hstage P Q f g L hfg (n + 1)).s.fn x) +
        (hstage P Q f g L hfg n).s.fn ((P.d n).fn x)
    rw [hstage_succ, (hstage P Q f g L hfg n).spec x]

noncomputable def lp {k : Type} [Field k] : List k → Polynomial k
  | [] => 0
  | c :: cs => Polynomial.C c + Polynomial.X * lp cs

section p1
variable {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C)

theorem E_fn (n : ℕ) (l : List k) (x : (C.C n).carrier) :
    (linEvalPoly (S.z n) l).fn x = Polynomial.aeval (toL (S.z n)) (lp l) x := by
  induction l generalizing x with
  | nil => simp [lp, linEvalPoly, linZero]; rfl
  | cons c cs ih =>
    show c • x + (S.z n).fn ((linEvalPoly (S.z n) cs).fn x) = _
    rw [ih]
    simp [lp, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, Module.algebraMap_end_apply]
    rfl

theorem pow_fn {V : VecSpace k} (f : LinMap V V) (m : ℕ) (x : V.carrier) :
    (linPow f m).fn x = (toL f ^ m) x := by
  induction m generalizing x with
  | zero => rfl
  | succ m ih =>
    show f.fn ((linPow f m).fn x) = _
    rw [ih, pow_succ', Module.End.mul_apply]; rfl

theorem T_fn (n : ℕ) (x : (C.C n).carrier) :
    (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn x =
      Polynomial.aeval (toL (S.z n)) ((Polynomial.X - Polynomial.C S.chi) ^ S.m) x := by
  rw [pow_fn, map_pow]
  congr 2
  ext y
  simp [Polynomial.aeval_X, Polynomial.aeval_C, Module.algebraMap_end_apply]
  rfl

noncomputable def piE (n : ℕ) : Module.End k (C.C n).carrier :=
  Polynomial.aeval (toL (S.z n)) (lp S.b * lp S.q)

theorem bez (n : ℕ) : Polynomial.aeval (toL (S.z n))
    (lp S.a * (Polynomial.X - Polynomial.C S.chi) ^ S.m + lp S.b * lp S.q) = 1 := by
  ext x
  rw [map_add, map_mul, map_mul, LinearMap.add_apply, Module.End.mul_apply, Module.End.mul_apply,
    ← E_fn, ← E_fn, ← E_fn, ← T_fn, Module.End.one_apply]
  exact S.bezout n x

theorem ann (n : ℕ) : Polynomial.aeval (toL (S.z n))
    ((Polynomial.X - Polynomial.C S.chi) ^ S.m * lp S.q) = 0 := by
  ext x
  rw [map_mul, Module.End.mul_apply, ← E_fn, ← T_fn, LinearMap.zero_apply]
  exact S.annihil n x

theorem pi_idem (n : ℕ) : piE C S n * piE C S n = piE C S n := by
  have hb := bez C S n
  have ha := ann C S n
  unfold piE
  rw [← map_mul]
  have e : lp S.b * lp S.q * (lp S.b * lp S.q) = lp S.b * lp S.q -
      lp S.b * lp S.q * (lp S.a * (Polynomial.X - Polynomial.C S.chi) ^ S.m) +
      lp S.b * lp S.q * (lp S.a * (Polynomial.X - Polynomial.C S.chi) ^ S.m + lp S.b * lp S.q -
        1) := by ring
  rw [e, map_add, map_sub, map_mul (Polynomial.aeval _) _ (_ - 1), map_sub, hb, map_one, sub_self,
    mul_zero, add_zero]
  have e2 : lp S.b * lp S.q * (lp S.a * (Polynomial.X - Polynomial.C S.chi) ^ S.m) =
      lp S.b * lp S.a * ((Polynomial.X - Polynomial.C S.chi) ^ S.m * lp S.q) := by ring
  rw [e2, map_mul (Polynomial.aeval _) (lp S.b * lp S.a), ha, mul_zero, sub_zero]

theorem pi_T (n : ℕ) : Polynomial.aeval (toL (S.z n)) ((Polynomial.X - Polynomial.C S.chi) ^ S.m) *
    piE C S n = 0 := by
  unfold piE
  rw [← map_mul]
  have e : (Polynomial.X - Polynomial.C S.chi) ^ S.m * (lp S.b * lp S.q) =
    lp S.b * ((Polynomial.X - Polynomial.C S.chi) ^ S.m * lp S.q) := by ring
  rw [e, map_mul, ann, mul_zero]

theorem q_pi (n : ℕ) : Polynomial.aeval (toL (S.z n)) (lp S.q) =
    Polynomial.aeval (toL (S.z n)) (lp S.q) * piE C S n := by
  have hb := bez C S n
  have ha := ann C S n
  unfold piE
  rw [← map_mul]
  have e : lp S.q = lp S.a * ((Polynomial.X - Polynomial.C S.chi) ^ S.m * lp S.q) +
      lp S.q * (lp S.b * lp S.q) -
      lp S.q * (lp S.a * (Polynomial.X - Polynomial.C S.chi) ^ S.m + lp S.b * lp S.q - 1) := by
    ring
  conv_lhs => rw [e]
  rw [map_sub, map_add, map_mul (Polynomial.aeval _) (lp S.a), ha, mul_zero, zero_add,
    map_mul (Polynomial.aeval _) (lp S.q) (_ - 1), map_sub, hb, map_one, sub_self, mul_zero,
    sub_zero]

theorem pi_fn (n : ℕ) (x : (C.C n).carrier) :
    piE C S n x = (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x := by
  show _ = (linEvalPoly (S.z n) S.b).fn ((linEvalPoly (S.z n) S.q).fn x)
  rw [E_fn, E_fn]
  unfold piE
  rw [map_mul]; rfl

theorem E_d (n : ℕ) (l : List k) (x : (C.C (n + 1)).carrier) :
    (linEvalPoly (S.z n) l).fn ((C.d n).fn x) = (C.d n).fn ((linEvalPoly (S.z (n + 1)) l).fn x) := by
  induction l with
  | nil => show (C.C n).zero = (C.d n).fn (C.C (n + 1)).zero; rw [fn_zero]
  | cons c cs ih =>
    show c • (C.d n).fn x + (S.z n).fn ((linEvalPoly (S.z n) cs).fn ((C.d n).fn x)) =
      (C.d n).fn (c • x + (S.z (n + 1)).fn ((linEvalPoly (S.z (n + 1)) cs).fn x))
    rw [ih, S.comm_d, fn_add, fn_smul]

theorem pi_d (n : ℕ) (x : (C.C (n + 1)).carrier) :
    piE C S n ((C.d n).fn x) = (C.d n).fn (piE C S (n + 1) x) := by
  rw [pi_fn, pi_fn]
  show (linEvalPoly (S.z n) S.b).fn ((linEvalPoly (S.z n) S.q).fn ((C.d n).fn x)) =
    (C.d n).fn ((linEvalPoly (S.z (n + 1)) S.b).fn ((linEvalPoly (S.z (n + 1)) S.q).fn x))
  rw [E_d, E_d]

theorem E_aug (l : List k) (x : (C.C 0).carrier) :
    C.aug.fn ((linEvalPoly (S.z 0) l).fn x) = (lp l).eval S.chi • C.aug.fn x := by
  induction l with
  | nil =>
    show C.aug.fn (C.C 0).zero = _
    rw [fn_zero]; simp [lp]; rfl
  | cons c cs ih =>
    show C.aug.fn (c • x + (S.z 0).fn ((linEvalPoly (S.z 0) cs).fn x)) = _
    rw [fn_add, fn_smul]
    show _ + C.aug.fn ((S.z 0).fn _) = _
    rw [S.comm_aug, ih]
    simp only [lp, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul, Polynomial.eval_X]
    show c • C.aug.fn x + S.chi • _ = _
    rw [smul_smul, add_smul]

theorem pi_aug (x : (C.C 0).carrier) : C.aug.fn (piE C S 0 x) = C.aug.fn x := by
  have h := S.bezout 0 x
  obtain ⟨m', hm'⟩ : ∃ m', S.m = m' + 1 := ⟨S.m - 1, by have := S.hm; omega⟩
  have hT : C.aug.fn ((linPow (linSub (S.z 0) (linSmul S.chi (linId (C.C 0)))) S.m).fn x) = 0 := by
    rw [hm']
    show C.aug.fn ((S.z 0).fn _ + -(S.chi • _)) = 0
    rw [fn_add, fn_neg, fn_smul, S.comm_aug]
    show S.chi • _ + -(S.chi • _) = (0 : C.V.carrier)
    exact add_neg_cancel _
  rw [pi_fn]
  conv_rhs => rw [← h]
  show _ = C.aug.fn ((linEvalPoly (S.z 0) S.a).fn ((linPow _ S.m).fn x) +
    (linEvalPoly (S.z 0) S.b).fn ((linEvalPoly (S.z 0) S.q).fn x))
  rw [fn_add, E_aug, hT, smul_zero, zero_add]
  rfl

theorem pi_pi (n : ℕ) (x : (C.C n).carrier) : piE C S n (piE C S n x) = piE C S n x := by
  rw [← Module.End.mul_apply, pi_idem]

noncomputable def Bsub (n : ℕ) : Submodule k (C.C n).carrier := LinearMap.ker (piE C S n - 1)
noncomputable def Asub (n : ℕ) : Submodule k (C.C n).carrier := LinearMap.ker (piE C S n)

theorem memB (n : ℕ) (x : (C.C n).carrier) : x ∈ Bsub C S n ↔ piE C S n x = x := by
  simp [Bsub, LinearMap.mem_ker, sub_eq_zero]

theorem memA (n : ℕ) (x : (C.C n).carrier) : x ∈ Asub C S n ↔ piE C S n x = 0 := by
  simp [Asub, LinearMap.mem_ker]

noncomputable def Bcx : AugChainComplex k where
  C n := VS ↥(Bsub C S n)
  d n := { fn := fun (x : ↥(Bsub C S (n + 1))) =>
              (⟨(C.d n).fn x.1, by rw [memB, pi_d, (memB C S _ _).1 x.2]⟩ : ↥(Bsub C S n))
           map_add := fun a b => Subtype.ext ((C.d n).map_add a.1 b.1)
           map_smul := fun c a => Subtype.ext ((C.d n).map_smul c a.1) }
  d_sq n x := Subtype.ext (C.d_sq n (x : ↥(Bsub C S (n + 2))).1)
  V := C.V
  aug := { fn := fun (x : ↥(Bsub C S 0)) => C.aug.fn x.1
           map_add := fun a b => C.aug.map_add a.1 b.1
           map_smul := fun c a => C.aug.map_smul c a.1 }
  aug_d x := C.aug_d (x : ↥(Bsub C S 1)).1

noncomputable def Acx : AugChainComplex k where
  C n := VS ↥(Asub C S n)
  d n := { fn := fun (x : ↥(Asub C S (n + 1))) =>
              (⟨(C.d n).fn x.1, by rw [memA, pi_d, (memA C S _ _).1 x.2]; exact fn_zero (C.d n)⟩ :
                ↥(Asub C S n))
           map_add := fun a b => Subtype.ext ((C.d n).map_add a.1 b.1)
           map_smul := fun c a => Subtype.ext ((C.d n).map_smul c a.1) }
  d_sq n x := Subtype.ext (C.d_sq n (x : ↥(Asub C S (n + 2))).1)
  V := C.V
  aug := { fn := fun (x : ↥(Asub C S 0)) => C.aug.fn x.1
           map_add := fun a b => C.aug.map_add a.1 b.1
           map_smul := fun c a => C.aug.map_smul c a.1 }
  aug_d x := C.aug_d (x : ↥(Asub C S 1)).1

noncomputable def inclB : ChainMap (Bcx C S) C where
  f n := { fn := fun (x : ↥(Bsub C S n)) => x.1
           map_add := fun _ _ => rfl
           map_smul := fun _ _ => rfl }
  comm_d _ _ := rfl
  fV := linId C.V
  comm_aug _ := rfl

noncomputable def inclA : ChainMap (Acx C S) C where
  f n := { fn := fun (x : ↥(Asub C S n)) => x.1
           map_add := fun _ _ => rfl
           map_smul := fun _ _ => rfl }
  comm_d _ _ := rfl
  fV := linId C.V
  comm_aug _ := rfl

noncomputable def projB : ChainMap C (Bcx C S) where
  f n := { fn := fun x => (⟨piE C S n x, (memB C S _ _).2 (pi_pi C S n x)⟩ : ↥(Bsub C S n))
           map_add := fun a b => Subtype.ext ((piE C S n).map_add a b)
           map_smul := fun c a => Subtype.ext ((piE C S n).map_smul c a) }
  comm_d n x := Subtype.ext (pi_d C S n x)
  fV := linId C.V
  comm_aug x := (pi_aug C S x).symm

theorem projA_mem (n : ℕ) (x : (C.C n).carrier) : x - piE C S n x ∈ Asub C S n := by
  rw [memA, map_sub, pi_pi, sub_self]

noncomputable def projA : ChainMap C (Acx C S) where
  f n := { fn := fun x => (⟨x - piE C S n x, projA_mem C S n x⟩ : ↥(Asub C S n))
           map_add := fun a b => Subtype.ext (by
             show a + b - piE C S n (a + b) = (a - piE C S n a) + (b - piE C S n b)
             rw [map_add]; abel)
           map_smul := fun c a => Subtype.ext (by
             show c • a - piE C S n (c • a) = c • (a - piE C S n a)
             rw [map_smul, smul_sub]) }
  comm_d n x := Subtype.ext (by
    show (C.d n).fn x - piE C S n ((C.d n).fn x) = (C.d n).fn (x - piE C S (n + 1) x)
    rw [pi_d, fn_sub])
  fV := linZero C.V C.V
  comm_aug x := by
    show C.V.zero = C.aug.fn (x - piE C S 0 x)
    rw [fn_sub, pi_aug, sub_self]; rfl

theorem c_projB_inclB (n : ℕ) (x : ↥(Bsub C S n)) :
    ((projB C S).f n).fn (((inclB C S).f n).fn x) = x := Subtype.ext ((memB C S _ _).1 x.2)

theorem c_projA_inclA (n : ℕ) (x : ↥(Asub C S n)) :
    ((projA C S).f n).fn (((inclA C S).f n).fn x) = x := Subtype.ext (by
  show x.1 - piE C S n x.1 = x.1
  rw [(memA C S _ _).1 x.2, sub_zero])

theorem c_projA_inclB (n : ℕ) (x : ↥(Bsub C S n)) :
    ((projA C S).f n).fn (((inclB C S).f n).fn x) = (0 : ↥(Asub C S n)) := Subtype.ext (by
  show x.1 - piE C S n x.1 = 0
  rw [(memB C S _ _).1 x.2, sub_self])

theorem c_projB_inclA (n : ℕ) (x : ↥(Asub C S n)) :
    ((projB C S).f n).fn (((inclA C S).f n).fn x) = (0 : ↥(Bsub C S n)) := Subtype.ext (by
  show piE C S n x.1 = 0
  rw [(memA C S _ _).1 x.2])

theorem c_aug_A (x : (C.C 0).carrier) (hx : piE C S 0 x = 0) : C.aug.fn x = C.V.zero := by
  rw [← pi_aug, hx]; exact fn_zero C.aug

end p1

theorem part1 {k : Type} [Field k] (C : AugChainComplex k) (S : CentralSplittingData C) :
      ∃ (B A : AugChainComplex k)
        (inclB : ChainMap B C) (projB : ChainMap C B)
        (inclA : ChainMap A C) (projA : ChainMap C A),
        B.V = C.V ∧
        (∀ n x, (projB.f n).fn ((inclB.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclA.f n).fn x) = x) ∧
        (∀ n x, (projA.f n).fn ((inclB.f n).fn x) = (A.C n).zero) ∧
        (∀ n x, (projB.f n).fn ((inclA.f n).fn x) = (B.C n).zero) ∧
        (∀ n x, (C.C n).add ((inclB.f n).fn ((projB.f n).fn x))
          ((inclA.f n).fn ((projA.f n).fn x)) = x) ∧
        (∀ n x, (inclB.f n).fn ((projB.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        (∀ n x, (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn
          ((inclB.f n).fn x) = (C.C n).zero) ∧
        (∀ n x, (linEvalPoly (S.z n) S.q).fn ((inclA.f n).fn x) = (C.C n).zero) ∧
        (∀ x, C.aug.fn ((inclB.f 0).fn ((projB.f 0).fn x)) = C.aug.fn x) ∧
        (∀ x, C.aug.fn ((inclA.f 0).fn x) = C.V.zero) ∧
        (IsExactAug C → IsExactAug B ∧ IsAcyclic A) ∧
        (∀ (hA : ∀ n, LinMap (A.C n) (A.C (n + 1))),
          (∀ x, (A.d 0).fn ((hA 0).fn x) = x) →
          (∀ n x, (A.C (n + 1)).add ((A.d (n + 1)).fn ((hA (n + 1)).fn x))
            ((hA n).fn ((A.d n).fn x)) = x) →
          ∃ sdr : ChainSDR C B,
            (∀ n x, (sdr.incl.f n).fn x = (inclB.f n).fn x) ∧
            (∀ n x, (sdr.proj.f n).fn x = (projB.f n).fn x)) := by
  refine ⟨Bcx C S, Acx C S, inclB C S, projB C S, inclA C S, projA C S, rfl,
    c_projB_inclB C S, c_projA_inclA C S, c_projA_inclB C S, c_projB_inclA C S, ?_, ?_, ?_, ?_,
    fun x => pi_aug C S x, ?_, ?_, ?_⟩
  · intro n x
    show piE C S n x + (x - piE C S n x) = x
    abel
  · intro n x
    exact pi_fn C S n x
  · intro n x
    show (linPow (linSub (S.z n) (linSmul S.chi (linId (C.C n)))) S.m).fn x.1 = 0
    rw [T_fn, ← (memB C S _ _).1 x.2, ← Module.End.mul_apply, pi_T]; rfl
  · intro n x
    show (linEvalPoly (S.z n) S.q).fn x.1 = 0
    rw [E_fn, q_pi, Module.End.mul_apply, (memA C S _ _).1 x.2, map_zero]
  · intro x
    exact c_aug_A C S x.1 ((memA C S _ _).1 x.2)
  · rintro ⟨e1, e2, e3⟩
    refine ⟨⟨fun v => ?_, fun x hx => ?_, fun n x hx => ?_⟩, fun x => ?_, fun n x hx => ?_⟩
    · obtain ⟨y, hy⟩ := e1 v
      exact ⟨((projB C S).f 0).fn y, by
        show C.aug.fn (piE C S 0 y) = v
        rw [pi_aug, hy]⟩
    · obtain ⟨y, hy⟩ := e2 x.1 hx
      exact ⟨((projB C S).f 1).fn y, Subtype.ext (by
        show (C.d 0).fn (piE C S 1 y) = x.1
        rw [← pi_d, hy, (memB C S _ _).1 x.2])⟩
    · obtain ⟨y, hy⟩ := e3 n x.1 (congrArg Subtype.val hx)
      exact ⟨((projB C S).f (n + 2)).fn y, Subtype.ext (by
        show (C.d (n + 1)).fn (piE C S (n + 2) y) = x.1
        rw [← pi_d, hy, (memB C S _ _).1 x.2])⟩
    · obtain ⟨y, hy⟩ := e2 x.1 (c_aug_A C S x.1 ((memA C S _ _).1 x.2))
      exact ⟨((projA C S).f 1).fn y, Subtype.ext (by
        show (C.d 0).fn (y - piE C S 1 y) = x.1
        rw [fn_sub, ← pi_d, hy, (memA C S _ _).1 x.2, sub_zero])⟩
    · obtain ⟨y, hy⟩ := e3 n x.1 (congrArg Subtype.val hx)
      exact ⟨((projA C S).f (n + 2)).fn y, Subtype.ext (by
        show (C.d (n + 1)).fn (y - piE C S (n + 2) y) = x.1
        rw [fn_sub, ← pi_d, hy, (memA C S _ _).1 x.2, sub_zero])⟩
  · intro hA h0 hs
    refine ⟨{ incl := inclB C S, proj := projB C S,
              h := fun n => linComp ((inclA C S).f (n + 1)) (linComp (hA n) ((projA C S).f n)),
              proj_incl := c_projB_inclB C S,
              homotopy_zero := fun x => ?_,
              homotopy_succ := fun n x => ?_,
              h_incl := fun n x => ?_,
              proj_h := fun n x => ?_ }, fun _ _ => rfl, fun _ _ => rfl⟩
    · have e := congrArg Subtype.val (h0 (((projA C S).f 0).fn x))
      exact e.symm
    · have e := congrArg Subtype.val (hs n (((projA C S).f (n + 1)).fn x))
      show _ = (C.d (n + 1)).fn ((hA (n + 1)).fn (((projA C S).f (n + 1)).fn x)).1 +
        ((hA n).fn (((projA C S).f n).fn ((C.d n).fn x))).1
      rw [(projA C S).comm_d]
      exact e.symm
    · have e : (hA n).fn (((projA C S).f n).fn (((inclB C S).f n).fn x)) =
          ((Acx C S).C (n + 1)).zero := by
        exact (congrArg (hA n).fn (c_projA_inclB C S n x)).trans (fn_zero (hA n))
      exact congrArg Subtype.val e
    · exact c_projB_inclA C S (n + 1) _

section p4
open Polynomial
variable {k : Type} [Field k]

def bk (x y : k × k × k) : k × k × k :=
  (2 * (x.2.1 * y.1 - x.1 * y.2.1), x.1 * y.2.2 - x.2.2 * y.1, 2 * (x.2.2 * y.2.1 - x.2.1 * y.2.2))

theorem bk_add_left (a b c : k × k × k) : bk (a + b) c = bk a c + bk b c := by
  simp only [bk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
theorem bk_add_right (a b c : k × k × k) : bk a (b + c) = bk a b + bk a c := by
  simp only [bk, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk, Prod.mk.injEq]; refine ⟨?_, ?_, ?_⟩ <;> ring
theorem bk_smul_left (c : k) (a b : k × k × k) : bk (c • a) b = c • bk a b := by
  simp only [bk, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
theorem bk_smul_right (c : k) (a b : k × k × k) : bk a (c • b) = c • bk a b := by
  simp only [bk, Prod.smul_fst, Prod.smul_snd, Prod.smul_mk, smul_eq_mul, Prod.mk.injEq]
  refine ⟨?_, ?_, ?_⟩ <;> ring
theorem bk_self (a : k × k × k) : bk a a = 0 := by
  simp only [bk, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> ring
theorem bk_jacobi (a b c : k × k × k) : bk a (bk b c) + bk b (bk c a) + bk c (bk a b) = 0 := by
  simp only [bk, Prod.mk_add_mk, Prod.mk_eq_zero]; refine ⟨?_, ?_, ?_⟩ <;> ring

def sl2 : LieAlg k where
  space := VS (k × k × k)
  bracket := bk
  bracket_add_left := bk_add_left
  bracket_add_right := bk_add_right
  bracket_smul_left := bk_smul_left
  bracket_smul_right := bk_smul_right
  bracket_self := bk_self
  jacobi := bk_jacobi

section mk
variable {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M)

def actF (x : k × k × k) (v : M) : M := x.1 • E v + x.2.1 • H v + x.2.2 • F v

theorem actF_add_left (x y : k × k × k) (v : M) :
    actF E H F (x + y) v = actF E H F x v + actF E H F y v := by
  simp only [actF, Prod.fst_add, Prod.snd_add, add_smul]; abel

theorem actF_add_right (x : k × k × k) (u v : M) :
    actF E H F x (u + v) = actF E H F x u + actF E H F x v := by
  simp only [actF, map_add, smul_add]; abel

theorem actF_smul_left (c : k) (x : k × k × k) (v : M) :
    actF E H F (c • x) v = c • actF E H F x v := by
  simp only [actF, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, mul_smul, smul_add]

theorem actF_smul_right (c : k) (x : k × k × k) (v : M) :
    actF E H F x (c • v) = c • actF E H F x v := by
  simp only [actF, map_smul, smul_add, smul_comm c]

theorem actF_bracket
    (hHE : ∀ v, H (E v) - E (H v) = (2 : k) • E v)
    (hHF : ∀ v, H (F v) - F (H v) = -((2 : k) • F v))
    (hEF : ∀ v, E (F v) - F (E v) = H v) (x y : k × k × k) (v : M) :
    actF E H F (bk x y) v = actF E H F x (actF E H F y v) + -actF E H F y (actF E H F x v) := by
  simp only [actF, bk, map_add, map_smul]
  linear_combination (norm := module) -((x.2.1 * y.1 - x.1 * y.2.1) • hHE v +
      (x.1 * y.2.2 - x.2.2 * y.1) • hEF v + (x.2.1 * y.2.2 - x.2.2 * y.2.1) • hHF v)

def mkMod
    (hHE : ∀ v, H (E v) - E (H v) = (2 : k) • E v)
    (hHF : ∀ v, H (F v) - F (H v) = -((2 : k) • F v))
    (hEF : ∀ v, E (F v) - F (E v) = H v) : LieMod (sl2 (k := k)) where
  space := VS M
  act := actF (M := M) E H F
  act_add_left := actF_add_left (M := M) E H F
  act_add_right := actF_add_right (M := M) E H F
  act_smul_left := actF_smul_left (M := M) E H F
  act_smul_right := actF_smul_right (M := M) E H F
  act_bracket := actF_bracket (M := M) E H F hHE hHF hEF

end mk

noncomputable def vE (lam : k) : k[X] →ₗ[k] k[X] where
  toFun p := C lam * derivative p - X * derivative (derivative p)
  map_add' p q := by simp only [map_add]; ring
  map_smul' c p := by
    simp only [smul_eq_C_mul, derivative_mul, derivative_C, zero_mul, zero_add, RingHom.id_apply]
    ring

noncomputable def vH (lam : k) : k[X] →ₗ[k] k[X] where
  toFun p := C lam * p - C 2 * (X * derivative p)
  map_add' p q := by simp only [map_add]; ring
  map_smul' c p := by
    simp only [smul_eq_C_mul, derivative_mul, derivative_C, zero_mul, zero_add, RingHom.id_apply]
    ring

noncomputable def vF : k[X] →ₗ[k] k[X] where
  toFun p := X * p
  map_add' p q := by ring
  map_smul' c p := by simp only [smul_eq_C_mul, RingHom.id_apply]; ring

theorem vHE (lam : k) (p : k[X]) : vH lam (vE lam p) - vE lam (vH lam p) = (2 : k) • vE lam p := by
  simp only [vE, vH, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul, derivative_mul, derivative_C,
    derivative_X, derivative_sub, derivative_add, zero_mul, zero_add, one_mul, mul_one]
  ring

theorem vHF (lam : k) (p : k[X]) : vH lam (vF p) - vF (vH lam p) = -((2 : k) • vF p) := by
  simp only [vF, vH, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul, derivative_mul, derivative_C,
    derivative_X, derivative_sub, derivative_add, zero_mul, zero_add, one_mul, mul_one]
  ring

theorem vEF (lam : k) (p : k[X]) : vE lam (vF p) - vF (vE lam p) = vH lam p := by
  simp only [vF, vE, vH, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul, derivative_mul,
    derivative_C, derivative_X, derivative_sub, zero_mul, zero_add, one_mul, mul_one,
    derivative_add, map_ofNat]
  ring

noncomputable def verma (lam : k) : LieMod (sl2 (k := k)) :=
  mkMod (vE lam) (vH lam) vF (vHE lam) (vHF lam) (vEF lam)

noncomputable def wE : k × k →ₗ[k] k × k := LinearMap.prod (LinearMap.snd k k k) 0
noncomputable def wH : k × k →ₗ[k] k × k := LinearMap.prod (LinearMap.fst k k k) (-LinearMap.snd k k k)
noncomputable def wF : k × k →ₗ[k] k × k := LinearMap.prod 0 (LinearMap.fst k k k)

theorem wHE (v : k × k) : wH (wE v) - wE (wH v) = (2 : k) • wE v := by
  simp [wE, wH, Prod.ext_iff]; ring
theorem wHF (v : k × k) : wH (wF v) - wF (wH v) = -((2 : k) • wF v) := by
  simp [wF, wH, Prod.ext_iff]; ring
theorem wEF (v : k × k) : wE (wF v) - wF (wE v) = wH v := by
  simp [wE, wF, wH, Prod.ext_iff]

noncomputable def V1mod : LieMod (sl2 (k := k)) := mkMod wE wH wF wHE wHF wEF

noncomputable def ZS : VecSpace k := VS (k := k) PUnit

noncomputable def BBC : ℕ → VecSpace k
  | 0 => VS (k := k) k[X]
  | 1 => VS (k := k) k[X]
  | _ + 2 => ZS

noncomputable def mulX2 : LinMap (VS (k := k) k[X]) (VS (k := k) k[X]) where
  fn := fun (p : k[X]) => X ^ 2 * p
  map_add := fun (a b : k[X]) => mul_add _ a b
  map_smul := fun c (a : k[X]) => mul_smul_comm c ((X : k[X]) ^ 2) a

noncomputable def BBd : ∀ n, LinMap (BBC (k := k) (n + 1)) (BBC n)
  | 0 => mulX2
  | _ + 1 => linZero _ _

noncomputable def augV1 : LinMap (VS (k := k) k[X]) (VS (k := k) (k × k)) where
  fn := fun (p : k[X]) => (p.coeff 0, p.coeff 1)
  map_add := fun (a b : k[X]) => by
    show ((a + b).coeff 0, (a + b).coeff 1) = (a.coeff 0, a.coeff 1) + (b.coeff 0, b.coeff 1)
    simp
  map_smul := fun c (a : k[X]) => by
    show ((c • a).coeff 0, (c • a).coeff 1) = c • (a.coeff 0, a.coeff 1)
    simp

noncomputable def BB : AugChainComplex k where
  C := BBC
  d := BBd
  d_sq n _ := fn_zero (BBd n)
  V := VS (k := k) (k × k)
  aug := augV1
  aug_d := fun (x : k[X]) => by
    show (((X : k[X]) ^ 2 * x).coeff 0, ((X : k[X]) ^ 2 * x).coeff 1) = ((0 : k), (0 : k))
    simp [coeff_X_pow_mul']

noncomputable def AAd : ∀ n, LinMap (BBC (k := k) (n + 1)) (BBC n)
  | 0 => linId _
  | _ + 1 => linZero _ _

noncomputable def AA : AugChainComplex k where
  C := BBC
  d := AAd
  d_sq n _ := fn_zero (AAd n)
  V := ZS
  aug := linZero _ _
  aug_d _ := rfl

theorem E1 (V : VecSpace k) (c : k) (y : V.carrier) :
    (linEvalPoly (linSmul c (linId V)) [1]).fn y = y := by
  show V.add (V.smul 1 y) (V.smul c V.zero) = y
  rw [v_smul_zero, V.add_zero, V.one_smul]

noncomputable def S4 : CentralSplittingData (BB (k := k)) where
  z n := linSmul (1 + 1 + 1) (linId _)
  comm_d n x := ((BB.d n).map_smul _ x).symm
  chi := 1 + 1 + 1
  comm_aug x := BB.aug.map_smul _ x
  m := 1
  hm := le_rfl
  q := [1]
  a := []
  b := [1]
  annihil n x := by
    show (BB.C n).add ((BB.C n).smul (1 + 1 + 1) _) ((BB.C n).neg ((BB.C n).smul (1 + 1 + 1) _)) = _
    rw [(BB.C n).add_comm]; exact (BB.C n).neg_add_cancel _
  bezout n x := by
    show (BB.C n).add (BB.C n).zero _ = x
    rw [(BB.C n).zero_add]
    show (linEvalPoly (linSmul (1 + 1 + 1) (linId _)) [1]).fn
      ((linEvalPoly (linSmul (1 + 1 + 1) (linId _)) [1]).fn x) = x
    rw [E1, E1]

noncomputable def idCM : ChainMap (BB (k := k)) BB where
  f n := linId _
  comm_d _ _ := rfl
  fV := linId _
  comm_aug _ := rfl

noncomputable def sdr4 : ChainSDR (BB (k := k)) BB where
  incl := idCM
  proj := idCM
  h n := linZero _ _
  proj_incl _ _ := rfl
  homotopy_zero x := by
    show (BB.C 0).add x ((BB.C 0).neg x) = (BB.d 0).fn (BB.C 1).zero
    rw [fn_zero, (BB.C 0).add_comm]; exact (BB.C 0).neg_add_cancel _
  homotopy_succ n x := by
    show (BB.C (n + 1)).add x ((BB.C (n + 1)).neg x) =
      (BB.C (n + 1)).add ((BB.d (n + 1)).fn (BB.C (n + 2)).zero) (BB.C (n + 1)).zero
    rw [fn_zero, (BB.C (n + 1)).add_zero, (BB.C (n + 1)).add_comm]
    exact (BB.C (n + 1)).neg_add_cancel _
  h_incl _ _ := rfl
  proj_h _ _ := rfl

theorem BB_exact : IsExactAug (BB (k := k)) := by
  refine ⟨fun (v : k × k) => ?_, fun (x : k[X]) hx => ?_, fun n => ?_⟩
  · refine ⟨(C v.1 + C v.2 * X : k[X]), ?_⟩
    show ((C v.1 + C v.2 * X : k[X]).coeff 0, (C v.1 + C v.2 * X : k[X]).coeff 1) = v
    ext <;> simp [coeff_C, coeff_X]
  · have h : (X : k[X]) ^ 2 ∣ x := by
      rw [X_pow_dvd_iff]
      intro d hd
      have h' : (x.coeff 0, x.coeff 1) = ((0 : k), (0 : k)) := hx
      simp only [Prod.mk.injEq] at h'
      interval_cases d
      · exact h'.1
      · exact h'.2
    obtain ⟨y, hy⟩ := h
    exact ⟨y, hy.symm⟩
  · rcases n with _ | n
    · intro x hx
      change k[X] at x
      have h' : (X : k[X]) ^ 2 * x = 0 := hx
      have hx0 : x = 0 := by
        rcases mul_eq_zero.mp h' with h1 | h1
        · exact absurd h1 (pow_ne_zero 2 X_ne_zero)
        · exact h1
      exact ⟨PUnit.unit, hx0.symm⟩
    · intro x _
      exact ⟨PUnit.unit, rfl⟩

theorem AA_acyc : IsAcyclic (AA (k := k)) := by
  refine ⟨fun x => ⟨x, rfl⟩, fun n => ?_⟩
  rcases n with _ | n
  · intro x hx
    exact ⟨PUnit.unit, hx.symm⟩
  · intro x _
    exact ⟨PUnit.unit, rfl⟩

theorem actF_h {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (v : M) :
    actF E H F ((0, 1, 0) : k × k × k) v = H v := by simp [actF]
theorem actF_e {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (v : M) :
    actF E H F ((1, 0, 0) : k × k × k) v = E v := by simp [actF]
theorem actF_f {M : Type} [AddCommGroup M] [Module k M] (E H F : M →ₗ[k] M) (v : M) :
    actF E H F ((0, 0, 1) : k × k × k) v = F v := by simp [actF]

theorem casimir (lam c : k) (hc : lam * lam + 2 * lam = c) (p : k[X]) :
    vH lam (vH lam p) + (1 + 1 : k) • vH lam p + ((1 + 1) * (1 + 1) : k) • vF (vE lam p) =
      c • p := by
  simp only [vF, vE, vH, LinearMap.coe_mk, AddHom.coe_mk, smul_eq_C_mul, derivative_mul,
    derivative_C, derivative_X, derivative_sub, zero_mul, zero_add, one_mul, mul_one,
    derivative_add]
  rw [← hc]
  simp only [map_add, map_mul, map_ofNat, map_one]
  ring

theorem part4 (_h2 : (1 + 1 : k) ≠ 0) :
      ∃ (sl2 : LieAlg k) (V1 : LieMod sl2)
        (M1 Mm1 Mm3 : LieMod sl2)
        (D B A : AugChainComplex k) (S : CentralSplittingData D) (sdr : ChainSDR D B),
        D.V = V1.space ∧ B.V = V1.space ∧
        B.C 0 = M1.space ∧ B.C 1 = Mm3.space ∧
        A.C 0 = Mm1.space ∧ A.C 1 = Mm1.space ∧
        S.chi = 1 + 1 + 1 ∧
        IsExactAug D ∧ IsExactAug B ∧ IsAcyclic A ∧
        (∃ a0 : (A.C 0).carrier, a0 ≠ (A.C 0).zero) ∧
        (∃ b0 : (B.C 0).carrier, B.aug.fn b0 ≠ B.V.zero) ∧
        (∃ b1 : (B.C 1).carrier, (B.d 0).fn b1 ≠ (B.C 0).zero) ∧
        (∀ n x, (sdr.incl.f n).fn ((sdr.proj.f n).fn x) =
          (linComp (linEvalPoly (S.z n) S.b) (linEvalPoly (S.z n) S.q)).fn x) ∧
        (∃ e h f : sl2.space.carrier,
          sl2.bracket h e = sl2.space.smul (1 + 1) e ∧
          sl2.bracket h f = sl2.space.neg (sl2.space.smul (1 + 1) f) ∧
          sl2.bracket e f = h ∧
          (∀ v : M1.space.carrier,
            M1.space.add (M1.space.add (M1.act h (M1.act h v))
              (M1.space.smul (1 + 1) (M1.act h v)))
              (M1.space.smul ((1 + 1) * (1 + 1)) (M1.act f (M1.act e v))) =
              M1.space.smul (1 + 1 + 1) v) ∧
          (∀ v : Mm1.space.carrier,
            Mm1.space.add (Mm1.space.add (Mm1.act h (Mm1.act h v))
              (Mm1.space.smul (1 + 1) (Mm1.act h v)))
              (Mm1.space.smul ((1 + 1) * (1 + 1)) (Mm1.act f (Mm1.act e v))) =
              Mm1.space.neg v) ∧
          (∀ v : Mm3.space.carrier,
            Mm3.space.add (Mm3.space.add (Mm3.act h (Mm3.act h v))
              (Mm3.space.smul (1 + 1) (Mm3.act h v)))
              (Mm3.space.smul ((1 + 1) * (1 + 1)) (Mm3.act f (Mm3.act e v))) =
              Mm3.space.smul (1 + 1 + 1) v)) := by
  refine ⟨sl2, V1mod, verma 1, verma (-1), verma (-3), BB, BB, AA, S4, sdr4, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, BB_exact, BB_exact, AA_acyc, ⟨(1 : k[X]), (one_ne_zero : (1 : k[X]) ≠ 0)⟩,
    ⟨(1 : k[X]), ?_⟩, ⟨(1 : k[X]), ?_⟩, ?_, ⟨(1, 0, 0), (0, 1, 0), (0, 0, 1), ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · show (((1 : k[X]).coeff 0, (1 : k[X]).coeff 1) : k × k) ≠ ((0 : k), (0 : k))
    simp
  · show (X : k[X]) ^ 2 * (1 : k[X]) ≠ 0
    simp
  · intro n x
    show x = (linEvalPoly (linSmul (1 + 1 + 1) (linId _)) [1]).fn
      ((linEvalPoly (linSmul (1 + 1 + 1) (linId _)) [1]).fn x)
    rw [E1, E1]
  · show bk ((0, 1, 0) : k × k × k) (1, 0, 0) = (1 + 1 : k) • ((1, 0, 0) : k × k × k)
    simp [bk]; norm_num
  · show bk ((0, 1, 0) : k × k × k) (0, 0, 1) = -((1 + 1 : k) • ((0, 0, 1) : k × k × k))
    simp [bk]; norm_num
  · show bk ((1, 0, 0) : k × k × k) (0, 0, 1) = (0, 1, 0)
    simp [bk]
  · intro v
    change k[X] at v
    show actF (vE 1) (vH 1) vF ((0, 1, 0) : k × k × k) (actF (vE 1) (vH 1) vF (0, 1, 0) (v : k[X])) +
      (1 + 1 : k) • actF (vE 1) (vH 1) vF (0, 1, 0) v +
      ((1 + 1) * (1 + 1) : k) • actF (vE 1) (vH 1) vF (0, 0, 1) (actF (vE 1) (vH 1) vF (1, 0, 0) v) =
      (1 + 1 + 1 : k) • v
    simp only [actF_h, actF_e, actF_f]
    exact casimir 1 (1 + 1 + 1) (by ring) v
  · intro v
    change k[X] at v
    show actF (vE (-1)) (vH (-1)) vF ((0, 1, 0) : k × k × k)
        (actF (vE (-1)) (vH (-1)) vF (0, 1, 0) (v : k[X])) +
      (1 + 1 : k) • actF (vE (-1)) (vH (-1)) vF (0, 1, 0) v +
      ((1 + 1) * (1 + 1) : k) • actF (vE (-1)) (vH (-1)) vF (0, 0, 1)
        (actF (vE (-1)) (vH (-1)) vF (1, 0, 0) v) = -v
    simp only [actF_h, actF_e, actF_f]
    rw [casimir (-1) (-1) (by ring) v, neg_one_smul]
  · intro v
    change k[X] at v
    show actF (vE (-3)) (vH (-3)) vF ((0, 1, 0) : k × k × k)
        (actF (vE (-3)) (vH (-3)) vF (0, 1, 0) (v : k[X])) +
      (1 + 1 : k) • actF (vE (-3)) (vH (-3)) vF (0, 1, 0) v +
      ((1 + 1) * (1 + 1) : k) • actF (vE (-3)) (vH (-3)) vF (0, 0, 1)
        (actF (vE (-3)) (vH (-3)) vF (1, 0, 0) v) = (1 + 1 + 1 : k) • v
    simp only [actF_h, actF_e, actF_f]
    exact casimir (-3) (1 + 1 + 1) (by ring) v

end p4

end OMA.X224W4E

open OMA.X224W4E in
theorem OMA.solution : type_of% @OMA.S_mo_487159.main :=
  ⟨fun C S => part1 C S, fun g M x y m => part2 g M x y m, fun P Q L => part3 P Q L,
   fun h2 => part4 h2⟩

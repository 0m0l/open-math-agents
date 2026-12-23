import OMAStatements.S_mo_324155
import Mathlib

-- Problem: mo-324155
-- Upstream: https://mathoverflow.net/questions/324155
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open OMA.S_mo_324155
namespace OMA.Aux_mo_324155

abbrev P := Equiv.Perm ℕ

def act (p : P) (b : Bool) : ℕ → ℕ
  | 0 => if b then 1 else 0
  | 1 => if b then 0 else 1
  | n+2 => p n + 2

lemma undo (p q : P) (h : ∀ n, p (q n) = n) (b : Bool) :
    Function.LeftInverse (act p b) (act q b) := by
  rintro (_|_|n)
  · cases b <;> rfl
  · cases b <;> rfl
  · simp [act, h]

def liftP (p : P) (b : Bool) : P :=
  ⟨act p b, act p⁻¹ b, undo p⁻¹ p p.left_inv b, undo p p⁻¹ p.right_inv b⟩

lemma liftMul (p q : P) (a b : Bool) :
    liftP (p*q) (xor a b) = liftP p a * liftP q b := by
  apply Equiv.Perm.ext
  rintro (_|_|n)
  · cases a <;> cases b <;> rfl
  · cases a <;> cases b <;> rfl
  · rfl

lemma liftOne : liftP 1 false = 1 := by
  apply Equiv.Perm.ext
  rintro (_|_|n) <;> rfl

def turn : ℕ → ℕ
  | 0 => 2
  | 1 => 3
  | 2 => 0
  | 3 => 1
  | n+4 => n+4

lemma twice : Function.Involutive turn := by
  rintro (_|_|_|_|n) <;> rfl

def R : P := ⟨turn, turn, twice, twice⟩

lemma conjugate (p : P) (b : Bool) :
    R * (liftP (liftP p b) false * R⁻¹) = liftP (liftP p false) b := by
  apply Equiv.Perm.ext
  rintro (_|_|_|_|n) <;> cases b <;> rfl

def perms : Grp :=
  ⟨P, (· * ·), 1, Inv.inv, mul_assoc, one_mul, mul_one, inv_mul_cancel, mul_inv_cancel⟩

def system : OrthSystem where
  O _ := grpProd perms Z2
  det _ := ⟨Prod.snd, fun _ _ => rfl, rfl, fun _ => rfl⟩
  stab _ := {
    toFun := fun x => (liftP x.1 false, x.2)
    map_mul := fun x y => Prod.ext (liftMul x.1 y.1 false false) rfl
    map_one := Prod.ext liftOne rfl
    map_inv := fun _ => rfl }
  det_stab _ _ := rfl
  blockDiag _ x b := (liftP x.1 b, xor x.2 b)
  blockDiag_false _ x := Prod.ext rfl (Z2.mul_one x.2)
  blockDiag_mul _ x y a b := by
    refine Prod.ext (liftMul x.1 y.1 a b) ?_
    change xor (xor x.2 y.2) (xor a b) = xor (xor x.2 a) (xor y.2 b)
    cases x.2 <;> cases y.2 <;> cases a <;> cases b <;> rfl
  blockDiag_one _ := Prod.ext liftOne rfl
  blockDiag_inv _ _ _ := rfl
  blockDiag_det _ _ _ := rfl
  blockDiag_inj _ x y a b h := by
    have e : liftP x.1 a = liftP y.1 b := congrArg Prod.fst h
    have ab : a = b := by
      have u := DFunLike.congr_fun e 0
      cases a <;> cases b <;> first | rfl | contradiction
    subst b
    refine ⟨Prod.ext (Equiv.Perm.ext fun n => ?_) ?_, rfl⟩
    · exact Nat.succ.inj (Nat.succ.inj (DFunLike.congr_fun e (n+2)))
    · have u : xor x.2 a = xor y.2 a := congrArg Prod.snd h
      revert u
      cases x.2 <;> cases y.2 <;> cases a <;> intro u <;> first | rfl | contradiction
  rot _ := (R, false)
  det_rot _ := rfl
  rot_conj_blockDiag _ x b := by
    refine Prod.ext (conjugate x.1 b) ?_
    exact (Z2.one_mul _).trans (Z2.mul_one _)

lemma restore (G : Grp) (x y : G.Carrier) :
    G.mul (G.mul x (G.inv y)) y = x := by
  rw [G.mul_assoc, G.inv_mul, G.mul_one]

lemma five : ∀ {A₁ A₂ A₃ A₄ A₅ B₁ B₂ B₃ B₄ B₅ : Grp}
        (a₁ : GrpHom A₁ A₂) (a₂ : GrpHom A₂ A₃) (a₃ : GrpHom A₃ A₄) (a₄ : GrpHom A₄ A₅)
        (b₁ : GrpHom B₁ B₂) (b₂ : GrpHom B₂ B₃) (b₃ : GrpHom B₃ B₄) (b₄ : GrpHom B₄ B₅)
        (g₁ : GrpHom A₁ B₁) (g₂ : GrpHom A₂ B₂) (g₃ : GrpHom A₃ B₃)
        (g₄ : GrpHom A₄ B₄) (g₅ : GrpHom A₅ B₅),
        IsExactAt a₁ a₂ → IsExactAt a₂ a₃ → IsExactAt a₃ a₄ →
        IsExactAt b₁ b₂ → IsExactAt b₂ b₃ → IsExactAt b₃ b₄ →
        (∀ x, g₂.toFun (a₁.toFun x) = b₁.toFun (g₁.toFun x)) →
        (∀ x, g₃.toFun (a₂.toFun x) = b₂.toFun (g₂.toFun x)) →
        (∀ x, g₄.toFun (a₃.toFun x) = b₃.toFun (g₃.toFun x)) →
        (∀ x, g₅.toFun (a₄.toFun x) = b₄.toFun (g₄.toFun x)) →
        IsSurjective g₁ → IsGrpIso g₂ → IsGrpIso g₄ → IsInjective g₅ →
        IsGrpIso g₃ := by
  intro A B C D E F G H I J a b c d e f g h u v w s t
    ab bc cd ef fg gh uv vw ws st hu hv hs ht
  constructor
  · have ker : ∀ x, w.toFun x = H.one → x = C.one := by
      intro x hx
      have cx : c.toFun x = D.one := by
        apply hs.1
        rw [ws, hx, g.map_one, s.map_one]
      obtain ⟨y, rfl⟩ := (bc x).mp cx
      rw [vw] at hx
      obtain ⟨z, hz⟩ := (ef _).mp hx
      obtain ⟨r, rfl⟩ := hu z
      have hy := hv.1 _ _ ((uv r).trans hz)
      exact (ab y).mpr ⟨r, hy⟩
    intro x y he
    have q := ker (C.mul x (C.inv y)) (by rw [w.map_mul, w.map_inv, he, H.mul_inv])
    exact (restore C x y).symm.trans (by rw [q, C.one_mul])
  · intro y
    obtain ⟨z, hz⟩ := hs.2 (g.toFun y)
    have dz : d.toFun z = E.one := by
      apply ht
      rw [st, hz, (gh _).mpr ⟨y, rfl⟩, t.map_one]
    obtain ⟨x, rfl⟩ := (cd z).mp dz
    rw [ws] at hz
    have eq : g.toFun (H.mul y (H.inv (w.toFun x))) = I.one := by
      rw [g.map_mul, g.map_inv, hz, I.mul_inv]
    obtain ⟨r, hr⟩ := (fg _).mp eq
    obtain ⟨l, rfl⟩ := hv.2 r
    exact ⟨C.mul (b.toFun l) x, by rw [w.map_mul, vw, hr, restore]⟩

def ident (G : Grp) : GrpHom G G := ⟨id, fun _ _ => rfl, rfl, fun _ => rfl⟩
lemma iso (G : Grp) : IsGrpIso (ident G) := ⟨fun _ _ h => h, fun x => ⟨x,rfl⟩⟩
def zero (G : Grp) : GrpHom G Z2 := ⟨fun _ => false, fun _ _ => rfl, rfl, fun _ => rfl⟩
lemma terminal {A B : Grp} (f : GrpHom A B) (hf : IsSurjective f) :
    IsExactAt f (zero B) := fun x => ⟨fun _ => hf x, fun _ => rfl⟩

lemma weak (S : OrthSystem) (C : ClassifyingSpaceSystem S) : IsWeakEquiv C C.BPhi := by
  intro k
  cases k with
  | zero =>
    exact five _ _ _ _ _ _ _ _ (ident _) _ _ (ident _) (ident Z2)
      (C.exact_prod_1 0) (C.exact_prod_2 0) (terminal _ C.surj_proj_prod_0)
      (C.exact_BE_1 0) (C.exact_BE_2 0) (terminal _ C.surj_proj_BE_0)
      (C.comm_conn 0) (C.comm_incl 0) (fun x => (C.comm_proj 0 x).symm)
      (fun _ => rfl) (iso _).2 (C.shift_BSO_iso 0) (iso _) (iso _).1
  | succ k =>
    exact five _ _ _ _ _ _ _ _ (ident _) _ _ (ident _) _
      (C.exact_prod_1 _) (C.exact_prod_2 _) (C.exact_prod_3 k)
      (C.exact_BE_1 _) (C.exact_BE_2 _) (C.exact_BE_3 k)
      (C.comm_conn _) (C.comm_incl _) (fun x => (C.comm_proj _ x).symm)
      (C.comm_conn k) (iso _).2 (C.shift_BSO_iso _) (iso _) (C.shift_BSO_iso k).1

def back (D : SeqGrpSys) : SeqColim (shiftSeqSys D) → SeqColim D :=
  Quot.lift (fun p => Quot.mk (SeqColimStep D) ⟨p.1+1, p.2⟩)
    (by
      intro _ _ h
      cases h with
      | step d x => exact Quot.sound (SeqColimStep.step (D := D) (d+1) x))

lemma firstSeq (S : OrthSystem) (d : Nat) :
    IsShortExact (inclZ2_FH S d) (projO_FH S d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    have e : inclZ2Z4.toFun a = inclZ2Z4.toFun b :=
      congrArg (projZ4_FH S d).toFun h
    cases a <;> cases b <;> first | rfl | contradiction
  · intro x
    cases h : (S.det d).toFun x
    · exact ⟨⟨(x, Z4Elem.e0), h⟩, rfl⟩
    · exact ⟨⟨(x, Z4Elem.e1), h⟩, rfl⟩
  · rintro ⟨⟨x,j⟩,h⟩
    constructor
    · intro e
      change x = (S.O d).one at e
      subst x
      change (S.det d).toFun (S.O d).one = sqZ4.toFun j at h
      rw [(S.det d).map_one] at h
      cases j
      · exact ⟨false,rfl⟩
      · contradiction
      · exact ⟨true,rfl⟩
      · contradiction
    · rintro ⟨a,ha⟩
      exact congrArg (projO_FH S d).toFun ha.symm

lemma secondSeq (S : OrthSystem) (d : Nat) (hd : d ≥ 1) :
    IsShortExact (inclSO_FH S d) (projZ4_FH S d) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b h
    exact Subtype.ext (congrArg (projO_FH S d).toFun h)
  · cases d with
    | zero => omega
    | succ n =>
      intro j
      exact ⟨(phiFH S n).toFun ((SO S n).one,j), rfl⟩
  · rintro ⟨⟨x,j⟩,h⟩
    constructor
    · intro e
      change j = Z4.one at e
      subst j
      exact ⟨⟨x,h⟩, rfl⟩
    · rintro ⟨a,ha⟩
      exact congrArg (projZ4_FH S d).toFun ha.symm

end OMA.Aux_mo_324155
open OMA.Aux_mo_324155

theorem OMA.solution : type_of% @OMA.S_mo_324155.main := by
  refine ⟨?_, ⟨system⟩, ⟨?_, five, weak⟩, ?_, ?_, ?_⟩
  · intro S d
    refine ⟨firstSeq S d, secondSeq S d, ?_, fun _ _ => rfl, ?_⟩
    · rintro ⟨x,i⟩ ⟨y,j⟩ h
      have e := congrArg (projO_FH S (d+1)).toFun h
      have q := S.blockDiag_inj d x.1 y.1 (sqZ4.toFun i) (sqZ4.toFun j) e
      exact Prod.ext (Subtype.ext q.1) (congrArg (projZ4_FH S (d+1)).toFun h)
    · intro a j
      exact Subtype.ext (Prod.ext (S.rot_conj_blockDiag d a.1 (sqZ4.toFun j))
        ((Z4.one_mul _).trans (Z4.mul_one j)))
  · intro D
    have l : ∀ x, back D (seqColimShift D x) = x := by
      intro x
      induction x using Quot.inductionOn with
      | _ p => exact (Quot.sound (SeqColimStep.step (D := D) p.1 p.2)).symm
    constructor
    · intro x y h
      exact (l x).symm.trans ((congrArg (back D) h).trans (l y))
    · intro y
      refine ⟨back D y, ?_⟩
      induction y using Quot.inductionOn with
      | _ p => exact (Quot.sound (SeqColimStep.step (D := shiftSeqSys D) p.1 p.2)).symm
  · intro S C T
    have i := T.thom_weakEquiv T.inv_BSO T.V_SO T.inv_BSO_weakEquiv
    rw [T.pullback_inv_BSO] at i
    have p := T.thom_weakEquiv C.BPhi (T.negBundle T.V_E) (weak S C)
    rw [T.pullback_BPhi_negV] at p
    have a := T.equiv_trans (T.equiv_symm p) (T.thom_extSum _ _)
    have b := T.equiv_trans a (T.smash_congr i (T.equiv_refl _))
    exact ⟨i, a, b, T.equiv_trans b
      (T.smash_congr (T.equiv_refl _) (T.thom_addTriv1 _))⟩
  · refine ⟨fun j => match j with
      | Z4Elem.e0 | Z4Elem.e1 => false
      | Z4Elem.e2 | Z4Elem.e3 => true, ?_⟩
    intro g h
    cases g <;> cases h <;> rfl
  · rintro ⟨c,h⟩
    have a := h false false
    have b := h true true
    change xor (xor (c false) (c false)) (c false) = false at a
    change xor (xor (c true) (c true)) (c false) = true at b
    simp only [Bool.xor_self, Bool.false_xor] at a b
    exact Bool.false_ne_true (a.symm.trans b)

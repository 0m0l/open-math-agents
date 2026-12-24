import OMAStatements.S_mo_365501
import Mathlib.GroupTheory.Congruence.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Abel
import Mathlib.Data.Fin.VecNotation

open OMA.S_mo_365501
namespace Help

section
variable {E G : Type} [Group E] [Group G] {p : E →* G} (s : SectionObj p)

def sec : SectionObj p ≃ NonAbelianZ1 (sectionGGroup s) where
  toFun t := ⟨fun g => ⟨t.1 g * (s.1 g)⁻¹, by rw [map_mul, map_inv, t.2, s.2, mul_inv_cancel]⟩,
    fun g h => Subtype.ext (by
      change t.1 (g*h) * (s.1 (g*h))⁻¹ = t.1 g * (s.1 g)⁻¹ *
        (s.1 g * (t.1 h * (s.1 h)⁻¹) * (s.1 g)⁻¹)
      rw [map_mul, map_mul]
      group)⟩
  invFun c := ⟨MonoidHom.mk' (fun g => (c.1 g).1 * s.1 g) (by
    intro g h
    rw [c.2, map_mul]
    change (c.1 g).1 * (s.1 g * (c.1 h).1 * (s.1 g)⁻¹) * _ = _
    group), fun g => by
      change p ((c.1 g).1 * s.1 g) = g
      rw [map_mul, (c.1 g).2, one_mul, s.2]⟩
  left_inv t := Subtype.ext (MonoidHom.ext fun g => inv_mul_cancel_right _ _)
  right_inv c := Subtype.ext (funext fun g => Subtype.ext (mul_inv_cancel_right _ _))

lemma conj (x y : E) : x*y*x⁻¹ = y ↔ y*x*y⁻¹ = x := by
  rw [mul_inv_eq_iff_eq_mul, mul_inv_eq_iff_eq_mul, eq_comm]

def aut : SectionAut s ≃* NonAbelianH0 (sectionGGroup s) where
  toFun a := ⟨a.1, fun g => Subtype.ext ((conj _ _).mp (a.2 g))⟩
  invFun a := ⟨a.1, fun g => (conj _ _).mpr (congrArg Subtype.val (a.2 g))⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

def comp : SectionPi0 p ≃ NonAbelianH1 (sectionGGroup s) :=
  Quotient.congr (sec s) fun t u => by
    have H (a : Ker p) (g : G) :
        (sec s u).1 g = a * (sec s t).1 g * ((sectionGGroup s).act g a)⁻¹ ↔
          a.1 * t.1 g * a.1⁻¹ = u.1 g := by
      rw [← Subtype.val_inj]
      change u.1 g * (s.1 g)⁻¹ = a.1 * (t.1 g * (s.1 g)⁻¹) *
        (s.1 g * a.1 * (s.1 g)⁻¹)⁻¹ ↔ _
      rw [show a.1 * (t.1 g * (s.1 g)⁻¹) * (s.1 g * a.1 * (s.1 g)⁻¹)⁻¹ =
        a.1 * t.1 g * a.1⁻¹ * (s.1 g)⁻¹ by group, mul_left_inj, eq_comm]
    constructor
    · rintro ⟨⟨a,h⟩⟩
      exact ⟨a, fun g => (H a g).mpr (h g)⟩
    · rintro ⟨a,h⟩
      exact ⟨⟨a, fun g => (H a g).mp (h g)⟩⟩
end

section
variable {G A : Type} [Group G] [AddCommGroup A] (T : GModule G A)

lemma shift (n k : ℕ) : Nonempty (SpectrumPi T (n+1) (k+1) ≃+ SpectrumPi T n k) := by
  cases k <;> exact ⟨AddEquiv.refl _⟩

lemma bottom (n : ℕ) : Nonempty (SpectrumPi T n 0 ≃+ GroupCohomology T n) := by
  cases n with
  | succ n => exact ⟨AddEquiv.refl _⟩
  | zero =>
    have H (x y : Cocycle T 0) : (specPiSetoid T 0 0).r x y ↔ (cohomSetoid T 0).r x y := by
      change (∃ z : SpecChain G A 0 1, x.1 - y.1 = (0 : Cochain G A 0)) ↔ x = y
      exact ⟨fun ⟨_,h⟩ => Subtype.ext (sub_eq_zero.mp h), by rintro rfl; exact ⟨0, sub_self _⟩⟩
    exact ⟨{ toEquiv := Quotient.congr (Equiv.refl _) H
             map_add' := fun x y => Quotient.inductionOn₂ x y fun _ _ => rfl }⟩

lemma level (n i : ℕ) (h : i ≤ n) : Nonempty (SpectrumPi T n (n-i) ≃+ GroupCohomology T i) := by
  induction n, h using Nat.le_induction with
  | base => rw [Nat.sub_self]; exact bottom T i
  | succ n h ih =>
    rw [Nat.succ_sub h]
    exact (shift T n (n-i)).elim fun e => ih.map e.trans

lemma cancelAlt {n : ℕ} (F : Fin (n+1) → Fin n → A)
    (h : ∀ i j : Fin n, i ≤ j → F i.castSucc j = F j.succ i) :
    altSum (fun i => altSum (F i)) = 0 := by
  induction n with
  | zero => simp [altSum]
  | succ n ih =>
    have sub {m : ℕ} (u v : Fin m → A) :
        altSum (fun i => u i - v i) = altSum u - altSum v := by
      induction m with
      | zero => simp [altSum]
      | succ m ih => simp only [altSum, ih]; abel
    have e := ih (fun i j => F i.succ j.succ) (fun i j hij =>
      h i.succ j.succ (Fin.succ_le_succ_iff.mpr hij))
    rw [altSum]
    change altSum (F 0) - altSum (fun i : Fin (n+1) =>
      F i.succ 0 - altSum (fun j => F i.succ j.succ)) = 0
    rw [sub, e, sub_zero, sub_eq_zero]
    exact congrArg altSum (funext fun j => h 0 j (Fin.zero_le _))

def skip {n : ℕ} (j : Fin (n+1)) (i : Fin n) : Fin (n+1) :=
  if i.val < j.val then i.castSucc else i.succ

lemma skips {n : ℕ} (i j : Fin (n+1)) (h : i ≤ j) (k : Fin n) :
    skip i.castSucc (skip j k) = skip j.succ (skip i k) := by
  apply Fin.ext
  unfold skip
  split_ifs <;> simp only [Fin.val_castSucc, Fin.val_succ] at * <;> omega

def diff {n : ℕ} (x : Fin (n+1) → G) : Fin n → G :=
  fun i => (x i.castSucc)⁻¹ * x i.succ

lemma onto {n : ℕ} (g : Fin n → G) : ∃ x, diff x = g := by
  let a : ℕ → G := Nat.rec 1 (fun i y => if h : i < n then y * g ⟨i,h⟩ else 1)
  refine ⟨fun i => a i.val, ?_⟩
  funext i
  change (a i.val)⁻¹ * (if h : i.val < n then a i.val * g ⟨i.val,h⟩ else 1) = _
  rw [dif_pos i.isLt, inv_mul_cancel_left]

def hom {n : ℕ} (f : Cochain G A n) (x : Fin (n+1) → G) := T.smul (x 0) (f (diff x))

lemma homD {n : ℕ} (f : Cochain G A n) (x : Fin (n+2) → G) :
    hom T (coboundary T f) x = altSum (fun j => hom T f (x ∘ skip j)) := by
  have sm {m : ℕ} (u : Fin m → A) :
      T.smul (x 0) (altSum u) = altSum (fun i => T.smul (x 0) (u i)) := by
    induction m with
    | zero =>
      have e := T.smul_add (x 0) 0 0
      rw [add_zero] at e
      exact add_left_cancel (e.symm.trans (add_zero _).symm)
    | succ m ih =>
      rw [altSum, altSum, ← ih, eq_sub_iff_add_eq, ← T.smul_add, sub_add_cancel]
  unfold hom coboundary
  rw [sm]
  apply congrArg altSum
  funext j
  unfold faceTerm
  split
  next hj =>
    have hj' : j = 0 := Fin.ext hj
    subst j
    rw [← T.mul_smul]
    change T.smul (x 0 * ((x 0)⁻¹ * x (Fin.succ 0))) _ = _
    rw [mul_inv_cancel_left]
    rfl
  next hj =>
    have hz : (x ∘ skip j) 0 = x 0 := by
      simp only [Function.comp_apply, skip]
      split <;> first | rfl | (simp only [Fin.val_zero] at *; omega)
    rw [hz]
    split
    · congr 2
      funext i
      unfold mergeTuple diff skip
      simp only [Function.comp_apply, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | rfl | (erw [mul_assoc, mul_inv_cancel_left]; congr 3 <;> apply Fin.ext <;> simp <;> omega)
    · congr 2
      funext i
      simp only [diff, Function.comp_apply, skip, Fin.val_castSucc, Fin.val_succ]
      split_ifs <;> first | omega | rfl

lemma dd (n : ℕ) (f : Cochain G A n) : coboundary T (coboundary T f) = 0 := by
  funext g
  obtain ⟨x,rfl⟩ := onto g
  have H : hom T (coboundary T (coboundary T f)) x = 0 := by
    simp only [homD]
    apply cancelAlt
    intro i j hij
    apply congrArg (hom T f)
    funext k
    simp only [Function.comp_apply, skips i j hij]
  have e := T.smul_add (x 0) 0 0
  rw [add_zero] at e
  have z : T.smul (x 0) 0 = 0 := add_left_cancel (e.symm.trans (add_zero _).symm)
  unfold hom at H
  have q := congrArg (T.smul (x 0)⁻¹) (H.trans z.symm)
  simpa only [← T.mul_smul, inv_mul_cancel, T.one_smul, Pi.zero_apply] using q
end

variable {G M N : Type} [Group G] [Group M] [Group N] (C : GCrossedModule G M N)

lemma a1 (B : GGroup G M) (g : G) : B.act g 1 = 1 := by
  have h := B.act_mul g 1 1
  rw [mul_one] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

lemma ai (B : GGroup G M) (g : G) (x : M) : B.act g x⁻¹ = (B.act g x)⁻¹ := by
  apply mul_left_cancel (a := B.act g x)
  rw [← B.act_mul, mul_inv_cancel, a1, mul_inv_cancel]

def B : GGroup N M := ⟨C.nAct, C.one_nAct, C.mul_nAct, C.nAct_mul⟩

lemma n1 (n : N) : C.nAct n 1 = 1 := a1 (B C) n
lemma ni (n : N) (m : M) : C.nAct n m⁻¹ = (C.nAct n m)⁻¹ := ai (B C) n m

lemma central {m : M} (h : C.bdry m = 1) (x : M) : m*x = x*m := by
  have e := C.peiffer m x
  rw [h, C.one_nAct] at e
  exact mul_inv_eq_iff_eq_mul.mp e.symm

abbrev fixed : CommGroup (CrossedH0 C) where
  mul x y := ⟨x.1*y.1, by rw [map_mul, x.2.1, y.2.1, mul_one],
    fun g => by rw [C.actM.act_mul, x.2.2, y.2.2]⟩
  one := ⟨1, map_one _, a1 _⟩
  inv x := ⟨x.1⁻¹, by rw [map_inv, x.2.1, inv_one], fun g => by rw [ai, x.2.2]⟩
  mul_assoc x y z := Subtype.ext (mul_assoc x.1 y.1 z.1)
  mul_comm x y := Subtype.ext (central C x.2.1 y.1)
  one_mul x := Subtype.ext (one_mul x.1)
  mul_one x := Subtype.ext (mul_one x.1)
  inv_mul_cancel x := Subtype.ext (inv_mul_cancel x.1)

abbrev Z := Crossed1Cocycle C

lemma move (x : Z C) (g : G) (m : M) :
    C.nAct x.1.1 m = x.1.2 g * C.nAct (C.actN.act g x.1.1) m * (x.1.2 g)⁻¹ := by
  rw [← C.peiffer, x.2.1, ← C.mul_nAct, inv_mul_cancel_right]

def zi (x : Z C) : Z C :=
  ⟨(x.1.1⁻¹, fun g => C.nAct x.1.1⁻¹ (x.1.2 g)⁻¹), fun g => by
    rw [C.equivar, map_inv, x.2.1, ai]
    group, fun g h => by
      dsimp only
      rw [x.2.2, mul_inv_rev, C.nAct_mul, C.nAct_equiv, ai, ai]
      have e := move C x g (C.nAct (C.actN.act g x.1.1)⁻¹ (C.actM.act g (x.1.2 h))⁻¹)
      rw [← C.mul_nAct (C.actN.act g x.1.1), mul_inv_cancel, C.one_nAct] at e
      apply (show Function.Injective (C.nAct x.1.1) from by
        intro a b h
        have q := congrArg (C.nAct x.1.1⁻¹) h
        simpa only [← C.mul_nAct, inv_mul_cancel, C.one_nAct] using q)
      rw [C.nAct_mul, C.nAct_mul, ← C.mul_nAct, ← C.mul_nAct, mul_inv_cancel, C.one_nAct,
        C.one_nAct, e]
      group⟩

instance zm : Mul (Z C) := ⟨crossed1Mul⟩
instance zo : One (Z C) := ⟨⟨(1, fun _ => 1), fun g => by simp [a1], fun g h => by simp [a1]⟩⟩
instance zv : Inv (Z C) := ⟨zi C⟩
lemma zmul (x y : Z C) : (x*y).1 = (x.1.1*y.1.1, fun g => x.1.2 g * C.nAct (C.actN.act g x.1.1) (y.1.2 g)) := rfl
lemma zone : (1 : Z C).1 = (1, fun _ => 1) := rfl
lemma zinv (x : Z C) : (x⁻¹).1 = (x.1.1⁻¹, fun g => C.nAct x.1.1⁻¹ (x.1.2 g)⁻¹) := rfl

instance zg : Group (Z C) where
  mul_assoc x y z := Subtype.ext (Prod.ext (mul_assoc x.1.1 y.1.1 z.1.1) (funext fun g => by
    simp only [zmul, C.actN.act_mul, C.mul_nAct, C.nAct_mul, mul_assoc]))
  one_mul x := Subtype.ext (Prod.ext (one_mul x.1.1) (funext fun g => by
    simp only [zmul, zone, a1, C.one_nAct, one_mul]))
  mul_one x := Subtype.ext (Prod.ext (mul_one x.1.1) (funext fun g => by
    simp only [zmul, zone, n1, mul_one]))
  inv_mul_cancel x := Subtype.ext (Prod.ext (inv_mul_cancel x.1.1) (funext fun g => by
    simp only [zmul, zone, zinv, ai]
    have e := move C x g (C.nAct (C.actN.act g x.1.1)⁻¹ (x.1.2 g))
    rw [← C.mul_nAct (C.actN.act g x.1.1), mul_inv_cancel, C.one_nAct, mul_inv_cancel_right] at e
    have q := congrArg (C.nAct x.1.1⁻¹) e
    rw [← C.mul_nAct, inv_mul_cancel, C.one_nAct] at q
    rw [q, ni, inv_mul_cancel]))

lemma rel (x y : Z C) : Crossed1Rel C x y ↔ ∃ m : M,
    x.1.1 = C.bdry m * y.1.1 ∧ ∀ g, x.1.2 g = m * y.1.2 g * (C.actM.act g m)⁻¹ := by
  unfold Crossed1Rel
  simp only [← C.bdry_equiv, C.peiffer, mul_assoc, inv_mul_cancel_left]

lemma eqv : Equivalence (Crossed1Rel C) where
  refl x := (rel C x x).mpr ⟨1, by simp, fun g => by simp [a1]⟩
  symm := by
    intro x y h
    obtain ⟨m,e,t⟩ := (rel C x y).mp h
    exact (rel C y x).mpr ⟨m⁻¹, by rw [map_inv,e]; group, fun g => by rw [t,ai]; group⟩
  trans := by
    intro x y z h k
    obtain ⟨m,e,t⟩ := (rel C x y).mp h
    obtain ⟨l,d,u⟩ := (rel C y z).mp k
    exact (rel C x z).mpr ⟨m*l, by rw [map_mul,e,d,mul_assoc],
      fun g => by rw [t,u,C.actM.act_mul]; group⟩

def con : Con (Z C) where
  r := Crossed1Rel C
  iseqv := eqv C
  mul' := by
    intro x y z w h k
    obtain ⟨m,e,t⟩ := (rel C x y).mp h
    obtain ⟨l,d,u⟩ := (rel C z w).mp k
    apply (rel C _ _).mpr
    refine ⟨m * C.nAct y.1.1 l, ?_, fun g => ?_⟩
    · rw [zmul,zmul]
      dsimp only
      rw [e,d,map_mul,C.equivar]
      group
    · rw [zmul,zmul]
      dsimp only
      rw [e,t,u,C.actN.act_mul,← C.bdry_equiv,C.mul_nAct,C.peiffer,
        C.actM.act_mul,C.nAct_equiv,move C y g l,C.nAct_mul,C.nAct_mul,ni]
      group

def st : Setoid (Z C) := ⟨Crossed1Rel C, eqv C⟩

def smallN [Subsingleton N] : Quotient (st C) ≃ NonAbelianH1 C.actM :=
  Quotient.congr
    (show Z C ≃ NonAbelianZ1 C.actM from
      { toFun := fun x => ⟨x.1.2, x.2.2⟩
        invFun := fun x => ⟨(1,x.1), fun _ => Subsingleton.elim _ _, x.2⟩
        left_inv := fun _ => Subtype.ext (Prod.ext (Subsingleton.elim _ _) rfl)
        right_inv := fun _ => rfl }) fun x y => by
      change Crossed1Rel C x y ↔ NonAbelianH1Rel C.actM _ _
      rw [show Crossed1Rel C x y ↔ Crossed1Rel C y x from ⟨(eqv C).symm,(eqv C).symm⟩, rel]
      exact ⟨fun ⟨m,_,h⟩ => ⟨m,h⟩, fun ⟨m,h⟩ => ⟨m,Subsingleton.elim _ _,h⟩⟩

def proj [Subsingleton M] (x : Z C) : NonAbelianH0 C.actN :=
  ⟨x.1.1, fun g => by
    have e := x.2.1 g
    rw [Subsingleton.elim (x.1.2 g) 1, map_one] at e
    exact (mul_inv_eq_one.mp e.symm).symm⟩

def smallM [Subsingleton M] : (con C).Quotient ≃* NonAbelianH0 C.actN where
  toFun := Quotient.lift (proj C) (by
    rintro x y ⟨m,e,_⟩
    rw [Subsingleton.elim m 1, map_one, one_mul] at e
    exact Subtype.ext e)
  invFun x := Quotient.mk (st C) ⟨(x.1,fun _ => 1),
    fun g => by rw [map_one,x.2,mul_inv_cancel], fun _ _ => Subsingleton.elim _ _⟩
  left_inv x := Quotient.inductionOn x fun y =>
    congrArg (Quotient.mk (st C)) (Subtype.ext (Prod.ext rfl (funext fun _ => Subsingleton.elim _ _)))
  right_inv _ := rfl
  map_mul' x y := Quotient.inductionOn₂ x y fun _ _ => rfl

lemma two : Equivalence (Crossed2Rel C) ∧ Nonempty (Crossed2Cocycle C) := by
  refine ⟨⟨?_,?_,?_⟩, ⟨⟨(fun _ => 1, fun _ _ => 1),
    fun g h => by simp [a1], fun g h k => by simp [a1,n1]⟩⟩⟩
  · intro x
    exact ⟨fun _ => 1, fun g => by simp, fun g h => by simp [a1,n1]⟩
  · rintro x y ⟨u,e,d⟩
    exact ⟨fun g => (u g)⁻¹, fun g => by rw [map_inv,e]; group, fun g h => by
      rw [e,d,C.mul_nAct,C.peiffer,ai,ni]
      group⟩
  · rintro x y z ⟨u,e,d⟩ ⟨v,a,b⟩
    exact ⟨fun g => v g * u g, fun g => by rw [a,e,map_mul,mul_assoc], fun g h => by
      rw [b,d,e,C.mul_nAct,C.peiffer,C.actM.act_mul,C.nAct_mul]
      group⟩

variable (f : G → N) (c : G → G → M)
  (L : ∀ g h : G, C.bdry (c g h) * f (g*h) = f g * C.actN.act g (f h))

def act (g : G) (m : M) := C.nAct (f g) (C.actM.act g m)

lemma am (g : G) (x y : M) : act C f g (x*y) = act C f g x * act C f g y := by
  rw [act, C.actM.act_mul, C.nAct_mul]; rfl

include L in
lemma aa (g h : G) (m : M) : act C f g (act C f h m) =
    c g h * act C f (g*h) m * (c g h)⁻¹ := by
  unfold act
  rw [C.nAct_equiv, ← C.mul_nAct, ← L, C.mul_nAct, C.peiffer, C.actM.mul_act]

abbrev K := KerBdryAdd C
def O (g h k : G) : K C := obstruction3 C f c L ![g,h,k]

lemma law (g h k : G) : act C f g (c h k) * c g (h*k) =
    (O C f c L g h k).val * c g h * c (g*h) k := by
  change _ = act C f g (c h k) * c g (h*k) * (c (g*h) k)⁻¹ * (c g h)⁻¹ * c g h * c (g*h) k
  group

lemma kc (a : K C) (x : M) : x * a.val = a.val * x := (central C a.mem x).symm

lemma ke {a b : K C} (h : a.val = b.val) : a = b := by
  cases a; cases b
  exact (KerBdryAdd.mk.injEq _ _ _ _).mpr h

lemma plus (a b : K C) : (a+b).val = a.val*b.val := rfl
lemma sm (g : G) (a : K C) : ((twistedKerGModule C f c L).smul g a).val = act C f g a.val := rfl

set_option maxHeartbeats 800000 in
lemma pent (g h k l : G) :
    (twistedKerGModule C f c L).smul g (O C f c L h k l) + O C f c L g (h*k) l +
      O C f c L g h k = O C f c L (g*h) k l + O C f c L g h (k*l) := by
  apply ke C
  rw [plus,plus,plus,sm]
  apply mul_right_cancel (b := c g h * c (g*h) k * c (g*h*k) l)
  have e := congrArg (fun m => act C f g m * c g (h*(k*l))) (law C f c L h k l)
  rw [am, aa C f c L, mul_assoc _ (act C f g (c h (k*l))), law C f c L,
    ← kc C (O C f c L g h (k*l)), ← mul_assoc _ (c g h * _), ← mul_assoc _ (c g h),
    inv_mul_cancel_right, mul_assoc (c g h) _ (O C f c L g h (k*l)).val,
    kc C, ← mul_assoc, kc C, mul_assoc _ (act C f (g*h) _), law C f c L] at e
  rw [am, am, ← mul_assoc h k l, mul_assoc _ (act C f g (c (h*k) l)), law C f c L,
    ← mul_assoc g h k] at e
  simp only [← mul_assoc] at e ⊢
  rw [kc C (O C f c L (g*h) k l), mul_assoc _ (act C f g (c h k)) (O C f c L g (h*k) l).val,
    kc C (O C f c L g (h*k) l), ← mul_assoc (act C f g (O C f c L h k l).val), mul_assoc _ (act C f g (c h k)), law C f c L] at e
  simpa only [mul_assoc] using e.symm

lemma closed : coboundary (twistedKerGModule C f c L) (obstruction3 C f c L) = 0 := by
  funext x
  let g := x 0
  let h := x 1
  let k := x 2
  let l := x 3
  change (twistedKerGModule C f c L).smul g (O C f c L h k l) -
    (O C f c L (g*h) k l - (O C f c L g (h*k) l -
      (O C f c L g h (k*l) - (O C f c L g h k - 0)))) = 0
  rw [sub_zero, ← sub_eq_zero.mpr (pent C f c L g h k l)]
  abel

lemma separate (a b : K C) (x y : M) :
    a.val * x * (b.val * y) = (a+b).val * (x*y) := by
  rw [plus, mul_assoc, ← mul_assoc x, kc C b, mul_assoc, mul_assoc]

lemma compareLift (a : G → G → K C) (d : G → G → M)
    (H : ∀ g h, c g h = (a g h).val * d g h) (g h k : G) :
    act C f g (d h k) * d g (h*k) = d g h * d (g*h) k ↔
    O C f c L g h k = (twistedKerGModule C f c L).smul g (a h k) -
      (a (g*h) k - (a g (h*k) - (a g h - 0))) := by
  have e := law C f c L g h k
  rw [H h k, H g (h*k), H g h, H (g*h) k, am, ← sm C f c L,
    separate, mul_assoc (O C f c L g h k).val, separate, ← mul_assoc (O C f c L g h k).val, ← plus] at e
  constructor
  · intro q
    rw [q] at e
    have r := ke C (mul_right_cancel e)
    rw [← add_left_inj (a g h + a (g*h) k), ← r]
    abel
  · intro q
    rw [q, show ((twistedKerGModule C f c L).smul g (a h k) - (a (g*h) k - (a g (h*k) - (a g h - 0)))) + (a g h + a (g*h) k) =
        (twistedKerGModule C f c L).smul g (a h k) + a g (h*k) from by abel] at e
    exact mul_left_cancel e

lemma liftIff : (∃ d, IsCrossed2Cocycle C f d) ↔
    ∃ a : Cochain G (K C) 2, obstruction3 C f c L = coboundary (twistedKerGModule C f c L) a := by
  constructor
  · rintro ⟨d,D,P⟩
    let a : G → G → K C := fun g h => ⟨c g h * (d g h)⁻¹, by
      rw [map_mul,map_inv,mul_inv_eq_one]
      exact mul_right_cancel ((L g h).trans (D g h).symm)⟩
    have H (g h : G) : c g h = (a g h).val * d g h := (inv_mul_cancel_right _ _).symm
    refine ⟨fun x => a (x 0) (x 1), ?_⟩
    funext x
    exact (compareLift C f c L a d H (x 0) (x 1) (x 2)).mp (P _ _ _)
  · rintro ⟨u,U⟩
    let a : G → G → K C := fun g h => u ![g,h]
    have eta : u = fun x => a (x 0) (x 1) := by
      funext x
      apply congrArg u
      funext i
      refine Fin.cases rfl (fun j => ?_) i
      exact Fin.cases rfl (fun z => Fin.elim0 z) j
    rw [eta] at U
    let d := fun g h => (a g h).val⁻¹ * c g h
    have H (g h : G) : c g h = (a g h).val * d g h := (mul_inv_cancel_left _ _).symm
    refine ⟨d, fun g h => ?_, fun g h k => (compareLift C f c L a d H g h k).mpr ?_⟩
    · unfold d
      rw [map_mul,map_inv,(a g h).mem,inv_one,one_mul,L]
    · exact congrFun U ![g,h,k]

end Help
open Help

theorem OMA.solution : type_of% @OMA.S_mo_365501.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro E G _ _ p s
    refine ⟨⟨aut s⟩, comp s, ?_⟩
    apply congrArg (Quotient.mk (nonAbelianH1Setoid (sectionGGroup s)))
    exact Subtype.ext (funext fun g => Subtype.ext (mul_inv_cancel (s.1 g)))
  · intro G A _ _ T
    exact ⟨dd T, shift T, level T⟩
  · intro G M N _ _ _ C
    refine ⟨⟨fixed C, fun _ _ => rfl⟩, ?_, two C, fun f c L =>
      ⟨closed C f c L, liftIff C f c L⟩⟩
    exact ⟨eqv C, inferInstanceAs (Group (con C).Quotient), fun _ _ => rfl,
      fun _ => ⟨smallM C⟩, fun _ => ⟨smallN C⟩⟩

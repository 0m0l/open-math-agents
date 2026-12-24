import OMAStatements.S_mo_249303
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

open OMA.S_mo_249303
namespace Bar
instance (G : AbGroup) : Zero G.Carrier := ⟨G.zero⟩
instance (G : AbGroup) : Add G.Carrier := ⟨G.add⟩
instance (G : AbGroup) : Neg G.Carrier := ⟨G.neg⟩
instance (G : AbGroup) : AddCommGroup G.Carrier where
  add_assoc := G.add_assoc
  add_comm := G.add_comm
  zero_add := G.zero_add
  add_zero := G.add_zero
  neg_add_cancel a := (G.add_comm ..).trans (G.add_neg a)
  nsmul := nsmulRec
  zsmul := zsmulRec

variable {G : AbGroup}
def s (d : ℤ) (x : G.Carrier) := sgnMul d G x
lemma sa (d : ℤ) (x y : G.Carrier) : s d (x+y) = s d x + s d y := by
  simp only [s, sgnMul]; split <;> first | rfl | exact neg_add _ _
lemma sz (d : ℤ) : s d (0 : G.Carrier) = 0 := by
  unfold s sgnMul; split <;> first | rfl | exact neg_zero
lemma ss (a b : ℤ) (x : G.Carrier) : s a (s b x) = s (a+b) x := by
  unfold s sgnMul
  split_ifs <;> first | omega | rfl | exact neg_neg _
lemma sn (a : ℤ) (x : G.Carrier) : s (a+1) x = -s a x := by
  unfold s sgnMul
  split_ifs <;> first | omega | rfl | exact (neg_neg _).symm
lemma so (x : G.Carrier) : s 0 x = x := rfl
lemma sm {H : AbGroup} {f : G.Carrier → H.Carrier}
    (h : ∀ x y, f (x+y) = f x + f y) (d : ℤ) (x : G.Carrier) : f (s d x) = s d (f x) := by
  unfold s sgnMul; split
  · rfl
  change f (-x) = -f x
  exact map_neg (AddMonoidHom.mk' f h) x

variable {O : Type} {H : O → O → AbGroup} {U V W X Y Z : O}
open Chain
abbrev M (H : O → O → AbGroup) (X Y : O) := ∀ {A}, Chain H A X → (H A Y).Carrier
abbrev L (H : O → O → AbGroup) (U W : O) := ∀ {B}, Chain H W B → (H U B).Carrier
abbrev Kt (H : O → O → AbGroup) (W X : O) (G : AbGroup) := Chain H W X → G.Carrier
def head (K : Kt H W X G) := ∀ {A} (d : ℤ) (r : OptChain H A X) (x y : (H W A).Carrier),
  K (appendOpt (one d (x+y)) r) = K (appendOpt (one d x) r) + K (appendOpt (one d y) r)
def lin (K : Kt H W X G) := ∀ {A} (p : OptChain H W A), head (fun t => K (prependOpt p t))
def good (f : M H X Y) := ∀ {W}, lin (f (A := W))

def push (d : ℤ) (x : (H W V).Carrier) : OptChain H V X → OptChain H W X
  | .nil _ => .some (one d x)
  | .some p => .some (cons d x p)
variable {K : Kt H W X G}
lemma hd (h : lin K) : head K := h (.nil _)
lemma tl (h : lin K) {V} (d : ℤ) (x : (H W V).Carrier) : lin (fun t => K (cons d x t)) := by
  intro A p
  cases p with
  | nil => exact h (.some (one d x))
  | some p => exact h (.some (cons d x p))
lemma h1 (h : head K) (d : ℤ) (x y : (H W X).Carrier) :
    K (one d (x+y)) = K (one d x) + K (one d y) := h d (.nil _) x y
lemma hc (h : head K) {V} (d : ℤ) (r : Chain H V X) (x y : (H W V).Carrier) :
    K (cons d (x+y) r) = K (cons d x r) + K (cons d y r) := h d (.some r) x y
variable (C : AInfCat O H)
lemma gb : good (X := X) (Y := X) (H := H) C.b := by
  intro W A p B d r x y; exact C.b_multiAdd.1 p d x y r

def P (a : ℤ) (K : Kt H U X G) (l : L H U W) (r : Chain H W X) := sumPrefix a K l r
def I (K : Kt H W X G) (r : Chain H W X) := sumInner C.b K r
def T (k : ℤ) (f : M H X Y) : ∀ {W}, Kt H W Y G → Chain H W X → G.Carrier
  | _, K, one d x => K (one (d+k) (f (one d x)))
  | _, K, cons d x r => K (one (d+chainDeg r+k) (f (cons d x r))) +
      s (k*d) (T k f (fun t => K (cons d x t)) r)
lemma pc (a : ℤ) (K : Kt H U X G) (l : L H U W) (d : ℤ) (x : (H W V).Carrier) (r : Chain H V X) :
    P a K l (cons d x r) = K (cons (a+d+1) (l (one d x)) r) +
      P (a+d) K (fun t => l (cons d x t)) r := rfl
lemma po (a : ℤ) (K : Kt H U X G) (l : L H U W) (d : ℤ) (x : (H W X).Carrier) :
    P a K l (one d x) = K (one (a+d+1) (l (one d x))) := rfl
lemma ic (K : Kt H W X G) (d : ℤ) (x : (H W V).Carrier) (r : Chain H V X) :
    I C K (cons d x r) = P 0 K C.b (cons d x r) + s d (I C (fun t => K (cons d x t)) r) := rfl
lemma io (K : Kt H W X G) (d : ℤ) (x : (H W X).Carrier) :
    I C K (one d x) = K (one (d+1) (C.b (one d x))) := rfl
lemma pa (a : ℤ) (K J : Kt H U X G) (l : L H U W) (r : Chain H W X) :
    P a (fun t => K t + J t) l r = P a K l r + P a J l r := by
  induction r generalizing a with
  | one => rfl
  | cons _ _ _ ih => simp only [pc, ih]; abel
lemma ia (K J : Kt H W X G) (r : Chain H W X) :
    I C (fun t => K t + J t) r = I C K r + I C J r := by
  induction r with
  | one => rfl
  | cons _ _ _ ih =>
    rw [ic, pa, ih (fun t => K (cons _ _ t)) (fun t => J (cons _ _ t)), sa, ic, ic]; abel
lemma ta (k : ℤ) (f : M H X Y) (K J : Kt H W Y G) (r : Chain H W X) :
    T k f (fun t => K t + J t) r = T k f K r + T k f J r := by
  induction r with
  | one => rfl
  | cons d x _ ih =>
    rw [T, ih f (fun t => K (cons d x t)) (fun t => J (cons d x t)), sa, T, T]; abel
lemma pl {K : Kt H U X G} (h : head K) (a : ℤ) (l m : L H U W) (r : Chain H W X) :
    P a K (fun t => l t + m t) r = P a K l r + P a K m r := by
  induction r generalizing a with
  | one => exact h1 h _ _ _
  | cons d x _ ih =>
    rw [pc, hc h, ih h _ (fun t => l (cons d x t)) (fun t => m (cons d x t)), pc, pc]; abel
lemma s1 (h : head K) (d b : ℤ) (x : (H W X).Carrier) :
    K (one d (s b x)) = s b (K (one d x)) := sm (f := fun z => K (one d z)) (h1 h d) b x
lemma sc (h : head K) {V} (d : ℤ) (r : Chain H V X) (b : ℤ) (x : (H W V).Carrier) :
    K (cons d (s b x) r) = s b (K (cons d x r)) := sm (f := fun z => K (cons d z r)) (hc h d r) b x
lemma ps {K : Kt H U X G} (h : head K) (a b : ℤ) (l : L H U W) (r : Chain H W X) :
    P a K (fun t => s b (l t)) r = s b (P a K l r) := by
  induction r generalizing a with
  | one => exact s1 h _ _ _
  | cons d x _ ih =>
    rw [pc, sc h, ih h _ (fun t => l (cons d x t)), pc, sa]
lemma tf {K : Kt H W Y G} (h : lin K) (k : ℤ) (f g : M H X Y) (r : Chain H W X) :
    T k (fun t => f t + g t) K r = T k f K r + T k g K r := by
  induction r with
  | one => exact h1 (hd h) _ _ _
  | cons d x _ ih =>
    rw [T, h1 (hd h), ih (tl h d x) f g, sa, T, T]; abel
lemma ts {K : Kt H W Y G} (h : lin K) (k b : ℤ) (f : M H X Y) (r : Chain H W X) :
    T k (fun t => s b (f t)) K r = s b (T k f K r) := by
  induction r with
  | one => exact s1 (hd h) _ _ _
  | cons d x _ ih =>
    rw [T, s1 (hd h), ih (tl h d x) f, T, sa, ss, ss, add_comm (k*d) b]

lemma pm {J : AbGroup} (a : ℤ) (K : Kt H U X G) (l : L H U W) (r : Chain H W X)
    (u : ℤ → G.Carrier → J.Carrier) (hu : ∀ i x y, u i (x+y) = u i x + u i y) :
    P a (fun t => u (chainDeg t) (K t)) l r = u (a+chainDeg r+1) (P a K l r) := by
  induction r generalizing a with
  | one => rfl
  | cons d x r ih =>
    rw [pc, pc, ih, chainDeg, chainDeg, hu, show a+d+1+chainDeg r = a+(d+chainDeg r)+1 by omega,
      add_assoc a d (chainDeg r)]
lemma imap {J : AbGroup} (K : Kt H W X G) (r : Chain H W X)
    (u : ℤ → G.Carrier → J.Carrier) (hu : ∀ i x y, u i (x+y) = u i x + u i y) :
    I C (fun t => u (chainDeg t) (K t)) r = u (chainDeg r+1) (I C K r) := by
  induction r generalizing u with
  | one => rfl
  | cons d x r ih =>
    rw [ic, pm _ _ _ _ u hu]
    simp only [chainDeg]
    rw [ih (fun t => K (cons d x t)) (fun i => u (d+i)) (fun _ => hu _),
      ic, zero_add, hu, sm (f := u _) (hu _), add_assoc]
lemma tm {J : AbGroup} (k : ℤ) (f : M H X Y) (K : Kt H W Y G) (r : Chain H W X)
    (u : ℤ → G.Carrier → J.Carrier) (hu : ∀ i x y, u i (x+y) = u i x + u i y) :
    T k f (fun t => u (chainDeg t) (K t)) r = u (chainDeg r+k) (T k f K r) := by
  induction r generalizing u with
  | one => rfl
  | cons d x r ih =>
    rw [T]
    simp only [chainDeg]
    rw [ih f (fun t => K (cons d x t)) (fun i => u (d+i)) (fun _ => hu _),
      T, hu, sm (f := u _) (hu _), add_assoc]

lemma pp {K : Kt H U X G} (h : head K) (a e : ℤ)
    (l : L H U W) (m : L H W V) (r : Chain H V X) :
    P e (P a K l) m r = P (a+e+1) K (fun t => P e l m t) r := by
  induction r generalizing e with
  | one => simp only [po, show ∀ d, a+(e+d+1)+1 = a+e+1+d+1 by intro; omega]
  | cons d x r ih =>
    simp only [pc, ih h, pl h]
    rw [show a+(e+d+1) = a+e+1+d by omega, show a+(e+d)+1 = a+e+1+d by omega, add_assoc]; rfl

lemma piK {K : Kt H U X G} (h : head K) (a : ℤ) (l : L H U W) (r : Chain H W X) :
    P a (I C K) l r + s a (I C (P a K l) r) =
      P (a+1) K (fun t => P a C.b l t) r + s a (P (a+1) K (fun t => I C l t) r) := by
  induction r generalizing a with
  | one d x =>
    simp only [po, io]
    rw [show a+1+d = a+d+1 by omega, add_assoc a d 1]
  | cons d x r ih =>
    have q := ih h (a+d) (fun t => l (cons d x t))
    rw [pc, ic, ic, pp h, add_zero a]
    simp only [pc, po, io, ic, zero_add, pl h, ps h, ia, sa, ss]
    rw [show a+1+d = a+d+1 by omega, sn]
    rw [eq_sub_of_add_eq q]; abel

lemma ii (h : lin K) (r : Chain H W X) : I C (I C K) r = 0 := by
  have z {A B} (t : Chain H A B) : I C C.b t = 0 := C.stasheff t
  induction r with
  | one d x =>
    rw [io, io]
    have q := C.stasheff (one d x)
    change C.b (one (d+1) (C.b (one d x))) = 0 at q
    rw [q]; exact map_zero (AddMonoidHom.mk' (fun y => K (one (d+1+1) y)) (h1 (hd h) _))
  | cons d x r ih =>
    have p := piK C (hd h) 0 C.b (cons d x r)
    have u : P (0+0+1) K (fun t => I C C.b t) (cons d x r) = 0 := by
      apply add_left_cancel (a := P (0+0+1) K (fun t => I C C.b t) (cons d x r))
      rw [← pl (hd h)]
      simp only [z, add_zero]
    have w := pp (hd h) 0 0 C.b C.b (cons d x r)
    simp only [so, add_zero, zero_add] at p u w
    rw [u, add_zero, ← w] at p
    rw [ic C (P 0 K C.b)] at p
    rw [ic]
    simp only [ic, ia]
    rw [imap C _ r (fun _ => s d) (fun _ => sa d), ih (tl h d x), sz, add_zero]
    rw [eq_sub_of_add_eq p]; abel

lemma pt {K : Kt H U Y G} (h : head K) (k a : ℤ)
    (f : M H X Y) (l : L H U W) (r : Chain H W X) :
    P a (T k f K) l r + s (k*(a+1)) (K (one (a+chainDeg r+k+1) (T k f l r))) =
    K (one (a+chainDeg r+k+1) (P a f l r)) + s (k*(a+1)) (T k f (P a K l) r) := by
  induction r generalizing a with
  | one d x =>
    simp only [po, T, chainDeg]
    rw [show a+d+1+k = a+d+k+1 by omega, add_assoc a d k]
  | cons d x r ih =>
    have q := ih (a+d) f (fun t => l (cons d x t))
    simp only [pc, T, po, chainDeg, ta, h1 h, s1 h, sa, ss]
    rw [show a+d+1+chainDeg r+k = a+(d+chainDeg r)+k+1 by omega,
      show a+(d+chainDeg r+k)+1 = a+(d+chainDeg r)+k+1 by omega,
      show k*(a+1)+k*d = k*(a+d+1) by ring, ← add_assoc a d (chainDeg r),
      eq_sub_of_add_eq q]
    abel
lemma tt {K : Kt H W Z G} (h : lin K) (k j : ℤ)
    (f : M H X Y) (g : M H Y Z) (r : Chain H W X) :
    T k f (T j g K) r = T (k+j) (fun t => T k f g t) K r := by
  induction r with
  | one => simp only [T, add_assoc]
  | cons d x r ih =>
    simp only [T, ta, h1 (hd h), s1 (hd h), sa]
    rw [tm k f (fun t => g (cons d x t)) r (fun i z => K (one (d+i+j) z))
      (fun i => h1 (hd h) _), tm k f _ r (fun _ => s (j*d)) (fun _ => sa _),
      ih (tl h d x) f, ss, add_mul]
    simp only [add_assoc]

lemma ti {K : Kt H W Y G} (h : lin K) (k : ℤ)
    (f : M H X Y) (r : Chain H W X) :
    T k f (I C K) r + s k (T (k+1) (fun t => I C f t) K r) =
    T (k+1) (fun t => T k f C.b t) K r + s k (I C (T k f K) r) := by
  induction r with
  | one d x =>
    simp only [T, io, add_assoc, add_comm k (1:ℤ)]
  | cons d x r ih =>
    have p := congrArg (s k (G := G)) (pt (hd h) k 0 f C.b (cons d x r))
    have v (x : G.Carrier) : s (k+k) x = x := by unfold s sgnMul; split <;> first | rfl | omega
    simp only [zero_add, mul_one, chainDeg, sa, ss, v] at p
    have q := congrArg (s ((k+1)*d) (G := G)) (ih (K := fun t => K (cons d x t)) (tl h d x) f)
    simp only [sa, ss] at q
    simp only [ic, io, T, po, ta, ia, h1 (hd h), s1 (hd h), sa, ss] at p ⊢
    rw [tm k f _ r (fun _ => s d) (fun _ => sa _),
      imap C (fun t => f (cons d x t)) r (fun i z => K (one (d+i+k) z)) (fun _ => h1 (hd h) _),
      imap C _ r (fun _ => s (k*d)) (fun _ => sa _)]
    simp only [ss, zero_add, ← add_assoc, add_mul, one_mul] at p q ⊢
    rw [show d+chainDeg r+1+k = d+chainDeg r+k+1 by omega,
      show k+k*d+d = k*d+d+k by ring, show k+d+k*d = k*d+d+k by ring,
      eq_sub_of_add_eq (eq_sub_of_add_eq p), eq_sub_of_add_eq q]
    abel
lemma pre (d : ℤ) (x : (H W V).Carrier) (p : OptChain H V X) (r : Chain H X Y) :
    prependOpt (push d x p) r = cons d x (prependOpt p r) := by cases p <;> rfl
lemma oi {motive : ∀ {A B}, OptChain H A B → Prop}
    (nil : ∀ A, motive (.nil A))
    (step : ∀ {A B D} d (x : (H A B).Carrier) (p : OptChain H B D), motive p → motive (push d x p))
    {A B} (p : OptChain H A B) : motive p := by
  cases p with
  | nil => exact nil _
  | some p =>
    induction p with
    | one d x => exact step d x (.nil _) (nil _)
    | cons d x r ih => exact step d x (.some r) ih
lemma de (p : OptChain H W U) (d : ℤ) (x y : (H U V).Carrier) (r : OptChain H V X) :
    chainDeg (prependOpt p (appendOpt (one d x) r)) =
    chainDeg (prependOpt p (appendOpt (one d y) r)) := by
  induction p using oi with
  | nil => cases r <;> rfl
  | step _ _ _ ih => rw [pre, pre, chainDeg, chainDeg, ih]
lemma lp {K : Kt H U X G} (h : lin K) (a : ℤ) (l : L H U W)
    (hl : ∀ {B}, lin (l (B := B))) : lin (P a K l) := by
  intro A p
  induction p using oi generalizing a with
  | nil =>
    intro B d r x y
    cases r with
    | nil => exact (congrArg (fun z => K (one (a+d+1) z)) (h1 (hd hl) d x y)).trans (h1 (hd h) _ _ _)
    | some r =>
      simp only [prependOpt, appendOpt, chainAppend, pc, h1 (hd hl), hc (hd hl), hc (hd h), pl (hd h)]
      abel
  | step d x p ih =>
    intro B e r y z
    simp only [pre, pc]
    simp only [ih (a+d) (fun t => l (cons d x t)) (tl hl d x) e r y z,
      tl h (a+d+1) (l (one d x)) p e r y z]
    abel
lemma li (h : lin K) : lin (I C K) := by
  intro A p
  induction p using oi with
  | nil =>
    intro B d r x y
    cases r with
    | nil =>
      simp only [prependOpt, appendOpt, io, h1 (hd (gb C)), h1 (hd h)]
    | some r =>
      have q := lp h 0 C.b (gb C) (.nil _) d (.some r) x y
      simp only [prependOpt, appendOpt, chainAppend] at q ⊢
      simp only [ic, q, hc (hd h), ia, sa]
      abel
  | step d x p ih =>
    intro B e r y z
    simp only [pre, ic]
    have q := lp h 0 C.b (gb C) (push d x p) e r y z
    simp only [pre] at q
    simp only [q, ih (K := fun t => K (cons d x t)) (tl h d x) e r y z, sa]; abel
lemma ltK {K : Kt H W Y G} (h : lin K) (k : ℤ) {f : M H X Y} (hf : good f) :
    lin (T k f K) := by
  intro A p
  induction p using oi with
  | nil =>
    intro B d r x y
    cases r <;> simp only [prependOpt, appendOpt, chainAppend, T, h1 (hd hf), hc (hd hf),
      h1 (hd h), hc (hd h), ta, sa]
    abel
  | step d x p ih =>
    intro B e r y z
    have q := hf (push d x p) e r y z
    simp only [pre] at q ⊢
    simp only [T, q, h1 (hd h)]
    simp only [ih (K := fun t => K (cons d x t)) (tl h d x) e r y z, sa]
    rw [de p e (y+z) y, de p e z y]
    abel

structure B (H : O → O → AbGroup) (X Y : O) where
  val : M H X Y
  ok : good val

lemma ext {f g : B H X Y} (h : ∀ {W} (r : Chain H W X), f.val r = g.val r) : f = g := by
  cases f; cases g; congr; funext; apply h
lemma plus {J : Kt H W X G} (h : lin K) (j : lin J) : lin (fun t => K t + J t) := by
  intro A p B d r x y
  simp only [h p d r x y, j p d r x y]; abel
lemma signs (h : lin K) (u : ℤ → ℤ) : lin (fun t => s (u (chainDeg t)) (K t)) := by
  intro A p B d r x y
  simp only [h p d r x y, sa]
  rw [de p d (x+y) x, de p d y x]
def A (H : O → O → AbGroup) (X Y : O) : AbGroup where
  Carrier := B H X Y
  zero := ⟨fun _ => 0, by intro W U p V d r x y; exact (zero_add _).symm⟩
  add f g := ⟨fun t => f.val t + g.val t, fun {_} => plus f.ok g.ok⟩
  neg f := ⟨fun t => -f.val t, by
    intro W U p V d r x y
    simp only [f.ok p d r x y, neg_add]⟩
  add_assoc _ _ _ := ext fun _ => add_assoc ..
  add_comm _ _ := ext fun _ => add_comm ..
  zero_add _ := ext fun _ => zero_add _
  add_zero _ := ext fun _ => add_zero _
  add_neg _ := ext fun _ => add_neg_cancel _
lemma vs (a : ℤ) (f : B H X Y) (r : Chain H W X) :
    B.val (sgnMul a (A H X Y) f) r = s a (f.val r) := by
  by_cases h : a % 2 = 0 <;> simp only [s, sgnMul, h, if_true, if_false] <;> rfl
def mul (k : ℤ) (g : B H Y Z) (f : B H X Y) : B H X Z :=
  ⟨fun t => T k f.val g.val t, fun {_} => ltK g.ok k f.ok⟩
def D (C : AInfCat O H) (k : ℤ) (f : B H X Y) : B H X Y :=
  ⟨fun t => T k f.val C.b t + s (k+1) (I C f.val t),
   by intro W; apply plus; exact ltK (gb C) k f.ok; exact signs (li C f.ok) (fun _ => k+1)⟩
lemma commD {K : Kt H W Y G} (h : lin K) (k : ℤ) (f : B H X Y) (r : Chain H W X) :
    T (k+1) (D C k f).val K r = T k f.val (I C K) r + s (k+1) (I C (T k f.val K) r) := by
  simp only [D, tf h, ts h]
  simp only [sn]
  rw [eq_sub_of_add_eq (ti C h k f.val r)]; abel
lemma sq (k : ℤ) (f : B H X Y) (r : Chain H W X) : (D C (k+1) (D C k f)).val r = 0 := by
  have z {A B} (t : Chain H A B) : I C C.b t = 0 := C.stasheff t
  have p : T k f.val (I C C.b) r = 0 := by
    apply add_left_cancel (a := T k f.val (I C C.b) r)
    rw [← ta]
    have w : (fun t : Chain H W Y => I C C.b t + I C C.b t) = I C C.b :=
      funext fun t => by rw [z, add_zero]
    rw [w, add_zero]
  change T (k+1) (D C k f).val C.b r + s (k+1+1) (I C (D C k f).val r) = 0
  rw [commD C (gb C), p]
  simp only [D, ia]
  rw [imap C _ r (fun _ => s (k+1)) (fun _ => sa _), ii C f.ok, sz, add_zero, sn (k+1)]
  abel
lemma leib (j k : ℤ) (g : B H Y Z) (f : B H X Y) (r : Chain H W X) :
    (D C (k+j) (mul k g f)).val r =
    (mul k (D C j g) f).val r + s j ((mul (k+1) g (D C k f)).val r) := by
  change T (k+j) (mul k g f).val C.b r + s (k+j+1) (I C (T k f.val g.val) r) =
    T k f.val (D C j g).val r + s j (T (k+1) (D C k f).val g.val r)
  rw [commD C g.ok]
  simp only [mul, D, ta, tt (gb C)]
  rw [tm k f.val _ r (fun _ => s (j+1)) (fun _ => sa _), sa, ss, sn j, show j+(k+1) = k+j+1 by omega]
  abel

def proj : M H X X
  | _, one _ x => x
  | _, cons .. => 0
def unitB (H : O → O → AbGroup) (X : O) : B H X X :=
  ⟨proj, by
    intro W A p B d r x y
    cases p with
    | nil => cases r <;> simp [prependOpt, appendOpt, chainAppend, proj]
    | some p => cases p <;> simp [prependOpt, chainAppend, proj]⟩
lemma left (k : ℤ) (f : B H X Y) (r : Chain H W X) :
    (mul k (unitB H Y) f).val r = f.val r := by
  have z {V U} (t : Chain H V U) (g : M H U Y) (d : ℤ) (x : (H W V).Carrier) :
      T k g (fun t => proj (cons d x t)) t = 0 := by
    simp only [proj]
    apply add_left_cancel (a := T k g (fun _ => (0 : (H W Y).Carrier)) t)
    rw [← ta]; simp only [add_zero]
  cases r <;> simp only [mul, unitB, T, z, sz, add_zero] <;> rfl
lemma right (h : lin K) (r : Chain H W X) : T 0 proj K r = K r := by
  induction r with
  | one => simp [T, proj]
  | cons d x r ih =>
    simp only [T, proj, zero_mul, so, ih (K := fun t => K (cons d x t)) (tl h d x)]
    rw [show ∀ i, K (one i 0) = 0 from fun i => map_zero (AddMonoidHom.mk' (fun y => K (one i y)) (h1 (hd h) i)), zero_add]
lemma da (k : ℤ) (f g : B H X Y) (r : Chain H W X) :
    (D C k ((A H X Y).add f g)).val r = (D C k f).val r + (D C k g).val r := by
  simp only [A, D, tf (gb C), ia, sa]; abel
def dg (C : AInfCat O H) : DGCategory O (A H) where
  diff := D C
  diff_add k f g := ext fun r => da C k f g r
  diff_zero := by
    intro X Y k
    apply ext; intro W r
    have q := da C k (A H X Y).zero (A H X Y).zero r
    rw [AbGroup.zero_add] at q
    exact (add_left_cancel ((add_zero _).trans q)).symm
  diff_sq k f := ext fun r => sq C k f r
  comp _ k g f := mul k g f
  comp_add_left _ k g j f := ext fun r => ta k f.val g.val j.val r
  comp_add_right _ k g f j := ext fun r => tf g.ok k f.val j.val r
  comp_zero_left := by
    intro X Y Z j k f
    apply ext; intro W r
    have q := ta k f.val (B.val (A H Y Z).zero) (B.val (A H Y Z).zero) r
    simp only [A, add_zero] at q
    exact (add_left_cancel ((add_zero _).trans q)).symm
  comp_zero_right := by
    intro X Y Z j k g
    apply ext; intro W r
    have q := tf g.ok k (B.val (A H X Y).zero) (B.val (A H X Y).zero) r
    simp only [A, add_zero] at q
    exact (add_left_cancel ((add_zero _).trans q)).symm
  comp_assoc _ j k h g f := ext fun r => tt h.ok k j f.val g.val r
  id := unitB H
  diff_id := by
    intro X
    apply ext; intro W r
    have e : mul 0 (unitB H X) (unitB H X) = unitB H X := ext fun t => left ..
    have q := leib C 0 0 (unitB H X) (unitB H X) r
    rw [e, left, so, add_zero] at q
    have u : ∀ f : B H X X, mul 0 f (unitB H X) = f := fun f => ext fun t => right f.ok t
    rw [u] at q
    exact (add_left_cancel ((add_zero _).trans q)).symm
  comp_id_left k f := ext fun r => left k f r
  comp_id_right _ f := ext fun r => right f.ok r
  leibniz := by
    intro X Y Z j k g f
    apply ext; intro W r
    exact (leib C j k g f r).trans (congrArg (_ + ·) (vs j _ r).symm)

lemma aa (r : Chain H W X) (t : Chain H X Y) (u : Chain H Y Z) :
    chainAppend (chainAppend r t) u = chainAppend r (chainAppend t u) := by
  induction r <;> simp_all only [chainAppend]
lemma deg (r : Chain H W X) (t : Chain H X Y) :
    chainDeg (chainAppend r t) = chainDeg r + chainDeg t := by
  induction r <;> simp_all only [chainAppend, chainDeg, add_assoc]
lemma post (h : lin K) (t : Chain H Y X) : lin (fun r => K (chainAppend r t)) := by
  intro A p B d r x y
  cases p <;> cases r <;> simp only [prependOpt, appendOpt, aa, chainAppend]
  · exact hc (hd h) ..
  · exact hc (hd h) ..
  · rename_i p; exact h (.some p) d (.some t) x y
  · rename_i p r; exact h (.some p) d (.some (chainAppend r t)) x y
lemma before {K : Kt H W Y G} (h : lin K) (r : Chain H W X) :
    lin (fun t => K (chainAppend r t)) := by
  induction r with
  | one d x => exact tl h d x
  | cons d x r ih => exact ih (K := fun t => K (cons d x t)) (tl h d x)
def yon (C : AInfCat O H) (t : Chain H X Y) : B H X Y :=
  ⟨fun r => s ((chainDeg r+1)*chainDeg t) (C.b (chainAppend r t)),
   by intro W; exact signs (K := fun r => C.b (chainAppend r t)) (post (gb C) t) (fun i => (i+1)*chainDeg t)⟩
lemma ym : IsMultiAdd (Hom := H) (Z := Y) (G := fun W => A H W Y) (fun {_} t => yon C t) := by
  have q : ∀ {W U V} (p : OptChain H W U) d (x y : (H U V).Carrier) (t : OptChain H V Y),
      yon C (prependOpt p (appendOpt (one d (x+y)) t)) =
      (A H W Y).add (yon C (prependOpt p (appendOpt (one d x) t))) (yon C (prependOpt p (appendOpt (one d y) t))) := by
    intro W U V p d x y t
    apply ext; intro B r
    simp only [yon, A, before (gb C) r p d t x y, sa]
    rw [de p d (x+y) x, de p d y x]
  refine ⟨q, ?_⟩
  intro W U V p d t
  exact map_zero (AddMonoidHom.mk' (fun x : (H U V).Carrier =>
    (show (A H W Y).Carrier from yon C (prependOpt p (appendOpt (one d x) t)))) (fun x y => q p d x y t))

lemma pap (a : ℤ) (K : Kt H U Y G) (l : L H U W) (r : Chain H W X) (t : Chain H X Y) :
    P a K l (chainAppend r t) = P a (fun u => K (chainAppend u t)) l r +
      P (a+chainDeg r) K (fun u => l (chainAppend r u)) t := by
  induction r generalizing a with
  | one => rfl
  | cons d x r ih => simp only [chainAppend, pc, ih, chainDeg, add_assoc]

abbrev Jt (H : O → O → AbGroup) (X U : O) :=
  ∀ {V B}, Chain H V X → Chain H U B → (H V B).Carrier
def cross (a : ℤ) (F : Jt H X U) (t : Chain H U Y) :
    ∀ {W}, Kt H W Y G → Chain H W X → G.Carrier
  | _, K, one d x => P (d+a) K (F (one d x)) t
  | _, K, cons d x r => P (d+chainDeg r+a) K (F (cons d x r)) t +
      s d (cross a F t (fun u => K (cons d x u)) r)
lemma iap (K : Kt H W Y G) (r : Chain H W X) (t : Chain H X Y) :
    I C K (chainAppend r t) = I C (fun u => K (chainAppend u t)) r +
      s (chainDeg r) (I C (fun u => K (chainAppend r u)) t) + cross 0 (fun r t => C.b (chainAppend r t)) t K r := by
  induction r with
  | one d x =>
    simp only [chainAppend, ic, io, pc, cross, chainDeg, zero_add, add_zero]; abel
  | cons d x r ih =>
    rw [chainAppend, ic, pc, pap, ih (fun u => K (cons d x u))]
    simp only [chainAppend, ic, pc, chainDeg, cross, zero_add, add_zero, sa, ss]; abel

lemma parity {a b : ℤ} (h : a % 2 = b % 2) (x : G.Carrier) : s a x = s b x := by
  unfold s sgnMul; rw [h]
lemma flipS {a b : ℤ} (h : a % 2 = (b+1) % 2) (x : G.Carrier) : s a x = -s b x :=
  (parity h x).trans (sn b x)
def part (a : ℤ) (F : Jt H X U) (t : Chain H U Y) : M H X Y :=
  fun r => s ((chainDeg r+1)*(a+chainDeg t)) (F r t)
lemma shift (d a e : ℤ) : (a+1)*d+(e+1)*a = (d+e+1)*a+d := by ring
lemma co {K : Kt H W Y G} (h : lin K) (a : ℤ) (F : Jt H X U)
    (d : ℤ) (x : (H U Y).Carrier) (r : Chain H W X) :
    s ((chainDeg r+1)*(a+d)) (cross a F (one d x) K r) =
      T (a+d+1) (part a F (one d x)) K r := by
  induction r with
  | one e y =>
    simp only [T, part, chainDeg, cross, po, s1 (hd h), add_assoc]
  | cons e y r ih =>
    rw [T, ← ih (K := fun t => K (cons e y t)) (tl h e y) F]
    simp only [part, chainDeg, cross, po, s1 (hd h), sa, ss, shift e (a+d) (chainDeg r)]
    simp only [add_assoc]

lemma cc {K : Kt H W Y G} (h : lin K) (a : ℤ) (F : Jt H X U)
    (d : ℤ) (x : (H U V).Carrier) (t : Chain H V Y) (r : Chain H W X) :
    s ((chainDeg r+1)*(a+d)) (cross a F (cons d x t) K r) =
      T (a+d+1) (part a F (one d x)) (fun u => K (chainAppend u t)) r +
      s ((chainDeg r+1)*(a+d)) (cross (a+d) (fun u v => F u (cons d x v)) t K r) := by
  induction r with
  | one e y =>
    simp only [T, part, chainDeg, cross, pc, chainAppend, sc (hd h), sa, add_assoc]
  | cons e y r ih =>
    have q := congrArg (s ((a+d+1)*e) (G := G)) (ih (K := fun u => K (cons e y u)) (tl h e y) F)
    simp only [sa, ss, shift e (a+d) (chainDeg r)] at q
    simp only [T, part, chainDeg, cross, pc, chainAppend, sc (hd h), sa, ss,
      show ∀ z, z+a+d = z+(a+d) by intro; omega, ← add_assoc (e+chainDeg r) (a+d) 1]
    rw [q]; abel

def splits (a : ℤ) (Lft : ∀ {V}, Chain H U V → B H X V)
    (t : Chain H U Y) := sumFunctorSplits (dg C) (yon C) a Lft t
lemma splitEq (a : ℤ) (F : Jt H X U) (Lft : ∀ {V}, Chain H U V → B H X V)
    (hl : ∀ {V W} (t : Chain H U V) (r : Chain H W X), (Lft t).val r = part a F t r)
    (t : Chain H U Y) (r : Chain H W X) :
    T (a+chainDeg t+1) (Lft t).val C.b r + B.val (splits C a Lft t) r =
      s ((chainDeg r+1)*(a+chainDeg t)) (cross a F t C.b r) := by
  induction t generalizing a with
  | one d x =>
    have he {V} (v : Chain H _ V) : @(Lft v).val = @part O H _ X V a F v := by
      funext; apply hl
    change T (a+d+1) (Lft (one d x)).val C.b r + 0 = _
    simp only [he, chainDeg, co (gb C), add_zero]
  | cons d x t ih =>
    have he {V} (v : Chain H _ V) : @(Lft v).val = @part O H _ X V a F v := by
      funext; apply hl
    have q := ih (a+d) (fun u v => F u (cons d x v)) (fun v => Lft (cons d x v))
      (by intro V W t r; rw [hl]; simp only [part, chainDeg, add_assoc])
    change T (a+(d+chainDeg t)+1) (Lft (cons d x t)).val C.b r +
      (B.val (sgnMul (chainDeg t*(a+d+1)) (A H X _)
        (mul (a+d+1) (yon C t) (Lft (one d x)))) r +
      B.val (splits C (a+d) (fun v => Lft (cons d x v)) t) r) = _
    rw [vs, ← add_assoc a d, add_left_comm, q]
    simp only [mul, yon, he, chainDeg]
    rw [tm _ _ (fun u => C.b (chainAppend u t)) r (fun i => s ((i+1)*chainDeg t)) (fun _ => sa _), ss]
    rw [parity (a := chainDeg t*(a+d+1)+((chainDeg r+(a+d+1)+1)*chainDeg t)) (b := (chainDeg r+1)*chainDeg t) (by
      ring_nf
      omega), ← add_assoc a d, mul_add _ (a+d), add_comm ((chainDeg r+1)*(a+d)),
      ← ss, ← ss, cc (gb C) a F d x t r, sa]

lemma feq (t : Chain H X Y) (r : Chain H W X) :
    (D C (chainDeg t+1) (yon C t)).val r + B.val (splits C 0 (yon C) t) r =
      B.val (I C (G := A H X Y) (yon C) t) r := by
  have q := splitEq C 0 (fun u v => C.b (chainAppend u v)) (yon C)
    (by intro V W t r; simp only [yon, part, zero_add]) t r
  simp only [zero_add] at q
  have z : I C C.b (chainAppend r t) = 0 := C.stasheff _
  rw [iap] at z
  have p := imap C (G := A H X Y) (yon C) t (fun _ f => B.val f r) (fun _ _ _ => rfl)
  unfold D
  rw [← p]
  change T (chainDeg t+1) (yon C t).val C.b r + s (chainDeg t+1+1) (I C (yon C t).val r) +
    B.val (splits C 0 (yon C) t) r = I C (fun u => (yon C u).val r) t
  rw [add_right_comm, q]
  simp only [yon]
  rw [imap C (fun u => C.b (chainAppend u t)) r (fun i => s ((i+1)*chainDeg t)) (fun _ => sa _),
    imap C (fun u => C.b (chainAppend r u)) t (fun i => s ((chainDeg r+1)*i)) (fun _ => sa _),
    ss, parity (a := chainDeg t+1+1+(chainDeg r+1+1)*chainDeg t)
      (b := (chainDeg r+1)*chainDeg t) (by ring_nf; omega), ← sa]
  have w := congrArg (s ((chainDeg r+1)*chainDeg t) (G := H W Y)) z
  simp only [sa, ss, sz] at w
  rw [add_comm] at w
  rw [sa, eq_sub_of_add_eq w]
  rw [flipS (a := (chainDeg r+1)*chainDeg t+chainDeg r) (b := (chainDeg r+1)*(chainDeg t+1))
    (by ring_nf; omega)]
  abel

def functorY : AInfFunctorToDG C (dg C) where
  map := yon C
  map_multiAdd := ym C
  functor_eq t := ext fun r => feq C t r

def e (X : O) : Chain H X X := one (-1) (C.unit X)
def ev (f : B H X Y) := f.val (e C X)
def ht (k : ℤ) (f : B H X Y) : B H X Y :=
  ⟨fun r => s (chainDeg r+k+1) (f.val (chainAppend r (e C X))), by
    intro W
    exact signs (K := fun r => f.val (chainAppend r (e C X))) (post f.ok _) (fun i => i+k+1)⟩
lemma z1 (h : lin K) (i : ℤ) : K (one i 0) = 0 :=
  map_zero (AddMonoidHom.mk' (fun y => K (one i y)) (h1 (hd h) i))
lemma evD (d : ℤ) (f : B H X Y) : ev C (D C (d+1) f) = C.b (one d (ev C f)) := by
  have q : C.b (one (-1) (C.unit X)) = 0 := C.b_one_unit _
  simp only [ev, e, D, T, io, q, z1 f.ok, sz, add_zero, show (-1:ℤ)+(d+1) = d by omega]
lemma evY (d : ℤ) (x : (H X Y).Carrier) : ev C (yon C (one d x)) = x := by
  simp [ev, e, yon, chainDeg, chainAppend, C.b_two_unit_left, so]
lemma pos (r : Chain H W X) : 1 ≤ chainLen r := by
  cases r <;> simp [chainLen]
lemma endUnit (d : ℤ) (x : (H W V).Carrier) (r : Chain H V X) :
    C.b (chainAppend (cons d x r) (e C X)) = 0 := by
  apply C.b_higher_unit (.some (cons d x r)) (.nil X)
  have p := pos r
  have q : ∀ {A}, ∀ t : Chain H A X, chainLen (chainAppend t (e C X)) = chainLen t + 1 := by
    clear p r
    intro A t
    induction t <;> simp_all only [chainAppend, chainLen, e]
  change 3 ≤ chainLen (chainAppend (cons d x r) (e C X))
  rw [q, chainLen]; omega
lemma cu (h : lin K) (r : Chain H W X) :
    cross 0 (fun u v => C.b (chainAppend u v)) (e C X) K r = s (chainDeg r+1) (K r) := by
  induction r with
  | one d x =>
    have q : C.b (cons d x (one (-1) (C.unit _))) = s (d+1) x := by
      rw [sn]; exact C.b_two_unit_right d x
    simp only [e, cross, po, chainAppend, chainDeg, q, s1 (hd h), add_zero,
      show d+(-1)+1 = d by omega]
  | cons d x r ih =>
    rw [cross, show e C _ = one (-1) (C.unit _) from rfl, po]
    rw [← show e C _ = one (-1) (C.unit _) from rfl, endUnit, z1 h, zero_add,
      ih (K := fun t => K (cons d x t)) (tl h d x), ss, chainDeg, add_assoc]
lemma iu (h : lin K) (r : Chain H W X) :
    I C K (chainAppend r (e C X)) = I C (fun u => K (chainAppend u (e C X))) r +
      s (chainDeg r+1) (K r) := by
  rw [iap, cu C h]
  have z : C.b (one (-1) (C.unit X)) = 0 := C.b_one_unit _
  have q := z1 (K := fun u => K (chainAppend r u)) (before h r) (-1+1)
  simp only [e, io, z, q, sz, add_zero]
lemma tu {K : Kt H W Y G} (h : lin K) (d : ℤ) (f : B H X Y) (r : Chain H W X) :
    T d (ht C (d+1) f).val K r =
      s (chainDeg r+d) (T (d+1) f.val K (chainAppend r (e C X))) +
      s ((chainDeg r+1)*d+1) (K (chainAppend r (one d (ev C f)))) := by
  induction r with
  | one i x =>
    simp only [ht, chainAppend, e, ev, T, chainDeg, s1 (hd h), sa, ss]
    rw [parity (a := i+(d+1)+1) (b := i+d) (by omega),
      show i+(-1)+(d+1) = i+d by omega, show (-1:ℤ)+(d+1) = d by omega,
      parity (a := i+d+(d+1)*i) (b := (i+1)*d) (by ring_nf; omega), sn ((i+1)*d)]
    abel
  | cons i x r ih =>
    rw [T, ih (K := fun u => K (cons i x u)) (tl h i x) f, chainAppend, T]
    simp only [ht, s1 (hd h), chainAppend, sa, ss, chainDeg, deg]
    rw [show chainDeg (e C _) = -1 from rfl,
      show i+(chainDeg r+ -1)+(d+1) = i+chainDeg r+d by omega,
      parity (a := i+chainDeg r+(d+1)+1) (b := i+chainDeg r+d) (by omega),
      parity (a := d*i+(chainDeg r+d)) (b := i+chainDeg r+d+(d+1)*i) (by ring_nf; omega),
      show d*i+((chainDeg r+1)*d+1) = (i+chainDeg r+1)*d+1 by ring, add_assoc (s _ _)]
lemma retract (d : ℤ) (f : B H X Y) (r : Chain H W X) :
    (D C d (ht C (d+1) f)).val r + (ht C (d+1+1) (D C (d+1) f)).val r =
      f.val r + -(yon C (one d (ev C f))).val r := by
  unfold D
  dsimp only
  rw [tu C (gb C)]
  simp only [ht, yon, chainDeg]
  rw [imap C (fun u => f.val (chainAppend u (e C X))) r (fun i => s (i+(d+1)+1)) (fun _ => sa _),
    iu C f.ok]
  simp only [sa, ss]
  rw [sn ((chainDeg r+1)*d),
    flipS (a := chainDeg r+(d+1+1)+1) (b := chainDeg r+d) (by omega),
    flipS (a := d+1+(chainDeg r+1+(d+1)+1)) (b := chainDeg r+(d+1+1)+1+(d+1+1)) (by omega),
    parity (a := chainDeg r+(d+1+1)+1+(d+1+1+(chainDeg r+1))) (b := 0) (by omega), so]
  abel

variable (R : DGCategory O H)
def op : ∀ {X Y}, Chain H X Y → (H X Y).Carrier
  | _, _, one d x => R.diff (d+1) x
  | _, _, cons d x (one j y) => s ((d+1)*j) (R.comp (j+1) (d+1) y x)
  | _, _, cons _ _ (cons ..) => 0
lemma high (t : Chain H X Y) (h : 3 ≤ chainLen t) : op R t = 0 := by
  cases t with
  | one => simp [chainLen] at h
  | cons _ _ t => cases t <;> first | rfl | simp [chainLen] at h
lemma opLin : lin (X := Y) (W := X) (H := H) (G := H X Y) (op R) := by
  intro U p V d t x y
  cases p with
  | nil =>
    cases t with
    | nil => exact R.diff_add _ _ _
    | some t =>
      cases t with
      | one j z =>
        simp only [prependOpt, appendOpt, chainAppend, op]
        change s _ (R.comp _ _ _ ((H _ _).add x y)) = _
        rw [R.comp_add_right]; exact sa _ _ _
      | cons => exact (add_zero _).symm
  | some p =>
    cases p with
    | cons _ _ r => cases r <;> simp only [prependOpt, chainAppend, op, add_zero]
    | one j z =>
      cases t with
      | some => exact (add_zero _).symm
      | nil =>
        simp only [prependOpt, appendOpt, chainAppend, op]
        change s _ (R.comp _ _ ((H _ _).add x y) _) = _
        rw [R.comp_add_left]; exact sa _ _ _
lemma multi : IsMultiAdd (Hom := H) (Z := Y) (G := fun W => H W Y) (op R) := by
  refine ⟨fun p d x y r => opLin R p d r x y, ?_⟩
  intro W A B p d r
  exact map_zero (AddMonoidHom.mk' (fun x : (H A B).Carrier =>
    op R (prependOpt p (appendOpt (one d x) r))) (opLin R p d r))
def J (K : Kt H W X G) (r : Chain H W X) := sumInner (op R) K r
lemma jc (K : Kt H W X G) (d : ℤ) (x : (H W V).Carrier) (r : Chain H V X) :
    J R K (cons d x r) = P 0 K (op R) (cons d x r) + s d (J R (fun t => K (cons d x t)) r) := rfl
lemma jo (K : Kt H W X G) (d : ℤ) (x : (H W X).Carrier) :
    J R K (one d x) = K (one (d+1) (op R (one d x))) := rfl
lemma pz (a : ℤ) (l : L H U W) (r : Chain H W X) :
    P a (fun _ => (0 : G.Carrier)) l r = 0 := by
  induction r generalizing a with
  | one => rfl
  | cons _ _ _ ih => rw [pc, ih, add_zero]
lemma jz (r : Chain H W X) : J R (fun _ => (0 : G.Carrier)) r = 0 := by
  induction r with
  | one => rfl
  | cons _ _ _ ih => rw [jc, pz, ih, sz, add_zero]
lemma pzl {K : Kt H U X G} (h : lin K) (a : ℤ) (r : Chain H W X) :
    P a K (fun _ => 0) r = 0 := by
  apply add_left_cancel (a := P a (W := W) K (fun _ => 0) r)
  rw [← pl (hd h)]
  simp only [add_zero]
lemma op3 (i j : ℤ) (x : (H W U).Carrier) (y : (H U V).Carrier) (r : Chain H V X) :
    op R (cons i x (cons j y r)) = 0 := rfl
lemma op0 (i : ℤ) (r : Chain H V X) : op R (cons (X := W) i 0 r) = 0 :=
  map_zero (AddMonoidHom.mk' (fun y => op R (cons i y r)) (hc (hd (opLin R)) i r))
lemma big (i j k : ℤ) (x : (H W U).Carrier) (y : (H U V).Carrier) (z : (H V X).Carrier)
    (r : Chain H X Y) : J R (op R) (cons i x (cons j y (cons k z r))) = 0 := by
  simp only [jc, pc, op3 R, op0 R, pz, jz, sz, add_zero, zero_add]
  rw [pzl (opLin R), pzl (tl (opLin R) i x), sz, add_zero]
lemma ds (i a : ℤ) (x : (H W X).Carrier) : R.diff i (s a x) = s a (R.diff i x) :=
  sm (f := R.diff i) (R.diff_add i) a x
lemma ls (i j a : ℤ) (y : (H X Y).Carrier) (x : (H W X).Carrier) :
    R.comp j i (s a y) x = s a (R.comp j i y x) :=
  sm (f := fun z => R.comp j i z x) (fun _ _ => R.comp_add_left ..) a y
lemma rs (i j a : ℤ) (y : (H X Y).Carrier) (x : (H W X).Carrier) :
    R.comp j i y (s a x) = s a (R.comp j i y x) :=
  sm (f := R.comp j i y) (R.comp_add_right j i y) a x
lemma small (i j : ℤ) (x : (H W X).Carrier) (y : (H X Y).Carrier) :
    J R (op R) (cons i x (one j y)) = 0 := by
  simp only [jc, jo, pc, po, op, zero_add, ds, ss]
  have q : R.diff (i+1+(j+1)) (R.comp (j+1) (i+1) y x) =
    R.comp (j+1+1) (i+1) (R.diff (j+1) y) x + s (j+1) (R.comp (j+1) (i+1+1) y (R.diff (i+1) x)) :=
    R.leibniz .. 
  rw [show i+j+1+1 = i+1+(j+1) by omega, q, sa, ss,
    flipS (a := (i+1)*j+(j+1)) (b := (i+1+1)*j) (by ring_nf),
    flipS (a := i+(i+1)*(j+1)) (b := (i+1)*j) (by ring_nf; omega)]
  abel
lemma three (i j k : ℤ) (x : (H W U).Carrier) (y : (H U V).Carrier) (z : (H V X).Carrier) :
    J R (op R) (cons i x (cons j y (one k z))) = 0 := by
  simp only [jc, jo, pc, po, op, zero_add, ls, rs, ss]
  rw [show R.diff (i+j+k+1+1) (0 : (H W X).Carrier) = 0 from R.diff_zero _, sz, add_zero, add_zero, ss,
    show i+j+1+1 = i+1+(j+1) by omega, show j+k+1+1 = j+1+(k+1) by omega, R.comp_assoc,
    flipS (a := i+((i+1)*(j+k+1)+(j+1)*k)) (b := (i+j+1+1)*k+(i+1)*j) (by ring_nf; omega)]
  abel
lemma st (t : Chain H W Y) : J R (op R) t = 0 := by
  cases t with
  | one => exact R.diff_sq ..
  | cons i x t =>
    cases t with
    | one => exact small R ..
    | cons j y t =>
      cases t with
      | one => exact three R ..
      | cons => exact big R ..

def embed : AInfCat O H where
  b := op R
  b_multiAdd := multi R
  stasheff := st R
  unit := R.id
  b_one_unit X := by
    change R.diff (-1+1) (R.id X) = _
    rw [neg_add_cancel, R.diff_id]
  b_two_unit_left d x := by
    simp only [op, neg_add_cancel, zero_mul, so, R.comp_id_right]
  b_two_unit_right d x := by
    simp only [op, neg_add_cancel, R.comp_id_left]
    exact flipS (b := d) (by ring_nf; omega) _
  b_higher_unit _ _ h := high R _ h
lemma binary (i j : ℤ) (x : (H W X).Carrier) (y : (H X Y).Carrier) :
    (embed R).b (cons i x (one j y)) =
      -s (i+(i+1)*(j+1)) (R.comp (j+1) (i+1) y x) := by
  exact flipS (a := (i+1)*j) (b := i+(i+1)*(j+1)) (by ring_nf; omega) _
end Bar

open Bar in
theorem OMA.solution : type_of% @OMA.S_mo_249303.main := by
  constructor
  · intro O H C
    refine ⟨A H, dg C, functorY C, ev C, ht C, ?_, ?_, ?_, ?_⟩
    · intros; rfl
    · intro X Y d f; exact evD C d f
    · intro X Y d x; exact evY C d x
    · intro X Y d f; exact Bar.ext fun r => retract C d f r
  · intro O H R
    exact ⟨embed R, fun _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => binary R, fun _ _ => high R⟩

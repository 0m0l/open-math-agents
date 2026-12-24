import OMAStatements.S_mo_307436
import Mathlib.Algebra.Ring.MinimalAxioms
import Mathlib.Algebra.Module.MinimalAxioms
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

namespace Quantum
open OMA.S_mo_307436

abbrev ringOf {R : Type} {z o : R} {A M : R → R → R} {N : R → R}
    (h : IsCommRing R z o A N M) : CommRing R := by
  letI : Zero R := ⟨z⟩
  letI : One R := ⟨o⟩
  letI : Add R := ⟨A⟩
  letI : Neg R := ⟨N⟩
  letI : Mul R := ⟨M⟩
  exact CommRing.ofMinimalAxioms h.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2.1
    h.2.2.2.2.2.1 h.2.2.2.2.2.2.1 h.2.2.2.2.2.2.2

abbrev groupOf {R V : Type} {o : R} {A M : R → R → R} {z : V}
    {B : V → V → V} {N : V → V} {S : R → V → V}
    (h : IsRModule R o A M V z B N S) : AddCommGroup V := by
  letI : Zero V := ⟨z⟩
  letI : Add V := ⟨B⟩
  letI : Neg V := ⟨N⟩
  letI := AddGroup.ofLeftAxioms h.1 h.2.2.1 h.2.2.2.1
  exact { add_comm := h.2.1 }

variable {R V : Type} [CommRing R] [AddCommGroup V]

abbrev modOf {S : R → V → V}
    (h : IsRModule R 1 (· + ·) (· * ·) V 0 (· + ·) Neg.neg S) : Module R V := by
  letI : SMul R V := ⟨S⟩
  have k := h.2.2.2.2
  exact Module.ofMinimalAxioms k.1 k.2.1 k.2.2.1 k.2.2.2

variable [Module R V] {q t : R} {l : ℕ}

lemma rp (x : R) (n : ℕ) : rpow 1 (· * ·) x n = x ^ n := by
  induction n with
  | zero => simp [rpow]
  | succ n ih => rw [rpow, ih, pow_succ]

def gs (x : R) := geomSum 0 1 (· + ·) (· * ·) x

lemma gs_next (x : R) (n : ℕ) : gs x (n+1) = gs x n + x ^ n := by
  simp only [gs, geomSum, rp]

lemma gs_step (x : R) (n : ℕ) : gs x (n+1) = 1 + x * gs x n := by
  induction n with
  | zero => simp [gs, geomSum, rpow]
  | succ n ih =>
    rw [gs_next, pow_succ]
    conv_lhs => rw [ih]
    rw [gs_next]
    ring

lemma inverse_data {x y : R} (h : x*y = 1) (p : x ^ l = 1) (g : gs x l = 0) :
    y ^ l = 1 ∧ gs y l = 0 := by
  have H (n : ℕ) : x ^ n * gs y n = x * gs x n := by
    induction n with
    | zero => simp [gs, geomSum]
    | succ n ih =>
      rw [gs_step, gs_next, pow_succ]
      calc
        _ = x ^ n * x + (x*y) * (x ^ n * gs y n) := by ring
        _ = _ := by rw [h, ih]; ring
  have a := H l
  rw [p, g, one_mul, mul_zero] at a
  exact ⟨by simpa [p] using (show x^l * y^l = 1 by rw [← mul_pow, h, one_pow]), a⟩

lemma sqinv (h : q*t = 1) : q*q*(t*t) = 1 := by
  rw [show q*q*(t*t) = (q*t)^2 by ring, h, one_pow]

omit [AddCommGroup V] in
lemma inter {W : Type} {X : V → V} {Y : W → W} {P : V → W}
    (h : ∀ v, P (X v) = Y (P v)) (n : ℕ) (v : V) :
    P (iterOp X n v) = iterOp Y n (P v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iterOp, h, ih, iterOp]

lemma move (A B : V →ₗ[R] V) (x : R) (h : ∀ v, A (B v) = x • B (A v))
    (n : ℕ) (v : V) :
    A (iterOp B n v) = x ^ n • iterOp B n (A v) := by
  induction n with
  | zero => simp [iterOp]
  | succ n ih => rw [iterOp, h, ih, map_smul, smul_smul, pow_succ', iterOp]

lemma move' (A B : V →ₗ[R] V) (x : R) (h : ∀ v, A (B v) = x • B (A v))
    (n : ℕ) (v : V) :
    iterOp A n (B v) = x ^ n • B (iterOp A n v) := by
  induction n with
  | zero => simp [iterOp]
  | succ n ih => rw [iterOp, ih, map_smul, h, smul_smul, pow_succ, iterOp]

lemma bracket (X Y K L : V →ₗ[R] V) (x y d : R)
    (hx : ∀ v, K (X v) = x • X (K v)) (hy : ∀ v, L (X v) = y • X (L v))
    (hd : ∀ v, d • (X (Y v) - Y (X v)) = K v - L v)
    (gx : gs x l = 0) (gy : gs y l = 0) (hl : 0 < l) (v : V) :
    d • (iterOp X l (Y v) - Y (iterOp X l v)) = 0 := by
  have H (n : ℕ) : d • (iterOp X (n+1) (Y v) - Y (iterOp X (n+1) v)) =
      gs x (n+1) • iterOp X n (K v) - gs y (n+1) • iterOp X n (L v) := by
    induction n with
    | zero => simpa [iterOp, gs, geomSum, rpow] using hd v
    | succ n ih =>
      rw [iterOp]
      conv_lhs => rhs; arg 2; rw [iterOp]
      rw [← sub_add_sub_cancel _ (X (Y (iterOp X (n+1) v))), smul_add, hd,
        ← map_sub, ← map_smul, ih, map_sub, map_smul, map_smul,
        move K X x hx, move L X y hy, gs_next x (n+1), gs_next y (n+1)]
      simp only [iterOp, add_smul]
      abel
  obtain _ | n := l
  · omega
  · simpa only [gx, gy, zero_smul, sub_zero] using H n

def lin (f : V → V) (h : IsRLinear (· + ·) (· • ·) (· + ·) (· • ·) (R := R) f) :
    V →ₗ[R] V where
  toFun := f
  map_add' := h.1
  map_smul' := h.2

lemma inv_move (K L X : V →ₗ[R] V) (x y : R) (h : x*y = 1)
    (a : ∀ v, K (L v) = v) (b : ∀ v, L (K v) = v)
    (c : ∀ v, K (X v) = x • X (K v)) (v : V) :
    L (X v) = y • X (L v) := by
  apply Function.LeftInverse.injective (show Function.LeftInverse L K from b)
  rw [a, map_smul, c, a, smul_smul, mul_comm, h, one_smul]

lemma center (E F K L : V →ₗ[R] V) (h : q*t = 1)
    (a : ∀ v, K (L v) = v) (b : ∀ v, L (K v) = v)
    (e : ∀ v, K (E v) = (q*q) • E (K v))
    (f : ∀ v, K (F v) = (t*t) • F (K v))
    (r : ∀ v, (q-t) • (E (F v) - F (E v)) = K v - L v) :
    let C := fun v => ((q-t)*(q-t)) • F (E v) + (q • K v + t • L v)
    let D := fun v => ((q-t)*(q-t)) • E (F v) + (t • K v + q • L v)
    (∀ v, C v = D v) ∧ (∀ v, C (E v) = E (C v)) ∧ (∀ v, C (F v) = F (C v)) ∧
    (∀ v, C (K v) = K (C v)) ∧ (∀ v, C (L v) = L (C v)) ∧
    (∀ n : ℕ, 0 < n → rpow 1 (· * ·) (q*q) n = 1 → gs (q*q) n = 0 →
      (∀ v, iterOp K n (E v) = E (iterOp K n v)) ∧
      (∀ v, iterOp K n (F v) = F (iterOp K n v)) ∧
      (∀ v, iterOp K n (K v) = K (iterOp K n v)) ∧
      (∀ v, iterOp K n (L v) = L (iterOp K n v)) ∧
      (∀ v, K (iterOp E n v) = iterOp E n (K v)) ∧
      (∀ v, K (iterOp F n v) = iterOp F n (K v)) ∧
      (∀ v, (q-t) • (iterOp E n (F v) - F (iterOp E n v)) = 0) ∧
      (∀ v, (q-t) • (E (iterOp F n v) - iterOp F n (E v)) = 0)) := by
  intro C D
  have ht := sqinv h
  have le' := inv_move K L E _ _ ht a b e
  have lf := inv_move K L F _ _ ((mul_comm _ _).trans ht) a b f
  have u : t * (q*q) = q := by rw [← mul_assoc, mul_comm t, h, one_mul]
  have w : q * (t*t) = t := by rw [← mul_assoc, h, one_mul]
  have cd (v : V) : C v = D v := by
    have H := r v
    rw [smul_sub, sub_eq_iff_eq_add] at H
    dsimp [C, D]
    rw [mul_smul, mul_smul, H]
    module
  have ck (v : V) : C (K v) = K (C v) := by
    dsimp [C]
    have k : K (F (E v)) = F (E (K v)) := by
      rw [f, e, map_smul, smul_smul, mul_comm, ht, one_smul]
    rw [map_add, map_smul, k, map_add, map_smul, map_smul, a, b]
  refine ⟨cd, ?_, ?_, ck, ?_, ?_⟩
  · intro v
    rw [cd (E v)]
    dsimp [C, D]
    rw [e, le', smul_smul, smul_smul, u, w, map_add, map_add, map_smul, map_smul, map_smul]
  · intro v
    rw [cd v]
    dsimp [C, D]
    rw [f, lf, smul_smul, smul_smul, u, w, map_add, map_add, map_smul, map_smul, map_smul]
  · intro v
    apply Function.LeftInverse.injective (show Function.LeftInverse L K from b)
    rw [← ck, a, a]
  · intro n hn p g
    rw [rp] at p
    obtain ⟨pt, gt⟩ := inverse_data ht p g
    refine ⟨fun v => by rw [move' K E _ e, p, one_smul],
      fun v => by rw [move' K F _ f, pt, one_smul],
      fun v => (inter (X := K) (Y := K) (P := K) (fun _ => rfl) n v).symm,
      fun v => (inter (X := K) (Y := K) (P := L) (fun u => (b u).trans (a u).symm) n v).symm,
      fun v => by rw [move K E _ e, p, one_smul],
      fun v => by rw [move K F _ f, pt, one_smul],
      bracket E F K L _ _ _ e le' r g gt hn, ?_⟩
    intro v
    have H := bracket F E L K _ _ (q-t) lf f
      (fun z => by rw [← neg_sub (α := V), smul_neg, r, neg_sub]) g gt hn v
    rw [← neg_sub (α := V), smul_neg, H, neg_zero]

lemma separate {U : Type} [SMul R U] (P : U → V) (x y : R)
    (h : ∀ (c : R) v, P (c • v) = c • P v)
    (e : ∀ v, P (x • v) = y • P v) (ne : x ≠ y)
    (tf : ∀ (c : R) (v : V), c • v = 0 → c = 0 ∨ v = 0) (v : U) : P v = 0 := by
  apply (tf (x-y) (P v) _).resolve_left (sub_ne_zero.mpr ne)
  rw [sub_smul, ← h, e, sub_self]


variable {m : ℕ} {d b c : R}

abbrev W (R : Type) (m l : ℕ) := Fin m → Fin l → R

def first {n : ℕ} (h : 0 < n) : Fin n := ⟨0,h⟩
def last {n : ℕ} (h : 0 < n) : Fin n := ⟨n-1, by omega⟩
def prev {n : ℕ} (i : Fin n) : Fin n := ⟨i.val-1, by omega⟩

def F (a : R) (h : 0 < l) (v : W R m l) : W R m l :=
  vmlF 0 (· + ·) (· * ·) a h v

def K (t b : R) (v : W R m l) : W R m l :=
  vmlK 1 (· * ·) t b v

def E (s : ℕ → R) (v : W R m l) : W R m l :=
  fun i j => if h : j.val + 1 < l then s (j.val+1) * v i ⟨_,h⟩ else 0

def coeff (q t d b c : R) := vmlCoeff 0 1 (· + ·) Neg.neg (· * ·) q t d b c

lemma kval (v : W R m l) (i : Fin m) (j : Fin l) :
    K t b v i j = b * (t*t)^j.val * v i j := by
  simp only [K, vmlK, rp]

lemma fval (a : R) (h : 0 < l) (v : W R m l) (i : Fin m) (j : Fin l) :
    F a h v i j = if j.val = 0 then
      a * v i (last h) + (if i.val = 0 then 0 else v (prev i) (last h))
      else v i (prev j) := rfl

lemma coeff_data (hq : q*t = 1) (hd : (q-t)*d = 1)
    (p : (q*q)^l = 1) (g : gs (q*q) l = 0) (b c : R) :
    let s := coeff q t d b c
    s 0 = 0 ∧ s l = 0 ∧
    ∀ j, (q-t)*(s (j+1) - s j) = b*(t*t)^j - c*(q*q)^j := by
  have H (j : ℕ) : coeff q t d b c j = d * (b * gs (t*t) j - c * gs (q*q) j) := by
    induction j with
    | zero => simp [coeff, vmlCoeff, vmlCoeffSum, gs, geomSum]
    | succ j ih =>
      rw [gs_next, gs_next]
      simp only [coeff, vmlCoeff, vmlCoeffSum, rp] at ih ⊢
      rw [mul_add d, ih]
      ring
  obtain ⟨_, gt⟩ := inverse_data (sqinv hq) p g
  dsimp only
  refine ⟨by simp [H, gs, geomSum], by simp [H, gt, g], ?_⟩
  intro j
  rw [H, H, gs_next, gs_next, ← mul_sub, ← mul_assoc, hd]
  ring

lemma flin (a : R) (h : 0 < l) :
    IsRLinear (R := R) (· + ·) (· • ·) (· + ·) (· • ·) (F (m := m) a h) := by
  constructor
  · intro u v
    funext i j
    simp only [Pi.add_apply, fval]
    split_ifs <;> ring
  · intro x v
    funext i j
    simp only [Pi.smul_apply, smul_eq_mul, fval]
    split_ifs <;> ring

lemma klin (t b : R) :
    IsRLinear (R := R) (· + ·) (· • ·) (· + ·) (· • ·) (K (m := m) (l := l) t b) := by
  constructor <;> intro u v <;> funext i j <;>
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, kval] <;> ring

lemma elin (s : ℕ → R) :
    IsRLinear (R := R) (· + ·) (· • ·) (· + ·) (· • ·) (E (m := m) (l := l) s) := by
  constructor <;> intro u v <;> funext i j <;>
    simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, E] <;> split <;> ring

lemma ki (hq : q*t = 1) (hb : b*c = 1) (v : W R m l) : K t b (K q c v) = v := by
  funext i j
  rw [kval, kval, ← mul_assoc, mul_mul_mul_comm b _ c, hb, ← mul_pow,
    mul_comm (t*t), sqinv hq, one_pow, one_mul, one_mul]

lemma ke (hq : q*t = 1) (s : ℕ → R) (b : R) (v : W R m l) :
    K t b (E s v) = (q*q) • E s (K t b v) := by
  funext i j
  simp only [kval, E, Pi.smul_apply, smul_eq_mul]
  split
  · rw [pow_succ]
    conv_lhs => rw [← one_mul (b * _ * _), ← sqinv hq]
    ring
  · simp

lemma kf (pt : (t*t)^l = 1) (a b : R) (hl : 0 < l) (v : W R m l) :
    K t b (F a hl v) = (t*t) • F a hl (K t b v) := by
  funext i j
  simp only [kval, fval, Pi.smul_apply, smul_eq_mul]
  by_cases hj : j.val = 0
  · have H : (t*t)^(last hl).val * (t*t) = 1 := by
      rw [← pow_succ, show (last hl).val + 1 = l by unfold last; dsimp; omega, pt]
    simp only [hj, pow_zero, if_true, mul_one]
    conv_lhs => rw [← one_mul (b * _), ← H]
    split <;> ring
  · have H : (t*t)^j.val = (t*t)^(prev j).val * (t*t) := by
      rw [← pow_succ, show (prev j).val + 1 = j.val by unfold prev; dsimp; omega]
    simp only [if_neg hj, H]
    ring

lemma ef (s : ℕ → R) (s0 : s 0 = 0) (sl : s l = 0) (a : R) (hl : 0 < l)
    (v : W R m l) (i : Fin m) (j : Fin l) :
    E s (F a hl v) i j - F a hl (E s v) i j =
      (s (j.val+1) - s j.val) * v i j := by
  rw [sub_mul]
  congr 1
  · unfold E
    split
    · simp [fval, prev]
    · rename_i h
      rw [show j.val + 1 = l by omega, sl, zero_mul]
  · rw [fval]
    by_cases hj : j.val = 0
    · have h : ¬ (last hl).val + 1 < l := by unfold last; dsimp; omega
      simp [hj, E, h, s0]
    · have h : (prev j).val + 1 = j.val := by unfold prev; dsimp; omega
      rw [if_neg hj]
      unfold E
      rw [dif_pos (show (prev j).val + 1 < l by omega)]
      exact congrArg₂ (· * ·) (congrArg s h) (congrArg (v i) (Fin.ext h))

lemma rep (hq : q*t = 1) (hd : (q-t)*d = 1) (p : (q*q)^l = 1)
    (g : gs (q*q) l = 0) (hl : 0 < l) (hb : b*c = 1) (a : R) :
    IsUqSl2Module 1 (· + ·) Neg.neg (· * ·) q t (0 : W R m l)
      (· + ·) Neg.neg (· • ·) (E (coeff q t d b c)) (F a hl) (K t b) (K q c) := by
  refine ⟨⟨add_assoc, add_comm, zero_add, neg_add_cancel, smul_add, add_smul,
    mul_smul, one_smul _⟩, elin _, flin _ _, klin _ _, klin _ _, ki hq hb,
    ki ((mul_comm _ _).trans hq) ((mul_comm _ _).trans hb), ke hq _ _,
    kf (inverse_data (sqinv hq) p g).1 _ _ _, ?_⟩
  intro v
  obtain ⟨s0, sl, hs⟩ := coeff_data hq hd p g b c
  funext i j
  simp only [Pi.smul_apply, smul_eq_mul, Pi.add_apply, Pi.neg_apply, Pi.sub_apply, ← sub_eq_add_neg, kval]
  rw [ef _ s0 sl, ← mul_assoc, hs, sub_mul]

def N (v : W R m l) : W R m l :=
  fun i j => if i.val = 0 then 0 else v (prev i) j

lemma itadd {U : Type} (f : U → U) (x y : ℕ) (v : U) :
    iterOp f (x+y) v = iterOp f x (iterOp f y v) := by
  induction x with
  | zero => rw [zero_add, iterOp]
  | succ x ih => rw [Nat.succ_add, iterOp, ih, iterOp]

lemma cycleF (a : R) (hl : 0 < l) (v : W R m l) :
    iterOp (F a hl) l v = a • v + N v := by
  have shift (n : ℕ) (u : W R m l) (i : Fin m) (x y : Fin l)
      (h : x.val + n = y.val) : iterOp (F a hl) n u i y = u i x := by
    induction n generalizing y with
    | zero =>
      have : x = y := Fin.ext h
      rw [this, iterOp]
    | succ n ih =>
      rw [iterOp, fval, if_neg (by omega)]
      apply ih
      unfold prev
      dsimp
      omega
  funext i j
  let k := l - 1 - j.val
  have p : j.val + k = (last hl).val := by unfold k last; dsimp; omega
  have h (r : Fin m) := shift k v r j (last hl) p
  have e : l = j.val + (k+1) := by unfold k; omega
  calc
    _ = iterOp (F a hl) (j.val + (k+1)) v i j := by rw [← e]
    _ = iterOp (F a hl) (k+1) v i (first hl) := by
      rw [itadd]
      exact shift _ _ _ _ _ (Nat.zero_add _)
    _ = _ := by
      rw [iterOp, fval, if_pos (show (first hl).val = 0 from rfl), h, h]
      rfl

def unitVec (r : Fin m) (s : Fin l) : W R m l :=
  fun i j => if i = r then (if j = s then 1 else 0) else 0

lemma expand (v : W R m l) :
    v = ∑ r : Fin m, ∑ s : Fin l, v r s • unitVec r s := by
  funext i j
  simp [Finset.sum_apply, unitVec, mul_ite]

lemma nextF (a : R) (hl : 0 < l) (r : Fin m) (x y : Fin l)
    (h : x.val+1 = y.val) : F a hl (unitVec r x) = unitVec r y := by
  funext i j
  rw [fval]
  by_cases hj : j.val = 0
  · have ne : last hl ≠ x := by
      unfold last
      simp only [Ne, Fin.ext_iff]
      omega
    have nj : j ≠ y := by intro e; subst j; omega
    simp [hj, unitVec, ne, nj]
  · have he : prev j = x ↔ j = y := by
      simp only [prev, Fin.ext_iff]
      omega
    simp [hj, unitVec, he]

lemma kill (a : R) (hl : 0 < l) (P : W R m l →ₗ[R] W R m l)
    (f : ∀ v, P (F a hl v) = F a hl (P v))
    (h : ∀ r, P (unitVec r (first hl)) = 0) (v : W R m l) : P v = 0 := by
  have H (r : Fin m) (s : Fin l) : P (unitVec r s) = 0 := by
    cases l with
    | zero => omega
    | succ l =>
      induction s using Fin.induction with
      | zero => exact h r
      | succ i ih =>
        rw [← nextF a hl r i.castSucc i.succ rfl, f, ih]
        exact map_zero (lin (R := R) (F a hl) (flin _ _))
  rw [expand v]
  simp [map_sum, H]

lemma nextN (r : Fin m) (s : Fin l) :
    N (unitVec r s : W R m l) =
    if h : r.val+1 < m then unitVec ⟨_,h⟩ s else 0 := by
  funext i j
  unfold N
  by_cases hi : i.val = 0
  · simp [hi]
    split
    · have ne : ∀ h : r.val + 1 < m, i ≠ (⟨_,h⟩ : Fin m) := by
        intro h
        simp only [Ne, Fin.ext_iff]
        omega
      simp [unitVec, ne]
    · rfl
  · rw [if_neg hi]
    split
    · rename_i h
      have e : prev i = r ↔ i = (⟨_,h⟩ : Fin m) := by
        simp only [prev, Fin.ext_iff]
        omega
      simp [unitVec, e]
    · have e : prev i ≠ r := by
        simp only [prev, Ne, Fin.ext_iff]
        omega
      simp [unitVec, e]

lemma commN (a : R) (hl : 0 < l) (P : W R m l →ₗ[R] W R m l)
    (f : ∀ v, P (F a hl v) = F a hl (P v)) (v : W R m l) :
    P (N v) = N (P v) := by
  have H := inter (P := P) (X := F a hl) (Y := F a hl) f l v
  rw [cycleF, cycleF, map_add, map_smul] at H
  exact add_left_cancel H

lemma keigen (q c : R) (hl : 0 < l) (r : Fin m) :
    K q c (unitVec r (first hl)) = c • unitVec r (first hl) := by
  funext i j
  rw [kval]
  by_cases hj : j = first hl
  · subst j
    simp [first]
  · simp [unitVec, hj]

variable [NoZeroDivisors R]

lemma cancelW (x : R) (h : x ≠ 0) {u v : W R m l} (e : x • u = x • v) : u = v := by
  funext i j
  have t := congrFun (congrFun e i) j
  exact sub_eq_zero.mp ((mul_eq_zero.mp (show x * (u i j - v i j) = 0 by
    rw [mul_sub, sub_eq_zero]; exact t)).resolve_left h)

lemma support (hm : 0 < m) (hl : 0 < l) (hc : c ≠ 0)
    (prim : ∀ i j : Fin l, i ≠ j → (q*q)^i.val ≠ (q*q)^j.val)
    (v : W R m l) (hn : N v = 0) (hk : K q c v = c • v) :
    v = v (last hm) (first hl) • unitVec (last hm) (first hl) := by
  funext i j
  by_cases hi : i = last hm
  · subst i
    by_cases hj : j = first hl
    · subst j
      simp [unitVec]
    have ne : (q*q)^j.val ≠ 1 := by simpa [first] using prim j (first hl) hj
    have H := congrFun (congrFun hk (last hm)) j
    rw [kval, Pi.smul_apply, Pi.smul_apply, smul_eq_mul] at H
    have e : (c * ((q*q)^j.val - 1)) * v (last hm) j = 0 := by
      rw [mul_sub, mul_one, sub_mul, H, sub_self]
    have z := (mul_eq_zero.mp e).resolve_left (mul_ne_zero hc (sub_ne_zero.mpr ne))
    simp [unitVec, hj, z]
  · have h : i.val + 1 < m := by
      simp only [last, Fin.ext_iff] at hi
      omega
    have H := congrFun (congrFun hn ⟨_,h⟩) j
    have z : v i j = 0 := by simpa [N, prev] using H
    simp [unitVec, hi, z]

lemma fixes (hm : 0 < m) (hl : 0 < l) (hc : c ≠ 0)
    (prim : ∀ i j : Fin l, i ≠ j → (q*q)^i.val ≠ (q*q)^j.val)
    (a : R) (P : W R m l →ₗ[R] W R m l)
    (f : ∀ v, P (F a hl v) = F a hl (P v))
    (k : ∀ v, P (K q c v) = K q c (P v))
    (idp : ∀ v, P (P v) = P v) (nz : ¬ ∀ v, P v = 0) :
    P (unitVec (last hm) (first hl)) = unitVec (last hm) (first hl) := by
  classical
  let S := Finset.univ.filter (fun r : Fin m => P (unitVec r (first hl)) ≠ 0)
  have ex : S.Nonempty := by
    by_contra he
    apply nz
    apply kill a hl P f
    intro r
    by_contra h
    exact he ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩⟩
  obtain ⟨r, hr, hmax⟩ := Finset.exists_max_image S Fin.val ex
  let u : W R m l := unitVec r (first hl)
  have nu : P u ≠ 0 := (Finset.mem_filter.mp hr).2
  have hn : N (P u) = 0 := by
    rw [← commN a hl P f]
    unfold u
    rw [nextN]
    split
    · rename_i h
      by_contra ne
      have := hmax ⟨_,h⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ne⟩)
      simp at this
    · exact map_zero P
  have hk : K q c (P u) = c • P u := by
    rw [← k]
    unfold u
    rw [keigen, map_smul]
  have e := support hm hl hc prim (P u) hn hk
  have ne : P u (last hm) (first hl) ≠ 0 := by
    intro he
    rw [he, zero_smul] at e
    exact nu e
  apply cancelW _ ne
  rw [← map_smul, ← e, idp]

variable [Nontrivial R]

lemma indecomp (hm : 0 < m) (hl : 0 < l) (hc : c ≠ 0)
    (prim : ∀ i j : Fin l, i ≠ j → (q*q)^i.val ≠ (q*q)^j.val)
    (a : R) (P : W R m l →ₗ[R] W R m l)
    (f : ∀ v, P (F a hl v) = F a hl (P v))
    (k : ∀ v, P (K q c v) = K q c (P v))
    (idp : ∀ v, P (P v) = P v) :
    (∀ v, P v = 0) ∨ ∀ v, P v = v := by
  by_cases nz : ∀ v, P v = 0
  · exact Or.inl nz
  right
  let Q : W R m l →ₗ[R] W R m l := LinearMap.id - P
  have eq (v) : Q v = v - P v := rfl
  have f' (v) : Q (F a hl v) = F a hl (Q v) := by
    rw [eq, eq, f]
    exact (map_sub (lin (R := R) (F a hl) (flin _ _)) v (P v)).symm
  have k' (v) : Q (K q c v) = K q c (Q v) := by
    rw [eq, eq, k]
    exact (map_sub (lin (R := R) (K q c) (klin _ _)) v (P v)).symm
  have idq (v) : Q (Q v) = Q v := by
    rw [eq, eq, map_sub, idp, sub_self, sub_zero]
  have z : ∀ v, Q v = 0 := by
    by_contra nq
    have H := fixes hm hl hc prim a Q f' k' idq nq
    rw [eq, fixes hm hl hc prim a P f k idp nz, sub_self] at H
    have e := congrFun (congrFun H (last hm)) (first hl)
    simp [unitVec] at e
  exact fun v => (sub_eq_zero.mp (show v - P v = 0 from z v)).symm

omit [NoZeroDivisors R] in
lemma nonzeroF (a : R) (hm : 0 < m) (hl : 0 < l) (h : a ≠ 0 ∨ 2 ≤ m) :
    ∃ v : W R m l, iterOp (F a hl) l v ≠ 0 := by
  refine ⟨unitVec (first hm) (first hl), ?_⟩
  rw [cycleF]
  intro e
  rcases h with ha | h2
  · have H := congrFun (congrFun e (first hm)) (first hl)
    simp [unitVec, N, first, ha] at H
  · have H := congrFun (congrFun e ⟨1, h2⟩) (first hl)
    simp [unitVec, N, first, prev] at H

omit [Nontrivial R] [NoZeroDivisors R] in
lemma cycleK (pt : (t*t)^l = 1) (b : R) (v : W R m l) :
    iterOp (K t b) l v = b^l • v := by
  funext i j
  have H (n : ℕ) : iterOp (K t b) n v i j = (b * (t*t)^j.val)^n * v i j := by
    induction n with
    | zero => simp [iterOp]
    | succ n ih => rw [iterOp, kval, ih, pow_succ', ← mul_assoc]
  rw [H, mul_pow, ← pow_mul, Nat.mul_comm, pow_mul, pt, one_pow, mul_one]
  rfl

omit [Nontrivial R] [NoZeroDivisors R] in
lemma scalarF (a : R) (hl : 0 < l) (v : W R 1 l) :
    iterOp (F a hl) l v = a • v := by
  have z : N v = 0 := by
    funext i j
    simp [N]
  rw [cycleF, z, add_zero]

omit [Nontrivial R] in
lemma homzero (hl : 0 < l) (pt : (t*t)^l = 1) (x y a b : R)
    (ne : a ≠ b ∨ x^l ≠ y^l) (P : W R 1 l →ₗ[R] W R 1 l)
    (f : ∀ v, P (F a hl v) = F b hl (P v))
    (k : ∀ v, P (K t x v) = K t y (P v)) (v : W R 1 l) : P v = 0 := by
  have aux (r s : R) (h : r ≠ s) (e : P (r • v) = s • P v) : P v = 0 := by
    apply cancelW (r-s) (sub_ne_zero.mpr h)
    rw [smul_zero, sub_smul, ← map_smul, e, sub_self]
  rcases ne with n | n
  · apply aux a b n
    rw [← scalarF a hl, ← scalarF b hl]
    exact inter (X := F a hl) (Y := F b hl) (P := P) f l v
  · apply aux _ _ n
    rw [← cycleK pt, ← cycleK pt]
    exact inter (X := K t x) (Y := K t y) (P := P) k l v

end Quantum

open Quantum OMA.S_mo_307436

theorem OMA.solution : type_of% @OMA.S_mo_307436.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro R V z o A N M q t Z B T S E F K L hr hq h
    letI := ringOf hr
    letI := groupOf h.1
    letI := modOf (R := R) (V := V) (S := S) h.1
    obtain ⟨_, he, hf, hk, hl, a, b, e, f, r⟩ := h
    exact center (lin (R := R) E he) (lin F hf) (lin K hk) (lin L hl)
      (q := q) (t := t) hq a b e f r
  · intro R U V z o A N M Z B T S W D G H X Y P x y hr hu hv hp e a b ne tf
    letI := ringOf hr.1
    letI := groupOf hv
    letI := modOf (R := R) (V := V) (S := H) hv
    letI : SMul R U := ⟨S⟩
    exact separate P x y hp.2 (fun v => (congrArg P (a v).symm).trans
      ((e v).trans (b (P v)))) ne tf
  · intro R z o A N M q t d l hr hq hd hl2 p g prim
    letI := ringOf hr.1
    letI : Nontrivial R := ⟨⟨o, z, hr.2.1⟩⟩
    letI : NoZeroDivisors R := ⟨fun {x y} => hr.2.2 x y⟩
    have hl : 0 < l := by omega
    have pq : (q*q)^l = 1 := (rp (q*q) l).symm.trans p
    have gg : gs (q*q) l = 0 := g
    have inv : q*t = 1 := hq
    have den : (q-t)*d = 1 := hd
    have distinct (i j : Fin l) (h : i ≠ j) : (q*q)^i.val ≠ (q*q)^j.val := by
      rw [← rp, ← rp]
      exact prim i j h
    constructor
    · intro m hm b c a hb
      have bc : b*c = 1 := hb
      have hc : c ≠ 0 := by
        intro e
        rw [e, mul_zero] at bc
        exact zero_ne_one bc
      refine ⟨rep (m := m) inv den pq gg hl bc a, ?_, nonzeroF a hm hl⟩
      intro P hp idp
      exact indecomp hm hl hc distinct a (lin (R := R) (V := W R m l) P hp.1)
        hp.2.2.1 hp.2.2.2.2 idp
    · intro x u a y v b _ _ ne _ P hp
      have hn : a ≠ b ∨ x^l ≠ y^l := by
        rw [← rp, ← rp]
        exact ne
      exact homzero hl (inverse_data (sqinv inv) pq gg).1 x y a b hn
        (lin (R := R) (V := W R 1 l) P hp.1) hp.2.2.1 hp.2.2.2.1

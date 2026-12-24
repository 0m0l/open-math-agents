import OMAStatements.S_mo_433333
import Mathlib

open OMA.S_mo_433333 Polynomial
namespace Sal

abbrev R := Polynomial ℤ
noncomputable def P : Poly → R
  | [] => 0
  | a :: l => C a + X * P l

lemma pc (l : Poly) (k : ℕ) : (P l).coeff k = polyCoeff l k := by
  induction l generalizing k with
  | nil => simp [P, polyCoeff]
  | cons a l ih =>
    cases k <;> simp only [P, coeff_add, coeff_X_mul, coeff_C, ih] <;> simp [polyCoeff]

lemma pe (a b : Poly) : polyEq a b ↔ P a = P b := by
  simp only [polyEq, ← pc, Polynomial.ext_iff]

lemma ev (l : Poly) (q : ℤ) : polyEval l q = (P l).eval q := by
  induction l <;> simp_all [P, polyEval]

@[simp] lemma pa (a b : Poly) : P (polyAdd a b) = P a + P b := by
  induction a generalizing b with
  | nil => simp [polyAdd, P]
  | cons a l ih =>
    cases b <;> simp [polyAdd, P, ih] <;> ring

lemma ps (a : ℤ) (l : Poly) : P (polyScale a l) = C a * P l := by
  unfold polyScale
  induction l <;> simp_all [P] <;> ring

@[simp] lemma shift (l : Poly) : P (polyShift l) = X * P l := by
  simp [polyShift, P]

@[simp] lemma pm (a b : Poly) : P (polyMul a b) = P a * P b := by
  induction a <;> simp_all [polyMul, P, ps] <;> ring

@[simp] lemma po : P polyOne = 1 := by simp [polyOne, P]

@[simp] lemma monoP (k : ℕ) : P (polyMonomial k) = X ^ k := by
  induction k with
  | zero => exact po
  | succ k ih =>
    change P (0 :: polyMonomial k) = _
    simp [P, ih, pow_succ']

lemma qi (k : ℕ) : P (qInt (k+1)) = 1 + X * P (qInt k) := by
  change P (1 :: qInt k) = _
  simp [P]

lemma two : P (qInt 2) = 1 + X := by
  simp [qInt, List.replicate_succ, P]

lemma splitQ (k m : ℕ) : P (qInt (k+m)) = P (qInt k) + X^k * P (qInt m) := by
  induction k with
  | zero => simp [qInt, P]
  | succ k ih => rw [Nat.succ_add, qi, ih, qi, pow_succ]; ring

set_option maxHeartbeats 2000000 in
lemma fact (k m : ℕ) :
    P (qFact (k+m)) = P (qBinom (k+m) k) * (P (qFact k) * P (qFact m)) := by
  induction k generalizing m with
  | zero => simp [qBinom, qFact]
  | succ k ih =>
    induction m with
    | zero =>
      have diag (n : ℕ) : P (qBinom n n) = 1 := by
        have out (n j : ℕ) (h : n < j) : P (qBinom n j) = 0 := by
          induction n generalizing j with
          | zero => cases j <;> first | omega | simp [qBinom, P]
          | succ n hn => cases j with
            | zero => omega
            | succ j => simp [qBinom, hn j (by omega), hn (j+1) (by omega)]
        induction n with
        | zero => simp [qBinom]
        | succ n hn => simp [qBinom, out n (n+1) (by omega), hn]
      simp [diag, qFact]
    | succ m hm =>
      have ha := ih (m+1)
      rw [Nat.add_succ, ← Nat.succ_add] at ha
      rw [Nat.add_succ, qBinom, pa, pm, monoP, qFact, pm, show k.succ + m + 1 = k.succ + (m+1) by omega, splitQ]
      rw [show qFact (k+1) = polyMul (qInt (k+1)) (qFact k) from rfl, pm] at hm ⊢
      rw [show qFact (m+1) = polyMul (qInt (m+1)) (qFact m) from rfl, pm] at ha ⊢
      simp only [Nat.succ_eq_add_one] at *
      linear_combination P (qInt (k+1)) * ha + X^(k+1) * P (qInt (m+1)) * hm

variable {N : ℕ}
abbrev L (N : ℕ) := List (Fin N)

lemma tailF {a : Fin N} {l : L N} (h : IsFace (a::l)) : IsFace l := by
  cases l with
  | nil => trivial
  | cons => exact h.2

lemma remF (l : L N) (i : ℕ) (h : IsFace l) : IsFace (removeAt l i) := by
  induction l generalizing i with
  | nil => trivial
  | cons a l ih =>
    cases i with
    | zero => exact tailF h
    | succ i =>
      cases l with
      | nil => trivial
      | cons b l =>
        cases i with
        | zero =>
          cases l with
          | nil => trivial
          | cons c l => exact ⟨lt_trans h.1 h.2.1,h.2.2⟩
        | succ i => exact ⟨h.1, ih (i+1) h.2⟩

lemma isum (n : ℕ) (f : ℕ → ℤ) :
    intSum (n+1) f = f 0 + intSum n (fun i => f (i+1)) := by
  induction n <;> simp_all [intSum, add_assoc]

lemma negS (n : ℕ) (f : ℕ → ℤ) :
    intSum n (fun i => -f i) = -intSum n f := by
  induction n <;> simp_all [intSum, add_comm]

def D (l : L N) (f : L N → ℤ) :=
  intSum l.length fun i => orientSign i * f (removeAt l i)

lemma dc (a : Fin N) (l : L N) (f : L N → ℤ) :
    D (a::l) f = f l - D l (fun t => f (a::t)) := by
  have os (i : ℕ) : orientSign (i+1) = -orientSign i := by
    unfold orientSign
    split_ifs <;> omega
  unfold D
  rw [List.length_cons, isum]
  simp only [os, removeAt, neg_mul, negS, sub_eq_add_neg, show orientSign 0 = 1 by rfl, one_mul]

lemma dd (l : L N) (f : L N → ℤ) : D l (fun t => D t f) = 0 := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    rw [dc]
    have aux (n : ℕ) (g h : ℕ → ℤ) :
        intSum n (fun i => g i - h i) = intSum n g - intSum n h := by
      induction n <;> simp_all only [intSum] <;> ring
    simp only [dc]
    have e := ih (fun t => f (a::t))
    unfold D at *
    simp only [mul_sub, aux, e, sub_zero, sub_self]

def Rel (q : ℤ) (a b : R) (u v : ℤ) : Prop :=
  ∃ p : R, p.eval q = u ∧ p * a = C v * b

lemma rs {q : ℤ} {a b : R} (n : ℕ) (f g : ℕ → ℤ)
    (h : ∀ i, i < n → Rel q a b (f i) (g i)) :
    Rel q a b (intSum n f) (intSum n g) := by
  induction n with
  | zero => exact ⟨0, by simp [intSum], by simp [intSum]⟩
  | succ n ih =>
    obtain ⟨p,hp,ep⟩ := ih (fun i hi => h i (by omega))
    obtain ⟨r,hr,er⟩ := h n (by omega)
    exact ⟨p+r, by rw [eval_add,hp,hr,intSum], by rw [add_mul,ep,er,intSum,map_add,add_mul]⟩

lemma chain (N : ℕ) (W : L N → Poly) (Q : L N → L N → Poly) (q : ℤ)
    (hw : ∀ x, IsFace x → P (W x) ≠ 0)
    (hf : ∀ x i, IsFace x → i < x.length →
      P (W x) = P (Q x (removeAt x i)) * P (W (removeAt x i)))
    (x z : L N) (hx : IsFace x) : salvettiBoundarySq Q q x z = 0 := by
  classical
  let A := if IsFace z then P (W z) else 1
  let f : L N → ℤ := fun t => if t = z then 1 else 0
  have inner (y : L N) (hy : IsFace y) :
      Rel q A (P (W y)) (salvettiBoundary Q q y z) (D y f) := by
    apply rs
    intro i hi
    by_cases e : removeAt y i = z
    · subst z
      refine ⟨C (orientSign i) * P (Q y (removeAt y i)), ?_, ?_⟩
      · simp [ev]
      · simp only [A, if_pos (remF y i hy), f, if_true, mul_one, mul_assoc]
        rw [← hf y i hy hi]
    · exact ⟨0, by simp [e], by simp [f,e]⟩
  have outer : Rel q A (P (W x)) (salvettiBoundarySq Q q x z) (D x (fun y => D y f)) := by
    apply rs
    intro i hi
    obtain ⟨p,hp,ep⟩ := inner _ (remF x i hx)
    refine ⟨C (orientSign i) * P (Q x (removeAt x i)) * p, by simp [hp,ev], ?_⟩
    rw [mul_assoc, ep, map_mul, hf x i hx hi]
    ring
  rw [dd] at outer
  obtain ⟨p,hp,ep⟩ := outer
  have ha : A ≠ 0 := by unfold A; split; exact hw _ ‹_›; exact one_ne_zero
  rw [map_zero, zero_mul] at ep
  rw [← hp, (mul_eq_zero.mp ep).resolve_right ha, eval_zero]

noncomputable def H (l : List ℕ) := P (l.foldr (fun r acc => polyMul (qFact (r+1)) acc) polyOne)
noncomputable def F (x k : ℕ) (l : L N) := H (anRunsAux x k (l.map Fin.val))
noncomputable def A (l : L N) := P (anPoincare l)
noncomputable def T (k : ℕ) := P (qFact (k+1))
def up (x : Fin N) (l : L N) := countUp (l.map Fin.val) x.val
def dn (l : L N) (x : Fin N) := countDown (l.map Fin.val).reverse x.val

lemma fnil (x k : ℕ) : F x k ([] : L N) = T k := by
  simp [F, H, anRunsAux, T]

lemma fc (x k : ℕ) (y : Fin N) (l : L N) :
    F x k (y::l) = if y.val = x+1 then F y.val (k+1) l else T k * F y.val 1 l := by
  simp only [F, List.map_cons, anRunsAux]
  split <;> simp [H,T]

lemma ac (x : Fin N) (l : L N) : A (x::l) = F x.val 1 l := rfl
lemma anil : A ([] : L N) = 1 := po
lemma tzero : T 0 = 1 := by simp [T, qFact, show qInt 1 = polyOne by rfl]

lemma suffix (x : Fin N) (l : L N) :
    ∃ d : R, A l = T (up x l) * d ∧ ∀ k, F x.val k l = T (k + up x l) * d := by
  induction l generalizing x with
  | nil => exact ⟨1, by simp [anil,up,countUp,tzero], fun k => by simp [fnil,up,countUp]⟩
  | cons y l ih =>
    obtain ⟨d,_,hd⟩ := ih y
    by_cases h : y.val = x.val+1
    · refine ⟨d, ?_, fun k => ?_⟩
      · rw [ac,hd]; simp [up,countUp,h]
      · rw [fc, if_pos h, hd]
        simp [up, countUp, h, add_assoc]
    · exact ⟨A (y::l), by simp [up,countUp,h,tzero], fun k => by
        rw [fc,if_neg h,ac]; simp [up,countUp,h]⟩

lemma preRuns (l : L N) (x : Fin N) (hl : IsFace (l ++ [x])) :
    ∃ d : R, (∀ t, A (l ++ x::t) = d * F x.val (dn l x + 1) t) ∧
      ∀ t, IsFace (x::t) → A (l ++ t) = d * T (dn l x) * A t := by
  induction l using List.reverseRecOn generalizing x with
  | nil => exact ⟨1, by simp [dn,countDown,ac], by simp [dn,countDown,tzero]⟩
  | append_singleton l y ih =>
    rw [List.append_assoc, List.singleton_append] at hl
    have cut (s : L N) (h : IsFace (s ++ [y,x])) :
        IsFace (s ++ [y]) ∧ y.val < x.val := by
      induction s with
      | nil => exact ⟨by trivial,h.1⟩
      | cons a s ihs =>
        obtain ⟨e,g⟩ := ihs (tailF h)
        cases s <;> exact ⟨⟨h.1,e⟩,g⟩
    obtain ⟨hy,hxy⟩ := cut l hl
    obtain ⟨d,hd,_⟩ := ih y hy
    have gap (t : L N) (ht : IsFace (x::t)) :
        F y.val (dn l y + 1) t = T (dn l y + 1) * A t := by
      cases t with
      | nil => simp [fnil,anil]
      | cons z t =>
        have hz : x.val < z.val := ht.1
        rw [fc, if_neg (by omega), ac]
    by_cases e : y.val + 1 = x.val
    · have eq : dn (l ++ [y]) x = dn l y + 1 := by
        simp [dn,countDown,e,add_comm]
      refine ⟨d, fun t => ?_, fun t ht => ?_⟩
      · rw [eq,List.append_assoc,List.singleton_append,hd,fc,if_pos e.symm]
      · rw [eq,List.append_assoc,List.singleton_append,hd,gap t ht,mul_assoc]
    · have eq : dn (l ++ [y]) x = 0 := by simp [dn,countDown,e]
      refine ⟨d * T (dn l y + 1), fun t => ?_, fun t ht => ?_⟩
      · rw [eq,List.append_assoc,List.singleton_append,hd,fc,if_neg (Ne.symm e),mul_assoc]
      · rw [eq,List.append_assoc,List.singleton_append,hd,gap t ht,tzero,mul_one,mul_assoc]

lemma deletion (l : L N) (x : Fin N) (t : L N) (h : IsFace (l ++ x::t)) :
    A (l ++ x::t) = P (qBinom (dn l x + up x t + 2) (dn l x + 1)) * A (l ++ t) := by
  have cut : IsFace (l ++ [x]) ∧ IsFace (x::t) := by
    induction l with
    | nil => exact ⟨by trivial,h⟩
    | cons a l ih =>
      obtain ⟨e,g⟩ := ih (tailF h)
      cases l <;> exact ⟨⟨h.1,e⟩,g⟩
  obtain ⟨d,hd,gd⟩ := preRuns l x cut.1
  obtain ⟨b,hb,gb⟩ := suffix x t
  rw [hd,gb,gd t cut.2,hb]
  unfold T
  rw [show dn l x + 1 + up x t + 1 = dn l x + 1 + (up x t + 1) by omega,
      fact (dn l x + 1) (up x t + 1),
      show dn l x + 1 + (up x t + 1) = dn l x + up x t + 2 by omega]
  ring

lemma diff (l : L N) (i j : ℕ) (h : IsFace l) (e : i < j) (g : j < l.length) :
    removeAt l i ≠ removeAt l j := by
  induction l generalizing i j with
  | nil => simp at g
  | cons a l ih =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [List.length_cons] at g
      cases i with
      | zero =>
        cases l with
        | nil => simp at g
        | cons b l =>
          have hab : b ≠ a := (Fin.ne_of_lt h.1).symm
          simp [removeAt,hab]
      | succ i => simp [removeAt,ih i j (tailF h) (by omega) (by omega)]

lemma lookupQ (l : L N) (i : ℕ) (h : IsFace l) (hi : i < l.length) :
    anQuot l (removeAt l i) = anQuotAt l i := by
  have aux (s : L N) (k : ℕ) (hk : k ≤ i) (hs : i < k + s.length) :
      anQuot.findIdx l (removeAt l i) s k = anQuotAt l i := by
    induction s generalizing k with
    | nil => simp at hs; omega
    | cons a s ih =>
      rw [anQuot.findIdx]
      by_cases he : k = i
      · simp [he]
      · simp only [List.length_cons] at hs
        rw [if_neg (diff l k i h (by omega) hi), ih (k+1) (by omega) (by omega)]
  exact aux l 0 (by omega) (by omega)

lemma splitAtI (l : L N) (i : ℕ) (hi : i < l.length) :
    ∃ x, l[i]? = some x ∧ l = l.take i ++ x :: l.drop (i+1) ∧
      removeAt l i = l.take i ++ l.drop (i+1) := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => exact ⟨a,rfl,rfl,rfl⟩
    | succ i =>
      obtain ⟨x,hx,e,g⟩ := ih i (by simpa using hi)
      exact ⟨x,hx,congrArg (List.cons a) e,congrArg (List.cons a) g⟩

lemma af (l : L N) (i : ℕ) (h : IsFace l) (hi : i < l.length) :
    P (anPoincare l) = P (anQuot l (removeAt l i)) * P (anPoincare (removeAt l i)) := by
  obtain ⟨x,hx,e,g⟩ := splitAtI l i hi
  rw [lookupQ l i h hi, anQuotAt, hx, g]
  have hh := deletion (l.take i) x (l.drop (i+1)) (e ▸ h : IsFace (l.take i ++ x :: l.drop (i+1)))
  rw [← e] at hh
  exact hh

lemma aw (l : L N) : P (anPoincare l) ≠ 0 := by
  have qi0 (k : ℕ) : (P (qInt (k+1))).eval 0 = 1 := by simp [qi]
  have qf0 (k : ℕ) : (P (qFact k)).eval 0 = 1 := by
    induction k <;> simp_all [qFact]
  suffices (P (anPoincare l)).eval 0 = 1 by
    intro e
    simp [e] at this
  unfold anPoincare
  induction anRuns l <;> simp_all

lemma rlen (l : L N) (i : ℕ) (hi : i < l.length) :
    l.length = (removeAt l i).length + 1 := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    cases i with
    | zero => rfl
    | succ i => exact congrArg Nat.succ (ih i (by simpa using hi))

lemma parity (n : ℕ) : polyEval (qInt n) (-1) = if n % 2 = 0 then 0 else 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change polyEval (1 :: qInt n) (-1) = _
    rw [polyEval,ih]
    split_ifs <;> omega

lemma bin (n k : ℕ) :
    polyEval (qBinom n k) (-1) =
      if n % 2 = 0 ∧ k % 2 = 1 then 0 else (chooseNat (n / 2) (k / 2) : ℤ) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => rfl
    | succ k =>
      rw [qBinom,polyEval]
      split
      · rfl
      · obtain ⟨j,hj⟩ : ∃ j, (k+1)/2 = j+1 := ⟨(k+1)/2-1,by omega⟩
        rw [hj]; rfl
  | succ n ih =>
    cases k with
    | zero => simp [qBinom,polyOne,polyEval,chooseNat]
    | succ k =>
      have recu : polyEval (qBinom (n+1) (k+1)) (-1) =
          (-1 : ℤ)^(k+1) * polyEval (qBinom n (k+1)) (-1) + polyEval (qBinom n k) (-1) := by
        rw [qBinom]
        simp only [ev,pa,pm,monoP,eval_add,eval_mul,eval_pow,eval_X]
      rw [recu, ih, ih]
      by_cases hk : k % 2 = 0
      · obtain ⟨j,rfl⟩ : ∃ j, k = 2*j := ⟨k/2, by omega⟩
        rw [pow_succ,pow_mul,show (-1 : ℤ)^2 = 1 by decide,one_pow]
        rw [show (2*j+1)/2 = j by omega,show 2*j/2 = j by omega]
        split_ifs <;> first | omega | rw [show (n+1)/2 = n/2 by omega]; ring
      · obtain ⟨j,rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
        rw [show 2*j+1+1 = 2*(j+1) by omega,pow_mul,show (-1 : ℤ)^2 = 1 by decide,one_pow]
        rw [show 2*(j+1)/2 = j+1 by omega,show (2*j+1)/2 = j by omega]
        by_cases hn : n % 2 = 0
        · rw [show (n+1)/2 = n/2 by omega]
          split_ifs <;> omega
        · rw [show (n+1)/2 = n/2+1 by omega,chooseNat]
          split_ifs <;> omega

lemma dih (m : ℕ) : P (dihedralPoincare m) = P (qInt 2) * P (qInt m) := by
  have aux (b : Bool) (n : ℕ) :
      P (dihedralPoincare.intSumPoly n (fun k => polyMonomial (dihedralLen b k))) =
        (if b then X else 1) * P (qInt n) := by
    induction n with
    | zero => simp [dihedralPoincare.intSumPoly,qInt,P]
    | succ n ih =>
      rw [dihedralPoincare.intSumPoly,pa,ih,monoP,splitQ n 1]
      cases b <;> simp [dihedralLen,show qInt 1 = polyOne by rfl,pow_succ] <;> ring
  rw [dihedralPoincare,pa,aux,aux,two]
  simp; ring

lemma cube (k : ℕ) : P (hypercubePoincare (k+1)) = P (qInt 2) * P (hypercubePoincare k) := by
  rw [hypercubePoincare,pa,shift,two]; ring

lemma edge (G : CoxeterGraph N) (u v : Fin N) (Y : L N) :
    salvettiBoundary (skel2Quot G) (-1) [u,v] Y =
      (if Y = [v] then polyEval (qInt (G.m u v)) (-1) else 0) -
      (if Y = [u] then polyEval (qInt (G.m u v)) (-1) else 0) := by
  simp only [salvettiBoundary,List.length_cons,List.length_nil,intSum,removeAt,
    show orientSign 0 = 1 by rfl,show orientSign 1 = -1 by rfl]
  split_ifs <;> subst_vars <;> simp_all [skel2Quot]

lemma co (G : CoxeterGraph N) (f : Fin N → ℤ) :
    (∀ u v : Fin N, u.val < v.val → 2 ≤ G.m u v →
      f v * salvettiBoundary (skel2Quot G) (-1) [u,v] [v] +
      f u * salvettiBoundary (skel2Quot G) (-1) [u,v] [u] = 0) ↔
    (∀ u v, OddReach G u v → f u = f v) := by
  constructor
  · intro h
    have eq (u v : Fin N) (lt : u.val < v.val) (g : 2 ≤ G.m u v) (o : G.m u v % 2 = 1) :
        f u = f v := by
      have ne : u ≠ v := Fin.ne_of_lt lt
      have e := h u v lt g
      simp [edge,parity,o,ne,Ne.symm ne] at e
      omega
    intro u v r
    induction r with
    | refl => rfl
    | @step u v w e _ ih =>
      obtain ⟨ne,g,o⟩ := e
      apply Eq.trans _ ih
      rcases lt_or_gt_of_ne ne with a|a
      · exact eq u v a g o
      · rw [G.symm] at g o
        exact (eq v u a g o).symm
  · intro h u v lt g
    have ne : u ≠ v := Fin.ne_of_lt lt
    by_cases o : G.m u v % 2 = 0
    · simp [edge,parity,o]
    · have e := h u v (.step ⟨ne,g,by omega⟩ (.refl v))
      simp [edge,parity,o,ne,Ne.symm ne,e]

lemma target (a y : L N) (f : L N → ℤ) :
    (if a = y then f y else 0) = if y = a then f a else 0 := by
  by_cases e : y = a
  · subst y; rfl
  · simp [e,Ne.symm e]

lemma concrete :
    (∀ y : L 3, salvettiBoundary anQuot (-1) [0,1,2] y = if y = [0,2] then -2 else 0) ∧
    (∀ y : L 3, salvettiBoundary anQuot (-1) [0,2] y = 0) := by
  have term (l y : L 3) (i : ℕ) :
      (if removeAt l i = y then orientSign i * polyEval (anQuot l y) (-1) else 0) =
      if y = removeAt l i then orientSign i * polyEval (anQuot l (removeAt l i)) (-1) else 0 :=
    target _ _ (fun t => orientSign i * polyEval (anQuot l t) (-1))
  have a : polyEval (anQuot [0,1,2] ([1,2] : L 3)) (-1) = 0 := by decide
  have b : polyEval (anQuot [0,1,2] ([0,2] : L 3)) (-1) = 2 := by decide
  have c : polyEval (anQuot [0,1,2] ([0,1] : L 3)) (-1) = 0 := by decide
  have d : polyEval (anQuot [0,2] ([2] : L 3)) (-1) = 0 := by decide
  have e : polyEval (anQuot [0,2] ([0] : L 3)) (-1) = 0 := by decide
  constructor <;> intro y <;>
    simp only [salvettiBoundary,List.length_cons,List.length_nil,intSum,term,removeAt,a,b,c,d,e,
      mul_zero,ite_self,zero_add,add_zero,show orientSign 1 * 2 = -2 by decide]

end Sal
open Sal

theorem OMA.solution : type_of% @OMA.S_mo_433333.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, fun n k _ => bin n k, concrete⟩
  · intro N W Q q hw hf
    apply chain N W Q q
    · intro x h
      have e := hw x h
      rw [← pc] at e
      intro g
      simp [g] at e
    · intro x i h hi
      rw [← pm, ← pe]
      exact hf x i h hi
  · intro N G
    refine ⟨fun m _ => by rw [pe,pm,dih], ?_, ?_, ?_, ?_, co G⟩
    · intro u v _ _
      simp only [skel2Poincare,skel2Quot,pe,pm,dih,mul_comm]
      exact ⟨trivial,trivial⟩
    · intro v y
      by_cases h : y = []
      · subst y; rfl
      · simp [salvettiBoundary,intSum,removeAt,Ne.symm h]
    · intro u v _ _ h y
      simp [edge,parity,h]
    · intro u v _ _ h y
      simp [edge,parity,h]
  · intro N G hg
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro k
      rw [pe]
      induction k with
      | zero => rfl
      | succ k ih => rw [cube,ih,polyPow,pm]
    · intro u v lt h
      have e : G.m u v = 2 := (hg u v (Fin.ne_of_lt lt)).resolve_left (by omega)
      simp only [skel2Poincare,skel2Quot,raagPoincare,raagQuot,e,pe,dih,List.length_cons,List.length_nil]
      constructor
      · rw [cube,cube,hypercubePoincare,po,mul_one]
      · trivial
    · intro l i hi
      rw [pe,pm,raagPoincare,raagPoincare,raagQuot,rlen l i hi,cube]
    · intro l y
      have e : polyEval (qInt 2) (-1) = 0 := rfl
      simp only [salvettiBoundary,raagQuot,e,mul_zero,ite_self]
      induction l.length <;> simp_all [intSum]
  · intro n k h
    rw [pe,pm,pm]
    simpa only [Nat.add_sub_of_le h] using fact k (n-k)
  · intro N l i h hi
    rw [pe,pm]
    exact af l i h hi
  · intro N q
    exact chain N anPoincare anQuot q (fun l _ => aw l) af

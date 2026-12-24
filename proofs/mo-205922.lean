import OMAStatements.S_mo_205922
import Mathlib
open OMA.S_mo_205922 Finset
noncomputable section
namespace Aux205

abbrev M := ℕ → ℕ → ℂ
abbrev V := ℕ → ℂ
abbrev D := kronecker
def S (n : ℕ) (A : M) := ∀ i j, n ≤ i ∨ n ≤ j → A i j = D i j
def R (A : M) (x : V) (i : ℕ) := ∑' j, A i j * x j
def P (A B : M) : M := fun i j => R A (fun k => B k j) i
variable {A B C : M} {n m : ℕ} {x y : V}

lemma sc (n : ℕ) (f : V) : sumC n f = ∑ i ∈ range n, f i := by
  induction n <;> simp [sumC, *, sum_range_succ]

lemma S.up (h : S n A) (l : n ≤ m) : S m A :=
  fun i j e => h i j (by omega)

lemma ds (i j : ℕ) : D i j = D j i := by simp [D, kronecker, eq_comm]
lemma ad (A : M) : adjoint (adjoint A) = A := by
  funext i j
  exact starRingEnd_self_apply _
lemma S.adj (h : S n A) : S n (adjoint A) := by
  intro i j e
  unfold adjoint
  rw [h _ _ e.symm, ds]
  simp [D, kronecker]

lemma row (h : S n A) (x : V) (i : ℕ) :
    R A x i = if i < n then ∑ j ∈ range n, A i j * x j else x i := by
  unfold R
  split
  next hi =>
    apply tsum_eq_sum
    intro j hj
    simp only [mem_range, not_lt] at hj
    rw [h i j (.inr hj)]
    simp [D, kronecker, show i ≠ j by omega]
  next hi =>
    simp [fun j => h i j (.inl (le_of_not_gt hi)), D, kronecker, ite_mul]

lemma sf (h : S n A) (x : V) {i : ℕ} (hi : i < n) :
    R A x i = ∑ j ∈ range n, A i j * x j := (row h x i).trans (if_pos hi)

lemma col (h : S n A) (i j : ℕ) : R A (D j) i = A i j := by
  rw [sf (h.up (show n ≤ n+i+j+1 by omega)) _ (by omega)]
  simp [D, kronecker, mul_ite, show j < n+i+j+1 by omega]

lemma rid (x : V) : R D x = x :=
  funext fun i => (row (show S 0 D from fun _ _ _ => rfl) x i).trans (if_neg (by omega))

lemma ps (a : S n A) (b : S n B) : S n (P A B) := by
  intro i j e
  unfold P
  rw [row a]
  split
  next hi =>
    have hj : n ≤ j := by omega
    apply Eq.trans _ (show (0 : ℂ) = D i j by simp [D, kronecker, show i ≠ j by omega])
    apply sum_eq_zero
    intro k hk
    simp only [mem_range] at hk
    rw [b k j (.inr hj)]
    simp [D, kronecker, show k ≠ j by omega]
  next => exact b _ _ e

lemma comp (a : S n A) (b : S n B) (x : V) : R (P A B) x = R A (R B x) := by
  funext i
  rw [row (ps a b), row a]
  split
  next hi =>
    simp only [P, sf a _ hi, sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro k hk
    rw [sf b x (mem_range.mp hk), mul_sum]
    simp [mul_assoc]
  next hi => rw [row b, if_neg hi]

lemma extR (a : S n A) (b : S m B) (h : ∀ x, R A x = R B x) : A = B := by
  funext i j
  rw [← col a i j, ← col b i j, h]

lemma block (a : S n A) (b : S n B) (c : S n C) :
    (∀ i j, i < n → j < n → matMulN n A B i j = C i j) ↔ P A B = C := by
  have e (i j : ℕ) (hi : i < n) : matMulN n A B i j = P A B i j := by
    rw [matMulN, sc, P, sf a _ hi]
  constructor
  · intro h
    funext i j
    by_cases l : n ≤ i ∨ n ≤ j
    · rw [ps a b i j l, c i j l]
    · rw [← e i j (by omega), h i j (by omega) (by omega)]
  · intro h i j hi _
    rw [e i j hi, h]

lemma supp (U : UInf) : ∃ n, S n U.val := by
  obtain ⟨n,h,_⟩ := U.property
  exact ⟨n,h⟩

lemma op (U : UInf) : OpApply U x y ↔ R U.val x = y := by
  constructor
  · rintro ⟨n,a,h⟩
    funext i
    rw [row a, h i, sc]
  · intro h
    obtain ⟨n,a⟩ := supp U
    exact ⟨n,a,fun i => by rw [← h, row a, sc]⟩

lemma prod (U V W : UInf) : IsMatProd U V W ↔ P U.val V.val = W.val := by
  constructor
  · rintro ⟨n,h,e⟩
    exact (block (n:=n) (fun i j l => (h i j l).1)
      (fun i j l => (h i j l).2.1) (fun i j l => (h i j l).2.2)).mp e
  · intro h
    obtain ⟨i,a⟩ := supp U
    obtain ⟨j,b⟩ := supp V
    obtain ⟨k,c⟩ := supp W
    have a' := a.up (show i ≤ i+j+k by omega)
    have b' := b.up (show j ≤ i+j+k by omega)
    have c' := c.up (show k ≤ i+j+k by omega)
    exact ⟨_,fun p q l => ⟨a' p q l,b' p q l,c' p q l⟩,(block a' b' c').mpr h⟩

lemma unit (U : UInf) : P (adjoint U.val) U.val = D ∧ P U.val (adjoint U.val) = D := by
  obtain ⟨n,a,l,r⟩ := U.property
  change S n U.val at a
  exact ⟨(block a.adj a (fun _ _ _ => rfl)).mp l,(block a a.adj (fun _ _ _ => rfl)).mp r⟩

lemma mk (a : S n A) (l : P (adjoint A) A = D) (r : P A (adjoint A) = D) :
    IsUnitaryMat A :=
  ⟨n,a,(block a.adj a (fun _ _ _ => rfl)).mpr l,(block a a.adj (fun _ _ _ => rfl)).mpr r⟩

open Nat (pair unpair)
abbrev F := NonzeroFinVec
abbrev T := vecTensor
lemma pairs (p : ℕ → Prop) (h : ∀ i j, p (pair i j)) (k : ℕ) : p k := by
  simpa using h (unpair k).1 (unpair k).2

lemma pl {i j : ℕ} : pair i j < n*n ↔ i < n ∧ j < n := by
  have aux (a b : ℕ) (l : b ≤ a+a) : a*a+b < n*n ↔ a < n := by
    rw [← Nat.sqrt_lt, Nat.sqrt_add_eq a l]
  unfold pair
  split
  · rw [aux _ _ (by omega)]
    omega
  · rw [add_assoc, aux _ _ (by omega)]
    omega

lemma square (n : ℕ) (f : V) :
    ∑ k ∈ range (n*n), f k = ∑ i ∈ range n, ∑ j ∈ range n, f (pair i j) := by
  rw [← sum_product']
  symm
  apply sum_bij (fun p _ => pair p.1 p.2)
  · simp [pl]
  · intro a _ b _ e
    simpa using congrArg unpair e
  · intro k hk
    refine ⟨unpair k, ?_, Nat.pair_unpair k⟩
    simpa [← pl] using hk
  · intros; rfl

lemma tp (x y : V) (i j : ℕ) : T x y (pair i j) = x i * y j := by
  change x (unpair (pair i j)).1 * y (unpair (pair i j)).2 = _
  rw [Nat.unpair_pair]

lemma dp (i j k l : ℕ) : D (pair i j) (pair k l) = D i k * D j l := by
  have e : pair i j = pair k l ↔ i = k ∧ j = l := by
    constructor
    · intro h
      simpa using congrArg unpair h
    · rintro ⟨rfl,rfl⟩; rfl
  by_cases h : i = k <;> simp [D, kronecker,e,h]

def dot (v : F) (x : V) := innerProd v.bound v.val x
lemma dotN (v : F) (x : V) (h : v.bound ≤ n) :
    dot v x = ∑ i ∈ range n, starRingEnd ℂ (v.val i) * x i := by
  rw [dot, innerProd, sc]
  apply sum_subset (range_mono h)
  intro i _ l
  simp [v.support i (by simpa using l)]

def d (v : F) := dot v v.val
lemma dn (v : F) : d v ≠ 0 := by
  obtain ⟨k,hk⟩ := v.nonzero
  have l : k < v.bound := lt_of_not_ge fun h => hk (v.support k h)
  have e : d v = ↑(∑ i ∈ range v.bound, Complex.normSq (v.val i)) := by
    rw [d, dotN v _ le_rfl]
    simp [Complex.normSq_eq_conj_mul_self]
  rw [e, Ne, Complex.ofReal_eq_zero]
  exact ne_of_gt (sum_pos' (fun i _ => Complex.normSq_nonneg _)
    ⟨k,mem_range.mpr l,Complex.normSq_pos.mpr hk⟩)

lemma dc (v : F) : starRingEnd ℂ (d v) = d v := by
  rw [d, dotN v _ le_rfl, map_sum]
  simp [mul_comm]

def L (v : F) (A : M) : M := fun p q =>
  D p q + v.val (unpair p).1 * starRingEnd ℂ (v.val (unpair q).1) / d v *
    (A (unpair p).2 (unpair q).2 - D (unpair p).2 (unpair q).2)

lemma lp (v : F) (A : M) (i j k l : ℕ) :
    L v A (pair i j) (pair k l) = D (pair i j) (pair k l) +
    v.val i * starRingEnd ℂ (v.val k) / d v * (A j l - D j l) := by
  simp [L]

lemma ls (v : F) (h : v.bound ≤ n) (a : S n A) : S (n*n) (L v A) := by
  intro p
  induction p using pairs with
  | h i j =>
    intro q
    induction q using pairs with
    | h k l =>
      intro e
      rw [lp]
      by_cases b : n ≤ j ∨ n ≤ l
      · simp [a j l b]
      simp only [← not_lt, pl] at e
      rcases show v.bound ≤ i ∨ v.bound ≤ k by omega with hi|hk
      · simp [v.support i hi]
      · simp [v.support k hk]

lemma la (v : F) (A : M) : adjoint (L v A) = L v (adjoint A) := by
  funext p q
  simp only [adjoint, L, map_add, map_mul, map_div₀, map_sub, dc, starRingEnd_self_apply]
  rw [ds q p, ds (unpair q).2 (unpair p).2]
  simp [D, kronecker, mul_comm]

lemma lr (v : F) (a : S n A) (x w : V) (i j : ℕ) :
    R (L v A) (T x w) (pair i j) =
    x i * w j + v.val i / d v * dot v x * (R A w j - w j) := by
  let m := n + v.bound + i + j + 1
  have hi : i < m := by unfold m; omega
  have hj : j < m := by unfold m; omega
  have hv : v.bound ≤ m := by unfold m; omega
  have b := a.up (show n ≤ m by unfold m; omega)
  rw [sf (ls v hv b) _ (pl.mpr ⟨hi,hj⟩)]
  simp only [L, add_mul, sum_add_distrib]
  have z : S (m*m) D := fun _ _ _ => rfl
  rw [← sf z _ (pl.mpr ⟨hi,hj⟩), rid, tp, square, dotN v x hv, sf b _ hj]
  congr 1
  have idw : w j = ∑ l ∈ range m, D j l * w l := by
    simpa [rid] using sf (show S m D from fun _ _ _ => rfl) w hj
  conv_rhs => rhs; rhs; rw [idw]
  rw [← sum_sub_distrib, mul_sum _ _ (v.val i / d v), sum_mul]
  apply sum_congr rfl
  intro k _
  rw [mul_sum]
  apply sum_congr rfl
  intro l _
  simp only [Nat.unpair_pair,tp]
  ring

lemma addR (a : S n A) (x y : V) (c : ℂ) :
    R A (fun i => x i + c * y i) = fun i => R A x i + c * R A y i := by
  funext i
  simp only [row a]
  split
  · simp [mul_add, sum_add_distrib, mul_sum, mul_left_comm c]
  · rfl

def Good (v : F) (A B : M) :=
  (∀ w, R B (T v.val w) = T v.val (R A w)) ∧
  (∀ x w, dot v x = 0 → R B (T x w) = T x w)

lemma good (v : F) (a : S n A) : Good v A (L v A) := by
  constructor
  · intro w
    funext p
    induction p using pairs with
    | h i j =>
      rw [lr v a, tp, show dot v v.val = d v from rfl, div_mul_cancel₀ _ (dn v)]
      ring
  · intro x w e
    funext p
    induction p using pairs with
    | h i j => simp [lr v a, tp, e]

lemma unique (v : F) (b : S n B) (c : S m C)
    (g : Good v A B) (f : Good v A C) : B = C := by
  have eq (x w : V) : R B (T x w) = R C (T x w) := by
    let r := dot v x / d v
    let y := fun i => x i - r * v.val i
    have e : dot v y = 0 := by
      have l : dot v y = dot v x - r * d v := by
        simp only [d, dotN v _ le_rfl, y, mul_sub, sum_sub_distrib, mul_sum, mul_left_comm r]
      rw [l, show r = _ from rfl, div_mul_cancel₀ _ (dn v), sub_self]
    have t : T x w = fun i => T y w i + r * T v.val w i := by
      funext i
      unfold T vecTensor y
      ring
    rw [t, addR b, addR c, g.1, f.1, g.2 _ _ e, f.2 _ _ e]
  funext i j
  induction j using pairs with
  | h k l =>
    have t : D (pair k l) = T (D k) (D l) := by
      funext p
      induction p using pairs with
      | h a b => rw [dp, tp]
    rw [← col b, ← col c, t, eq]

lemma ls' (v : F) (a : S n A) : S ((n+v.bound)*(n+v.bound)) (L v A) :=
  ls v (by omega) (a.up (by omega))

lemma li (v : F) : L v D = D := by funext i j; simp [L]

lemma lm (v : F) (a : S n A) (b : S n B) : L v (P A B) = P (L v A) (L v B) := by
  have l := ls' v a
  have r := ls' v b
  apply unique v (ls' v (ps a b)) (ps l r) (good v (ps a b))
  constructor
  · intro w
    rw [comp l r, (good v b).1, (good v a).1, comp a b]
  · intro x w e
    rw [comp l r, (good v b).2 _ _ e, (good v a).2 _ _ e]

def liftU (v : F) (U : UInf) : UInf :=
  ⟨L v U.val, by
    obtain ⟨n,a⟩ := supp U
    apply mk (ls' v a)
    · rw [la, ← lm v a.adj a, (unit U).1, li]
    · rw [la, ← lm v a a.adj, (unit U).2, li]⟩

def act : CPInf → UInf → UInf :=
  Quotient.lift liftU (by
    rintro u v ⟨c,hc,e⟩
    funext U
    apply Subtype.ext
    change L u U.val = L v U.val
    have h : d v = starRingEnd ℂ c * c * d u := by
      rw [d,d,dotN v _ (le_max_left v.bound u.bound), dotN u _ (le_max_right _ _), mul_sum]
      apply sum_congr rfl
      intro i _
      rw [e, map_mul]
      ring
    funext i j
    simp only [L,e,map_mul,h]
    have hc' : starRingEnd ℂ c ≠ 0 := (map_ne_zero _).mpr hc
    have hu := dn u
    field_simp)

lemma assocP (a : S n A) (b : S n B) (C : M) :
    P (P A B) C = P A (P B C) := by
  funext i j
  exact congrFun (comp a b (fun k => C k j)) i

lemma leftP (A : M) : P D A = A := by funext i j; simp [P,rid]
lemma rightP (a : S n A) : P A D = A := by
  funext i j
  unfold P
  simp_rw [show (fun k => D k j) = D j from funext fun _ => ds _ _]
  exact col a _ _

lemma adjP (a : S n A) (b : S n B) : adjoint (P A B) = P (adjoint B) (adjoint A) := by
  funext i j
  have a' := a.up (show n ≤ n+i+j+1 by omega)
  have b' := b.up (show n ≤ n+i+j+1 by omega)
  change starRingEnd ℂ (R A (fun k => B k i) j) = R (adjoint B) (fun k => adjoint A k j) i
  rw [sf a' _ (by omega), sf b'.adj _ (by omega), map_sum]
  simp [adjoint,mul_comm]

lemma pu (U V : UInf) : IsUnitaryMat (P U.val V.val) := by
  obtain ⟨i,u⟩ := supp U
  obtain ⟨j,v⟩ := supp V
  have a := u.up (show i ≤ i+j by omega)
  have b := v.up (show j ≤ i+j by omega)
  apply mk (ps a b)
  · rw [adjP a b, assocP b.adj a.adj, ← assocP a.adj a, (unit U).1, leftP, (unit V).1]
  · rw [adjP a b, assocP a b, ← assocP b b.adj, (unit V).2, leftP, (unit U).2]

def perm (p : Equiv.Perm ℕ) : M := fun i j => D (p.symm i) j
lemma per (p : Equiv.Perm ℕ) (x : V) (i : ℕ) : R (perm p) x i = x (p.symm i) :=
  congrFun (rid x) (p.symm i)

lemma pm (p q : Equiv.Perm ℕ) : P (perm p) (perm q) = perm (p*q) := by
  funext i j
  rw [P, per]
  rfl

def Reach (A : M) := ∃ (g : ℝ → M) (n : ℕ),
  (∀ t, S n (g t)) ∧ (∀ t, IsUnitaryMat (g t)) ∧
  (∀ i j, Continuous fun t => g t i j) ∧ g 0 = D ∧ g 1 = A

lemma joinR (a : Reach A) (b : Reach B) : Reach (P A B) := by
  obtain ⟨f,n,h,u,c,l,r⟩ := a
  obtain ⟨g,m,k,v,d,s,t⟩ := b
  have h' (x) := (h x).up (show n ≤ n+m by omega)
  have k' (x) := (k x).up (show m ≤ n+m by omega)
  refine ⟨fun x => P (f x) (g x),n+m,fun x => ps (h' x) (k' x),
    fun x => pu ⟨_,u x⟩ ⟨_,v x⟩,?_,by simp [l,s,leftP],by simp [r,t]⟩
  intro i j
  simp only [P, row (h' _)]
  by_cases e : i < n+m
  · simp only [if_pos e]
    exact continuous_finsetSum _ fun z _ => (c i z).mul (d z j)
  · simpa only [if_neg e] using d i j

lemma path (a : Reach A) : ∃ (W : UInf) (γ : ℝ → UInf),
    IsContPath γ ∧ γ 0 = uId ∧ γ 1 = W ∧ W.val = A := by
  obtain ⟨g,n,h,u,c,l,r⟩ := a
  refine ⟨⟨_,u 1⟩,fun x => ⟨_,u x⟩,⟨⟨n,h⟩,?_⟩,Subtype.ext l,rfl,r⟩
  intro i j ε he
  have z := isCompact_Icc.uniformContinuousOn_of_continuous
    ((c i j).continuousOn (s:=Set.Icc (0:ℝ) 1))
  obtain ⟨δ,hd,e⟩ := Metric.uniformContinuousOn_iff.mp z (Real.sqrt ε) (Real.sqrt_pos.mpr he)
  refine ⟨δ,hd,fun s t hs hs' ht ht' hst => ?_⟩
  have q := e (x:=s) ⟨hs,hs'⟩ (y:=t) ⟨ht,ht'⟩ (by rwa [Real.dist_eq])
  rw [dist_eq_norm] at q
  rw [Complex.normSq_eq_norm_sq]
  exact (Real.lt_sqrt (norm_nonneg _)).mp q

def H (a b : ℕ) (z : ℂ) : M := fun i j =>
  D i j + (z-1)/2 * (D i a - D i b) * (D a j - D b j)

lemma hs (a b : ℕ) (z : ℂ) : S (a+b+1) (H a b z) := by
  intro i j e
  rcases e with e|e
  · simp [H,D,kronecker,show i ≠ a by omega,show i ≠ b by omega]
  · simp [H,D,kronecker,show a ≠ j by omega,show b ≠ j by omega]

lemma hr (a b : ℕ) (z : ℂ) (x : V) (i : ℕ) :
    R (H a b z) x i = x i + (z-1)/2 * (D i a - D i b) * (x a - x b) := by
  let m := a+b+1+i+1
  have l : S m D := fun _ _ _ => rfl
  have e (k : ℕ) (hk : k < m) : ∑ j ∈ range m, D k j * x j = x k :=
    (sf l x hk).symm.trans (congrFun (rid x) k)
  rw [sf ((hs a b z).up (show a+b+1 ≤ m by unfold m; omega)) _ (by unfold m; omega)]
  simp only [H, add_mul, sum_add_distrib, mul_assoc ((z-1)/2 * _), sub_mul,
    ← mul_sum, sum_sub_distrib, e i (by unfold m; omega), e a (by unfold m; omega),
    e b (by unfold m; omega)]

lemma hh (a b : ℕ) (h : a ≠ b) (z w : ℂ) (e : z*w = 1) :
    P (H a b z) (H a b w) = D := by
  apply extR (ps (hs a b z) (hs a b w)) (show S 0 D from fun _ _ _ => rfl)
  intro x
  rw [comp (hs a b z) (hs a b w),rid]
  funext i
  simp only [hr, show D a a = 1 by simp [D,kronecker], show D b b = 1 by simp [D,kronecker],
    show D a b = 0 by simp [D,kronecker,h], show D b a = 0 by simp [D,kronecker,h.symm]]
  linear_combination (D i a - D i b) * (x a - x b) / 2 * e

lemma swapR (a b : ℕ) (h : a ≠ b) : Reach (perm (Equiv.swap a b)) := by
  let z := fun t : ℝ => Complex.exp (↑(t * Real.pi) * Complex.I)
  refine ⟨fun t => H a b (z t),a+b+1,fun t => hs _ _ _,?_,?_,?_,?_⟩
  · intro t
    have e : starRingEnd ℂ (z t) * z t = 1 := by
      simp [z, ← Complex.exp_conj, ← Complex.exp_add]
    have q : adjoint (H a b (z t)) = H a b (starRingEnd ℂ (z t)) := by
      funext i j
      simp only [adjoint,H]
      rw [ds j i, ds j a, ds j b, ds a i, ds b i]
      simp [D,kronecker,show starRingEnd ℂ 2 = 2 by rw [show (2:ℂ) = 1+1 by norm_num,map_add,map_one]]
      ring
    apply mk (hs a b (z t))
    · rw [q]; exact hh _ _ h _ _ e
    · rw [q]; exact hh _ _ h _ _ ((mul_comm _ _).trans e)
  · intro i j
    unfold H z
    fun_prop
  · funext i j
    simp [H,z]
  · funext i j
    by_cases l : i = a
    · subst i
      simp [H,z,Complex.exp_pi_mul_I,perm,show D a a = 1 by simp [D,kronecker],
        show D a b = 0 by simp [D,kronecker,h]]
      ring
    by_cases r : i = b
    · subst i
      simp [H,z,Complex.exp_pi_mul_I,perm,show D b b = 1 by simp [D,kronecker],
        show D b a = 0 by simp [D,kronecker,h.symm]]
      ring
    simp [H,perm,Equiv.swap_apply_of_ne_of_ne l r,D,kronecker,l,r]

lemma extend (f : ℕ → ℕ) (hf : Function.Injective f) (n : ℕ) :
    ∃ p : Equiv.Perm ℕ, Reach (perm p) ∧ ∀ i < n, p i = f i := by
  induction n with
  | zero =>
    exact ⟨1,⟨fun _ => D,0,fun _ _ _ _ => rfl,fun _ => uId.property,
      fun _ _ => continuous_const,rfl,rfl⟩,fun i hi => by omega⟩
  | succ n ih =>
    obtain ⟨p,h,e⟩ := ih
    by_cases q : p n = f n
    · refine ⟨p,h,fun i hi => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
      · exact e i l
      · exact q
    refine ⟨Equiv.swap (p n) (f n) * p, by rw [← pm]; exact joinR (swapR _ _ q) h,?_⟩
    intro i hi
    change Equiv.swap (p n) (f n) (p i) = _
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with l|rfl
    · rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne l.ne)
        (by rw [e i l]; exact hf.ne l.ne), e i l]
    · simp

lemma conjP (W U V : UInf) (p : Equiv.Perm ℕ) (e : W.val = perm p)
    (h : ∀ i j, U.val (p i) (p j) = V.val i j) : IsConjBy W U V := by
  refine ⟨⟨_,pu W V⟩,(prod _ _ _).mpr rfl,(prod _ _ _).mpr ?_⟩
  change P (P W.val V.val) (adjoint W.val) = U.val
  rw [e]
  funext i j
  have q : (fun k => adjoint (perm p) k j) = D (p.symm j) := by
    funext k
    simp [adjoint,perm,D,kronecker]
  obtain ⟨n,a⟩ := supp V
  change R (P (perm p) V.val) (fun k => adjoint (perm p) k j) i = _
  rw [q]
  have z : P (perm p) V.val i = V.val (p.symm i) :=
    funext fun _ => per _ _ _
  have r := h (p.symm i) (p.symm j)
  simp only [Equiv.apply_symm_apply] at r
  rw [r]
  unfold R
  rw [z]
  exact col a _ _

lemma transport (W U V : UInf) (p : Equiv.Perm ℕ) (e : W.val = perm p)
    (f : ℕ → ℕ) (hf : Function.Injective f) (l : ∀ i < n, p i = f i)
    (s : S n V.val) (t : ∀ i j, U.val (f i) (f j) = V.val i j)
    (o : ∀ i j, U.val i j ≠ D i j → i ∈ Set.range f ∧ j ∈ Set.range f) :
    IsConjBy W U V := by
  apply conjP W U V p e
  intro i j
  by_cases b : n ≤ i ∨ n ≤ j
  · rw [s i j b, show D i j = D (p i) (p j) by simp [D,kronecker]]
    by_contra q
    obtain ⟨⟨k,hk⟩,⟨m,hm⟩⟩ := o _ _ q
    rw [← hk,← hm,t,show D (f k) (f m) = D k m by simp [D,kronecker,hf.eq_iff]] at q
    apply q
    apply s
    by_contra r
    have a := p.injective ((l k (by omega)).trans hk)
    have c := p.injective ((l m (by omega)).trans hm)
    omega
  · rw [l i (by omega),l j (by omega),t]

def base : F :=
  ⟨fun i => D i 0,1,fun i hi => by simp [D,kronecker,show i ≠ 0 by omega],
    ⟨0,by simp [D,kronecker]⟩⟩

lemma baseInj : Function.Injective (pair 0) := by
  intro i j e
  simpa using congrArg unpair e

lemma baseEq (A : M) (i j : ℕ) : L base A (pair 0 i) (pair 0 j) = A i j := by
  rw [lp,dp]
  simp [d,dot,innerProd,base,sumC,D,kronecker]

lemma baseOut (A : M) (i j : ℕ) : L base A i j ≠ D i j →
    i ∈ Set.range (pair 0) ∧ j ∈ Set.range (pair 0) := by
  induction i using pairs with
  | h k l =>
    induction j using pairs with
    | h a b =>
      intro e
      rw [lp] at e
      by_cases q : k = 0
      · by_cases r : a = 0
        · subst k; subst a
          exact ⟨⟨l,rfl⟩,⟨b,rfl⟩⟩
        · simp [base,D,kronecker,r] at e
      · simp [base,D,kronecker,q] at e

def reidx (i : ℕ) :=
  pair (unpair (unpair i).1).1 (pair (unpair (unpair i).1).2 (unpair i).2)

lemma re (a b c : ℕ) : reidx (pair (pair a b) c) = pair a (pair b c) := by
  simp [reidx]

lemma bij : Function.Bijective reidx := by
  let g := fun i => pair (pair (unpair i).1 (unpair (unpair i).2).1) (unpair (unpair i).2).2
  constructor
  · apply Function.LeftInverse.injective (g:=g)
    intro i
    induction i using pairs with
    | h a b =>
      induction a using pairs with
      | h k l => simp [g,re]
  · intro i
    induction i using pairs with
    | h a b =>
      induction b using pairs with
      | h k l => exact ⟨_,re a k l⟩

lemma dt (u v : F) : d (tensorFinVec u v) = d u * d v := by
  let m := max u.bound v.bound
  rw [d,d,d,dotN _ _ (show (tensorFinVec u v).bound ≤ m*m from le_rfl),
    dotN u _ (le_max_left _ v.bound),dotN v _ (le_max_right u.bound _),square,sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  change starRingEnd ℂ (T u.val v.val (pair i j)) * T u.val v.val (pair i j) = _
  rw [tp,map_mul]
  ring

lemma reEq (u v : F) (A : M) (i j : ℕ) :
    L u (L v A) (reidx i) (reidx j) = L (tensorFinVec u v) A i j := by
  induction i using pairs with
  | h a b =>
    induction j using pairs with
    | h c e =>
      induction a using pairs with
      | h k l =>
        induction c using pairs with
        | h x y =>
          rw [re,re,lp,lp,lp,dt]
          have t (r s : ℕ) : (tensorFinVec u v).val (pair r s) = u.val r * v.val s :=
            tp _ _ _ _
          simp only [t, map_mul,dp,div_eq_mul_inv,mul_inv_rev]
          ring

end Aux205
open Aux205

theorem OMA.solution : type_of% @OMA.S_mo_205922.main := by
  refine ⟨act,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro v U w y h
    obtain ⟨n,a⟩ := supp U
    rw [op] at h ⊢
    rw [← h]
    exact (good v a).1 w
  · intro v U x w h
    obtain ⟨n,a⟩ := supp U
    exact (op _).mpr ((good v a).2 x w h)
  · intro f h k
    funext x U
    induction x using Quotient.inductionOn with
    | _ v =>
      obtain ⟨n,a⟩ := supp U
      obtain ⟨m,b⟩ := supp (f (cpMk v) U)
      apply Subtype.ext
      apply unique v b (ls' v a) _ (good v a)
      exact ⟨fun w => (op _).mp (h v U w _ ((op U).mpr rfl)),
        fun x w e => (op _).mp (k v U x w e)⟩
  · intro x
    induction x using Quotient.inductionOn with
    | _ v => exact Subtype.ext (li v)
  · intro x U V W h
    induction x using Quotient.inductionOn with
    | _ v =>
      obtain ⟨n,a⟩ := supp U
      obtain ⟨m,b⟩ := supp V
      apply (prod _ _ _).mpr
      change P (L v U.val) (L v V.val) = L v W.val
      rw [← (prod _ _ _).mp h]
      exact (lm v (a.up (le_max_left n m)) (b.up (le_max_right n m))).symm
  · intro x U
    induction x using Quotient.inductionOn with
    | _ v => exact Subtype.ext (la v U.val).symm
  · intro n
    obtain ⟨p,h,l⟩ := extend (Nat.pair 0) baseInj n
    obtain ⟨W,g,c,z,r,e⟩ := path h
    refine ⟨W,g,c,z,r,fun U s => ?_⟩
    exact transport W (act cpBase U) U p e _ baseInj l s (baseEq U.val) (baseOut U.val)
  · intro n
    let m := n*n+n
    obtain ⟨p,h,l⟩ := extend reidx bij.1 (m*m)
    obtain ⟨W,g,c,z,r,e⟩ := path h
    refine ⟨W,g,c,z,r,?_⟩
    intro u v U a b s
    have t : (tensorFinVec u v).bound ≤ m :=
      le_trans (Nat.mul_le_mul (max_le a b) (max_le a b)) (Nat.le_add_right _ _)
    change S n U.val at s
    exact transport W _ _ p e _ bij.1 l
      (ls _ t (s.up (Nat.le_add_left _ _))) (reEq u v U.val)
      (fun i j _ => ⟨bij.2 i,bij.2 j⟩)

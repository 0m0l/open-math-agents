import OMAStatements.S_mo_437215
import Mathlib

-- Problem: mo-437215
-- Upstream: https://mathoverflow.net/questions/437215
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



namespace OMA.Aux_mo_437215
open OMA.S_mo_437215

noncomputable def R := Real.sqrt 2
lemma rs : R ^ 2 = 2 := Real.sq_sqrt (by norm_num)
lemma rp : 1 < R := by
  have h : 0 ≤ R := Real.sqrt_nonneg _
  nlinarith [rs]

lemma irr (x : ℚ) : (x : ℝ) ≠ R := fun h => irrational_sqrt_two ⟨x,h⟩

lemma pos (a b : ℚ) : posQS2Bool a b = true ↔ 0 < (a : ℝ) + b * R := by
  simp only [posQS2Bool, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
  have sq : ((b : ℝ) * R)^2 = 2 * b * b := by rw [mul_pow, rs]; ring
  have hp : 0 < R := by linarith [rp]
  have aux (x y : ℝ) (hx : 0 < x) (hy : y < 0) :
      0 < x + y ↔ y^2 < x^2 := by
    constructor
    · intro h; nlinarith
    · intro h; nlinarith
  have neg (h : b < 0) : (b : ℝ) * R < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast h) hp
  have plus (h : 0 < b) : 0 < (b : ℝ) * R := mul_pos (by exact_mod_cast h) hp
  have left (h : 0 < a) (k : b < 0) :
      0 < (a : ℝ) + b * R ↔ 2*b*b < a*a := by
    rw [aux _ _ (by exact_mod_cast h) (neg k), sq, pow_two]
    norm_cast
  have right (h : a < 0) (k : 0 < b) :
      0 < (a : ℝ) + b * R ↔ a*a < 2*b*b := by
    rw [add_comm, aux _ _ (plus k) (by exact_mod_cast h), sq, pow_two]
    norm_cast
  constructor
  · rintro (((⟨h,k⟩|⟨h,k⟩)|⟨⟨h,k⟩,l⟩)|⟨⟨h,k⟩,l⟩)
    · positivity
    · positivity
    · exact (left h k).mpr l
    · exact (right h k).mpr l
  intro t
  rcases lt_or_ge b 0 with k|k
  · have h : 0 < (a : ℝ) := by linarith [neg k]
    have j : 0 < a := by exact_mod_cast h
    exact .inl (.inr ⟨⟨j,k⟩,(left j k).mp t⟩)
  by_cases h : 0 < a
  · exact .inl (.inl (.inl ⟨h,k⟩))
  have j : 0 < b := k.lt_of_ne (by
    rintro rfl
    simp at t
    exact h t)
  rcases lt_or_ge a 0 with i|i
  · exact .inr ⟨⟨i,j⟩,(right i j).mp t⟩
  exact .inl (.inl (.inr ⟨i,j⟩))

lemma margin (a b : ℚ) (hb : b < 0) (h : 0 < (a : ℝ) + b * R) :
    0 < posMargin a b ∧ (posMargin a b : ℝ) < a + b * R := by
  have hn : (b : ℝ) * R < 0 := mul_neg_of_neg_of_pos (by exact_mod_cast hb) (by linarith [rp])
  have ha : 0 < (a : ℝ) := by linarith
  have ha' : 0 < a := by exact_mod_cast ha
  have sq : ((b : ℝ) * R)^2 = 2 * b * b := by rw [mul_pow, rs]; ring
  simp only [posMargin, hb.not_ge, hb.not_gt, ha', hb, and_false, and_self, if_false, if_true]
  rw [← Rat.cast_pos (K := ℝ)]
  push_cast
  constructor
  · apply div_pos _ (by positivity)
    nlinarith
  · rw [div_lt_iff₀ (by positivity : 0 < 2 * (a : ℝ))]
    nlinarith [sq_pos_of_pos h]

noncomputable def E (z : QSqrt2) := (z.a : ℝ) + z.b * R
lemma inside (q : ℚ) (s : StairSeg) :
    inSegBool q s = true ↔ E s.lo ≤ q ∧ (q : ℝ) ≤ E s.hi := by
  simp [inSegBool, Bool.eq_false_iff, pos, E]
  constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith

structure Valid (s : StairSeg) : Prop where
  width : E s.lo ≤ E s.hi
  low : E s.lo = 0 ∨ s.lo.b < 0
  high : E s.hi = 1 ∨ 0 < s.hi.b

structure Gap (s t : StairSeg) : Prop where
  sep : E s.hi < E t.lo
  rising : s.val ≤ t.val
  right : 0 < s.hi.b
  left : t.lo.b < 0

inductive Good : StairSeg → List StairSeg → Prop
| last {s} : Valid s → E s.hi = 1 → Good s []
| step {s t l} : Valid s → Gap s t → Good t l → Good s (t :: l)

def Covers (l : List StairSeg) (q : ℚ) := ∃ s ∈ l, inSegBool q s = true

def mid (s t : StairSeg) (u : ℚ) : StairSeg :=
  let d := ratMin (posMargin (u - s.hi.a) (-s.hi.b)) (posMargin (t.lo.a - u) t.lo.b) / 2
  ⟨⟨u,-d⟩,⟨u,d⟩,(s.val+t.val)/2⟩

lemma middle {s t : StairSeg} (g : Gap s t) (u : ℚ)
    (a : E s.hi < u) (b : (u : ℝ) < E t.lo) :
    Gap s (mid s t u) ∧ Valid (mid s t u) ∧ Gap (mid s t u) t ∧
    inSegBool u (mid s t u) = true := by
  unfold E at a b
  obtain ⟨p,h⟩ := margin (u-s.hi.a) (-s.hi.b) (neg_lt_zero.mpr g.right) (by push_cast; linarith)
  obtain ⟨q,k⟩ := margin (t.lo.a-u) t.lo.b g.left (by push_cast; linarith)
  let d := ratMin (posMargin (u-s.hi.a) (-s.hi.b)) (posMargin (t.lo.a-u) t.lo.b) / 2
  have dp : 0 < d := by unfold d ratMin; split <;> positivity
  have dl : 2*d ≤ posMargin (u-s.hi.a) (-s.hi.b) := by unfold d ratMin; split <;> linarith
  have dr : 2*d ≤ posMargin (t.lo.a-u) t.lo.b := by unfold d ratMin; split <;> linarith
  have cl : 2*(d : ℝ) ≤ ↑(posMargin (u-s.hi.a) (-s.hi.b)) := by exact_mod_cast dl
  have cr : 2*(d : ℝ) ≤ ↑(posMargin (t.lo.a-u) t.lo.b) := by exact_mod_cast dr
  push_cast at h k
  have rd : 0 < (d : ℝ) := by exact_mod_cast dp
  have small : (d : ℝ)*R < 2*d := by
    have r : R < 2 := by nlinarith [rs]
    nlinarith
  have big : 0 < (d : ℝ)*R := mul_pos rd (by linarith [rp])
  have x : E (mid s t u).lo = (u : ℝ) - d*R := by
    change (u : ℝ) + ↑(-d)*R = _
    rw [Rat.cast_neg]; ring
  have y : E (mid s t u).hi = (u : ℝ) + d*R := rfl
  rw [inside, x, y]
  refine ⟨⟨?_,?_,g.right,neg_lt_zero.mpr dp⟩,
    ⟨?_,.inr (neg_lt_zero.mpr dp),.inr dp⟩,⟨?_,?_,dp,g.left⟩,?_,?_⟩
  · rw [x]; unfold E; linarith
  · change s.val ≤ (s.val+t.val)/2; linarith [g.rising]
  · linarith
  · rw [y]; unfold E; linarith
  · change (s.val+t.val)/2 ≤ t.val; linarith [g.rising]
  · linarith
  · linarith

lemma insert {s l} (G : Good s l) (u : ℚ) (one : u ≤ 1) :
    ∃ r, insertGap u (s :: l) = s :: r ∧ Good s r ∧ l ⊆ r ∧ ∀ _ : E s.lo ≤ u, Covers (s :: r) u := by
  have o : (u : ℝ) ≤ 1 := by exact_mod_cast one
  induction G with
  | @last s v e =>
    exact ⟨[],by rw [insertGap],.last v e, fun _ h => h,fun hu => ⟨s,by simp,(inside _ _).mpr ⟨hu, by linarith⟩⟩⟩
  | @step s t l v g G ih =>
    rw [insertGap]
    have test : (posQS2Bool (u-s.hi.a) (-s.hi.b) && posQS2Bool (t.lo.a-u) t.lo.b) = true ↔
        E s.hi < u ∧ (u : ℝ) < E t.lo := by
      simp only [Bool.and_eq_true, pos, E]
      push_cast
      constructor <;> rintro ⟨h,k⟩ <;> constructor <;> linarith
    split
    next H =>
      obtain ⟨a,b⟩ := test.mp H
      obtain ⟨i,j,k,m⟩ := middle g u a b
      exact ⟨mid s t u :: t :: l,rfl,.step v i (.step j k G),
        fun _ h => List.mem_cons_of_mem _ h,fun _ => ⟨mid s t u,by simp,m⟩⟩
    next H =>
      obtain ⟨r,e,w,sub,c⟩ := ih
      rw [e]
      refine ⟨_,rfl,.step v g w,List.cons_subset_cons _ sub,?_⟩
      intro hu
      rcases le_or_gt (u : ℝ) (E s.hi) with a|a
      · exact ⟨s,by simp,(inside _ _).mpr ⟨hu,a⟩⟩
      obtain ⟨z,hz,h⟩ := c (le_of_not_gt fun b => H (test.mpr ⟨a,b⟩))
      exact ⟨z,List.mem_cons_of_mem _ hz,h⟩

lemma lower {s l} (G : Good s l) {z} (h : z ∈ s :: l) :
    Valid z ∧ E s.lo ≤ E z.lo ∧ s.val ≤ z.val := by
  induction G with
  | last v _ => simp only [List.mem_singleton] at h; subst z; exact ⟨v,le_rfl,le_rfl⟩
  | step v g _ ih =>
    rcases List.mem_cons.mp h with rfl|h
    · exact ⟨v,le_rfl,le_rfl⟩
    obtain ⟨w,a,b⟩ := ih h
    exact ⟨w,v.width.trans (g.sep.le.trans a),g.rising.trans b⟩

lemma order {s l} (G : Good s l) {z t} (hz : z ∈ s :: l) (ht : t ∈ s :: l)
    (h : E z.lo ≤ E t.hi) : z.val ≤ t.val := by
  induction G with
  | last _ _ => simp only [List.mem_singleton] at hz ht; rw [hz,ht]
  | step v g w ih =>
    rcases List.mem_cons.mp hz with rfl|hz2
    · exact (lower (.step v g w) ht).2.2
    rcases List.mem_cons.mp ht with rfl|ht
    · exact (g.sep.not_ge ((lower w hz2).2.1.trans h)).elim
    exact ih hz2 ht

def OK (l : List StairSeg) := ∃ s r, l = s :: r ∧ Good s r ∧ E s.lo = 0

lemma found {l q v} (h : lookupSeg q l = some v) :
    ∃ s ∈ l, inSegBool q s = true ∧ s.val = v := by
  induction l with
  | nil => simp [lookupSeg] at h
  | cons s l ih =>
    rw [lookupSeg] at h
    split at h
    next k => exact ⟨s,by simp,k,Option.some.inj h⟩
    next =>
      obtain ⟨z,a,b⟩ := ih h
      exact ⟨z,List.mem_cons_of_mem _ a,b⟩

lemma existsLook {l q} (h : Covers l q) : ∃ v, lookupSeg q l = some v := by
  obtain ⟨z,hz,k⟩ := h
  induction l with
  | nil => simp at hz
  | cons s l ih =>
    rw [lookupSeg]
    split
    · exact ⟨_,rfl⟩
    next n =>
      rcases List.mem_cons.mp hz with rfl|hz2
      · contradiction
      exact ih hz2

lemma readSeg {l q s} (w : OK l) (a : s ∈ l) (b : inSegBool q s = true) :
    lookupSeg q l = some s.val := by
  obtain ⟨v,h⟩ := existsLook (show Covers l q from ⟨s,a,b⟩)
  obtain ⟨z,c,d,rfl⟩ := found h
  obtain ⟨t,r,rfl,G,_⟩ := w
  rw [h]
  obtain ⟨i,j⟩ := (inside _ _).mp b
  obtain ⟨k,m⟩ := (inside _ _).mp d
  rw [le_antisymm (order G c a (k.trans j)) (order G a c (i.trans m))]

lemma initial : OK stairInit := by
  unfold stairInit
  refine ⟨_,_,rfl,.step ⟨?_,.inl ?_,?_⟩ ⟨?_,?_,?_,?_⟩
    (.last ⟨?_,?_,.inl ?_⟩ ?_),?_⟩
  all_goals norm_num [E,ofRat] <;> nlinarith [rs,rp]

lemma advance (e : ℕ → ℚ) (n : ℕ) (w : OK (stairStep e n)) :
    OK (stairStep e (n+1)) ∧ stairStep e n ⊆ stairStep e (n+1) ∧
    (0 ≤ e n → e n ≤ 1 → Covers (stairStep e (n+1)) (e n)) := by
  rw [stairStep]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  split
  next h =>
    cases k : lookupSeg (e n) (stairStep e n) with
    | some v =>
      obtain ⟨s,a,b,_⟩ := found k
      exact ⟨w,fun _ i => i,fun _ _ => ⟨s,a,b⟩⟩
    | none =>
      obtain ⟨s,l,j,G,zero⟩ := w
      obtain ⟨r,i,V,sub,c⟩ := insert G (e n) h.2
      simp only [j,i]
      exact ⟨⟨_,_,rfl,V,zero⟩,List.cons_subset_cons _ sub,
        fun a _ => c (by rw [zero]; exact_mod_cast a)⟩
  next h => exact ⟨w,fun _ i => i,fun a b => (h ⟨a,b⟩).elim⟩

lemma ok (e : ℕ → ℚ) (n : ℕ) : OK (stairStep e n) := by
  induction n with
  | zero => rw [stairStep]; exact initial
  | succ n ih => exact (advance e n ih).1

lemma stable (e : ℕ → ℚ) (n m : ℕ) (h : n ≤ m) (q v : ℚ)
    (k : lookupSeg q (stairStep e n) = some v) :
    lookupSeg q (stairStep e m) = some v := by
  induction m, h using Nat.le_induction with
  | base => exact k
  | succ m _ ih =>
    obtain ⟨s,a,b,rfl⟩ := found ih
    exact readSeg (ok e _) ((advance e m (ok e m)).2.1 a) b

lemma ab (x : ℚ) : ratAbs x = |x| := by unfold ratAbs; split <;> simp_all [abs_of_nonneg, abs_of_neg]

lemma radius (x : ℚ) (a b : ℝ) (ha : a < x) (hb : (x : ℝ) < b) :
    ∃ d : ℚ, 0 < d ∧ ∀ y : ℚ, ratAbs (y-x) < d → a < y ∧ (y : ℝ) < b := by
  obtain ⟨d,p,k⟩ := exists_rat_btwn (show (0 : ℝ) < min (x-a) (b-x) from
    lt_min (by linarith) (by linarith))
  obtain ⟨i,j⟩ := lt_min_iff.mp k
  refine ⟨d,by exact_mod_cast p,?_⟩
  intro y h
  rw [ab,abs_lt] at h
  have t : -(d : ℝ) < (y : ℝ)-x ∧ (y : ℝ)-x < d := by exact_mod_cast h
  constructor <;> linarith

lemma neE (z : QSqrt2) (h : z.b ≠ 0) (x : ℚ) : E z ≠ x := by
  intro e
  apply irr ((x-z.a)/z.b)
  unfold E at e
  push_cast
  rw [div_eq_iff (by exact_mod_cast h : (z.b : ℝ) ≠ 0)]
  linarith

lemma nearby {s : StairSeg} (v : Valid s) (x : ℚ) (hx : inSegBool x s = true)
    (x0 : 0 ≤ x) (x1 : x ≤ 1) :
    ∃ d : ℚ, 0 < d ∧ ∀ y : ℚ, 0 ≤ y → y ≤ 1 → ratAbs (y-x) < d → inSegBool y s = true := by
  obtain ⟨a,b⟩ := (inside _ _).mp hx
  let L := if s.lo.b < 0 then E s.lo else -1
  let U := if 0 < s.hi.b then E s.hi else 2
  have i : L < x := by
    unfold L
    split
    next h => exact a.lt_of_ne (neE _ h.ne x)
    next => linarith [show (0 : ℝ) ≤ x by exact_mod_cast x0]
  have j : (x : ℝ) < U := by
    unfold U
    split
    next h => exact b.lt_of_ne (neE _ h.ne' x).symm
    next => linarith [show (x : ℝ) ≤ 1 by exact_mod_cast x1]
  obtain ⟨d,p,k⟩ := radius x L U i j
  refine ⟨d,p,?_⟩
  intro y y0 y1 h
  obtain ⟨l,r⟩ := k y h
  rw [inside]
  constructor
  · rcases v.low with e|e
    · rw [e]; exact_mod_cast y0
    simpa [L,e] using l.le
  · rcases v.high with e|e
    · rw [e]; exact_mod_cast y1
    simpa [U,e] using r.le

lemma deriv {f} (h : LocallyConstOnUnit f) (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1) :
    PointwiseZeroDerivAt f x := by
  intro ε p
  obtain ⟨d,k,l⟩ := h x a b
  refine ⟨d,k,?_⟩
  intro y i j m
  rw [l y i j m,sub_self,ab,abs_zero,ab]
  positivity

section
variable (e : ℕ → ℚ) (i : ℚ → ℕ) (H : ∀ q, 0 ≤ q → q ≤ 1 → e (i q) = q)
include H

lemma total (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1) :
    lookupSeg x (stairStep e (i x+1)) = some (stairLimit e i x) := by
  have c := (advance e (i x) (ok e _)).2.2
  rw [H x a b] at c
  obtain ⟨v,k⟩ := existsLook (c a b)
  simp [stairLimit,k]

lemma limitEq (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1) (n : ℕ) (v : ℚ)
    (h : lookupSeg x (stairStep e n) = some v) : stairLimit e i x = v := by
  have k := stable e _ (max (i x+1) n) (le_max_left _ _) _ _ (total e i H x a b)
  rw [stable e _ _ (le_max_right _ _) _ _ h] at k
  exact (Option.some.inj k).symm

lemma localLimit : LocallyConstOnUnit (stairLimit e i) := by
  intro x a b
  obtain ⟨s,m,k,r⟩ := found (total e i H x a b)
  have w := ok e (i x+1)
  have v : Valid s := by
    obtain ⟨t,l,j,G,_⟩ := w
    rw [j] at m
    exact (lower G m).1
  obtain ⟨d,p,c⟩ := nearby v x k a b
  refine ⟨d,p,?_⟩
  intro y h j z
  rw [← r]
  exact limitEq e i H y h j _ _ (readSeg w m (c y h j z))

lemma monoLimit : MonotoneOnUnit (stairLimit e i) := by
  intro x y a b c
  let n := max (i x+1) (i y+1)
  obtain ⟨s,m,k,r⟩ := found (stable e _ n (le_max_left _ _) _ _ (total e i H x a (b.trans c)))
  obtain ⟨t,l,h,j⟩ := found (stable e _ n (le_max_right _ _) _ _ (total e i H y (a.trans b) c))
  obtain ⟨z,u,w,G,_⟩ := ok e n
  rw [w] at m l
  rw [← r,← j]
  exact order G m l (((inside _ _).mp k).1.trans
    ((show (x : ℝ) ≤ y by exact_mod_cast b).trans ((inside _ _).mp h).2))

lemma ends : stairLimit e i 0 = 0 ∧ stairLimit e i 1 = 1 ∧
    (e 0 = 1/2 → stairLimit e i (1/2) = 1/2) := by
  refine ⟨limitEq e i H _ le_rfl zero_le_one 0 _ ?_,
    limitEq e i H _ zero_le_one le_rfl 0 _ ?_,?_⟩
  · norm_num [stairStep,stairInit,lookupSeg,inSegBool,posQS2Bool,ofRat]
  · norm_num [stairStep,stairInit,lookupSeg,inSegBool,posQS2Bool,ofRat]
  intro h
  apply limitEq e i H _ (by norm_num) (by norm_num) 1
  rw [stairStep,stairStep,h]
  norm_num [stairInit,lookupSeg,inSegBool,posQS2Bool,ofRat,insertGap,posMargin,ratMin]
end

lemma unpair (a b m k : ℕ) (h : k+m = a+b) :
    unpairAux ((a+b)*(a+b+1)/2+b - k*(k+1)/2) k = (a,b) := by
  induction m generalizing k with
  | zero =>
    simp only [Nat.add_zero] at h
    subst k
    rw [Nat.add_sub_cancel_left, unpairAux, if_pos (by omega)]
    simp
  | succ m ih =>
    have step : (k+1)*(k+1+1)/2 = k*(k+1)/2+(k+1) := by
      rw [show (k+1)*(k+1+1) = k*(k+1)+(k+1)*2 by ring, Nat.add_mul_div_right _ _ (by decide)]
    have le : (k+1)*(k+1+1)/2 ≤ (a+b)*(a+b+1)/2 :=
      Nat.div_le_div_right (Nat.mul_le_mul (by omega) (by omega))
    rw [unpairAux,if_neg (by omega),← Nat.sub_add_eq,← step]
    exact ih _ (by omega)

lemma enumeration (q : ℚ) (a : 0 ≤ q) (_b : q ≤ 1) : ratEnum (ratIdx q) = q := by
  have h := unpair q.num.toNat (q.den-1) (q.num.toNat+(q.den-1)) 0 (by omega)
  simp only [zero_mul,Nat.zero_div,Nat.sub_zero] at h
  simp only [ratIdx,pairNat,ratEnum,h,Nat.sub_add_cancel q.den_pos]
  rw [← Int.cast_natCast,Int.toNat_of_nonneg (Rat.num_nonneg.mpr a),Rat.num_div_den]

lemma propagate (f : ℚ → ℚ) (c d : ℚ) (p : 0 < d)
    (h : ∀ x y : ℚ, 0 ≤ x → x ≤ y → y ≤ 1 → y-x < d → |f y-f x| ≤ c*(y-x))
    (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1) : |f x-f 0| ≤ c*x := by
  obtain ⟨n,k⟩ := pow_unbounded_of_one_lt (x/d) (by norm_num : (1 : ℚ) < 2)
  have aux (m : ℕ) (u v : ℚ) (i : 0 ≤ u) (j : u ≤ v) (l : v ≤ 1)
      (z : v-u < 2^m*d) : |f v-f u| ≤ c*(v-u) := by
    induction m generalizing u v with
    | zero => exact h u v i j l (by simpa using z)
    | succ m ih =>
      rw [pow_succ] at z
      let w := (u+v)/2
      have uw : u ≤ w := by unfold w; linarith
      have wv : w ≤ v := by unfold w; linarith
      have left := ih u w i uw (wv.trans l) (by unfold w; linarith)
      have right := ih w v (i.trans uw) wv l (by unfold w; linarith)
      linarith [abs_sub_le (f v) (f w) (f u)]
  simpa using aux n 0 x le_rfl a b (by simpa using (div_lt_iff₀ p).mp k)

lemma constant (f : ℚ → ℚ) (h : UniformZeroDerivOnUnit f) (x : ℚ) (a : 0 ≤ x) (b : x ≤ 1) :
    f x = f 0 := by
  by_contra n
  have p := abs_pos.mpr (sub_ne_zero.mpr n)
  obtain ⟨d,k,l⟩ := h (|f x-f 0|/2) (by positivity)
  have est : |f x-f 0| ≤ |f x-f 0|/2*x := by
    apply propagate f _ d k _ x a b
    intro u v i j m z
    specialize l u v i (j.trans m) (i.trans j) m
    simp only [ab, abs_of_nonneg (sub_nonneg.mpr j)] at l
    exact l z
  nlinarith

lemma irrationalCut (q : ℚ) : 2*q*q ≠ 1 := by
  intro h
  have k : 2*(q : ℝ)*q = 1 := by exact_mod_cast h
  have r := irr |2*q|
  push_cast at r
  apply r
  have eq : |2*(q : ℝ)|^2 = R^2 := by rw [sq_abs,rs]; nlinarith
  nlinarith [abs_nonneg (2*(q : ℝ)),rp]

lemma localCut : LocallyConstOnUnit cutStep := by
  intro x a b
  have p := abs_pos.mpr (sub_ne_zero.mpr (irrationalCut x))
  refine ⟨|2*x*x-1|/4,by positivity,?_⟩
  intro y i j h
  rw [ab] at h
  have bound : |2*y*y-2*x*x| ≤ |y-x| * 4 := by
    rw [show 2*y*y-2*x*x = (y-x)*(2*y+2*x) by ring, abs_mul,
      abs_of_nonneg (by linarith : 0 ≤ 2*y+2*x)]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)
  have t := abs_lt.mp (show |2*y*y-2*x*x| < |2*x*x-1| by linarith)
  unfold cutStep
  split_ifs with k l l
  · rfl
  · rw [abs_of_nonneg (by linarith : 0 ≤ 2*x*x-1)] at t
    linarith
  · rw [abs_of_neg (by linarith : 2*x*x-1 < 0)] at t
    linarith
  · rfl

lemma monoCut : MonotoneOnUnit cutStep := by
  intro x y a b _
  have s : 2*x*x ≤ 2*y*y := by nlinarith
  unfold cutStep
  split_ifs <;> linarith

lemma notUniform : ¬ UniformContOnUnit cutStep := by
  intro h
  obtain ⟨d,k,l⟩ := h 1 zero_lt_one
  have e : |cutStep 1-cutStep 0| ≤ 0*1 := by
    apply propagate cutStep 0 d k _ 1 zero_le_one le_rfl
    intro u v i j m z
    specialize l u v i (j.trans m) (i.trans j) m
    simp only [ab,abs_of_nonneg (sub_nonneg.mpr j)] at l
    specialize l z
    unfold cutStep at *
    split_ifs at * <;> norm_num at *
  norm_num [cutStep] at e

lemma obstruction (f : ℚ → ℚ) (a : f 0 = 0) (b : f 1 = 1) : ¬ UniformZeroDerivOnUnit f := by
  intro h
  have k := constant f h 1 zero_le_one le_rfl
  linarith

end OMA.Aux_mo_437215

open OMA.Aux_mo_437215 OMA.S_mo_437215

theorem OMA.solution : type_of% @OMA.S_mo_437215.main := by
  have a : cutStep 0 = 0 := by norm_num [cutStep]
  have b : cutStep 1 = 1 := by norm_num [cutStep]
  refine ⟨⟨irrationalCut,localCut,deriv localCut,monoCut,a,b,notUniform⟩,?_,
    ⟨by rw [ratEnum],enumeration⟩,constant,obstruction _ a b,?_⟩
  · intro e i h
    exact ⟨stable e,total e i h,localLimit e i h,deriv (localLimit e i h),monoLimit e i h,ends e i h⟩
  · intro e i h
    exact obstruction _ (ends e i h).1 (ends e i h).2.1

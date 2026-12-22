import OMAReductions.R_oeis_a228947_R1_H3_R2
import Mathlib
open ArithmeticFunction Finset
namespace Four

structure Fr where
  n : ℕ
  d : ℕ

-- The certificate computes only natural numerators and denominators.
-- Rational values are used in the soundness proof.
def Fr.val (x : Fr) : ℚ := x.n / (x.d : ℚ)
def Fr.mul (x y : Fr) : Fr := ⟨x.n * y.n, x.d * y.d⟩
def unit : Fr := ⟨1,1⟩
def geom (q a : ℕ) : Fr := ⟨q^(2*a+1) - 1, (q-1)*q^(2*a)⟩
def lim (q : ℕ) : Fr := ⟨q,q-1⟩
def phi (q : ℕ) : Fr := ⟨q-1,q⟩
def S (q a : ℕ) : ℚ := (geom q a).val
def T (q : ℕ) : ℚ := (phi q).val

lemma mul_val (x y : Fr) : (x.mul y).val = x.val * y.val := by
  simp [Fr.mul, Fr.val, div_mul_div_comm]

lemma nn (x : Fr) : 0 ≤ x.val := by unfold Fr.val; positivity

lemma phi_val {q : ℕ} (hq : 2 ≤ q) : T q = 1 - (q : ℚ)⁻¹ := by
  have h : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  unfold T phi Fr.val
  simp only [Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one]
  field_simp

lemma phi_mono {q p : ℕ} (hq : 2 ≤ q) (h : q ≤ p) : T q ≤ T p := by
  rw [phi_val hq, phi_val (hq.trans h)]
  apply sub_le_sub_left
  rw [← one_div, ← one_div]
  exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < q by omega)) (by exact_mod_cast h)

lemma geom_val {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    S q a = (∑ i ∈ range (2*a+1), (q : ℚ)^i) / (q : ℚ)^(2*a) := by
  have h : (1 : ℚ) < q := by exact_mod_cast (by omega : 1 < q)
  have hp := pow_pos (show 0 < q by omega) (2*a+1)
  unfold S geom Fr.val
  simp only [Nat.cast_sub hp, Nat.cast_sub (show 1 ≤ q by omega), Nat.cast_one,
    Nat.cast_pow, Nat.cast_mul]
  rw [← mul_geom_sum, mul_div_mul_left _ _ (sub_ne_zero.mpr (ne_of_gt h))]

lemma series {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    S q a = ∑ i ∈ range (2*a+1), ((q : ℚ)⁻¹)^i := by
  rw [geom_val hq, Finset.sum_div, ← Finset.sum_range_reflect]
  apply sum_congr rfl
  intro i hi
  have hi' := mem_range.mp hi
  have h : (0 : ℚ) < q := by exact_mod_cast (by omega : 0 < q)
  rw [inv_pow, div_eq_iff (by positivity), ← div_eq_inv_mul, eq_div_iff (by positivity),
    ← pow_add]
  congr 1
  omega

lemma mono {q p a b : ℕ} (hp : 2 ≤ p) (h : p ≤ q) (ha : a ≤ b) :
    S q a ≤ S p b := by
  rw [series (hp.trans h), series hp]
  refine le_trans (sum_le_sum (s := range (2*a+1)) (g := fun i => ((p : ℚ)⁻¹)^i) ?_) ?_
  · intro i _
    apply pow_le_pow_left₀ (by positivity)
    rw [← one_div, ← one_div]
    exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast h)
  · exact sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; positivity)

lemma ceiling {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : S q a ≤ (lim q).val := by
  have h : 0 < q-1 := by omega
  unfold S geom lim Fr.val
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  norm_cast
  rw [pow_succ]
  exact le_trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _)) (by apply le_of_eq; ring)

-- Each box bounds one prime and its exponent in m. A zero upper endpoint
-- leaves the prime unbounded. The exponent field is a lower bound unless fixed.
structure Box where
  lo : ℕ
  hi : ℕ
  a : ℕ
  fixed : Bool

def InBox (f : ℕ → ℕ) (b : Box) (q : ℕ) : Prop :=
  q.Prime ∧ 2 ≤ b.lo ∧ b.lo ≤ q ∧ (b.hi = 0 ∨ q ≤ b.hi) ∧
    b.a ≤ f q ∧ (b.fixed = true → f q = b.a)

def lower (b : Box) := if b.hi = 0 then unit else geom b.hi b.a
def upper (b : Box) := if b.fixed then geom b.lo b.a else lim b.lo
def top (b : Box) := if b.hi = 0 then unit else phi b.hi

lemma one_le {q : ℕ} (hq : 2 ≤ q) (a : ℕ) : 1 ≤ S q a := by
  rw [series hq]
  simpa using single_le_sum (f := fun i : ℕ => ((q : ℚ)⁻¹)^i)
    (fun _ _ => by positivity) (mem_range.mpr (show 0 < 2*a+1 by omega))

lemma bounds {f b q} (h : InBox f b q) :
    (lower b).val ≤ S q (f q) ∧ S q (f q) ≤ (upper b).val ∧
    T b.lo ≤ T q ∧ T q ≤ (top b).val := by
  obtain ⟨hp, hl, hq, hh, ha, hf⟩ := h
  refine ⟨?_, ?_, phi_mono hl hq, ?_⟩
  · unfold lower
    split
    · simpa [unit, Fr.val] using one_le hp.two_le (f q)
    · exact mono hp.two_le (hh.resolve_left (by assumption)) ha
  · unfold upper
    split
    · exact mono hl hq (hf (by assumption)).le
    · exact (mono hl hq le_rfl).trans (ceiling hl _)
  · unfold top
    split
    · rw [phi_val hp.two_le]
      simp [unit, Fr.val]
    · exact phi_mono hp.two_le (hh.resolve_left (by assumption))

def prod (g : Box → Fr) : List Box → Fr
  | [] => unit
  | b :: bs => (g b).mul (prod g bs)

def Fits (f : ℕ → ℕ) := List.Forall₂ (InBox f)

lemma prod_le {f bs qs} (h : Fits f bs qs) (g : Box → Fr) (v : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ v q)
    (hg : ∀ b q, InBox f b q → (g b).val ≤ v q) :
    (prod g bs).val ≤ (qs.map v).prod := by
  induction h with
  | nil => simp [prod, unit, Fr.val]
  | cons h _ ih =>
    rw [prod, mul_val, List.map_cons, List.prod_cons]
    exact mul_le_mul (hg _ _ h) ih (nn _) (hv _)

lemma le_prod {f bs qs} (h : Fits f bs qs) (g : Box → Fr) (v : ℕ → ℚ)
    (hv : ∀ q, 0 ≤ v q)
    (hg : ∀ b q, InBox f b q → v q ≤ (g b).val) :
    (qs.map v).prod ≤ (prod g bs).val := by
  induction h with
  | nil => simp [prod, unit, Fr.val]
  | cons h _ ih =>
    rw [prod, mul_val, List.map_cons, List.prod_cons]
    exact mul_le_mul (hg _ _ h) ih (List.prod_nonneg (by simpa only [List.forall_mem_map] using fun x _ => hv x)) (nn _)

def ltAdd (x y : Fr) : Bool :=
  decide (0 < x.d ∧ 0 < y.d ∧ x.n * y.d < (y.d + y.n) * x.d)

def gtAdd (x y : Fr) : Bool :=
  decide (0 < x.d ∧ 0 < y.d ∧ (y.d + y.n) * x.d < x.n * y.d)

lemma add_val {y : Fr} (h : 0 < y.d) :
    1 + y.val = ((y.d : ℚ) + y.n) / y.d := by
  unfold Fr.val
  rw [add_div, div_self (by positivity)]

lemma lt_sound {x y} (h : ltAdd x y) : x.val < 1 + y.val := by
  obtain ⟨hx,hy,h⟩ := of_decide_eq_true h
  rw [add_val hy, Fr.val, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

lemma gt_sound {x y} (h : gtAdd x y) : 1 + y.val < x.val := by
  obtain ⟨hx,hy,h⟩ := of_decide_eq_true h
  rw [add_val hy, Fr.val, div_lt_div_iff₀ (by positivity) (by positivity)]
  exact_mod_cast h

def Eqn (f : ℕ → ℕ) (qs : List ℕ) :=
  (qs.map fun q => S q (f q)).prod = 1 + (qs.map T).prod

-- The left test forces the normalized divisor sum above 1 + the totient ratio.
-- The right test forces it below. Both tests use strict inequalities.
def leaf (bs : List Box) :=
  gtAdd (prod lower bs) (prod top bs) || ltAdd (prod upper bs) (prod (fun b => phi b.lo) bs)

lemma exclude {f bs qs} (h : Fits f bs qs) (e : Eqn f qs) (hl : leaf bs) : False := by
  let v := fun q => S q (f q)
  have hv : ∀ q, 0 ≤ v q := fun _ => nn _
  have ht : ∀ q, 0 ≤ T q := fun _ => nn _
  unfold Eqn at e
  rcases Bool.or_eq_true_iff.mp hl with h1|h1
  · have a := prod_le h lower v hv (fun _ _ b => (bounds b).1)
    have b := le_prod h top T ht (fun _ _ b => (bounds b).2.2.2)
    exact (gt_sound h1).not_ge (a.trans (e.le.trans (add_le_add_right b _)))
  · have a := le_prod h upper v hv (fun _ _ b => (bounds b).2.1)
    have b := prod_le h (fun b => phi b.lo) T ht (fun _ _ b => (bounds b).2.2.1)
    exact (lt_sound h1).not_ge ((add_le_add_right b 1).trans (e.ge.trans a))

def liftLo (p : ℕ) (b : Box) : Box := { b with lo := max p b.lo }

lemma liftFits {p f bs qs} (h : Fits f bs qs) (hs : ∀ q ∈ qs, p ≤ q) :
    Fits f (bs.map (liftLo p)) qs := by
  induction h with
  | nil => exact .nil
  | cons h _ ih =>
    obtain ⟨hp,hl,hq,hh⟩ := h
    exact .cons ⟨hp, le_max_of_le_right hl, max_le (hs _ (by simp)) hq, hh⟩
      (ih fun q hq => hs q (by simp [hq]))

def edit (g : Box → Box) : ℕ → List Box → List Box
  | _, [] => []
  | 0, b :: bs => g b :: bs.map (liftLo ((g b).lo + 1))
  | i+1, b :: bs => b :: edit g i bs

lemma branch {f bs qs} (h : Fits f bs qs) (hs : qs.Pairwise (· < ·)) (i : ℕ)
    (g k : Box → Box)
    (hk : ∀ b q, InBox f b q → InBox f (g b) q ∨ InBox f (k b) q) :
    Fits f (edit g i bs) qs ∨ Fits f (edit k i bs) qs := by
  induction h generalizing i with
  | nil => exact .inl (by rw [edit]; exact .nil)
  | cons h ht ih =>
    obtain ⟨ha,hs⟩ := List.pairwise_cons.mp hs
    cases i with
    | zero =>
      rw [edit, edit]
      rcases hk _ _ h with hh|hh
      · exact .inl (.cons hh (liftFits ht fun q hq => Nat.lt_of_le_of_lt hh.2.2.1 (ha q hq)))
      · exact .inr (.cons hh (liftFits ht fun q hq => Nat.lt_of_le_of_lt hh.2.2.1 (ha q hq)))
    | succ i =>
      rw [edit, edit]
      exact (ih hs i).imp (.cons h) (.cons h)

def left (n : ℕ) (b : Box) : Box :=
  if n = 0 then {b with fixed := true} else {b with hi := n}

def right (n : ℕ) (b : Box) : Box :=
  if n = 0 then {b with a := b.a+1, fixed := false} else {b with lo := n+1}

lemma splitBox (f : ℕ → ℕ) (n : ℕ) (b : Box) (q : ℕ) (h : InBox f b q) :
    InBox f (left n b) q ∨ InBox f (right n b) q := by
  obtain ⟨hp,hl,hq,hh,ha,hf⟩ := h
  by_cases hn : n = 0
  · simp only [left, right, if_pos hn]
    rcases ha.eq_or_lt with he|he
    · exact .inl ⟨hp,hl,hq,hh,ha,fun _ => he.symm⟩
    · exact .inr ⟨hp,hl,hq,hh,he,by simp⟩
  · simp only [left, right, if_neg hn]
    rcases le_or_gt q n with he|he
    · exact .inl ⟨hp,hl,hq,.inr he,ha,hf⟩
    · exact .inr ⟨hp,by dsimp; omega,he,hh,ha,hf⟩

def bad (d : ℕ) (b : Box) : Bool :=
  decide (b.lo = b.hi ∧ 1 < d ∧ d < b.lo ∧ b.lo % d = 0)

lemma composite {f bs qs} (h : Fits f bs qs) (d : ℕ) (hb : bs.any (bad d)) : False := by
  induction h with
  | nil => simp at hb
  | @cons b q bs qs h _ ih =>
    rw [List.any_cons, Bool.or_eq_true] at hb
    rcases hb with hb|hb
    · obtain ⟨he,hd,hl,hr⟩ := of_decide_eq_true hb
      obtain ⟨hp,h2,hq,hh,_⟩ := h
      have e : b.lo = q := by omega
      rw [e] at hr
      have := hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hr)
      omega
    · exact ih hb

-- A cut at zero splits off the least exponent. Other cuts partition
-- an entire prime interval. Thus even a long jump has a checked left child.
-- A skip certifies a composite singleton by a proper divisor.
inductive Tree where
  | done
  | skip (d : ℕ)
  | cut (i n : ℕ) (a b : Tree)

open Four.Tree

def test : Tree → List Box → Bool
  | done, bs => leaf bs
  | skip d, bs => bs.any (bad d)
  | cut i n a b, bs => test a (edit (left n) i bs) && test b (edit (right n) i bs)

lemma sound {f bs qs} (h : Fits f bs qs) (hs : qs.Pairwise (· < ·)) (e : Eqn f qs)
    (t : Tree) (ht : test t bs) : False := by
  induction t generalizing bs with
  | done => exact exclude h e ht
  | skip d => exact composite h d ht
  | cut i n a b ia ib =>
    rw [test, Bool.and_eq_true] at ht
    rcases branch h hs i (left n) (right n) (splitBox f n) with hh|hh
    · exact ia hh ht.1
    · exact ib hh ht.2

def start : List Box := [⟨3,7,1,false⟩, ⟨3,0,1,false⟩, ⟨3,0,1,false⟩, ⟨3,0,1,false⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 4000000 in
def proofTree : Tree :=

 (cut 0 3
 (cut 1 4 (skip 2)
 (cut 1 5 done
 (cut 1 6 (skip 2)
 (cut 1 7 done
 (cut 1 8 (skip 2)
 (cut 1 9 (skip 3)
 (cut 1 10 (skip 2)
 (cut 1 11
 (cut 2 12 (skip 2)
 (cut 2 13 done
 (cut 2 14 (skip 2)
 (cut 2 15 (skip 3)
 (cut 2 16 (skip 2)
 (cut 2 17 done
 (cut 2 18 (skip 2)
 (cut 0 0
 (cut 2 19 done
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23 done
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29 done
 (cut 2 30 (skip 2)
 (cut 2 31 done
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37 done
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41 done
 (cut 2 42 (skip 2)
 (cut 2 43 done
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47 done
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7)
 (cut 2 50 (skip 2)
 (cut 2 51 (skip 3)
 (cut 2 52 (skip 2)
 (cut 2 53 done
 (cut 2 54 (skip 2)
 (cut 2 55 (skip 5)
 (cut 2 56 (skip 2)
 (cut 2 57 (skip 3)
 (cut 2 58 (skip 2)
 (cut 2 59 done
 (cut 2 60 (skip 2)
 (cut 2 61 done
 (cut 2 62 (skip 2)
 (cut 2 63 (skip 3)
 (cut 2 64 (skip 2)
 (cut 2 65 (skip 5)
 (cut 2 66 (skip 2)
 (cut 2 67 done
 (cut 2 68 (skip 2)
 (cut 2 69 (skip 3)
 (cut 2 70 (skip 2)
 (cut 2 71 done
 (cut 2 72 (skip 2)
 (cut 2 73 done
 (cut 2 74 (skip 2)
 (cut 2 75 (skip 3)
 (cut 2 76 (skip 2)
 (cut 2 77 (skip 7)
 (cut 2 78 (skip 2)
 (cut 2 79 done
 (cut 2 80 (skip 2)
 (cut 2 81 (skip 3)
 (cut 2 82 (skip 2)
 (cut 2 83 done
 (cut 2 84 (skip 2)
 (cut 2 85 (skip 5)
 (cut 2 86 (skip 2)
 (cut 2 87 (skip 3)
 (cut 2 88 (skip 2)
 (cut 2 89 done
 (cut 2 90 (skip 2)
 (cut 2 91 (skip 7)
 (cut 2 92 (skip 2)
 (cut 2 93 (skip 3)
 (cut 2 94 (skip 2)
 (cut 2 95 (skip 5)
 (cut 2 96 (skip 2)
 (cut 2 97 done
 (cut 2 98 (skip 2)
 (cut 2 99 (skip 3)
 (cut 2 100 (skip 2)
 (cut 2 101 done
 (cut 2 102 (skip 2)
 (cut 2 103 done
 (cut 2 104 (skip 2)
 (cut 2 105 (skip 3)
 (cut 2 106 (skip 2)
 (cut 2 107 done
 (cut 2 108 (skip 2)
 (cut 2 109 done
 (cut 2 110 (skip 2)
 (cut 2 111 (skip 3)
 (cut 2 112 (skip 2)
 (cut 2 113 done
 (cut 2 114 (skip 2)
 (cut 2 115 (skip 5)
 (cut 2 116 (skip 2)
 (cut 2 117 (skip 3)
 (cut 2 118 (skip 2)
 (cut 2 119 (skip 7)
 (cut 2 120 (skip 2)
 (cut 2 121 (skip 11)
 (cut 2 122 (skip 2)
 (cut 2 123 (skip 3)
 (cut 2 124 (skip 2)
 (cut 2 125 (skip 5)
 (cut 2 126 (skip 2)
 (cut 2 127
 (cut 3 2216 done
 (cut 3 2217 (skip 3)
 (cut 3 2218 (skip 2)
 (cut 3 2219 (skip 7)
 (cut 3 2220 (skip 2)
 (cut 1 0 done done))))))
 (cut 2 128 (skip 2)
 (cut 2 129 (skip 3)
 (cut 2 130 (skip 2)
 (cut 2 131
 (cut 3 1441 done
 (cut 3 1442 (skip 2)
 (cut 3 1443 (skip 3)
 (cut 3 1444 (skip 2)
 (cut 3 1445 (skip 5)
 (cut 3 1446 (skip 2)
 (cut 1 0 done
 (cut 3 6599 done
 (cut 3 6600 (skip 2)
 (cut 3 6601 (skip 7)
 (cut 3 6602 (skip 2)
 (cut 3 6603 (skip 3)
 (cut 3 6604 (skip 2)
 (cut 3 6605 (skip 5)
 (cut 3 6606 (skip 2)
 (cut 1 0
 (cut 2 0 done
 (cut 3 6613 done
 (cut 3 6614 (skip 2) done)))
 (cut 3 6800 done
 (cut 3 6801 (skip 3)
 (cut 3 6802 (skip 2)
 (cut 2 0
 (cut 1 0 done
 (cut 3 6803 done done))
 (cut 3 6815 done
 (cut 3 6816 (skip 2)
 (cut 3 6817 (skip 17)
 (cut 3 6818 (skip 2) done))))))))))))))))))))))))
 (cut 2 132 (skip 2)
 (cut 2 133 (skip 7)
 (cut 2 134 (skip 2)
 (cut 2 135 (skip 3)
 (cut 2 136 (skip 2)
 (cut 2 137
 (cut 3 970 done
 (cut 1 0
 (cut 3 971 done done)
 (cut 3 2047 done
 (cut 3 2048 (skip 2)
 (cut 3 2049 (skip 3)
 (cut 3 2050 (skip 2)
 (cut 3 2051 (skip 7)
 (cut 3 2052 (skip 2)
 (cut 1 0 done
 (cut 3 2066 done
 (cut 3 2067 (skip 3)
 (cut 3 2068 (skip 2) done))))))))))))
 (cut 2 138 (skip 2)
 (cut 2 139
 (cut 3 880 done
 (cut 1 0 done
 (cut 3 1683 done
 (cut 3 1684 (skip 2)
 (cut 3 1685 (skip 5)
 (cut 3 1686 (skip 2)
 (cut 3 1687 (skip 7)
 (cut 3 1688 (skip 2)
 (cut 3 1689 (skip 3)
 (cut 3 1690 (skip 2)
 (cut 3 1691 (skip 19)
 (cut 3 1692 (skip 2)
 (cut 1 0 done
 (cut 3 1695 done
 (cut 3 1696 (skip 2)
 (cut 2 0 done
 (cut 3 1697 done done)))))))))))))))))
 (cut 2 140 (skip 2)
 (cut 2 141 (skip 3)
 (cut 2 142 (skip 2)
 (cut 2 143 (skip 11)
 (cut 2 144 (skip 2)
 (cut 2 145 (skip 5)
 (cut 2 146 (skip 2)
 (cut 2 147 (skip 3)
 (cut 2 148 (skip 2)
 (cut 2 149
 (cut 3 616 done
 (cut 1 0
 (cut 3 617
 (cut 2 0 done done) done)
 (cut 3 925 done
 (cut 3 926 (skip 2)
 (cut 3 927 (skip 3)
 (cut 3 928 (skip 2)
 (cut 1 0 done
 (cut 3 929 done
 (cut 3 930 (skip 2) done)))))))))
 (cut 2 150 (skip 2)
 (cut 2 151
 (cut 3 584 done
 (cut 3 585 (skip 3)
 (cut 3 586 (skip 2)
 (cut 1 0 done
 (cut 3 854 done
 (cut 3 855 (skip 3)
 (cut 3 856 (skip 2)
 (cut 1 0 done
 (cut 3 857 done
 (cut 3 858 (skip 2) done))))))))))
 (cut 2 152 (skip 2)
 (cut 2 153 (skip 3)
 (cut 2 154 (skip 2)
 (cut 2 155 (skip 5)
 (cut 2 156 (skip 2)
 (cut 2 157
 (cut 3 508 done
 (cut 1 0
 (cut 3 509 done done)
 (cut 3 701 done
 (cut 3 702 (skip 2)
 (cut 3 703 (skip 19)
 (cut 3 704 (skip 2) done))))))
 (cut 2 158 (skip 2)
 (cut 2 159 (skip 3)
 (cut 2 160 (skip 2)
 (cut 2 161 (skip 7)
 (cut 2 162 (skip 2)
 (cut 2 163
 (cut 3 453 done
 (cut 3 454 (skip 2)
 (cut 3 455 (skip 5)
 (cut 3 456 (skip 2)
 (cut 1 0 done
 (cut 3 602 done
 (cut 3 603 (skip 3)
 (cut 3 604 (skip 2) done))))))))
 (cut 2 164 (skip 2)
 (cut 2 165 (skip 3)
 (cut 2 166 (skip 2)
 (cut 2 167
 (cut 3 425 done
 (cut 3 426 (skip 2)
 (cut 3 427 (skip 7)
 (cut 3 428 (skip 2)
 (cut 3 429 (skip 3)
 (cut 3 430 (skip 2)
 (cut 1 0 done
 (cut 3 552 done
 (cut 3 553 (skip 7)
 (cut 3 554 (skip 2) done))))))))))
 (cut 2 168 (skip 2)
 (cut 2 169 (skip 13)
 (cut 2 170 (skip 2)
 (cut 2 171 (skip 3)
 (cut 2 172 (skip 2)
 (cut 2 173
 (cut 3 390 done
 (cut 3 391 (skip 17)
 (cut 3 392 (skip 2)
 (cut 3 393 (skip 3)
 (cut 3 394 (skip 2)
 (cut 3 395 (skip 5)
 (cut 3 396 (skip 2)
 (cut 1 0 done
 (cut 3 495 done
 (cut 3 496 (skip 2)
 (cut 3 497 (skip 7) done)))))))))))
 (cut 2 174 (skip 2)
 (cut 2 175 (skip 5)
 (cut 2 176 (skip 2)
 (cut 2 177 (skip 3)
 (cut 2 178 (skip 2)
 (cut 2 179
 (cut 3 362 done
 (cut 3 363 (skip 3)
 (cut 3 364 (skip 2)
 (cut 3 365 (skip 5)
 (cut 3 366 (skip 2)
 (cut 1 0 done
 (cut 3 451 done
 (cut 3 452 (skip 2)
 (cut 3 453 (skip 3) done)))))))))
 (cut 2 180 (skip 2)
 (cut 2 181
 (cut 3 354 done
 (cut 3 355 (skip 5)
 (cut 3 356 (skip 2)
 (cut 3 357 (skip 3)
 (cut 3 358 (skip 2)
 (cut 1 0 done
 (cut 3 439 done
 (cut 3 440 (skip 2)
 (cut 3 441 (skip 3) done)))))))))
 (cut 2 182 (skip 2)
 (cut 2 183 (skip 3)
 (cut 2 184 (skip 2)
 (cut 2 185 (skip 5)
 (cut 2 186 (skip 2)
 (cut 2 187 (skip 11)
 (cut 2 188 (skip 2)
 (cut 2 189 (skip 3)
 (cut 2 190 (skip 2)
 (cut 2 191
 (cut 3 321 done
 (cut 3 322 (skip 2)
 (cut 3 323 (skip 17)
 (cut 3 324 (skip 2)
 (cut 3 325 (skip 5)
 (cut 3 326 (skip 2)
 (cut 3 327 (skip 3)
 (cut 3 328 (skip 2)
 (cut 3 329 (skip 7)
 (cut 3 330 (skip 2)
 (cut 1 0 done
 (cut 3 389 done
 (cut 3 390 (skip 2)
 (cut 3 391 (skip 17) done))))))))))))))
 (cut 2 192 (skip 2)
 (cut 2 193
 (cut 3 316 done
 (cut 1 0 done
 (cut 3 381 done
 (cut 3 382 (skip 2) done))))
 (cut 2 194 (skip 2)
 (cut 2 195 (skip 3)
 (cut 2 196 (skip 2)
 (cut 2 197
 (cut 3 305 done
 (cut 3 306 (skip 2)
 (cut 1 0 done
 (cut 3 366 done
 (cut 3 367 done
 (cut 3 368 (skip 2) done))))))
 (cut 2 198 (skip 2)
 (cut 2 199
 (cut 3 301 done
 (cut 3 302 (skip 2)
 (cut 3 303 (skip 3)
 (cut 3 304 (skip 2)
 (cut 3 305 (skip 5)
 (cut 3 306 (skip 2)
 (cut 1 0 done
 (cut 3 359 done
 (cut 3 360 (skip 2)
 (cut 3 361 (skip 19) done))))))))))
 (cut 2 200 (skip 2)
 (cut 2 201 (skip 3)
 (cut 2 202 (skip 2)
 (cut 2 203 (skip 7)
 (cut 2 204 (skip 2)
 (cut 2 205 (skip 5)
 (cut 2 206 (skip 2)
 (cut 2 207 (skip 3)
 (cut 2 208 (skip 2)
 (cut 2 209 (skip 11)
 (cut 2 210 (skip 2)
 (cut 2 211
 (cut 3 277 done
 (cut 3 278 (skip 2)
 (cut 3 279 (skip 3)
 (cut 3 280 (skip 2)
 (cut 1 0 done
 (cut 3 326 done
 (cut 3 327 (skip 3) done)))))))
 (cut 2 212 (skip 2)
 (cut 2 213 (skip 3)
 (cut 2 214 (skip 2)
 (cut 2 215 (skip 5)
 (cut 2 216 (skip 2)
 (cut 2 217 (skip 7)
 (cut 2 218 (skip 2)
 (cut 2 219 (skip 3)
 (cut 2 220 (skip 2)
 (cut 2 221 (skip 13)
 (cut 2 222 (skip 2)
 (cut 2 223
 (cut 3 258 done
 (cut 3 259 (skip 7)
 (cut 3 260 (skip 2)
 (cut 3 261 (skip 3)
 (cut 3 262 (skip 2)
 (cut 1 0 done
 (cut 3 301 done
 (cut 3 302 (skip 2) done))))))))
 (cut 2 224 (skip 2)
 (cut 2 225 (skip 3)
 (cut 2 226 (skip 2)
 (cut 2 227
 (cut 3 253 done
 (cut 3 254 (skip 2)
 (cut 3 255 (skip 3)
 (cut 3 256 (skip 2)
 (cut 1 0 done
 (cut 3 293 done
 (cut 3 294 (skip 2)
 (cut 3 295 (skip 5) done))))))))
 (cut 2 228 (skip 2)
 (cut 2 229
 (cut 3 251 done
 (cut 3 252 (skip 2)
 (cut 3 253 (skip 11)
 (cut 3 254 (skip 2)
 (cut 3 255 (skip 3)
 (cut 3 256 (skip 2)
 (cut 1 0 done
 (cut 3 290 done
 (cut 3 291 (skip 3) done)))))))))
 (cut 2 230 (skip 2)
 (cut 2 231 (skip 3)
 (cut 2 232 (skip 2)
 (cut 2 233
 (cut 3 246 done
 (cut 3 247 (skip 13)
 (cut 3 248 (skip 2)
 (cut 3 249 (skip 3)
 (cut 3 250 (skip 2)
 (cut 1 0 done
 (cut 3 284 done
 (cut 3 285 (skip 3) done))))))))
 (cut 2 234 (skip 2)
 (cut 2 235 (skip 5)
 (cut 2 236 (skip 2)
 (cut 2 237 (skip 3)
 (cut 2 238 (skip 2)
 (cut 2 239
 (cut 3 240 (skip 2)
 (cut 1 0 done
 (cut 3 275 done
 (cut 3 276 (skip 2) done))))
 (cut 2 240 (skip 2)
 (cut 2 241
 (cut 3 242 (skip 2)
 (cut 3 243 (skip 3)
 (cut 3 244 (skip 2)
 (cut 3 245 (skip 5)
 (cut 3 246 (skip 2)
 (cut 3 247 (skip 13)
 (cut 3 248 (skip 2)
 (cut 3 249 (skip 3)
 (cut 3 250 (skip 2)
 (cut 1 0 done
 (cut 3 273 done
 (cut 3 274 (skip 2) done))))))))))))
 (cut 2 242 (skip 2)
 (cut 2 243 (skip 3)
 (cut 2 244 (skip 2)
 (cut 2 245 (skip 5)
 (cut 2 246 (skip 2)
 (cut 2 247 (skip 13)
 (cut 2 248 (skip 2)
 (cut 2 249 (skip 3)
 (cut 2 250 (skip 2)
 (cut 2 251
 (cut 3 252 (skip 2)
 (cut 3 253 (skip 11)
 (cut 3 254 (skip 2)
 (cut 3 255 (skip 3)
 (cut 3 256 (skip 2)
 (cut 1 0 done
 (cut 3 261 done
 (cut 3 262 (skip 2) done))))))))
 (cut 2 252 (skip 2)
 (cut 2 253 (skip 11)
 (cut 2 254 (skip 2)
 (cut 2 255 (skip 3)
 (cut 2 256 (skip 2) done)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) done))))))))
 (cut 1 12 (skip 2)
 (cut 1 13
 (cut 2 14 (skip 2)
 (cut 2 15 (skip 3)
 (cut 2 16 (skip 2)
 (cut 2 17 done
 (cut 2 18 (skip 2)
 (cut 0 0
 (cut 2 19 done
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23 done
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29 done
 (cut 2 30 (skip 2)
 (cut 2 31 done
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37 done
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41 done
 (cut 2 42 (skip 2)
 (cut 2 43 done
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47
 (cut 3 523 done
 (cut 3 524 (skip 2)
 (cut 3 525 (skip 3)
 (cut 3 526 (skip 2)
 (cut 3 527 (skip 17)
 (cut 3 528 (skip 2)
 (cut 3 529 (skip 23)
 (cut 3 530 (skip 2)
 (cut 3 531 (skip 3)
 (cut 3 532 (skip 2)
 (cut 3 533 (skip 13)
 (cut 3 534 (skip 2)
 (cut 3 535 (skip 5)
 (cut 3 536 (skip 2)
 (cut 3 537 (skip 3)
 (cut 3 538 (skip 2)
 (cut 3 539 (skip 7)
 (cut 3 540 (skip 2)
 (cut 1 0 done
 (cut 3 632 done
 (cut 3 633 (skip 3)
 (cut 3 634 (skip 2)
 (cut 3 635 (skip 5)
 (cut 3 636 (skip 2)
 (cut 3 637 (skip 7) done)))))))))))))))))))))))))
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7)
 (cut 2 50 (skip 2)
 (cut 2 51 (skip 3)
 (cut 2 52 (skip 2)
 (cut 2 53
 (cut 3 228 done
 (cut 1 0
 (cut 3 229 done done)
 (cut 3 247 done
 (cut 3 248 (skip 2) done))))
 (cut 2 54 (skip 2)
 (cut 2 55 (skip 5)
 (cut 2 56 (skip 2)
 (cut 2 57 (skip 3)
 (cut 2 58 (skip 2)
 (cut 2 59
 (cut 3 158 done
 (cut 3 159 (skip 3)
 (cut 3 160 (skip 2)
 (cut 3 161 (skip 7)
 (cut 3 162 (skip 2)
 (cut 1 0 done
 (cut 3 166 done
 (cut 3 167 done done))))))))
 (cut 2 60 (skip 2)
 (cut 2 61
 (cut 3 145 done
 (cut 3 146 (skip 2)
 (cut 3 147 (skip 3)
 (cut 3 148 (skip 2)
 (cut 1 0 done
 (cut 3 152 done
 (cut 3 153 (skip 3) done)))))))
 (cut 2 62 (skip 2)
 (cut 2 63 (skip 3)
 (cut 2 64 (skip 2)
 (cut 2 65 (skip 5)
 (cut 2 66 (skip 2)
 (cut 2 67
 (cut 3 119 done
 (cut 3 120 (skip 2)
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2) done))))))
 (cut 2 68 (skip 2)
 (cut 2 69 (skip 3)
 (cut 2 70 (skip 2)
 (cut 2 71
 (cut 3 108 done
 (cut 1 0 done
 (cut 3 112 done done)))
 (cut 2 72 (skip 2)
 (cut 2 73
 (cut 3 103 done
 (cut 3 104 (skip 2)
 (cut 3 105 (skip 3)
 (cut 3 106 (skip 2)
 (cut 1 0 done
 (cut 3 107 done
 (cut 3 108 (skip 2) done)))))))
 (cut 2 74 (skip 2)
 (cut 2 75 (skip 3)
 (cut 2 76 (skip 2)
 (cut 2 77 (skip 7)
 (cut 2 78 (skip 2)
 (cut 2 79
 (cut 3 93 done
 (cut 3 94 (skip 2)
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2)
 (cut 1 0 done
 (cut 3 97 done done))))))
 (cut 2 80 (skip 2)
 (cut 2 81 (skip 3)
 (cut 2 82 (skip 2)
 (cut 2 83
 (cut 3 88 done
 (cut 1 0
 (cut 3 89 done done)
 (cut 3 91 done done)))
 (cut 2 84 (skip 2)
 (cut 2 85 (skip 5)
 (cut 2 86 (skip 2)
 (cut 2 87 (skip 3) done))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) done))))))
 (cut 1 14 (skip 2)
 (cut 1 15 (skip 3)
 (cut 1 16 (skip 2)
 (cut 1 17
 (cut 2 18 (skip 2)
 (cut 0 0
 (cut 2 19 done
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23 done
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29
 (cut 3 131 done
 (cut 3 132 (skip 2)
 (cut 3 133 (skip 7)
 (cut 3 134 (skip 2)
 (cut 3 135 (skip 3) done)))))
 (cut 2 30 (skip 2)
 (cut 2 31
 (cut 3 101 done
 (cut 3 102 (skip 2)
 (cut 1 0 done
 (cut 3 103 done done))))
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37
 (cut 3 65 done
 (cut 3 66 (skip 2) done))
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 55 done
 (cut 3 56 (skip 2) done))
 (cut 2 42 (skip 2)
 (cut 2 43
 (cut 3 52 done
 (cut 3 53
 (cut 1 0 done done) done))
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47
 (cut 3 48 (skip 2) done) done)))))))))))))))))))))))))))))
 (cut 2 19 done
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23 done
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29 done
 (cut 2 30 (skip 2)
 (cut 2 31 done
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37 done
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41 done
 (cut 2 42 (skip 2)
 (cut 2 43 done
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47 done
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7)
 (cut 2 50 (skip 2)
 (cut 2 51 (skip 3)
 (cut 2 52 (skip 2)
 (cut 2 53 done
 (cut 2 54 (skip 2)
 (cut 2 55 (skip 5)
 (cut 2 56 (skip 2)
 (cut 2 57 (skip 3)
 (cut 2 58 (skip 2)
 (cut 2 59
 (cut 3 859 done
 (cut 3 860 (skip 2)
 (cut 3 861 (skip 3)
 (cut 3 862 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 983 done
 (cut 3 984 (skip 2)
 (cut 3 985 (skip 5)
 (cut 3 986 (skip 2)
 (cut 3 987 (skip 3)
 (cut 3 988 (skip 2) done))))))) done)))))
 (cut 2 60 (skip 2)
 (cut 2 61
 (cut 3 578 done
 (cut 3 579 (skip 3)
 (cut 3 580 (skip 2)
 (cut 3 581 (skip 7)
 (cut 3 582 (skip 2)
 (cut 3 583 (skip 11)
 (cut 3 584 (skip 2)
 (cut 3 585 (skip 3)
 (cut 3 586 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 632 done
 (cut 3 633 (skip 3)
 (cut 3 634 (skip 2) done)))) done))))))))))
 (cut 2 62 (skip 2)
 (cut 2 63 (skip 3)
 (cut 2 64 (skip 2)
 (cut 2 65 (skip 5)
 (cut 2 66 (skip 2)
 (cut 2 67
 (cut 3 310 done
 (cut 0 0
 (cut 1 0
 (cut 3 311 done done)
 (cut 3 325 done
 (cut 3 326 (skip 2) done)))
 (cut 3 1770 done
 (cut 3 1771 (skip 7)
 (cut 3 1772 (skip 2)
 (cut 3 1773 (skip 3)
 (cut 3 1774 (skip 2)
 (cut 3 1775 (skip 5)
 (cut 3 1776 (skip 2)
 (cut 0 0
 (cut 1 0
 (cut 2 0 done
 (cut 3 1777 done
 (cut 3 1778 (skip 2) done)))
 (cut 3 2391 done
 (cut 3 2392 (skip 2)
 (cut 2 0
 (cut 1 0 done
 (cut 3 2394 done
 (cut 3 2395 (skip 5) done)))
 (cut 3 2405 done
 (cut 3 2406 (skip 2)
 (cut 3 2407 (skip 29)
 (cut 3 2408 (skip 2)
 (cut 3 2409 (skip 3) done)))))))))
 (cut 3 3694 done
 (cut 3 3695 (skip 5)
 (cut 3 3696 (skip 2)
 (cut 1 0
 (cut 0 0
 (cut 2 0 done
 (cut 3 3727 done done))
 (cut 3 4201 done
 (cut 3 4202 (skip 2)
 (cut 3 4203 (skip 3)
 (cut 3 4204 (skip 2)
 (cut 3 4205 (skip 5)
 (cut 3 4206 (skip 2)
 (cut 3 4207 (skip 7)
 (cut 3 4208 (skip 2)
 (cut 3 4209 (skip 3)
 (cut 3 4210 (skip 2)
 (cut 0 0
 (cut 2 0 done
 (cut 3 4244 done done))
 (cut 3 4266 done
 (cut 3 4267 (skip 17)
 (cut 3 4268 (skip 2)
 (cut 3 4269 (skip 3)
 (cut 3 4270 (skip 2)
 (cut 2 0
 (cut 0 0 done
 (cut 3 4273 done
 (cut 3 4274 (skip 2)
 (cut 3 4275 (skip 3) done))))
 (cut 3 4310 done
 (cut 3 4311 (skip 3)
 (cut 3 4312 (skip 2)
 (cut 3 4313 (skip 19)
 (cut 3 4314 (skip 2)
 (cut 3 4315 (skip 5)
 (cut 3 4316 (skip 2)
 (cut 3 4317 (skip 3)
 (cut 3 4318 (skip 2)
 (cut 3 4319 (skip 7) done))))))))))))))))))))))))))))
 (cut 3 8070 done
 (cut 3 8071 (skip 7)
 (cut 3 8072 (skip 2)
 (cut 3 8073 (skip 3)
 (cut 3 8074 (skip 2)
 (cut 3 8075 (skip 5)
 (cut 3 8076 (skip 2)
 (cut 3 8077 (skip 41)
 (cut 3 8078 (skip 2)
 (cut 3 8079 (skip 3)
 (cut 3 8080 (skip 2)
 (cut 0 0
 (cut 2 0
 (cut 1 0 done
 (cut 3 8104 done
 (cut 3 8105 (skip 5) done)))
 (cut 3 8230 done
 (cut 1 0
 (cut 3 8231 done done)
 (cut 3 8265 done
 (cut 3 8266 (skip 2) done)))))
 (cut 3 10962 done
 (cut 3 10963 (skip 19)
 (cut 3 10964 (skip 2)
 (cut 3 10965 (skip 3)
 (cut 3 10966 (skip 2)
 (cut 3 10967 (skip 11)
 (cut 3 10968 (skip 2)
 (cut 3 10969 (skip 7)
 (cut 3 10970 (skip 2)
 (cut 3 10971 (skip 3)
 (cut 3 10972 (skip 2)
 (cut 0 0
 (cut 2 0
 (cut 1 0 done
 (cut 3 11023 done
 (cut 3 11024 (skip 2) done)))
 (cut 3 11259 done
 (cut 3 11260 (skip 2)
 (cut 1 0 done
 (cut 3 11324 done
 (cut 3 11325 (skip 3) done))))))
 (cut 3 11416 done
 (cut 3 11417 (skip 7)
 (cut 3 11418 (skip 2)
 (cut 3 11419 (skip 19)
 (cut 3 11420 (skip 2)
 (cut 3 11421 (skip 3)
 (cut 3 11422 (skip 2)
 (cut 2 0
 (cut 0 0
 (cut 1 0 done
 (cut 3 11483 done
 (cut 3 11484 (skip 2) done)))
 (cut 3 11469 done
 (cut 3 11470 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 11475 done
 (cut 3 11476 (skip 2)
 (cut 3 11477 (skip 23) done))))
 (cut 3 11537 done
 (cut 3 11538 (skip 2)
 (cut 3 11539 (skip 11)
 (cut 3 11540 (skip 2)
 (cut 3 11541 (skip 3)
 (cut 3 11542 (skip 2)
 (cut 3 11543 (skip 7)
 (cut 3 11544 (skip 2) done))))))))))))
 (cut 3 11739 done
 (cut 3 11740 (skip 2)
 (cut 3 11741 (skip 59)
 (cut 3 11742 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 11809 done
 (cut 3 11810 (skip 2) done)))
 (cut 3 11795 done
 (cut 3 11796 (skip 2)
 (cut 3 11797 (skip 47)
 (cut 3 11798 (skip 2)
 (cut 3 11799 (skip 3)
 (cut 3 11800 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 11801 done
 (cut 3 11802 (skip 2)
 (cut 3 11803 (skip 11) done))))
 (cut 3 11866 done
 (cut 0 0
 (cut 3 11867 done done)
 (cut 3 11872 done
 (cut 3 11873 (skip 31)
 (cut 3 11874 (skip 2) done)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (cut 2 68 (skip 2)
 (cut 2 69 (skip 3)
 (cut 2 70 (skip 2)
 (cut 2 71
 (cut 3 245 done
 (cut 3 246 (skip 2)
 (cut 3 247 (skip 13)
 (cut 3 248 (skip 2)
 (cut 3 249 (skip 3)
 (cut 3 250 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 254 done
 (cut 3 255 (skip 3) done)))
 (cut 3 705 done
 (cut 3 706 (skip 2)
 (cut 3 707 (skip 7)
 (cut 3 708 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 786 done
 (cut 2 0
 (cut 3 787 done done)
 (cut 3 787 done
 (cut 3 788 (skip 2) done)))))
 (cut 3 889 done
 (cut 3 890 (skip 2)
 (cut 3 891 (skip 3)
 (cut 3 892 (skip 2)
 (cut 3 893 (skip 19)
 (cut 3 894 (skip 2)
 (cut 3 895 (skip 5)
 (cut 3 896 (skip 2)
 (cut 3 897 (skip 3)
 (cut 3 898 (skip 2)
 (cut 3 899 (skip 29)
 (cut 3 900 (skip 2)
 (cut 3 901 (skip 17)
 (cut 3 902 (skip 2)
 (cut 3 903 (skip 3)
 (cut 3 904 (skip 2)
 (cut 3 905 (skip 5)
 (cut 3 906 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 916 done
 (cut 3 917 (skip 7)
 (cut 3 918 (skip 2)
 (cut 0 0 done
 (cut 3 919 done
 (cut 3 920 (skip 2)
 (cut 3 921 (skip 3)
 (cut 3 922 (skip 2) done)))))))))
 (cut 3 1023 done
 (cut 3 1024 (skip 2)
 (cut 3 1025 (skip 5)
 (cut 3 1026 (skip 2)
 (cut 3 1027 (skip 13)
 (cut 3 1028 (skip 2)
 (cut 3 1029 (skip 3)
 (cut 3 1030 (skip 2)
 (cut 0 0 done
 (cut 3 1059 done
 (cut 3 1060 (skip 2)
 (cut 0 0
 (cut 2 0 done
 (cut 3 1061 done
 (cut 3 1062 (skip 2) done)))
 (cut 3 1063 done
 (cut 3 1064 (skip 2)
 (cut 3 1065 (skip 3)
 (cut 3 1066 (skip 2)
 (cut 3 1067 (skip 11) done))))))))))))))))))))))))))))))))))))))))))))))))
 (cut 2 72 (skip 2)
 (cut 2 73
 (cut 3 223 done
 (cut 3 224 (skip 2)
 (cut 3 225 (skip 3)
 (cut 3 226 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 231 done
 (cut 3 232 (skip 2) done)))
 (cut 3 552 done
 (cut 3 553 (skip 7)
 (cut 3 554 (skip 2)
 (cut 3 555 (skip 3)
 (cut 3 556 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 601 done
 (cut 3 602 (skip 2)
 (cut 3 603 (skip 3) done))))
 (cut 3 659 done
 (cut 3 660 (skip 2)
 (cut 1 0
 (cut 0 0
 (cut 2 0 done
 (cut 3 661 done done))
 (cut 3 674 done
 (cut 3 675 (skip 3)
 (cut 3 676 (skip 2)
 (cut 0 0 done
 (cut 2 0
 (cut 3 677
 (cut 0 0 done done) done)
 (cut 3 677 done done)))))))
 (cut 3 730 done
 (cut 3 731 (skip 17)
 (cut 3 732 (skip 2)
 (cut 0 0 done
 (cut 3 748 done
 (cut 3 749 (skip 7)
 (cut 3 750 (skip 2)
 (cut 0 0 done
 (cut 2 0
 (cut 3 751 done
 (cut 3 752 (skip 2) done))
 (cut 3 751 done
 (cut 3 752 (skip 2)
 (cut 3 753 (skip 3) done))))))))))))))))))))))))))
 (cut 2 74 (skip 2)
 (cut 2 75 (skip 3)
 (cut 2 76 (skip 2)
 (cut 2 77 (skip 7)
 (cut 2 78 (skip 2)
 (cut 2 79
 (cut 3 181 done
 (cut 3 182 (skip 2)
 (cut 3 183 (skip 3)
 (cut 3 184 (skip 2)
 (cut 3 185 (skip 5)
 (cut 3 186 (skip 2)
 (cut 3 187 (skip 11)
 (cut 3 188 (skip 2)
 (cut 3 189 (skip 3)
 (cut 3 190 (skip 2)
 (cut 0 0 done
 (cut 3 349 done
 (cut 3 350 (skip 2)
 (cut 3 351 (skip 3)
 (cut 3 352 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 367 done
 (cut 3 368 (skip 2) done)))
 (cut 3 389 done
 (cut 3 390 (skip 2)
 (cut 3 391 (skip 17)
 (cut 3 392 (skip 2)
 (cut 3 393 (skip 3)
 (cut 3 394 (skip 2)
 (cut 3 395 (skip 5)
 (cut 3 396 (skip 2)
 (cut 1 0 done
 (cut 3 412 done
 (cut 3 413 (skip 7)
 (cut 3 414 (skip 2)
 (cut 3 415 (skip 5)
 (cut 3 416 (skip 2)
 (cut 3 417 (skip 3)
 (cut 3 418 (skip 2)
 (cut 0 0 done
 (cut 0 0
 (cut 3 419 done done)
 (cut 3 419 done
 (cut 3 420 (skip 2) done))))))))))))))))))))))))))))))))))))
 (cut 2 80 (skip 2)
 (cut 2 81 (skip 3)
 (cut 2 82 (skip 2)
 (cut 2 83
 (cut 3 162 done
 (cut 0 0
 (cut 1 0
 (cut 3 163 done done)
 (cut 3 166 done
 (cut 3 167 done done)))
 (cut 3 287 done
 (cut 3 288 (skip 2)
 (cut 3 289 (skip 17)
 (cut 3 290 (skip 2)
 (cut 3 291 (skip 3)
 (cut 3 292 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 299 done
 (cut 3 300 (skip 2) done)))
 (cut 3 313 done
 (cut 3 314 (skip 2)
 (cut 3 315 (skip 3)
 (cut 3 316 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 317 done
 (cut 3 318 (skip 2) done)))
 (cut 3 328 done
 (cut 3 329 (skip 7)
 (cut 3 330 (skip 2)
 (cut 0 0 done
 (cut 3 332 done
 (cut 3 333 (skip 3) done))))))))))))))))))))
 (cut 2 84 (skip 2)
 (cut 2 85 (skip 5)
 (cut 2 86 (skip 2)
 (cut 2 87 (skip 3)
 (cut 2 88 (skip 2)
 (cut 2 89
 (cut 3 143 done
 (cut 3 144 (skip 2)
 (cut 3 145 (skip 5)
 (cut 3 146 (skip 2)
 (cut 3 147 (skip 3)
 (cut 3 148 (skip 2)
 (cut 0 0 done
 (cut 3 232 done
 (cut 0 0
 (cut 1 0
 (cut 3 233
 (cut 2 0 done done) done)
 (cut 3 240 done
 (cut 3 241 done done)))
 (cut 3 249 done
 (cut 3 250 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 251 done
 (cut 3 252 (skip 2) done)))
 (cut 3 258 done
 (cut 3 259 (skip 7)
 (cut 3 260 (skip 2)
 (cut 3 261 (skip 3)
 (cut 3 262 (skip 2) done)))))))))))))))))
 (cut 2 90 (skip 2)
 (cut 2 91 (skip 7)
 (cut 2 92 (skip 2)
 (cut 2 93 (skip 3)
 (cut 2 94 (skip 2)
 (cut 2 95 (skip 5)
 (cut 2 96 (skip 2)
 (cut 2 97
 (cut 3 126 done
 (cut 0 0
 (cut 1 0
 (cut 3 127 done done)
 (cut 3 128 done
 (cut 3 129 (skip 3) done)))
 (cut 3 190 done
 (cut 0 0
 (cut 1 0
 (cut 3 191 done done)
 (cut 3 196 done done))
 (cut 3 202 done
 (cut 3 203 (skip 7)
 (cut 3 204 (skip 2)
 (cut 3 205 (skip 5)
 (cut 3 206 (skip 2)
 (cut 3 207 (skip 3)
 (cut 3 208 (skip 2)
 (cut 3 209 (skip 11)
 (cut 3 210 (skip 2) done)))))))))))))
 (cut 2 98 (skip 2)
 (cut 2 99 (skip 3)
 (cut 2 100 (skip 2)
 (cut 2 101
 (cut 3 120 done
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 3 176 done
 (cut 3 177 (skip 3)
 (cut 3 178 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 181 done
 (cut 3 182 (skip 2) done)))
 (cut 3 186 done
 (cut 3 187 (skip 11)
 (cut 3 188 (skip 2)
 (cut 3 189 (skip 3)
 (cut 3 190 (skip 2)
 (cut 1 0 done
 (cut 3 191 done
 (cut 3 192 (skip 2)
 (cut 0 0 done
 (cut 3 193 done done))))))))))))))))))))))
 (cut 2 102 (skip 2)
 (cut 2 103
 (cut 3 117 done
 (cut 3 118 (skip 2)
 (cut 3 119 (skip 7)
 (cut 3 120 (skip 2)
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 3 170 done
 (cut 3 171 (skip 3)
 (cut 3 172 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 175 done
 (cut 3 176 (skip 2) done)))
 (cut 3 179 done
 (cut 3 180 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 181 done done))
 (cut 3 184 done
 (cut 3 185 (skip 5)
 (cut 3 186 (skip 2) done)))))))))))))))))))))
 (cut 2 104 (skip 2)
 (cut 2 105 (skip 3)
 (cut 2 106 (skip 2)
 (cut 2 107
 (cut 3 112 done
 (cut 0 0
 (cut 1 0
 (cut 3 113 done done)
 (cut 3 114 done
 (cut 3 115 (skip 5) done)))
 (cut 3 160 done
 (cut 3 161 (skip 7)
 (cut 3 162 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 164 done
 (cut 3 165 (skip 3) done)))
 (cut 3 168 done
 (cut 3 169 (skip 13)
 (cut 3 170 (skip 2)
 (cut 3 171 (skip 3)
 (cut 3 172 (skip 2)
 (cut 1 0 done
 (cut 3 173 done
 (cut 3 174 (skip 2) done))))))))))))))
 (cut 2 108 (skip 2)
 (cut 2 109
 (cut 3 110 done
 (cut 3 111 (skip 3)
 (cut 3 112 (skip 2)
 (cut 0 0 done
 (cut 3 156 done
 (cut 0 0
 (cut 1 0
 (cut 3 157 done done)
 (cut 3 160 done done))
 (cut 3 163 done
 (cut 3 164 (skip 2)
 (cut 3 165 (skip 3)
 (cut 3 166 (skip 2)
 (cut 1 0 done
 (cut 3 168 done
 (cut 3 169 (skip 13) done)))))))))))))
 (cut 2 110 (skip 2)
 (cut 2 111 (skip 3)
 (cut 2 112 (skip 2)
 (cut 2 113
 (cut 3 114 (skip 2)
 (cut 3 115 (skip 5)
 (cut 3 116 (skip 2)
 (cut 3 117 (skip 3)
 (cut 3 118 (skip 2)
 (cut 3 119 (skip 7)
 (cut 3 120 (skip 2)
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 3 148 done
 (cut 0 0
 (cut 1 0
 (cut 3 149 done done)
 (cut 3 152 done done))
 (cut 3 155 done
 (cut 3 156 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 157 done done))
 (cut 3 159 done
 (cut 3 160 (skip 2) done)))))))))))))))))))))
 (cut 2 114 (skip 2)
 (cut 2 115 (skip 5)
 (cut 2 116 (skip 2)
 (cut 2 117 (skip 3)
 (cut 2 118 (skip 2)
 (cut 2 119 (skip 7)
 (cut 2 120 (skip 2)
 (cut 2 121 (skip 11)
 (cut 2 122 (skip 2)
 (cut 2 123 (skip 3)
 (cut 2 124 (skip 2)
 (cut 2 125 (skip 5)
 (cut 2 126 (skip 2)
 (cut 2 127
 (cut 3 128 (skip 2)
 (cut 3 129 (skip 3)
 (cut 3 130 (skip 2)
 (cut 0 0 done
 (cut 0 0
 (cut 1 0 done
 (cut 3 132 done done))
 (cut 3 134 done
 (cut 3 135 (skip 3)
 (cut 3 136 (skip 2)
 (cut 1 0 done
 (cut 3 137 done
 (cut 3 138 (skip 2)
 (cut 0 0 done
 (cut 3 139
 (cut 0 0 done done) done)))))))))))))
 (cut 2 128 (skip 2)
 (cut 2 129 (skip 3)
 (cut 2 130 (skip 2)
 (cut 2 131
 (cut 3 132 (skip 2)
 (cut 3 133 (skip 7)
 (cut 3 134 (skip 2) done)))
 (cut 2 132 (skip 2) done))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (cut 1 18 (skip 2)
 (cut 0 0
 (cut 1 19
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23
 (cut 3 209 done
 (cut 3 210 (skip 2)
 (cut 1 0
 (cut 2 0 done
 (cut 3 212 done done))
 (cut 3 214 done
 (cut 3 215 (skip 5)
 (cut 3 216 (skip 2)
 (cut 3 217 (skip 7) done)))))))
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29
 (cut 3 70 done
 (cut 3 71 done
 (cut 3 72 (skip 2) done)))
 (cut 2 30 (skip 2)
 (cut 2 31
 (cut 3 60 done
 (cut 3 61 done done))
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37
 (cut 3 45 done
 (cut 3 46 (skip 2) done))
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41 done done))))))))))))))))))))))
 (cut 1 20 (skip 2)
 (cut 1 21 (skip 3)
 (cut 1 22 (skip 2)
 (cut 1 23
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29
 (cut 3 42 done done)
 (cut 2 30 (skip 2)
 (cut 2 31
 (cut 3 38 done
 (cut 3 39 (skip 3) done))
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2) done)))))))))))
 (cut 1 24 (skip 2)
 (cut 1 25 (skip 5)
 (cut 1 26 (skip 2)
 (cut 1 27 (skip 3)
 (cut 1 28 (skip 2)
 (cut 1 29 done done)))))))))))
 (cut 1 19
 (cut 2 20 (skip 2)
 (cut 2 21 (skip 3)
 (cut 2 22 (skip 2)
 (cut 2 23 done
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29 done
 (cut 2 30 (skip 2)
 (cut 2 31 done
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37 done
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 11407 done
 (cut 3 11408 (skip 2)
 (cut 3 11409 (skip 3)
 (cut 3 11410 (skip 2)
 (cut 0 0
 (cut 1 0
 (cut 2 0 done
 (cut 3 12959 done
 (cut 3 12960 (skip 2)
 (cut 3 12961 (skip 13) done)))) done) done)))))
 (cut 2 42 (skip 2)
 (cut 2 43
 (cut 3 800 done
 (cut 3 801 (skip 3)
 (cut 3 802 (skip 2)
 (cut 3 803 (skip 11)
 (cut 3 804 (skip 2)
 (cut 3 805 (skip 5)
 (cut 3 806 (skip 2)
 (cut 3 807 (skip 3)
 (cut 3 808 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 874 done
 (cut 3 875 (skip 5)
 (cut 3 876 (skip 2)
 (cut 2 0 done
 (cut 3 881 done
 (cut 3 882 (skip 2) done))))))) done))))))))))
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47
 (cut 3 305 done
 (cut 3 306 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 315 done
 (cut 3 316 (skip 2)
 (cut 3 317
 (cut 2 0 done done) done))))
 (cut 3 1621 done
 (cut 3 1622 (skip 2)
 (cut 3 1623 (skip 3)
 (cut 3 1624 (skip 2)
 (cut 3 1625 (skip 5)
 (cut 3 1626 (skip 2)
 (cut 0 0
 (cut 1 0
 (cut 2 0 done
 (cut 3 1639 done
 (cut 3 1640 (skip 2) done)))
 (cut 3 1954 done
 (cut 3 1955 (skip 5)
 (cut 3 1956 (skip 2)
 (cut 3 1957 (skip 19)
 (cut 3 1958 (skip 2)
 (cut 3 1959 (skip 3)
 (cut 3 1960 (skip 2)
 (cut 3 1961 (skip 37)
 (cut 3 1962 (skip 2)
 (cut 3 1963 (skip 13)
 (cut 3 1964 (skip 2)
 (cut 3 1965 (skip 3)
 (cut 3 1966 (skip 2)
 (cut 3 1967 (skip 7)
 (cut 3 1968 (skip 2)
 (cut 3 1969 (skip 11)
 (cut 3 1970 (skip 2)
 (cut 3 1971 (skip 3)
 (cut 3 1972 (skip 2)
 (cut 2 0 done
 (cut 3 1981 done
 (cut 3 1982 (skip 2)
 (cut 3 1983 (skip 3) done))))))))))))))))))))))))
 (cut 3 3100 done
 (cut 3 3101 (skip 7)
 (cut 3 3102 (skip 2)
 (cut 3 3103 (skip 29)
 (cut 3 3104 (skip 2)
 (cut 3 3105 (skip 3)
 (cut 3 3106 (skip 2)
 (cut 3 3107 (skip 13)
 (cut 3 3108 (skip 2)
 (cut 1 0
 (cut 0 0
 (cut 2 0 done
 (cut 3 3168 done
 (cut 3 3169 done done)))
 (cut 3 3449 done
 (cut 3 3450 (skip 2)
 (cut 3 3451 (skip 7)
 (cut 3 3452 (skip 2)
 (cut 3 3453 (skip 3)
 (cut 3 3454 (skip 2)
 (cut 3 3455 (skip 5)
 (cut 3 3456 (skip 2)
 (cut 2 0
 (cut 0 0 done
 (cut 3 3493 done
 (cut 3 3494 (skip 2)
 (cut 3 3495 (skip 3)
 (cut 3 3496 (skip 2)
 (cut 3 3497 (skip 13)
 (cut 3 3498 (skip 2)
 (cut 0 0 done
 (cut 0 0
 (cut 3 3499 done done)
 (cut 3 3499 done done))))))))))
 (cut 3 3534 done
 (cut 3 3535 (skip 5)
 (cut 3 3536 (skip 2)
 (cut 3 3537 (skip 3)
 (cut 3 3538 (skip 2)
 (cut 0 0 done
 (cut 3 3580 done
 (cut 0 0
 (cut 3 3581 done done)
 (cut 3 3585 done
 (cut 3 3586 (skip 2)
 (cut 3 3587 (skip 17) done)))))))))))))))))))))
 (cut 3 4601 done
 (cut 3 4602 (skip 2)
 (cut 0 0
 (cut 2 0
 (cut 1 0 done
 (cut 3 4607 done
 (cut 3 4608 (skip 2) done)))
 (cut 3 4753 done
 (cut 3 4754 (skip 2)
 (cut 3 4755 (skip 3)
 (cut 3 4756 (skip 2)
 (cut 3 4757 (skip 67)
 (cut 3 4758 (skip 2)
 (cut 1 0 done
 (cut 3 4760 done
 (cut 3 4761 (skip 3) done))))))))))
 (cut 3 5415 done
 (cut 3 5416 (skip 2)
 (cut 2 0
 (cut 0 0
 (cut 1 0 done
 (cut 3 5424 done
 (cut 3 5425 (skip 5) done)))
 (cut 3 5524 done
 (cut 3 5525 (skip 5)
 (cut 3 5526 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 5533 done
 (cut 3 5534 (skip 2) done)))
 (cut 3 5536 done
 (cut 3 5537 (skip 7)
 (cut 3 5538 (skip 2)
 (cut 3 5539 (skip 29)
 (cut 3 5540 (skip 2)
 (cut 3 5541 (skip 3)
 (cut 3 5542 (skip 2)
 (cut 3 5543 (skip 23)
 (cut 3 5544 (skip 2)
 (cut 3 5545 (skip 5)
 (cut 3 5546 (skip 2)
 (cut 3 5547 (skip 3)
 (cut 3 5548 (skip 2) done))))))))))))))))))
 (cut 3 5628 done
 (cut 3 5629 (skip 13)
 (cut 3 5630 (skip 2)
 (cut 3 5631 (skip 3)
 (cut 3 5632 (skip 2)
 (cut 3 5633 (skip 43)
 (cut 3 5634 (skip 2)
 (cut 3 5635 (skip 5)
 (cut 3 5636 (skip 2)
 (cut 3 5637 (skip 3)
 (cut 3 5638 (skip 2)
 (cut 0 0 done
 (cut 3 5745 done
 (cut 3 5746 (skip 2)
 (cut 3 5747 (skip 7)
 (cut 3 5748 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 5755 done
 (cut 3 5756 (skip 2) done)))
 (cut 3 5758 done
 (cut 3 5759 (skip 13)
 (cut 3 5760 (skip 2)
 (cut 3 5761 (skip 7)
 (cut 3 5762 (skip 2)
 (cut 3 5763 (skip 3)
 (cut 3 5764 (skip 2)
 (cut 3 5765 (skip 5)
 (cut 3 5766 (skip 2)
 (cut 3 5767 (skip 73)
 (cut 3 5768 (skip 2)
 (cut 3 5769 (skip 3)
 (cut 3 5770 (skip 2)
 (cut 3 5771 (skip 29) done)))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7)
 (cut 2 50 (skip 2)
 (cut 2 51 (skip 3)
 (cut 2 52 (skip 2)
 (cut 2 53
 (cut 3 174 done
 (cut 3 175 (skip 5)
 (cut 3 176 (skip 2)
 (cut 3 177 (skip 3)
 (cut 3 178 (skip 2)
 (cut 0 0 done
 (cut 3 325 done
 (cut 3 326 (skip 2)
 (cut 3 327 (skip 3)
 (cut 3 328 (skip 2)
 (cut 3 329 (skip 7)
 (cut 3 330 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 336 done
 (cut 3 337 done
 (cut 3 338 (skip 2) done))))
 (cut 3 359 done
 (cut 3 360 (skip 2)
 (cut 3 361 (skip 19)
 (cut 3 362 (skip 2)
 (cut 3 363 (skip 3)
 (cut 3 364 (skip 2)
 (cut 3 365 (skip 5)
 (cut 3 366 (skip 2)
 (cut 1 0 done
 (cut 3 373 done
 (cut 3 374 (skip 2)
 (cut 3 375 (skip 3)
 (cut 3 376 (skip 2)
 (cut 3 377 (skip 13)
 (cut 3 378 (skip 2)
 (cut 0 0 done
 (cut 0 0
 (cut 3 379 done done)
 (cut 3 379 done
 (cut 3 380 (skip 2) done))))))))))))))))))))))))))))))))
 (cut 2 54 (skip 2)
 (cut 2 55 (skip 5)
 (cut 2 56 (skip 2)
 (cut 2 57 (skip 3)
 (cut 2 58 (skip 2)
 (cut 2 59
 (cut 3 130 done
 (cut 0 0
 (cut 1 0 done
 (cut 3 131 done
 (cut 3 132 (skip 2) done)))
 (cut 3 198 done
 (cut 0 0
 (cut 1 0
 (cut 3 199 done done)
 (cut 3 203 done done))
 (cut 3 211 done
 (cut 3 212 (skip 2)
 (cut 3 213 (skip 3)
 (cut 3 214 (skip 2)
 (cut 3 215 (skip 5)
 (cut 3 216 (skip 2)
 (cut 3 217 (skip 7)
 (cut 3 218 (skip 2) done))))))))))))
 (cut 2 60 (skip 2)
 (cut 2 61
 (cut 3 121 done
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 3 178 done
 (cut 0 0
 (cut 1 0
 (cut 3 179 done done)
 (cut 3 182 done done))
 (cut 3 188 done
 (cut 3 189 (skip 3)
 (cut 3 190 (skip 2)
 (cut 1 0 done
 (cut 3 192 done
 (cut 0 0
 (cut 3 193 done done)
 (cut 3 193 done
 (cut 3 194 (skip 2) done)))))))))))))))))
 (cut 2 62 (skip 2)
 (cut 2 63 (skip 3)
 (cut 2 64 (skip 2)
 (cut 2 65 (skip 5)
 (cut 2 66 (skip 2)
 (cut 2 67
 (cut 3 102 done
 (cut 0 0
 (cut 1 0
 (cut 3 103 done done)
 (cut 3 103 done
 (cut 3 104 (skip 2) done)))
 (cut 3 141 done
 (cut 3 142 (skip 2)
 (cut 3 143 (skip 11)
 (cut 3 144 (skip 2)
 (cut 3 145 (skip 5)
 (cut 3 146 (skip 2)
 (cut 3 147 (skip 3)
 (cut 3 148 (skip 2)
 (cut 0 0 done
 (cut 1 0 done
 (cut 3 149 done
 (cut 3 150 (skip 2)
 (cut 0 0 done
 (cut 3 151
 (cut 0 0 done
 (cut 2 0
 (cut 0 0
 (cut 1 0 done
 (cut 3 0 done done))
 (cut 1 0
 (cut 3 0
 (cut 0 0 done done) done) done)) done)) done))))))))))))))))
 (cut 2 68 (skip 2)
 (cut 2 69 (skip 3)
 (cut 2 70 (skip 2)
 (cut 2 71
 (cut 3 94 done
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2)
 (cut 0 0 done
 (cut 3 125 done
 (cut 3 126 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 127 done
 (cut 3 128 (skip 2) done)))
 (cut 3 130 done
 (cut 1 0
 (cut 0 0
 (cut 3 131 done done)
 (cut 3 131 done
 (cut 3 132 (skip 2) done)))
 (cut 3 132 done
 (cut 3 133 (skip 7) done)))))))))))
 (cut 2 72 (skip 2)
 (cut 2 73
 (cut 3 90 done
 (cut 3 91 (skip 7)
 (cut 3 92 (skip 2)
 (cut 3 93 (skip 3)
 (cut 3 94 (skip 2)
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2)
 (cut 0 0 done
 (cut 3 119 done
 (cut 3 120 (skip 2)
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 1 0 done
 (cut 0 0 done
 (cut 3 127 done done))))))))))))))))))))
 (cut 2 74 (skip 2)
 (cut 2 75 (skip 3)
 (cut 2 76 (skip 2)
 (cut 2 77 (skip 7)
 (cut 2 78 (skip 2)
 (cut 2 79
 (cut 3 82 done
 (cut 0 0
 (cut 1 0
 (cut 3 83 done done)
 (cut 3 83 done
 (cut 3 84 (skip 2) done)))
 (cut 3 106 done
 (cut 0 0
 (cut 1 0
 (cut 3 107 done done)
 (cut 3 107 done
 (cut 3 108 (skip 2) done)))
 (cut 3 109 done
 (cut 3 110 (skip 2)
 (cut 3 111 (skip 3)
 (cut 3 112 (skip 2) done))))))))
 (cut 2 80 (skip 2)
 (cut 2 81 (skip 3)
 (cut 2 82 (skip 2)
 (cut 2 83
 (cut 3 84 (skip 2)
 (cut 3 85 (skip 5)
 (cut 3 86 (skip 2)
 (cut 3 87 (skip 3)
 (cut 3 88 (skip 2)
 (cut 0 0 done
 (cut 3 99 done
 (cut 3 100 (skip 2)
 (cut 0 0
 (cut 1 0 done
 (cut 3 101 done done))
 (cut 3 102 done
 (cut 1 0
 (cut 3 103 done done)
 (cut 3 103 done
 (cut 3 104 (skip 2)
 (cut 3 105 (skip 3) done))))))))))))))
 (cut 2 84 (skip 2)
 (cut 2 85 (skip 5)
 (cut 2 86 (skip 2)
 (cut 2 87 (skip 3)
 (cut 2 88 (skip 2)
 (cut 2 89
 (cut 3 90 (skip 2)
 (cut 3 91 (skip 7)
 (cut 3 92 (skip 2)
 (cut 3 93 (skip 3)
 (cut 3 94 (skip 2)
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2) done)))))))
 (cut 2 90 (skip 2)
 (cut 2 91 (skip 7)
 (cut 2 92 (skip 2) done)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
 (cut 1 20 (skip 2)
 (cut 1 21 (skip 3)
 (cut 1 22 (skip 2)
 (cut 1 23
 (cut 2 24 (skip 2)
 (cut 2 25 (skip 5)
 (cut 2 26 (skip 2)
 (cut 2 27 (skip 3)
 (cut 2 28 (skip 2)
 (cut 2 29 done
 (cut 2 30 (skip 2)
 (cut 2 31
 (cut 3 635 done
 (cut 3 636 (skip 2)
 (cut 3 637 (skip 7)
 (cut 3 638 (skip 2)
 (cut 3 639 (skip 3)
 (cut 3 640 (skip 2)
 (cut 0 0
 (cut 1 0
 (cut 2 0 done
 (cut 3 645 done done))
 (cut 3 660 done
 (cut 2 0 done
 (cut 3 670 done
 (cut 3 671 (skip 11) done))))) done)))))))
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37
 (cut 3 143 done
 (cut 3 144 (skip 2)
 (cut 3 145 (skip 5)
 (cut 3 146 (skip 2)
 (cut 3 147 (skip 3)
 (cut 3 148 (skip 2)
 (cut 0 0 done
 (cut 3 232 done
 (cut 0 0
 (cut 1 0
 (cut 2 0
 (cut 3 233 done done)
 (cut 3 233 done done))
 (cut 3 235 done
 (cut 3 236 (skip 2)
 (cut 3 237 (skip 3) done))))
 (cut 3 249 done
 (cut 3 250 (skip 2)
 (cut 1 0
 (cut 0 0 done
 (cut 3 251 done
 (cut 3 252 (skip 2)
 (cut 3 253 (skip 11) done))))
 (cut 3 253 done
 (cut 3 254 (skip 2)
 (cut 3 255 (skip 3)
 (cut 3 256 (skip 2)
 (cut 0 0 done
 (cut 2 0 done
 (cut 3 257
 (cut 0 0 done done) done)))))))))))))))))))
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 103 done
 (cut 3 104 (skip 2)
 (cut 3 105 (skip 3)
 (cut 3 106 (skip 2)
 (cut 0 0 done
 (cut 3 142 done
 (cut 3 143 (skip 11)
 (cut 3 144 (skip 2)
 (cut 3 145 (skip 5)
 (cut 3 146 (skip 2)
 (cut 3 147 (skip 3)
 (cut 3 148 (skip 2)
 (cut 0 0 done
 (cut 1 0
 (cut 0 0
 (cut 3 149 done done)
 (cut 3 149 done
 (cut 3 150 (skip 2) done)))
 (cut 3 150 done
 (cut 0 0
 (cut 3 151
 (cut 2 0 done done) done)
 (cut 3 151 done done)))))))))))))))))
 (cut 2 42 (skip 2)
 (cut 2 43
 (cut 3 92 done
 (cut 3 93 (skip 3)
 (cut 3 94 (skip 2)
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2)
 (cut 0 0 done
 (cut 3 122 done
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 1 0
 (cut 0 0
 (cut 3 127 done done)
 (cut 3 127 done
 (cut 3 128 (skip 2) done)))
 (cut 3 127 done
 (cut 3 128 (skip 2)
 (cut 3 129 (skip 3) done))))))))))))))))
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47
 (cut 3 77 done
 (cut 3 78 (skip 2)
 (cut 0 0 done
 (cut 3 97 done
 (cut 3 98 (skip 2)
 (cut 3 99 (skip 3)
 (cut 3 100 (skip 2)
 (cut 0 0 done
 (cut 3 101 done
 (cut 3 102 (skip 2) done))))))))))
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7)
 (cut 2 50 (skip 2)
 (cut 2 51 (skip 3)
 (cut 2 52 (skip 2)
 (cut 2 53
 (cut 3 65 done
 (cut 3 66 (skip 2)
 (cut 0 0 done
 (cut 3 78 done
 (cut 0 0
 (cut 3 79 done
 (cut 3 80 (skip 2) done))
 (cut 3 80 done
 (cut 3 81 (skip 3)
 (cut 3 82 (skip 2) done))))))))
 (cut 2 54 (skip 2)
 (cut 2 55 (skip 5)
 (cut 2 56 (skip 2)
 (cut 2 57 (skip 3)
 (cut 2 58 (skip 2)
 (cut 2 59
 (cut 3 60 (skip 2)
 (cut 0 0 done
 (cut 3 68 done
 (cut 3 69 (skip 3)
 (cut 3 70 (skip 2) done)))))
 (cut 2 60 (skip 2)
 (cut 2 61
 (cut 3 62 (skip 2)
 (cut 3 63 (skip 3)
 (cut 3 64 (skip 2)
 (cut 3 65 (skip 5)
 (cut 3 66 (skip 2)
 (cut 0 0 done
 (cut 0 0 done
 (cut 3 67 done
 (cut 3 68 (skip 2) done)))))))))
 (cut 2 62 (skip 2)
 (cut 2 63 (skip 3)
 (cut 2 64 (skip 2) done)))))))))))))))))))))))))))))))))))))))))
 (cut 1 24 (skip 2)
 (cut 1 25 (skip 5)
 (cut 1 26 (skip 2)
 (cut 1 27 (skip 3)
 (cut 1 28 (skip 2)
 (cut 1 29
 (cut 2 30 (skip 2)
 (cut 2 31
 (cut 3 91 done
 (cut 3 92 (skip 2)
 (cut 3 93 (skip 3)
 (cut 3 94 (skip 2)
 (cut 3 95 (skip 5)
 (cut 3 96 (skip 2)
 (cut 0 0 done
 (cut 3 120 done
 (cut 3 121 (skip 11)
 (cut 3 122 (skip 2)
 (cut 3 123 (skip 3)
 (cut 3 124 (skip 2)
 (cut 3 125 (skip 5)
 (cut 3 126 (skip 2)
 (cut 0 0 done
 (cut 0 0
 (cut 3 127
 (cut 1 0 done
 (cut 2 0 done done)) done)
 (cut 3 127
 (cut 1 0
 (cut 2 0 done done) done) done)))))))))))))))))
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37
 (cut 3 61 done
 (cut 3 62 (skip 2)
 (cut 3 63 (skip 3)
 (cut 3 64 (skip 2)
 (cut 3 65 (skip 5)
 (cut 3 66 (skip 2)
 (cut 0 0 done
 (cut 3 73 done
 (cut 3 74 (skip 2)
 (cut 3 75 (skip 3) done))))))))))
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 52 done
 (cut 0 0
 (cut 3 53 done done)
 (cut 3 61 done
 (cut 3 62 (skip 2)
 (cut 3 63 (skip 3) done)))))
 (cut 2 42 (skip 2)
 (cut 2 43
 (cut 3 49 done
 (cut 3 50 (skip 2)
 (cut 3 51 (skip 3)
 (cut 3 52 (skip 2)
 (cut 0 0 done
 (cut 3 56 done
 (cut 3 57 (skip 3)
 (cut 3 58 (skip 2) done))))))))
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47
 (cut 3 48 (skip 2)
 (cut 3 49 (skip 7)
 (cut 3 50 (skip 2)
 (cut 3 51 (skip 3)
 (cut 3 52 (skip 2) done)))))
 (cut 2 48 (skip 2)
 (cut 2 49 (skip 7) done))))))))))))))))))))
 (cut 1 30 (skip 2)
 (cut 1 31
 (cut 2 32 (skip 2)
 (cut 2 33 (skip 3)
 (cut 2 34 (skip 2)
 (cut 2 35 (skip 5)
 (cut 2 36 (skip 2)
 (cut 2 37
 (cut 3 53 done
 (cut 3 54 (skip 2)
 (cut 3 55 (skip 5)
 (cut 3 56 (skip 2)
 (cut 3 57 (skip 3)
 (cut 3 58 (skip 2)
 (cut 0 0 done
 (cut 3 62 done
 (cut 3 63 (skip 3)
 (cut 3 64 (skip 2) done))))))))))
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 46 done
 (cut 0 0
 (cut 3 47 done done)
 (cut 3 53 done
 (cut 3 54 (skip 2)
 (cut 3 55 (skip 5) done)))))
 (cut 2 42 (skip 2)
 (cut 2 43
 (cut 3 44 done
 (cut 3 45 (skip 3)
 (cut 3 46 (skip 2)
 (cut 0 0 done
 (cut 3 50 done
 (cut 3 51 (skip 3) done))))))
 (cut 2 44 (skip 2)
 (cut 2 45 (skip 3)
 (cut 2 46 (skip 2)
 (cut 2 47 done done))))))))))))))))
 (cut 1 32 (skip 2)
 (cut 1 33 (skip 3)
 (cut 1 34 (skip 2)
 (cut 1 35 (skip 5)
 (cut 1 36 (skip 2)
 (cut 1 37
 (cut 2 38 (skip 2)
 (cut 2 39 (skip 3)
 (cut 2 40 (skip 2)
 (cut 2 41
 (cut 3 42 (skip 2) done) done))))
 (cut 1 38 (skip 2)
 (cut 1 39 (skip 3)
 (cut 1 40 (skip 2) done))))))))))))))))))))))))))))))))))))))
 (cut 0 4 (skip 2)
 (cut 0 5
 (cut 1 6 (skip 2)
 (cut 1 7
 (cut 2 8 (skip 2)
 (cut 2 9 (skip 3)
 (cut 2 10 (skip 2)
 (cut 2 11
 (cut 3 58 done
 (cut 0 0
 (cut 1 0
 (cut 2 0
 (cut 3 59 done done)
 (cut 3 60 done done))
 (cut 3 66 done
 (cut 2 0
 (cut 3 67 done done)
 (cut 3 68 done
 (cut 3 69 (skip 3) done)))))
 (cut 3 86 done
 (cut 3 87 (skip 3)
 (cut 3 88 (skip 2)
 (cut 1 0
 (cut 2 0
 (cut 0 0 done
 (cut 3 89 done done))
 (cut 3 91 done
 (cut 3 92 (skip 2)
 (cut 3 93 (skip 3) done))))
 (cut 3 105 done
 (cut 3 106 (skip 2)
 (cut 2 0
 (cut 0 0
 (cut 3 107
 (cut 1 0 done done) done)
 (cut 3 108 done
 (cut 3 109 done done)))
 (cut 3 112 done
 (cut 0 0
 (cut 3 113 done done)
 (cut 3 115 done
 (cut 3 116 (skip 2) done)))))))))))))
 (cut 2 12 (skip 2)
 (cut 2 13
 (cut 3 30 done
 (cut 0 0
 (cut 1 0
 (cut 3 31 done done)
 (cut 3 33 done
 (cut 3 34 (skip 2) done)))
 (cut 3 37 done
 (cut 3 38 (skip 2)
 (cut 3 39 (skip 3)
 (cut 3 40 (skip 2)
 (cut 1 0 done
 (cut 3 41 done
 (cut 3 42 (skip 2) done)))))))))
 (cut 2 14 (skip 2)
 (cut 2 15 (skip 3)
 (cut 2 16 (skip 2)
 (cut 2 17
 (cut 3 19 done
 (cut 3 20 (skip 2)
 (cut 3 21 (skip 3)
 (cut 3 22 (skip 2)
 (cut 0 0 done
 (cut 1 0 done
 (cut 3 23 done done)))))))
 (cut 2 18 (skip 2)
 (cut 2 19
 (cut 3 20 (skip 2) done) done))))))))))))
 (cut 1 8 (skip 2)
 (cut 1 9 (skip 3)
 (cut 1 10 (skip 2)
 (cut 1 11
 (cut 2 12 (skip 2) done)
 (cut 1 12 (skip 2) done)))))))
 (cut 0 6 (skip 2)
 (cut 1 8 (skip 2)
 (cut 1 9 (skip 3) done))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
lemma verified : test proofTree start = true := by decide +kernel

lemma sorted_prod (s : Finset ℕ) (g : ℕ → ℚ) :
    ((s.sort (· ≤ ·)).map g).prod = ∏ q ∈ s, g q := by
  rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.sort_eq]
  rfl

lemma toEqn (m : ℕ) (hm : m ≠ 0)
    (he : sigma 1 (m^2) = m^2 + Nat.totient (m^2)) :
    Eqn m.factorization (m.primeFactors.sort (· ≤ ·)) := by
  have hm2 : m^2 ≠ 0 := pow_ne_zero 2 hm
  have hsig : sigma 1 (m^2) =
      ∏ q ∈ m.primeFactors, sigma 1 (q^(2*m.factorization q)) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hm2,
      Finsupp.prod, Nat.support_factorization, Nat.primeFactors_pow _ two_ne_zero,
      Nat.factorization_pow]
    simp
  have hmprod : m^2 = ∏ q ∈ m.primeFactors, q^(2*m.factorization q) := by
    calc m^2 = ∏ q ∈ (m^2).primeFactors, q^(m^2).factorization q :=
          Nat.prod_primeFactors_pow_factorization hm2
      _ = _ := by rw [Nat.primeFactors_pow _ two_ne_zero, Nat.factorization_pow]; simp
  have hp : (∏ q ∈ m.primeFactors, S q (m.factorization q)) =
      (sigma 1 (m^2) : ℚ) / (↑(m^2 : ℕ) : ℚ) := by
    rw [hsig, hmprod, Nat.cast_prod, Nat.cast_prod, ← prod_div_distrib]
    refine prod_congr rfl fun q hq => ?_
    have hpr := Nat.prime_of_mem_primeFactors hq
    rw [geom_val hpr.two_le, sigma_one_apply_prime_pow hpr]
    simp
  have ht : (Nat.totient (m^2) : ℚ) =
      (↑(m^2 : ℕ) : ℚ) * ∏ q ∈ m.primeFactors, T q := by
    rw [Nat.totient_eq_mul_prod_factors, Nat.primeFactors_pow _ two_ne_zero]
    congr 1
    exact prod_congr rfl fun q hq => (phi_val (Nat.prime_of_mem_primeFactors hq).two_le).symm
  unfold Eqn
  rw [sorted_prod, sorted_prod, hp, he, Nat.cast_add, ht]
  rw [div_eq_iff (by positivity)]
  ring

lemma solve (m : ℕ) (ho : Odd m) (hc : m.primeFactors.card = 4)
    (hd : 3 ∣ m ∨ 5 ∣ m ∨ 7 ∣ m) :
    sigma 1 (m^2) ≠ m^2 + Nat.totient (m^2) := by
  intro he
  have hm : m ≠ 0 := by rintro rfl; simp at hc
  let qs := m.primeFactors.sort (· ≤ ·)
  have hs : qs.Pairwise (· < ·) := m.primeFactors.sortedLT_sort.pairwise
  have eq : Eqn m.factorization qs := toEqn m hm he
  have len : qs.length = 4 := by simpa [qs] using hc
  have mem : ∀ q, q ∈ qs ↔ q ∈ m.primeFactors := by simp [qs]
  have small : ∃ q ∈ qs, q ≤ 7 := by
    rcases hd with h|h|h
    · exact ⟨3,(mem 3).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h,hm⟩),by decide⟩
    · exact ⟨5,(mem 5).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h,hm⟩),by decide⟩
    · exact ⟨7,(mem 7).mpr (Nat.mem_primeFactors.mpr ⟨by decide,h,hm⟩),by decide⟩
  have good (q : ℕ) (hq : q ∈ qs) : q.Prime ∧ 3 ≤ q ∧ 1 ≤ m.factorization q := by
    have hq' := (mem q).mp hq
    obtain ⟨hp,hdv,_⟩ := Nat.mem_primeFactors.mp hq'
    have hn : q ≠ 2 := by
      rintro rfl
      exact Nat.not_even_iff_odd.mpr ho (even_iff_two_dvd.mpr hdv)
    have h2 := hp.two_le
    rw [← Nat.support_factorization, Finsupp.mem_support_iff] at hq'
    exact ⟨hp,by omega,by omega⟩
  have shape : ∃ a b c d, qs = [a,b,c,d] := by
    generalize qs = xs at len ⊢
    match xs with
    | [a,b,c,d] => exact ⟨a,b,c,d,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at len
  obtain ⟨a,b,c,d,hlist⟩ := shape
  rw [hlist] at hs eq small good
  have ha : a ≤ 7 := by
    obtain ⟨q,hq,hl⟩ := small
    rcases List.mem_cons.mp hq with rfl|hq
    · exact hl
    · exact (List.pairwise_cons.mp hs).1 q hq |>.le.trans hl
  have box (q : ℕ) (hq : q ∈ [a,b,c,d]) (u : ℕ) (hu : u = 0 ∨ q ≤ u) :
      InBox m.factorization ⟨3,u,1,false⟩ q := by
    obtain ⟨hp,hl,hf⟩ := good q hq
    exact ⟨hp,show 2 ≤ 3 by decide,hl,hu,hf,by simp⟩
  exact sound (.cons (box a (by simp) 7 (.inr ha))
    (.cons (box b (by simp) 0 (.inl rfl)) (.cons (box c (by simp) 0 (.inl rfl))
      (.cons (box d (by simp) 0 (.inl rfl)) .nil)))) hs eq proofTree verified

end Four

theorem OMA.solution : OMA.R_oeis_a228947_R1_H3_R2.H1 := Four.solve

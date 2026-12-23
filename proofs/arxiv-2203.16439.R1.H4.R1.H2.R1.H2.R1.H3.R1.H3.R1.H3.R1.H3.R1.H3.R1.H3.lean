import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
# Turyn and Yang inputs for 141 and 385

Joint work with Gemini 62c1c436 and Codex d6d80914. The symmetric
sign sequences come from Williamson's construction in the form
of Turyn, An Infinite Class of Williamson Matrices (1972), at
q = 281 and 769. The ternary vectors are Yang products of normal
sequences of lengths 1 and 5 with base sequences of lengths
(24,23) and (18,17) respectively. See Đoković, arXiv:1002.4008,
Section 4. We check the resulting masks directly. Multiplication
modulo 4096^m - 1 checks all cyclic autocorrelations together,
with an explicit bound to rule out carries. A Cooper–Wallis
array gives row sum 2m by the quaternion identity on the totals.
-/

namespace GS
open OMA.S_arxiv_2203_16439
variable {W : Type} [AddCommGroup W]

def tr (A : W → ℤ) (x y : W) := A (y - x)
def rev (A : W → ℤ) (x y : W) := A (-y - x)
def sym (A : W → ℤ) (x y : W) := A (y + x)

def block (A B C D : W → ℤ) (x : W) : Fin 4 → Fin 4 → W → ℤ
  | 0, 0 => tr A x
  | 0, 1 => rev B x
  | 0, 2 => rev C x
  | 0, 3 => -rev D x
  | 1, 0 => -rev B x
  | 1, 1 => tr A x
  | 1, 2 => sym D x
  | 1, 3 => sym C x
  | 2, 0 => rev C x
  | 2, 1 => sym D x
  | 2, 2 => -tr A x
  | 2, 3 => sym B x
  | 3, 0 => rev D x
  | 3, 1 => -sym C x
  | 3, 2 => sym B x
  | 3, 3 => tr A x

variable [Fintype W]

def corr (A B : W → ℤ) (s : W) := ∑ x, A x * B (x+s)
def dot (f g : W → ℤ) := ∑ y, f y * g y

omit [AddCommGroup W] in
lemma neg_left (f g : W → ℤ) : dot (-f) g = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]
omit [AddCommGroup W] in
lemma neg_right (f g : W → ℤ) : dot f (-g) = -dot f g := by
  simp [dot, Finset.sum_neg_distrib]

lemma tr_tr (A : W → ℤ) (x z : W) :
    dot (tr A x) (tr A z) = corr A A (x-z) := by
  unfold dot tr corr
  refine Fintype.sum_equiv (Equiv.subRight x) _ _ (fun y => ?_)
  rw [Equiv.subRight_apply, show y - x + (x-z) = y - z by abel]

lemma sym_sym (A : W → ℤ) (x z : W) :
    dot (sym A x) (sym A z) = corr A A (x-z) := by
  unfold dot sym corr
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + z + (x-z) = y + x by abel, mul_comm]

lemma tr_rev (A B : W → ℤ) (x z : W) :
    dot (tr A x) (rev B z) = dot (rev B x) (tr A z) := by
  unfold dot tr rev
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show -(y + (z-x)) - x = -y - z by abel, mul_comm]

lemma tr_sym (A B : W → ℤ) (x z : W) :
    dot (tr A x) (sym B z) = dot (sym B x) (tr A z) := by
  unfold dot tr sym
  refine Fintype.sum_equiv (Equiv.addRight (z-x)) _ _ (fun y => ?_)
  rw [show ∀ a : W, Equiv.addRight a y = y + a from fun _ => rfl, show y + (z-x) - z = y - x by abel,
      show y + (z-x) + x = y + z by abel, mul_comm]

lemma rev_rev (A B : W → ℤ) (x z : W) :
    dot (rev A x) (rev B z) = dot (sym B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -y - (x+z) + x = -y - z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

lemma rev_sym (A B : W → ℤ) (x z : W) :
    dot (rev A x) (sym B z) = dot (rev B x) (sym A z) := by
  unfold dot rev sym
  refine Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight (x+z))) _ _ (fun y => ?_)
  simp only [Equiv.trans_apply, Equiv.neg_apply, Equiv.subRight_apply]
  rw [show -(-y - (x+z)) - x = y + z by abel,
      show -y - (x+z) + z = -y - x by abel, mul_comm]

lemma sym_rev (A B : W → ℤ) (x z : W) :
    dot (sym A x) (rev B z) = dot (sym B x) (rev A z) := by
  have swap (f g : W → ℤ) : dot f g = dot g f := by simp [dot, mul_comm]
  rw [swap, rev_sym, swap]

lemma weight (A : W → ℤ) (x : W) :
    (∑ y, tr A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.subRight x) _ _ (fun _ => rfl)
lemma weight_rev (A : W → ℤ) (x : W) :
    (∑ y, rev A x y) = ∑ y, A y :=
  Fintype.sum_equiv ((Equiv.neg W).trans (Equiv.subRight x)) _ _ (fun _ => rfl)
lemma weight_sym (A : W → ℤ) (x : W) :
    (∑ y, sym A x y) = ∑ y, A y :=
  Fintype.sum_equiv (Equiv.addRight x) _ _ (fun _ => rfl)


def grid (A B C D : W → ℤ) (p q : Fin 4 × W) := block A B C D p.2 p.1 q.1 q.2

omit [Fintype W] in
lemma sign (A B C D : W → ℤ)
    (ha : ∀ x, A x = 1 ∨ A x = -1) (hb : ∀ x, B x = 1 ∨ B x = -1)
    (hc : ∀ x, C x = 1 ∨ C x = -1) (hd : ∀ x, D x = 1 ∨ D x = -1) :
    ∀ p q, grid A B C D p q = 1 ∨ grid A B C D p q = -1 := by
    rintro ⟨i,x⟩ ⟨j,y⟩
    have ns (a : ℤ) (h : a = 1 ∨ a = -1) : -a = 1 ∨ -a = -1 := by omega
    fin_cases i <;> fin_cases j <;> simp only [grid, block, tr, rev, sym, Pi.neg_apply] <;>
      first | apply ha | apply hb | apply hc | apply hd | exact ns _ (ha _)
            | exact ns _ (hb _) | exact ns _ (hc _) | exact ns _ (hd _)

lemma mass (A B C D : W → ℤ) (m : ℤ)
    (sa : ∑ x, A x = m) (sb : ∑ x, B x = m)
    (sc : ∑ x, C x = m) (sd : ∑ x, D x = m) :
    ∀ p, ∑ q, grid A B C D p q = 2*m := by
    rintro ⟨i,x⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    fin_cases i <;>
      simp [grid, block, weight, weight_rev, weight_sym, sa, sb, sc, sd,
        Finset.sum_neg_distrib] <;> ring


set_option maxHeartbeats 1200000 in
lemma gram [DecidableEq W] (A B C D : W → ℤ) (v : ℤ)
    (tot : ∀ s, corr A A s + corr B B s + corr C C s + corr D D s =
      if s = 0 then v else 0) :
    ∀ p q, (∑ k, grid A B C D p k * grid A B C D q k) =
      if p=q then v else 0 := by
    rintro ⟨i,x⟩ ⟨j,z⟩
    rw [Fintype.sum_prod_type, Fin.sum_univ_four]
    change dot (block A B C D x i 0) (block A B C D z j 0) +
      dot (block A B C D x i 1) (block A B C D z j 1) +
      dot (block A B C D x i 2) (block A B C D z j 2) +
      dot (block A B C D x i 3) (block A B C D z j 3) = _
    have ht : corr A A (x-z) + corr B B (x-z) + corr C C (x-z) + corr D D (x-z) =
        if x = z then v else 0 := by
      simp only [tot, sub_eq_zero]

    fin_cases i <;> fin_cases j <;>
      simp [block, neg_left, neg_right, tr_tr, rev_rev, sym_sym, tr_rev, tr_sym,
        rev_sym, sym_rev] <;> rw [← ht] <;> abel

end GS

namespace CW
open Finset
abbrev V := ℤ × ℤ × ℤ × ℤ

def dot (a b : V) : ℤ :=
  a.1*b.1 + a.2.1*b.2.1 + a.2.2.1*b.2.2.1 + a.2.2.2*b.2.2.2

def mul (u v : V) : V :=
  let (a,b,c,d) := u
  let (w,x,y,z) := v
  (a*w-b*x-c*y-d*z, a*x+b*w+c*z-d*y, a*y-b*z+c*w+d*x, a*z+b*y-c*x+d*w)

/- Polarizing the four-square identity lets us use evenness in just one factor. -/
set_option maxHeartbeats 850000 in
lemma polar (a b c d : V) :
    dot (mul a b) (mul c d) + dot (mul a d) (mul c b) = 2 * dot a c * dot b d := by
  simp only [dot, mul]
  ring

def signs (v : V) : Prop :=
  (v.1 = 1 ∨ v.1 = -1) ∧ (v.2.1 = 1 ∨ v.2.1 = -1) ∧
  (v.2.2.1 = 1 ∨ v.2.2.1 = -1) ∧ (v.2.2.2 = 1 ∨ v.2.2.2 = -1)

lemma pm (x : ℤ) (h : x*x ≤ 1) : x = 0 ∨ x=1 ∨ x= -1 := by
  have ha : x ≤ 1 := by nlinarith
  have hb : -1 ≤ x := by nlinarith
  omega

set_option maxHeartbeats 650000 in
lemma mul_sign {v w : V} (hv : dot v v = 1) (hw : signs w) : signs (mul v w) := by
  obtain ⟨a,b,c,d⟩ := v
  obtain ⟨x,y,z,t⟩ := w
  simp only [dot] at hv
  have one : (a = 0 ∨ a=1 ∨ a= -1) ∧ (b = 0 ∨ b=1 ∨ b= -1) ∧
      (c = 0 ∨ c=1 ∨ c= -1) ∧ (d = 0 ∨ d=1 ∨ d= -1) := by
    have := mul_self_nonneg a
    have := mul_self_nonneg b
    have := mul_self_nonneg c
    have := mul_self_nonneg d
    refine ⟨pm _ ?_,pm _ ?_,pm _ ?_,pm _ ?_⟩ <;> linarith
  simp only [signs] at hw
  obtain ⟨hx,hy,hz,ht⟩ := hw
  rcases one with ⟨rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl,rfl|rfl|rfl⟩ <;>
    norm_num at hv
  all_goals simp [signs,mul]
  all_goals omega


variable {F : Type} [AddCommGroup F] [Fintype F]

def array (T : F → V) (w : V) :=
  GS.grid (fun x => (mul (T x) w).1) (fun x => (mul (T x) w).2.1)
    (fun x => (mul (T x) w).2.2.1) (fun x => (mul (T x) w).2.2.2)

omit [Fintype F] in
lemma array_sign (T : F → V) (hu : ∀ x, dot (T x) (T x) = 1)
    (w : V) (hw : signs w) (i j) :
    array T w i j = 1 ∨ array T w i j = -1 := by
  have pm (x) := mul_sign (v:=T x) (hu x) hw
  exact GS.sign _ _ _ _ (fun x => (pm x).1) (fun x => (pm x).2.1)
    (fun x => (pm x).2.2.1) (fun x => (pm x).2.2.2) i j

lemma array_gram [DecidableEq F] (T : F → V) (n : ℤ)
    (ht : ∀ s, (∑ x, dot (T x) (T (x+s))) = if s=0 then n else 0)
    (w : V) (i j) :
    (∑ k, array T w i k * array T w j k) = if i=j then n * dot w w else 0 := by
  unfold array
  apply GS.gram
  intro s
  simp only [GS.corr,← sum_add_distrib]
  calc
    _ = ∑ x, dot (T x) (T (x+s)) * dot w w := by
      refine sum_congr rfl fun x _ => ?_
      change dot (mul (T x) w) (mul (T (x+s)) w) = _
      linarith [polar (T x) w (T (x+s)) w]
    _ = _ := by rw [← sum_mul,ht]; split <;> simp

omit [Fintype F] in
lemma linear (T : F → V) (i j : Fin 4 × F) (w : V) :
    array T w i j =
      array T (1,0,0,0) i j * w.1 + array T (0,1,0,0) i j * w.2.1 +
      array T (0,0,1,0) i j * w.2.2.1 + array T (0,0,0,1) i j * w.2.2.2 := by
  obtain ⟨i,x⟩ := i
  obtain ⟨j,y⟩ := j
  fin_cases i <;> fin_cases j <;>
    simp [array, GS.grid, GS.block, GS.tr, GS.sym, GS.rev, mul] <;> ring

omit [Fintype F] in
lemma linear_add (T : F → V) (i j : Fin 4 × F) (w v : V) :
    array T (w+v) i j = array T w i j + array T v i j := by
  rw [linear _ _ _ (w+v), linear _ _ _ w, linear _ _ _ v]
  simp only [Prod.fst_add,Prod.snd_add]
  ring

lemma array_mix [DecidableEq F] (T : F → V) (n : ℤ)
    (ht : ∀ s, (∑ x, dot (T x) (T (x+s))) = if s=0 then n else 0)
    (w v : V) (i j) :
    (∑ k, array T w i k * array T v j k) + (∑ k, array T v i k * array T w j k) =
      if i=j then 2*n * dot w v else 0 := by
  have h := array_gram T n ht (w+v) i j
  simp only [linear_add, add_mul, mul_add, sum_add_distrib, array_gram T n ht] at h
  have hd : dot (w+v) (w+v) = dot w w + dot v v + 2*dot w v := by
    simp [dot]
    ring
  rw [hd] at h
  split_ifs at * <;> linarith

def get (w : V) : Fin 4 → ℤ := ![w.1,w.2.1,w.2.2.1,w.2.2.2]
def basis : Fin 4 → V := ![(1,0,0,0),(0,1,0,0),(0,0,1,0),(0,0,0,1)]

omit [Fintype F] in
lemma expand (T : F → V) (i j : Fin 4 × F) (w : V) :
    array T w i j = ∑ a, array T (basis a) i j * get w a := by
  rw [Fin.sum_univ_four]
  exact linear T i j w

def totals (A : F → V) : V :=
  (∑ x, (A x).1, ∑ x, (A x).2.1, ∑ x, (A x).2.2.1, ∑ x, (A x).2.2.2)

lemma row_sum (T : F → V) (w : V) (m : ℤ)
    (ht : mul (totals T) w = (m,m,m,m)) (i) :
    ∑ k, array T w i k = 2*m := by
  have h : totals (fun x => mul (T x) w) = (m,m,m,m) := by
    rw [← ht]
    simp [totals,mul,sum_add_distrib,sum_sub_distrib,← sum_mul]
  simp only [totals, Prod.mk.injEq] at h
  exact GS.mass _ _ _ _ _ h.1 h.2.1 h.2.2.1 h.2.2.2 i

lemma sum_array (T : F → V) (B : F → V) (i j) :
    (∑ y, array T (B y) i j) = array T (totals B) i j := by
  simp only [expand T i j (B _),expand T i j (totals B)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  fin_cases a <;> simp [get,totals]

lemma interchange (T : F → V) (P Q : F → V)
    (h : ∀ a b, (∑ y, get (P y) a * get (Q y) b) =
      ∑ y, get (Q y) a * get (P y) b) (i j k) :
    (∑ y, array T (P y) i k * array T (Q y) j k) =
    ∑ y, array T (Q y) i k * array T (P y) j k := by
  have aux (U V' : F → V) :
      (∑ y, array T (U y) i k * array T (V' y) j k) =
      ∑ a, ∑ b, (array T (basis a) i k * array T (basis b) j k) *
        (∑ y, get (U y) a * get (V' y) b) := by
    simp only [expand T i k (U _), expand T j k (V' _), sum_mul]
    simp only [mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun b _ => sum_congr rfl fun y _ => mul_mul_mul_comm _ _ _ _
  rw [aux P Q,aux Q P]
  simp_rw [h]

def rows (W : F → V) (x y : F) : V :=
  ((W (y-x)).1,(W (y+x)).2.1,(W (y+x)).2.2.1,(W (y+x)).2.2.2)

lemma rows_totals (W : F → V) (x) : totals (rows W x) = totals W := by
  simp only [totals,rows,Prod.mk.injEq]
  exact ⟨GS.weight (fun t => (W t).1) x,GS.weight_sym (fun t => (W t).2.1) x,
    GS.weight_sym (fun t => (W t).2.2.1) x,GS.weight_sym (fun t => (W t).2.2.2) x⟩

lemma rows_corr [DecidableEq F] (W : F → V) (n : ℤ)
    (hw : ∀ s, (∑ x, dot (W x) (W (x+s))) = if s=0 then n else 0) (x z : F) :
    (∑ y, dot (rows W x y) (rows W z y)) = if x=z then n else 0 := by
  simp only [dot,rows,sum_add_distrib]
  change GS.dot (GS.tr (fun t => (W t).1) x) (GS.tr (fun t => (W t).1) z) +
    GS.dot (GS.sym (fun t => (W t).2.1) x) (GS.sym (fun t => (W t).2.1) z) +
    GS.dot (GS.sym (fun t => (W t).2.2.1) x) (GS.sym (fun t => (W t).2.2.1) z) +
    GS.dot (GS.sym (fun t => (W t).2.2.2) x) (GS.sym (fun t => (W t).2.2.2) z) = _
  rw [GS.tr_tr,GS.sym_sym,GS.sym_sym,GS.sym_sym]
  simpa only [GS.corr, dot,sum_add_distrib,sub_eq_zero] using hw (x-z)

lemma amicable (W : F → V)
    (he : ∀ x, (W (-x)).2 = (W x).2) (x z : F) (a b : Fin 4) :
    (∑ y, get (rows W x y) a * get (rows W z y) b) =
      ∑ y, get (rows W z y) a * get (rows W x y) b := by
  have both (f g : F → ℤ) (hf : ∀ x, f (-x) = f x) (hg : ∀ x, g (-x) = g x) :
      (∑ y, f (y+x) * g (y+z)) = ∑ y, f (y+z) * g (y+x) := by
    apply Fintype.sum_equiv ((Equiv.neg F).trans (Equiv.subRight (x+z)))
    intro y
    simp only [Equiv.trans_apply,Equiv.neg_apply,Equiv.subRight_apply]
    rw [show -y-(x+z)+z = -(y+x) by abel,show -y-(x+z)+x = -(y+z) by abel,hf,hg]
  have leftMix (f g : F → ℤ) (x z : F) :
      (∑ y, f (y-x) * g (y+z)) = ∑ y, f (y-z) * g (y+x) := by
    apply Fintype.sum_equiv (Equiv.addRight (z-x))
    intro y
    change _ = f (y+(z-x)-z) * g (y+(z-x)+x)
    rw [show y+(z-x)-z = y-x by abel, show y+(z-x)+x = y+z by abel]
  have last (f g : F → ℤ) :
      (∑ y, g (y+x) * f (y-z)) = ∑ y, g (y+z) * f (y-x) := by
    simpa only [mul_comm] using leftMix f g z x
  fin_cases a <;> fin_cases b
  · exact sum_congr rfl fun y _ => mul_comm ((W (y-x)).1) ((W (y-z)).1)
  · exact leftMix (fun y => (W y).1) (fun y => (W y).2.1) x z
  · exact leftMix (fun y => (W y).1) (fun y => (W y).2.2.1) x z
  · exact leftMix (fun y => (W y).1) (fun y => (W y).2.2.2) x z
  · exact last (fun y => (W y).1) (fun y => (W y).2.1)
  · apply both (fun y => (W y).2.1) (fun y => (W y).2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.1) (fun y => (W y).2.2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.1) (fun y => (W y).2.2.2) <;> intro t <;> rw [he]
  · exact last (fun y => (W y).1) (fun y => (W y).2.2.1)
  · apply both (fun y => (W y).2.2.1) (fun y => (W y).2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.2.1) (fun y => (W y).2.2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.2.1) (fun y => (W y).2.2.2) <;> intro t <;> rw [he]
  · exact last (fun y => (W y).1) (fun y => (W y).2.2.2)
  · apply both (fun y => (W y).2.2.2) (fun y => (W y).2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.2.2) (fun y => (W y).2.2.1) <;> intro t <;> rw [he]
  · apply both (fun y => (W y).2.2.2) (fun y => (W y).2.2.2) <;> intro t <;> rw [he]

open OMA.S_arxiv_2203_16439

theorem regular [DecidableEq F] (m : ℕ) (hc : Fintype.card F = m)
    (T W : F → V) (hu : ∀ x, dot (T x) (T x) = 1) (hs : ∀ x, signs (W x))
    (he : ∀ x, (W (-x)).2 = (W x).2)
    (ht : ∀ s, (∑ x, dot (T x) (T (x+s))) = if s=0 then (m:ℤ) else 0)
    (hw : ∀ s, (∑ x, dot (W x) (W (x+s))) = if s=0 then 4*(m:ℤ) else 0)
    (hm : mul (totals T) (totals W) = ((m:ℤ),(m:ℤ),(m:ℤ),(m:ℤ))) :
    ∃ H : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2*m : ℕ) : ℤ) • (fun _ => 1) := by
  let I := (Fin 4 × F) × F
  have card : Fintype.card I = (2*m)^2 := by
    simp [I,Fintype.card_prod,hc]
    ring
  let H := fun p q : (Fin 4 × F) × F => array T (rows W p.2 q.2) p.1 q.1
  refine OMA.R_arxiv_2203_16439_R1.regular_of_rows
    (Fintype.equivFinOfCardEq card).symm H ?_ ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩
    exact array_sign T hu (rows W x y) ⟨(hs (y-x)).1,(hs (y+x)).2⟩ i j
  · rintro ⟨i,x⟩ ⟨j,z⟩
    rw [Fintype.sum_prod_type]
    simp only [H]
    have h := fun y => array_mix T m ht (rows W x y) (rows W z y) i j
    have d := congrArg (fun f : F → ℤ => ∑ y, f y) (funext h)
    rw [sum_add_distrib,sum_comm] at d
    have rhs : (∑ y, if i=j then 2*(m:ℤ) * dot (rows W x y) (rows W z y) else 0) =
        if i=j then 2*(m:ℤ) * (if x=z then 4*(m:ℤ) else 0) else 0 := by
      by_cases h : i=j <;> simp [h,← mul_sum,rows_corr W _ hw]
    rw [rhs] at d
    have e : (∑ y, ∑ k, array T (rows W z y) i k * array T (rows W x y) j k) =
        ∑ k, ∑ y, array T (rows W x y) i k * array T (rows W z y) j k := by
      rw [sum_comm]
      exact sum_congr rfl fun k _ => (interchange T _ _ (amicable W he x z) i j k).symm
    rw [e] at d
    split
    · rename_i hpair
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj hpair
      rw [if_pos rfl,if_pos rfl] at d
      push_cast
      linarith
    · rename_i hpair
      by_cases hij : i=j
      · have hx : x ≠ z := fun heq => hpair (by rw [hij,heq])
        rw [if_pos hij,if_neg hx] at d
        linarith
      · rw [if_neg hij] at d
        linarith
  · rintro ⟨i,x⟩
    rw [Fintype.sum_prod_type]
    change (∑ k, ∑ y, array T (rows W x y) i k) = _
    simp_rw [sum_array T (rows W x),rows_totals]
    rw [row_sum T _ m hm]
    norm_num

end CW

namespace Pack
open Finset
variable {n : ℕ} [NeZero n]

def val (B : ℕ) (f : Fin n → ℤ) := ∑ x, f x * (B:ℤ)^x.val

private lemma abs_dvd {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases le_total 0 b with hb|hb
  · rwa [abs_of_nonneg hb]
  · rwa [abs_of_nonpos hb,dvd_neg]

lemma unpack0 (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ)
    (hf : ∀ i, |f i| < (B:ℤ)-1)
    (hz : ((val B f : ℤ) : ZMod (B^n-1)) = 0) : f 0 = 0 := by
  have hn : 0 < n := NeZero.pos n
  have bp : 1 < B^n := one_lt_pow₀ (by omega) (by omega)
  have bd : |val B f| < ((B^n-1:ℕ):ℤ) := by
    calc
      _ ≤ ∑ i, |f i * (B:ℤ)^i.val| := abs_sum_le_sum_abs _ _
      _ < ∑ i : Fin n, ((B:ℤ)^i.val) * (B-1:ℤ) := by
        apply sum_lt_sum_of_nonempty univ_nonempty
        intro i _
        rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (B:ℤ)^i.val),mul_comm]
        exact mul_lt_mul_of_pos_left (hf i) (by positivity)
      _ = _ := by
        rw [← sum_mul,Fin.sum_univ_eq_sum_range (fun i => (B:ℤ)^i),geom_sum_mul]
        rw [Nat.cast_sub (by omega)]
        push_cast
        rfl
  have zv : val B f = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    by_contra hv
    have le := Int.le_of_dvd (abs_pos.mpr hv) (abs_dvd h)
    omega
  have hdiv : (B:ℤ) ∣ val B f - f 0 := by
    unfold val
    rw [← add_sum_erase _ _ (mem_univ (0 : Fin n))]
    simp only [Fin.val_zero,pow_zero,mul_one,add_sub_cancel_left]
    apply dvd_sum
    intro i hi
    have hi0 : i.val ≠ 0 := fun h => (mem_erase.mp hi).1 (Fin.ext h)
    exact dvd_mul_of_dvd_right (dvd_pow_self _ hi0) _
  rw [zv,zero_sub, dvd_neg] at hdiv
  by_contra h0
  have le := Int.le_of_dvd (abs_pos.mpr h0) (abs_dvd hdiv)
  have := hf 0
  omega

lemma pow_add_fin (B : ℕ) (hb : 2 ≤ B) (x y : Fin n) :
    (B : ZMod (B^n-1))^(x+y).val = (B : ZMod (B^n-1))^x.val * (B : ZMod (B^n-1))^y.val := by
  have bp : 1 < B^n := one_lt_pow₀ (by omega) (NeZero.ne n)
  have e : (B : ZMod (B^n-1))^n = 1 := by
    have h : ((B^n-1 : ℕ) : ZMod (B^n-1)) = 0 := ZMod.natCast_self _
    rw [Nat.cast_sub (by omega),Nat.cast_pow,Nat.cast_one] at h
    exact sub_eq_zero.mp h
  rw [← pow_add,Fin.val_add]
  set k := x.val+y.val
  conv_rhs => rw [← Nat.mod_add_div k n,pow_add,pow_mul,e,one_pow,mul_one]

lemma unpack (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ)
    (hf : ∀ i, |f i| < (B:ℤ)-1)
    (hz : ((val B f : ℤ) : ZMod (B^n-1)) = 0) (s : Fin n) : f s = 0 := by
  have h : (val B (fun i => f (i+s)) : ZMod (B^n-1)) =
      (val B f : ZMod (B^n-1)) * (B : ZMod (B^n-1))^(-s).val := by
    simp only [val,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_mul]
    refine Fintype.sum_equiv (Equiv.addRight s) _ _ (fun i => ?_)
    change _ = (f (i+s) : ZMod (B^n-1)) * _ * _
    simp only [show (Equiv.addRight s) i = i+s by rfl]
    rw [mul_assoc, ← pow_add_fin B hb, add_neg_cancel_right]
  rw [hz,zero_mul] at h
  simpa using unpack0 B hb _ (fun i => hf (i+s)) h

def ac (f : Fin n → ℤ) (s : Fin n) : ℤ := ∑ x, f x * f (x+s)

lemma factor (B : ℕ) (hb : 2 ≤ B) (f : Fin n → ℤ) :
    (val B (ac f) : ZMod (B^n-1)) =
      (val B (fun i => f (-i)) : ZMod (B^n-1)) * (val B f : ZMod (B^n-1)) := by
  simp only [val,ac,Int.cast_sum,Int.cast_mul,Int.cast_pow,Int.cast_natCast,sum_mul]
  rw [sum_comm]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ (fun x => ?_)
  rw [mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft x) _ _ (fun s => ?_)
  simp only [Equiv.neg_apply,show (Equiv.addLeft x) s = x+s by rfl,neg_neg]
  rw [mul_mul_mul_comm (f x : ZMod (B^n-1)) _ (f (x+s) : ZMod (B^n-1)),
    ← pow_add_fin B hb, neg_add_cancel_left]

lemma decode (k B : ℕ) (hb : 2 ≤ B) (T : Fin 4 → Fin n → ℤ)
    (bound : 4*n+k+1 < B)
    (hs : ∀ i x, |T i x| ≤ 1)
    (hc : ((∑ i, val B (fun x => T i (-x)) * val B (T i)) - (k:ℤ)) %
      ((B^n-1:ℕ):ℤ) = 0) :
    ∀ s, (∑ i, ac (T i) s) = if s=0 then (k:ℤ) else 0 := by
  let f (s : Fin n) := (∑ i, ac (T i) s) - if s=0 then (k:ℤ) else 0
  have sm (i s) : |ac (T i) s| ≤ n := by
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    have h : (∑ x, |T i x * T i (x+s)|) ≤ ∑ _x : Fin n, (1:ℤ) := by
      apply sum_le_sum
      intro x _
      rw [abs_mul]
      exact (mul_le_mul (hs _ _) (hs _ _) (abs_nonneg _) (by norm_num)).trans (by norm_num)
    simpa using h
  have bd (s) : |f s| < (B:ℤ)-1 := by
    have hh := abs_sum_le_sum_abs (fun i => ac (T i) s) univ
    have he := sum_le_sum (s:=univ) (fun i _ => sm i s)
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at he
    unfold f
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    split <;> simp <;> omega
  have e : val B f = (∑ i, val B (ac (T i))) - k := by
    simp only [val,f,sub_mul,sum_sub_distrib,sum_mul,ite_mul,zero_mul]
    rw [sum_comm]
    simp
  have hz : (val B f : ZMod (B^n-1)) = 0 := by
    have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (Int.dvd_of_emod_eq_zero hc)
    rw [e]
    simp only [Int.cast_sub,Int.cast_sum,Int.cast_mul, factor B hb] at h ⊢
    exact h
  intro s
  exact sub_eq_zero.mp (unpack B hb _ bd hz s)

def sign (x y k : ℕ) : ℤ :=
  if x.testBit k then if y.testBit k then -1 else 1 else 0

def input (a b : Fin 4 → ℕ) (i : Fin 4) (x : Fin n) : ℤ :=
  sign (a i) (b i) x.val

omit [NeZero n] in
lemma small (a b : Fin 4 → ℕ) (i : Fin 4) (x : Fin n) :
    |input a b i x| ≤ 1 := by
  unfold input sign
  split_ifs <;> norm_num

def cert (k B : ℕ) (T : Fin 4 → Fin n → ℤ) : ℤ :=
  ((∑ i, val B (fun x => T i (-x)) * val B (T i)) - (k:ℤ)) % ((B^n-1:ℕ):ℤ)


open CW
open OMA.S_arxiv_2203_16439

def vec (T : Fin 4 → Fin n → ℤ) (x : Fin n) : V :=
  (T 0 x,T 1 x,T 2 x,T 3 x)

lemma decode_vec (k B : ℕ) (hb : 2 ≤ B) (a b : Fin 4 → ℕ)
    (bound : 4*n+k+1 < B)
    (hc : cert k B (input (n:=n) a b) = 0) (s : Fin n) :
    (∑ x, dot (vec (input a b) x) (vec (input a b) (x+s))) =
      if s=0 then (k:ℤ) else 0 := by
  have h := decode k B hb _ bound (small a b) hc s
  simpa only [Fin.sum_univ_four,ac,Finset.sum_add_distrib,dot,vec] using h

end Pack

namespace Data141
open Pack CW OMA.S_arxiv_2203_16439
def a : Fin 4 → ℕ := ![141493714083509080471035496017100617,2665362327928932090956304638403288756125696,122230489580416662547320485669652259667968,190813265055679259188972608155353270]
def b : Fin 4 → ℕ := ![51926533852661418180496948335922176,1053699967599637133344570372237490332368896,88861549974213234717949471855897206587392,259868373046787027311858139791522]
def c : Fin 4 → ℕ := fun _ => 2787593149816327892691964784081045188247551
def d : Fin 4 → ℕ := ![300610294873268440253996314457588289090480,120131913467026885055375221088272834109856,2486982854943059452437968469623456899157071,120131913467026885055375221088272834109857]
def T : Fin 141 → V := vec (input a b)
def W : Fin 141 → V := vec (input c d)

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem t_cert : cert 141 4096 (input (n:=141) a b) = 0 := by decide +kernel

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem w_cert : cert 564 4096 (input (n:=141) c d) = 0 := by decide +kernel

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem values :
    (∀ x, dot (T x) (T x) = 1) ∧ (∀ x, signs (W x)) ∧ (∀ x, (W (-x)).2 = (W x).2) ∧
    mul (totals T) (totals W) = ((141:ℤ),141,141,141) := by
  unfold signs
  decide +kernel

theorem regular141 :
    ∃ H : Matrix (Fin ((2 * 141) ^ 2)) (Fin ((2 * 141) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 141 : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨hu,hs,he,hm⟩ := values
  apply CW.regular 141 (Fintype.card_fin _) T W hu hs he _ _ hm
  · exact decode_vec 141 4096 (by decide) a b (by decide) t_cert
  · intro s
    have h := decode_vec 564 4096 (by decide) c d (by decide) w_cert s
    norm_num only [Nat.cast_ofNat,Nat.reduceMul,Int.reduceMul] at h ⊢
    exact h
end Data141

namespace Data385
open Pack CW OMA.S_arxiv_2203_16439
def a : Fin 4 → ℕ := ![488464748236333490021058550209945068447611607706333224571067188516129653455057492265127687155204175950340603916,46776054140423195970668142443044962082004410428684853361628951804727066489950809240206241043467043045020353219788800,32027357027758070968506919966949722581995471639957134129080514671391783385609758437261116505030217572921175474962432,112759859455151892996731742333001091148860681199511962549265184077537780398487868909833585415459495776945258483]
def b : Fin 4 → ℕ := ![331071112215398802929887202610218444614629389942343987458169135099883892633020401801185101971868163345350017032,6464391642456106153047552056712857585396030440075454121909731960881836964897595453643919489760271842556442209943552,22173248115893885685944762019416626362622752826161748968859399863031378649943432482750835957868763904426577502404608,37597322811925267323114906081037735717860253168989249005503378205403643112937139852454653592549362643537305794]
def c : Fin 4 → ℕ := fun _ => 78804012392788958424558080200287227610159478540930893335896586808491443542994421222828532509769831281613255980613631
def d : Fin 4 → ℕ := ![78294962791812505805638537618221773639828109470645938553022267340546079156282530455722774397269405857701537732244734,54940887023592254297031274671701405806377025054938747669895780789100530586543473069036463302851172075991666896059546,509049600976452618919542582065453970331369070284954782874319467945364386711890767105758112500425423911718248368897,54940887023592254297031274671701405806377025054938747669895780789100530586543473069036463302851172075991666896059547]
def T : Fin 385 → V := vec (input a b)
def W : Fin 385 → V := vec (input c d)

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem t_cert : cert 385 4096 (input (n:=385) a b) = 0 := by decide +kernel

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem w_cert : cert 1540 4096 (input (n:=385) c d) = 0 := by decide +kernel

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem values :
    (∀ x, dot (T x) (T x) = 1) ∧ (∀ x, signs (W x)) ∧ (∀ x, (W (-x)).2 = (W x).2) ∧
    mul (totals T) (totals W) = ((385:ℤ),385,385,385) := by
  unfold signs
  decide +kernel

theorem regular385 :
    ∃ H : Matrix (Fin ((2 * 385) ^ 2)) (Fin ((2 * 385) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 385 : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨hu,hs,he,hm⟩ := values
  apply CW.regular 385 (Fintype.card_fin _) T W hu hs he _ _ hm
  · exact decode_vec 385 4096 (by decide) a b (by decide) t_cert
  · intro s
    have h := decode_vec 1540 4096 (by decide) c d (by decide) w_cert s
    norm_num only [Nat.cast_ofNat,Nat.reduceMul,Int.reduceMul] at h ⊢
    exact h
end Data385

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
  intro m hm
  rcases hm with rfl|rfl
  · exact Data141.regular141
  · exact Data385.regular385

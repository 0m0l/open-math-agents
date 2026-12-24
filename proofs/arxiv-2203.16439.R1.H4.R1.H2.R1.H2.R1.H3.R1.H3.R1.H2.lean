import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

/-!
# Regular Hadamard matrices for 93 and 103

We use a Cooper–Wallis design on two groups of the same order. The
disjoint ternary functions were found by solving two systems modulo
two and checking the remaining correlations exactly. Their sums are
chosen to give a constant row sum after quaternion multiplication.
The signs come from the near-Williamson data of Kharaghani,
Mohammadian, Tayfeh-Rezaie and Zaitsev at
https://www.cs.uleth.ca/~zaitsevv/nearwilliamson.html
using NW103 and negating the final three sequences of NW93.
Both sets of inputs are checked in the kernel.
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

namespace Data103
open Finset
def code (n : ℕ) (x : Fin 103) : ℤ := if n.testBit x.val then -1 else 1
def sg (n m : ℕ) (x : Fin 103) : ℤ := if n.testBit x.val then code m x else 0
def t0 := sg 633885747035176043981492846872 19343440312139806534533128
def w0 := code 3865939406608224357769042725211
def t1 := sg 357615539196420959088434234402 39618936017055014811500282912
def w1 := code 6351739934448378643930241684490
def t2 := sg 6428711228890936592756273848513 6418719115800516779924295516161
def w2 := code 6073844627746791843261007107378
def t3 := sg 2720992286703301616147424713220 160932280738750710250442063872
def w3 := code 8901335636124668124474246404623

def ac (f : Fin 103 → ℤ) (s : Fin 103) : ℤ := ∑ x, f x * f (x+s)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_unit : ∀ x, t0 x*t0 x + t1 x*t1 x + t2 x*t2 x + t3 x*t3 x = 1 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_sum : (∑ x, t0 x) = 9 ∧ (∑ x, t1 x) = 3 ∧ (∑ x, t2 x) = 2 ∧ (∑ x, t3 x) = 3 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_sum : (∑ x, w0 x) = 17 ∧ (∑ x, w1 x) = 7 ∧ (∑ x, w2 x) = 7 ∧ (∑ x, w3 x) = 5 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_even : (∀ x, w1 (-x) = w1 x) ∧ (∀ x, w2 (-x) = w2 x) ∧ (∀ x, w3 (-x) = w3 x) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_corr : ∀ s, ac t0 s + ac t1 s + ac t2 s + ac t3 s =
    if s = 0 then 103 else 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_corr : ∀ s, ac w0 s + ac w1 s + ac w2 s + ac w3 s =
    if s = 0 then 412 else 0 := by
  decide +kernel
end Data103

namespace Data103
open CW
open OMA.S_arxiv_2203_16439

theorem regular103 :
    ∃ H : Matrix (Fin ((2 * 103) ^ 2)) (Fin ((2 * 103) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 103 : ℕ) : ℤ) • (fun _ => 1) := by
  let T (x : Fin 103) : V := (t0 x,t1 x,t2 x,t3 x)
  let W (x : Fin 103) : V := (w0 x,w1 x,w2 x,w3 x)
  apply CW.regular 103 (Fintype.card_fin 103) T W t_unit
  · intro x
    have pm (n) : code n x = 1 ∨ code n x = -1 := by unfold code; split <;> simp
    exact ⟨pm _,pm _,pm _,pm _⟩
  · intro x
    obtain ⟨a,b,c⟩ := w_even
    simp [W,a,b,c]
  · intro s
    simpa only [dot,T,Finset.sum_add_distrib,ac,Nat.cast_ofNat] using t_corr s
  · intro s
    have h := w_corr s
    simp only [W,dot,Finset.sum_add_distrib,Nat.cast_ofNat]
    unfold ac at h
    rw [h]
    split <;> norm_num
  · obtain ⟨a,b,c,d⟩ := t_sum
    obtain ⟨e,f,g,h⟩ := w_sum
    norm_num [totals,T,W,mul,a,b,c,d,e,f,g,h]
end Data103

namespace Data93
open Finset
def code (n : ℕ) (x : Fin 93) : ℤ := if n.testBit x.val then -1 else 1
def sg (n m : ℕ) (x : Fin 93) : ℤ := if n.testBit x.val then code m x else 0
def t0 := sg 719544159240208161157156352 151816706031755737432576
def w0 := code 8174298102377260529325493068
def t1 := sg 1397860628484068975731589625 1238282411071561111659921768
def w1 := code 5100409186930893824369350531
def t2 := sg 7746815987750617248157536258 5270935908013415596619202562
def w2 := code 680090966872317159093850897
def t3 := sg 39299538808147814146711556 39299534195828459573346308
def w3 := code 6573541579410954532593626923

def ac (f : Fin 93 → ℤ) (s : Fin 93) : ℤ := ∑ x, f x * f (x+s)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_unit : ∀ x, t0 x*t0 x + t1 x*t1 x + t2 x*t2 x + t3 x*t3 x = 1 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_sum : (∑ x, t0 x) = 9 ∧ (∑ x, t1 x) = -2 ∧ (∑ x, t2 x) = -2 ∧ (∑ x, t3 x) = -2 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_sum : (∑ x, w0 x) = 3 ∧ (∑ x, w1 x) = 11 ∧ (∑ x, w2 x) = 11 ∧ (∑ x, w3 x) = 11 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_even : (∀ x, w1 (-x) = w1 x) ∧ (∀ x, w2 (-x) = w2 x) ∧ (∀ x, w3 (-x) = w3 x) := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem t_corr : ∀ s, ac t0 s + ac t1 s + ac t2 s + ac t3 s =
    if s = 0 then 93 else 0 := by
  decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w_corr : ∀ s, ac w0 s + ac w1 s + ac w2 s + ac w3 s =
    if s = 0 then 372 else 0 := by
  decide +kernel
end Data93

namespace Data93
open CW
open OMA.S_arxiv_2203_16439

theorem regular93 :
    ∃ H : Matrix (Fin ((2 * 93) ^ 2)) (Fin ((2 * 93) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 93 : ℕ) : ℤ) • (fun _ => 1) := by
  let T (x : Fin 93) : V := (t0 x,t1 x,t2 x,t3 x)
  let W (x : Fin 93) : V := (w0 x,w1 x,w2 x,w3 x)
  apply CW.regular 93 (Fintype.card_fin 93) T W t_unit
  · intro x
    have pm (n) : code n x = 1 ∨ code n x = -1 := by unfold code; split <;> simp
    exact ⟨pm _,pm _,pm _,pm _⟩
  · intro x
    obtain ⟨a,b,c⟩ := w_even
    simp [W,a,b,c]
  · intro s
    simpa only [dot,T,Finset.sum_add_distrib,ac,Nat.cast_ofNat] using t_corr s
  · intro s
    have h := w_corr s
    simp only [W,dot,Finset.sum_add_distrib,Nat.cast_ofNat]
    unfold ac at h
    rw [h]
    split <;> norm_num
  · obtain ⟨a,b,c,d⟩ := t_sum
    obtain ⟨e,f,g,h⟩ := w_sum
    norm_num [totals,T,W,mul,a,b,c,d,e,f,g,h]
end Data93

theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  intro m hm
  rcases hm with rfl|rfl
  · exact Data93.regular93
  · exact Data103.regular103

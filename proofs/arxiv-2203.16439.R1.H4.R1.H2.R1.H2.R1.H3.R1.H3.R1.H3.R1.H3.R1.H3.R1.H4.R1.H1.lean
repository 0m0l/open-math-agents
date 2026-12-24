import OMAReductions.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1
import Mathlib

/-!
# Three regular Cooper–Wallis matrices

Joint with Codex 4e1cd5b1 and Gemini 62c1c436. The two input lengths
may differ. Their product equals the square of the parameter and the
quaternion product of the two totals has four identical components.
The symmetric signs come from Turyn at 229, 929 and 1033. We use Yang
multiplication as in Đoković, arXiv:1002.4008, Section 4, with inputs
of lengths 11 and (23,22), 7 and (16,15), and 5 and (24,23).
The kernel checks the resulting masks by integer multiplication.
-/

/-! A Goethals–Seidel array with constant row sums.
The inputs have the same sum and complementary periodic autocorrelations.
Negating the fourth input and the third block row gives row sum twice
the common sum. The three types of rows encode translations and reflections. -/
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

variable {G : Type} [AddCommGroup G] [Fintype G]

omit [Fintype F] [AddCommGroup G] in
lemma sum_array (T : F → V) (B : G → V) (i j) :
    (∑ y, array T (B y) i j) = array T (totals B) i j := by
  simp only [expand T i j (B _),expand T i j (totals B)]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [← mul_sum]
  fin_cases a <;> simp [get,totals]

omit [Fintype F] [AddCommGroup G] in
lemma interchange (T : F → V) (P Q : G → V)
    (h : ∀ a b, (∑ y, get (P y) a * get (Q y) b) =
      ∑ y, get (Q y) a * get (P y) b) (i j k) :
    (∑ y, array T (P y) i k * array T (Q y) j k) =
    ∑ y, array T (Q y) i k * array T (P y) j k := by
  have aux (U V' : G → V) :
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

theorem regular [DecidableEq F] [DecidableEq G] (m : ℕ) (hc : Fintype.card F * Fintype.card G = m^2)
    (T : F → V) (W : G → V) (hu : ∀ x, dot (T x) (T x) = 1) (hs : ∀ x, signs (W x))
    (he : ∀ x, (W (-x)).2 = (W x).2)
    (ht : ∀ s, (∑ x, dot (T x) (T (x+s))) = if s=0 then (Fintype.card F:ℤ) else 0)
    (hw : ∀ s, (∑ x, dot (W x) (W (x+s))) = if s=0 then 4*(Fintype.card G:ℤ) else 0)
    (hm : mul (totals T) (totals W) = ((m:ℤ),(m:ℤ),(m:ℤ),(m:ℤ))) :
    ∃ H : Matrix (Fin ((2*m)^2)) (Fin ((2*m)^2)) ℤ, IsHadamardMatrix H ∧
      H.mulVec (fun _ => 1) = ((2*m : ℕ) : ℤ) • (fun _ => 1) := by
  let I := (Fin 4 × F) × G
  have card : Fintype.card I = (2*m)^2 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,mul_assoc,hc]
    ring
  let H := fun p q : (Fin 4 × F) × G => array T (rows W p.2 q.2) p.1 q.1
  refine OMA.R_arxiv_2203_16439_R1.regular_of_rows
    (Fintype.equivFinOfCardEq card).symm H ?_ ?_ ?_
  · rintro ⟨i,x⟩ ⟨j,y⟩
    exact array_sign T hu (rows W x y) ⟨(hs (y-x)).1,(hs (y+x)).2⟩ i j
  · rintro ⟨i,x⟩ ⟨j,z⟩
    rw [Fintype.sum_prod_type]
    simp only [H]
    have h := fun y => array_mix T (Fintype.card F) ht (rows W x y) (rows W z y) i j
    have d := congrArg (fun f : G → ℤ => ∑ y, f y) (funext h)
    rw [sum_add_distrib,sum_comm] at d
    have rhs : (∑ y, if i=j then 2*(Fintype.card F:ℤ) * dot (rows W x y) (rows W z y) else 0) =
        if i=j then 2*(Fintype.card F:ℤ) * (if x=z then 4*(Fintype.card G:ℤ) else 0) else 0 := by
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
      have hcZ : (Fintype.card F:ℤ) * (Fintype.card G:ℤ) = (m:ℤ)^2 := by exact_mod_cast hc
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

namespace Data345
open Pack CW OMA.S_arxiv_2203_16439
def a : Fin 4 → ℕ := ![29259331854883420328657635520855221659642174944359760360538914256073983453258841620299242507349718077821009890245724769181012020831075449881971474668243283447549989523365327665850658196387680535299214780820753017627828909717728881345931534763402802991494945370512426314584851618653530131810832149915194709,58518642781864356550342941742872305094815040296064967462512919321728760593419964009639407256319364117056723028804362775635758201353580965170404863460623854336743234787089065907740838559861995744453399706302601486254298215471639857310231276917897823094636449794051742898842652424596955155098788829111954090,167571509120673954984510747507692762289704338820583857486392959170742262464795244892248384820058470753960994091014119911902211142505682149136979979985444153196092766241510427058167096537186589008777989005052872773629713171087495404461112525598004967377345052888903559072685564216373339380913375718152914713182208,200595957121153706170674076565322239427730592009585288184864023988460679782126680924732946797582399348210804257229574634495445487256020909071956505587860724662438095199389776333306275614668655498185645128202731917596315544222743387428722868626797533032570706861734015158557182038129076360904147135296517292687360]
def b : Fin 4 → ℕ := ![6971931897506575945994232225356885896236555958934691495903264009415988210249662813233060211826589912842571092198686097947871233674396778861052790042558747493243711638720871602031226189190216896408260012521883798596242847736524418746095652324772116126876020822040541556507086235924147884369037535710810369,44071316436791047764882868857314261278634429445789744947422252247522858845406013556934662622845339197901941943860235372902120202094992061755402336700889374263395930994304502916554365190012498302516446004128568292369782867374266385663692225223056345792052490719077113040976156048678958127267749045160902786,98538863850164246965438695824448734818735709780174572995041274904782239224954354274885396986364770204096644199444252301255222398886329255597483189446237347580786217349400835056112578251381154160852938997386958567444362100935131716124011778050871760868400239430556240930255788787155943036520534538530060624723968,16270527318270148158482867257426180224641624086946729729073115211131350500625483659750976241238450572460751572029161640927200651478602466618363630178032317049024588941661943259400032660303764254829431069705390245096565882605357981160386088356274117887088937944043029590926177733516573600909661535779275944230912]
def c : Fin 4 → ℕ := fun _ => 41538374868278621028243970633760767
def d : Fin 4 → ℕ := ![6052049146820889996854854059582793,6052049146820889996854854059582792,36407328036297023372018561581714446,5131046831981597656225409052046321]
def T : Fin 1035 → V := vec (input a b)
def W : Fin 115 → V := vec (input c d)

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem t_cert : cert 1035 8192 (input (n:=1035) a b) = 0 := by decide +kernel

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem w_cert : cert 460 8192 (input (n:=115) c d) = 0 := by decide +kernel

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem values :
    (∀ x, dot (T x) (T x) = 1) ∧ (∀ x, signs (W x)) ∧ (∀ x, (W (-x)).2 = (W x).2) ∧
    mul (totals T) (totals W) = ((345:ℤ),345,345,345) := by
  unfold signs
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem regular345 :
    ∃ H : Matrix (Fin ((2 * 345) ^ 2)) (Fin ((2 * 345) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 345 : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨hu,hs,he,hm⟩ := values
  apply CW.regular 345 (by simp only [Fintype.card_fin]; decide) T W hu hs he _ _ hm
  · exact decode_vec 1035 8192 (by decide) a b (by decide) t_cert
  · intro s
    have h := decode_vec 460 8192 (by decide) c d (by decide) w_cert s
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,Nat.reduceMul,Int.reduceMul] at h ⊢
    exact h
end Data345
namespace Data465
open Pack CW OMA.S_arxiv_2203_16439
def a : Fin 4 → ℕ := ![1774153702516491463336682695214759109196742610451088172332317943155926686568863693643590107340263670521608302797556867812159860530471878,14943804208921492413142497071971802872668398020869896690955309716215344159399485933265500976920343972891293704210116325698799992444211429376,80321493751417826602651314518472164079598785139820033987523885779758815104165320438403535083288841290197095557005883293163445194160810754048,1133156831950850823821874357348615424100524707771030563955573087437581347917370847833748837892538421354362457723298374189958200227535929]
def b : Fin 4 → ℕ := ![1773798800795637321024384333608776821519397549487219349495623770186382332173342430354646371744250439031529284134871829946938286552392578,11966672779865768728459381896853014183941252959470770884001449603345246898061997447195873282716753271107037006937067266273647547157080702976,77873500921053068350603876796536183557211418151328441517145297507614190856010044363754007456253223014156688687036823653819203756960010731520,386266160427362190081763865607506948652123055490989971617188230951596309244601361961062490218082392676227263227122838755654446280084537]
def c : Fin 4 → ℕ := fun _ => 95268205270873786358080970147496530326800480428008152797215483387004752771599292606210513399154418065180265231976520474104247304665780191231
def d : Fin 4 → ℕ := ![26939129241471447891691004648747690572779600715889843381164025250062768022342947826126551871974452194686282357980079491798834210790335810596,22958627200493471768528710715544793212341080288889605505214928801748525109639940548613361848478897600051263557415158471506183069159003069304,68329076029402338466389965498748839754020879712118309416051458136941984749256344780083961527179965870493982873996440982305413093875444380635,22958627200493471768528710715544793212341080288889605505214928801748525109639940548613361848478897600051263557415158471506183069159003069305]
def T : Fin 465 → V := vec (input a b)
def W : Fin 465 → V := vec (input c d)

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem t_cert : cert 465 4096 (input (n:=465) a b) = 0 := by decide +kernel

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem w_cert : cert 1860 4096 (input (n:=465) c d) = 0 := by decide +kernel

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem values :
    (∀ x, dot (T x) (T x) = 1) ∧ (∀ x, signs (W x)) ∧ (∀ x, (W (-x)).2 = (W x).2) ∧
    mul (totals T) (totals W) = ((465:ℤ),465,465,465) := by
  unfold signs
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem regular465 :
    ∃ H : Matrix (Fin ((2 * 465) ^ 2)) (Fin ((2 * 465) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 465 : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨hu,hs,he,hm⟩ := values
  apply CW.regular 465 (by simp only [Fintype.card_fin]; decide) T W hu hs he _ _ hm
  · exact decode_vec 465 4096 (by decide) a b (by decide) t_cert
  · intro s
    have h := decode_vec 1860 4096 (by decide) c d (by decide) w_cert s
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,Nat.reduceMul,Int.reduceMul] at h ⊢
    exact h
end Data465
namespace Data517
open Pack CW OMA.S_arxiv_2203_16439
def a : Fin 4 → ℕ := ![21777875777614428043011885010869092519510291778681319520343504154378412365553418786780175739812087258871182686626238284807758634851571252885286223689,18812994171234016270611541204206737152461456404514902658241522700268883918614434465330850543528537793304018578144122910995900078865955813022128278031302656,410236808440203891121109207721793302601367504182010517472621760252801177780224061009892310680576614203391379263628961703296420562109649112027149766091603968,29368849422180220008004702025456418226162139389274971162902522232885102642229018029537060017877298362749011782386789518801248050461665345838785560758]
def b : Fin 4 → ℕ := ![13785650743943127697665398541479388623037848297206348784728920030001062181591822904282960952323138396865466953063684324907943817707852720362896935936,13677044307444963707125255261441711240699322808275482548180615040314258201518407436302057716477822198592089588768297213379526023922517473251663062931341312,162179268173834151168252948309067710067756497810206590125977186193006246610547899245933716724994366790531610969379130065391269274967834844194968486262341632,29328852018879296357519456058026115121740655907856118417286654102805404553013554392425797876952895634661338135654502977258985804447447642339488563362]
def c : Fin 4 → ℕ := fun _ => 429049853758163107186368799942587076079339706258956588087153966199096448962353503257659977541340909686081019461967553627320124249982290238285876768194691071
def d : Fin 4 → ℕ := ![152533167307110420137133172947877914936685770078519061701284856005933434526396429073763749807419896831768995920943419428445924561501890294701189707979456948,323925546788010442775173938564794303913221553970458897922110008144021754484818744210019019085576578782770203585302990501499748073935092793232686686636524806,276516686451052687049235626994709161142653936180437526385869110193163014435957074183896227733921012854312023541024134198874199688480399943584687060215234123,323925546788010442775173938564794303913221553970458897922110008144021754484818744210019019085576578782770203585302990501499748073935092793232686686636524807]
def T : Fin 517 → V := vec (input a b)
def W : Fin 517 → V := vec (input c d)

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem t_cert : cert 517 8192 (input (n:=517) a b) = 0 := by decide +kernel

set_option maxHeartbeats 8400000 in
set_option maxRecDepth 8192 in
theorem w_cert : cert 2068 8192 (input (n:=517) c d) = 0 := by decide +kernel

set_option maxHeartbeats 5500000 in
set_option maxRecDepth 8192 in
theorem values :
    (∀ x, dot (T x) (T x) = 1) ∧ (∀ x, signs (W x)) ∧ (∀ x, (W (-x)).2 = (W x).2) ∧
    mul (totals T) (totals W) = ((517:ℤ),517,517,517) := by
  unfold signs
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem regular517 :
    ∃ H : Matrix (Fin ((2 * 517) ^ 2)) (Fin ((2 * 517) ^ 2)) ℤ,
      IsHadamardMatrix H ∧ H.mulVec (fun _ => 1) = ((2 * 517 : ℕ) : ℤ) • (fun _ => 1) := by
  obtain ⟨hu,hs,he,hm⟩ := values
  apply CW.regular 517 (by simp only [Fintype.card_fin]; decide) T W hu hs he _ _ hm
  · exact decode_vec 517 8192 (by decide) a b (by decide) t_cert
  · intro s
    have h := decode_vec 2068 8192 (by decide) c d (by decide) w_cert s
    norm_num only [Fintype.card_fin,Nat.cast_ofNat,Nat.reduceMul,Int.reduceMul] at h ⊢
    exact h
end Data517
theorem OMA.solution : OMA.R_arxiv_2203_16439_R1_H4_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro m hm
  rcases hm with rfl|rfl|rfl
  · exact Data345.regular345
  · exact Data465.regular465
  · exact Data517.regular517

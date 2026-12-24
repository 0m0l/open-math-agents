import OMAStatements.S_mo_383477
import Mathlib

-- Problem: Is there a discrete Schrödinger operator with empty spectrum?
-- Credit: @Halldon
/-!
# Empty spectrum on the integer line

Source: MathOverflow 383477. We keep both hopping coefficients equal to one.
The potential is purely imaginary. We prove both identities for the maximal
domain directly, at every complex parameter.

* Toda constructs finite skew chains with monotone diagonal and a single
  spectral value. Minimize the potential on a triangular array, compare
  with its shift, and interchange successive bidiagonal factors.
* TraceBound proves a uniform bound on the sum of exp(-2w) along the chain.
  It compares finite matrix powers. The key sign is the negative diagonal
  of a free evolution away from the ends.
* Operators constructs extended resolvents and passes to a compact norm
  limit. Spectral.transfer uses the maximum modulus principle on a circle
  avoiding the reciprocal spectrum of the limit.
* Passage combines these ingredients. The finite eigenvalues escape to
  infinity. A first vanishing entry of the limiting inverse diagonal would
  leave a finite block with a nonzero resolvent eigenvalue.
* Finally double the half-line across a single edge. The opposite imaginary
  corrections at the seam give a square-zero two-by-two matrix.

The finite triangle is inspired by Givental's flag mirror (alg-geom/9612001)
and Rietsch (arXiv:0705.3202). For related finite folds see Takata et al.,
doi:10.1038/s42005-026-02649-w, and Blattner, arXiv:2611.28952, Section 4.2.
The proof of discreteness away from zero follows the Riesz-lemma strategy
of Mathlib.Analysis.Normed.Operator.Compact.FredholmAlternative.
-/

noncomputable section
namespace EmptySpec

def skew (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => if i.val + 1 = j.val then 1 else if j.val + 1 = i.val then -1 else 0

structure Model (n : ℕ) where
  w : Fin n → ℝ
  a : ℝ
  hzero : ∀ i, i.val = 0 → w i = 0
  hmono : Monotone w
  nonneg : ∀ i, 0 ≤ w i
  nil : (Matrix.diagonal (fun i => w i - a) + skew n) ^ n = 0

def Heat : Prop :=
  ∃ C : ℝ, ∀ (n : ℕ) (M : Model n), ∑ i, Real.exp (-2 * M.w i) ≤ C

abbrev Half := lp (fun _ : ℕ => ℂ) 2

def acts (w : ℕ → ℝ) (z : ℂ) (x : Half) (j : ℕ) : ℂ :=
  ((w j : ℂ) - z) * x j + x (j+1) - if j = 0 then 0 else x (j-1)

def HalfSol : Prop :=
  ∃ w : ℕ → ℝ, ∀ z : ℂ, ∃ R : Half →L[ℂ] Half,
    (∀ y : Half, ∀ j, acts w z (R y) j = y j) ∧
    (∀ x y : Half, (∀ j, acts w z x j = y j) → R y = x)


namespace Toda
open Finset Real
abbrev Times := ℤ → ℤ → ℝ

variable {n : ℕ}

def In (n : ℕ) (i j : ℤ) : Prop := 0 ≤ i ∧ i < j ∧ j < n

instance instIn (n : ℕ) (i j : ℤ) : Decidable (In n i j) := by
  unfold In
  infer_instance

def cut (n : ℕ) (x : Times) : Times :=
  fun i j => if In n i j then x i j else 0

def a (n : ℕ) (x : Times) (i j : ℤ) : ℝ :=
  if In n i j then exp (x i (j-1) - x i j) else 0

def b (n : ℕ) (x : Times) (i j : ℤ) : ℝ :=
  if In n i j then exp (x i j - x (i+1) j) else 0

def cells (n : ℕ) : Finset (ℤ × ℤ) :=
  (Icc (-1) (n:ℤ)) ×ˢ (Icc (-1) (n:ℤ))

def cost (n : ℕ) (x : Times) : ℝ :=
  ∑ p ∈ cells n, (a n x p.1 p.2 + b n x p.1 p.2)

def Balanced (n : ℕ) (x : Times) : Prop :=
  (∀ i : ℤ, x i i = 0) ∧ ∀ i j, In n i j →
    a n x i (j+1) + b n x i j = a n x i j + b n x (i-1) j

lemma a_nonneg (n : ℕ) (x : Times) (i j : ℤ) : 0 ≤ a n x i j := by
  unfold a
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma b_nonneg (n : ℕ) (x : Times) (i j : ℤ) : 0 ≤ b n x i j := by
  unfold b
  split
  · exact (exp_pos _).le
  · exact le_rfl

lemma cost_nonneg (n : ℕ) (x : Times) : 0 ≤ cost n x :=
  sum_nonneg fun _ _ => add_nonneg (a_nonneg ..) (b_nonneg ..)

lemma edge_le {i j : ℤ} (h : In n i j) (x : Times) :
    x i (j-1) - x i j ≤ cost n x ∧ x i j - x (i+1) j ≤ cost n x := by
  have hm : (i,j) ∈ cells n := by
    unfold In at h
    simp only [cells, mem_product, mem_Icc]
    omega
  have he : a n x i j + b n x i j ≤ cost n x :=
    single_le_sum (f := fun p : ℤ × ℤ => a n x p.1 p.2 + b n x p.1 p.2)
      (fun _ _ => add_nonneg (a_nonneg ..) (b_nonneg ..)) hm
  constructor
  · have hx := le_trans (le_add_of_nonneg_right (b_nonneg n x i j)) he
    rw [a, if_pos h] at hx
    linarith [Real.add_one_le_exp (x i (j-1) - x i j)]
  · have hx := le_trans (le_add_of_nonneg_left (a_nonneg n x i j)) he
    rw [b, if_pos h] at hx
    linarith [Real.add_one_le_exp (x i j - x (i+1) j)]

lemma bounded {x : Times} (hz : ∀ i, x i i = 0) (k : ℕ) {i j : ℤ}
    (hi : 0 ≤ i) (hj : j < n) (he : j-i = k) :
    -(k:ℝ) * cost n x ≤ x i j ∧ x i j ≤ k * cost n x := by
  induction k generalizing i j with
  | zero =>
    have h : j = i := by omega
    simp [h, hz]
  | succ k ih =>
    have hd : In n i j := by unfold In; omega
    have hm := edge_le hd x
    rw [Nat.cast_succ]
    constructor
    · linarith [(ih hi (j := j-1) (by omega) (by omega)).1, hm.1]
    · linarith [(ih (i := i+1) (by omega) hj (by omega)).2, hm.2]

lemma cut_same {x : Times} (hz : ∀ i, x i i = 0) {i j : ℤ}
    (hi : 0 ≤ i) (hj : j < n) (hij : i ≤ j) : cut n x i j = x i j := by
  rcases hij.eq_or_lt with h|h
  · subst j
    simp [cut, In, hz]
  · exact if_pos ⟨hi,h,hj⟩

lemma cost_same {x : Times} (hz : ∀ i, x i i = 0) : cost n (cut n x) = cost n x := by
  apply sum_congr rfl
  rintro ⟨i,j⟩ _
  simp only [a,b]
  split
  · rename_i h
    unfold In at h
    rw [cut_same hz h.1 h.2.2 h.2.1.le, cut_same hz h.1 (by omega) (by omega),
      cut_same hz (by omega) h.2.2 (by omega)]
  · rfl

lemma cut_zero (n : ℕ) (x : Times) (i : ℤ) : cut n x i i = 0 := by
  simp [cut, In]

lemma cost_cont (n : ℕ) : Continuous (fun x => cost n (cut n x)) := by
  unfold cost
  apply continuous_finsetSum
  intro p _
  have h (i j : ℤ) : Continuous (fun x => cut n x i j) := by
    unfold cut
    by_cases hh : In n i j <;> simp only [hh, if_true, if_false] <;> fun_prop
  unfold a b
  by_cases hh : In n p.1 p.2 <;> simp only [hh, if_true, if_false] <;> fun_prop

lemma minimize (n : ℕ) : ∃ x : Times, (∀ i, x i i = 0) ∧
    ∀ y : Times, (∀ i, y i i = 0) → cost n x ≤ cost n y := by
  let C := (n:ℝ) * cost n 0
  have hc : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (cost_nonneg ..)
  let B : Set Times := Set.Icc (fun _ _ => -C) (fun _ _ => C)
  have h0 : (0 : Times) ∈ B := ⟨fun _ _ => neg_nonpos.mpr hc, fun _ _ => hc⟩
  obtain ⟨x, -, hx⟩ := isCompact_Icc.exists_isMinOn (s := B) ⟨0, h0⟩
    (cost_cont n).continuousOn
  refine ⟨cut n x, cut_zero n x, ?_⟩
  intro y hy
  by_cases h : cost n y ≤ cost n 0
  · have hy' : cut n y ∈ B := by
      have hbd (i j : ℤ) : -C ≤ cut n y i j ∧ cut n y i j ≤ C := by
        unfold cut
        split
        · rename_i hij
          unfold In at hij
          have hl := bounded hy (j-i).toNat hij.1 hij.2.2 (by omega)
          have hw : ((j-i).toNat:ℝ) * cost n y ≤ C :=
            mul_le_mul (Nat.cast_le.mpr (by omega)) h (cost_nonneg ..) (Nat.cast_nonneg _)
          constructor
          · linarith [hl.1]
          · exact hl.2.trans hw
        · exact ⟨neg_nonpos.mpr hc,hc⟩
      exact ⟨fun i j => (hbd i j).1, fun i j => (hbd i j).2⟩
    exact le_trans (hx hy') ((cost_same (cut_zero n y)).trans (cost_same hy)).le
  · exact le_trans (hx h0) ((cost_same (x := 0) (fun _ => rfl)).le.trans (le_of_not_ge h))

def tweak (x : Times) (i j : ℤ) (t : ℝ) : Times :=
  fun r s => x r s + if (r,s) = (i,j) then t else 0

lemma tweak_a (x : Times) (i j r s : ℤ) (t : ℝ) :
    a n (tweak x i j t) r s =
      a n x r s + (if (r,s) = (i,j+1) then (exp t-1) * a n x i (j+1) else 0) +
        if (r,s) = (i,j) then (exp (-t)-1) * a n x i j else 0 := by
  by_cases h : (r,s) = (i,j+1)
  · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    simp only [a, tweak, Prod.mk.injEq, true_and, if_true, add_sub_cancel_right,
      show j+1 ≠ j by omega, if_false, add_zero]
    split
    · rw [add_sub_right_comm, Real.exp_add]
      ring
    · ring
  by_cases g : (r,s) = (i,j)
  · rcases Prod.mk.inj g with ⟨rfl,rfl⟩
    simp only [a, tweak, h, if_false, if_true, add_zero,
      show (r,s-1) ≠ (r,s) by simp]
    split
    · rw [← sub_sub, sub_eq_add_neg _ t, Real.exp_add]
      ring
    · ring
  have hg : (r,s-1) ≠ (i,j) := by simp only [Ne, Prod.mk.injEq] at *; omega
  simp [a,tweak,g,h,hg]

lemma tweak_b (x : Times) (i j r s : ℤ) (t : ℝ) :
    b n (tweak x i j t) r s =
      b n x r s + (if (r,s) = (i,j) then (exp t-1) * b n x i j else 0) +
        if (r,s) = (i-1,j) then (exp (-t)-1) * b n x (i-1) j else 0 := by
  by_cases h : (r,s) = (i,j)
  · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
    simp only [b, tweak, if_true, if_false, add_zero,
      show (r,s) ≠ (r-1,s) by simp; omega, show (r+1,s) ≠ (r,s) by simp]
    split
    · rw [add_sub_right_comm, Real.exp_add]
      ring
    · ring
  by_cases g : (r,s) = (i-1,j)
  · rcases Prod.mk.inj g with ⟨rfl,rfl⟩
    simp only [b, tweak, h, if_false, if_true, add_zero, sub_add_cancel]
    split
    · rw [← sub_sub, sub_eq_add_neg _ t, Real.exp_add]
      ring
    · ring
  have hg : (r+1,s) ≠ (i,j) := by simp only [Ne, Prod.mk.injEq] at *; omega
  simp [b,tweak,g,h,hg]

lemma cost_tweak {i j : ℤ} (h : In n i j) (x : Times) (t : ℝ) :
    cost n (tweak x i j t) = cost n x +
      (exp t-1) * (a n x i (j+1) + b n x i j) +
      (exp (-t)-1) * (a n x i j + b n x (i-1) j) := by
  unfold In at h
  have h1 : (i,j+1) ∈ cells n := by simp only [cells, mem_product,mem_Icc]; omega
  have h2 : (i,j) ∈ cells n := by simp only [cells, mem_product,mem_Icc]; omega
  have h3 : (i-1,j) ∈ cells n := by simp only [cells, mem_product,mem_Icc]; omega
  simp only [cost, tweak_a, tweak_b, sum_add_distrib, Prod.mk.eta, sum_ite_eq',
    h1, h2, h3, if_true]
  ring

lemma optimum (u v : ℝ) (hu : 0 < u) (hv : 0 < v)
    (h : ∀ t : ℝ, 0 ≤ (exp t - 1) * u + (exp (-t) - 1) * v) : u = v := by
  have hpos : 0 < u+v := by positivity
  have he := h (log ((u+v)/(2*u)))
  rw [Real.exp_neg, Real.exp_log (by positivity), inv_div] at he
  field_simp at he
  nlinarith [sq_nonneg (u-v)]

lemma has_balanced (n : ℕ) : ∃ x : Times, Balanced n x := by
  obtain ⟨x,hz,hx⟩ := minimize n
  refine ⟨x,hz,?_⟩
  intro i j h
  have hint : i < j := h.2.1
  apply optimum
  · exact add_pos_of_nonneg_of_pos (a_nonneg ..) (by rw [b, if_pos h]; exact exp_pos _)
  · exact add_pos_of_pos_of_nonneg (by rw [a, if_pos h]; exact exp_pos _) (b_nonneg ..)
  intro t
  have hm := hx (tweak x i j t) (fun l => by simp only [tweak, hz, Prod.mk.injEq,
    show ¬ (l=i ∧ l=j) by omega, if_false, add_zero])
  rw [cost_tweak h, add_assoc] at hm
  exact le_of_add_le_add_left (by simpa using hm : cost n x + 0 ≤ _)

lemma shift_mono {x : Times} (hb : Balanced n x) {r s : ℤ}
    (hr : 0 ≤ r) (hs : s+1 < n) (hrs : r ≤ s) : x r s ≤ x (r+1) (s+1) := by
  let S := (cells n).filter (fun c => 0 ≤ c.1 ∧ c.1 ≤ c.2 ∧ c.2 + 1 < (n:ℤ))
  have mem (i j : ℤ) : (i,j) ∈ S ↔ 0 ≤ i ∧ i ≤ j ∧ j+1 < n := by
    simp only [S, mem_filter, cells, mem_product, mem_Icc]
    omega
  let f : ℤ × ℤ → ℝ := fun p => x p.1 p.2 - x (p.1+1) (p.2+1)
  have h0 := (mem r s).mpr ⟨hr,hrs,hs⟩
  obtain ⟨p,hp,hmax⟩ := exists_max_image S f ⟨_,h0⟩
  let F := S.filter (fun c => f c = f p)
  have hpF : p ∈ F := mem_filter.mpr ⟨hp,rfl⟩
  obtain ⟨⟨i,j⟩,hij,hmin⟩ := exists_min_image F (fun c => c.2-c.1) ⟨p,hpF⟩
  obtain ⟨hm,hval⟩ := mem_filter.mp hij
  obtain ⟨hi,hij,hj⟩ := (mem i j).mp hm
  by_contra! h
  have hpos : 0 < f (i,j) := hval.symm ▸ lt_of_lt_of_le (sub_pos.mpr h) (hmax _ h0)
  have ha : i < j := by
    rcases hij.eq_or_lt with rfl|he
    · simp [f, hb.1] at hpos
    exact he
  have h1 : In n i j := by unfold In; omega
  have h2 : In n (i+1) (j+1) := by unfold In; omega
  have hb1 := hb.2 i j h1
  have hb2 := hb.2 (i+1) (j+1) h2
  have hleft : a n x i j < a n x (i+1) (j+1) := by
    rw [a, a, if_pos h1, if_pos h2, Real.exp_lt_exp, add_sub_cancel_right]
    have hz := (mem i (j-1)).mpr (by omega)
    have hs : f (i,j-1) < f p := by
      refine lt_of_le_of_ne (hmax _ hz) ?_
      intro he
      have hle := hmin (i,j-1) (mem_filter.mpr ⟨hz,he⟩)
      dsimp only at hle
      omega
    rw [← hval] at hs
    simp only [f,sub_add_cancel] at hs
    linarith
  have hdown : b n x (i+1) (j+1) ≤ b n x i j := by
    rw [b, b, if_pos h2, if_pos h1, Real.exp_le_exp]
    have he := hmax (i+1,j) ((mem ..).mpr (by omega))
    rw [← hval] at he
    simp only [f] at he
    linarith
  have hright : a n x (i+1) (j+1+1) ≤ a n x i (j+1) := by
    by_cases hg : In n (i+1) (j+1+1)
    · rw [a, a, if_pos hg, if_pos (show In n i (j+1) by unfold In; omega), Real.exp_le_exp,
        add_sub_cancel_right, add_sub_cancel_right]
      have he := hmax (i,j+1) ((mem ..).mpr (by unfold In at hg; omega))
      rw [← hval] at he
      simp only [f] at he
      linarith
    · rw [a, if_neg hg]
      exact a_nonneg ..
  have hup : b n x (i-1) j ≤ b n x (i+1-1) (j+1) := by
    by_cases hg : In n (i-1) j
    · rw [b, b, if_pos hg, if_pos (show In n (i+1-1) (j+1) by unfold In; omega),
        Real.exp_le_exp, sub_add_cancel, add_sub_cancel_right]
      have he := hmax (i-1,j) ((mem ..).mpr (by unfold In at hg; omega))
      rw [← hval] at he
      simp only [f, sub_add_cancel] at he
      linarith
    · rw [b, if_neg hg]
      exact b_nonneg ..
  linarith

/-- The rectangular factors are padded by zeros, with the identity harmless
on the unused rows of the first factor. -/
def lower (n : ℕ) (x : Times) (h : ℕ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  (if In n i (i+h+1) then f i else 0) + b n x (i-1) (i+h) * f (i-1)

def upper (n : ℕ) (x : Times) (h : ℕ) (f : ℤ → ℝ) (i : ℤ) : ℝ :=
  if In n i (i+h+1) then a n x i (i+h+1) * f i - f (i+1) else 0

lemma lower_upper (n : ℕ) (x : Times) (h : ℕ) (f : ℤ → ℝ) (i : ℤ) :
    lower n x h (upper n x h f) i =
    (a n x i (i+h+1) - b n x (i-1) (i+h)) * f i +
    a n x (i-1) (i+h) * b n x (i-1) (i+h) * f (i-1) -
    if In n i (i+h+1) then f (i+1) else 0 := by
  unfold lower upper
  rw [show i-1+h+1=i+h by omega, sub_add_cancel]
  by_cases ha : In n i (i+h+1) <;> by_cases hb : In n (i-1) (i+h) <;>
    simp only [a,b,ha,hb,if_true,if_false] <;> ring

lemma cross {x : Times} {i j : ℤ} (h : In n i j) :
    a n x i j * b n x (i-1) (j-1) = a n x (i-1) j * b n x (i-1) j := by
  by_cases hi : 0 < i
  · unfold In at h
    simp only [a,b,if_pos (show In n i j from h),
      if_pos (show In n (i-1) j by unfold In; omega),
      if_pos (show In n (i-1) (j-1) by unfold In; omega), sub_add_cancel, ← Real.exp_add]
    congr 1
    ring
  · simp only [b, In, show ¬ 0 ≤ i - 1 by omega, false_and, if_false, mul_zero]

lemma swap {x : Times} (hb : Balanced n x) (h : ℕ) :
    upper n x h ∘ lower n x h = lower n x (h+1) ∘ upper n x (h+1) := by
  funext f i
  simp only [Function.comp_apply, lower_upper, Nat.cast_add, Nat.cast_one, ← add_assoc]
  by_cases he : In n i (i+h+1)
  · rw [upper, if_pos he, lower, lower, show i+1+h=i+h+1 by omega, add_sub_cancel_right]
    have hc := cross (x := x) he
    rw [add_sub_cancel_right] at hc
    rw [← hc, show a n x i (i+h+1+1) - b n x (i-1) (i+h+1) =
      a n x i (i+h+1) - b n x i (i+h+1) by linarith [hb.2 _ _ he]]
    simp only [if_pos he, show In n (i+1) (i+h+1+1) ↔ In n i (i+h+1+1) by unfold In at he ⊢; omega]
    ring
  · unfold In at he
    simp [a,b,upper, show ¬ In n i (i+h+1) by unfold In; omega,
      show ¬ In n i (i+h+1+1) by unfold In; omega,
      show ¬ In n (i-1) (i+h+1) by unfold In; omega]

lemma unroll (f g : (ℤ → ℝ) → ℤ → ℝ) (r : ℕ) (y : ℤ → ℝ) :
    ((f ∘ g)^[r+1]) y = f (((g ∘ f)^[r]) (g y)) := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    rfl

lemma power_zero {x : Times} (hb : Balanced n x) (r h : ℕ) (hn : n = h + r + 1)
    (y : ℤ → ℝ) : ((lower n x h ∘ upper n x h)^[r+1]) y = 0 := by
  induction r generalizing h y with
  | zero =>
    funext i
    have hug (j : ℤ) : upper n x h y j = 0 := by
      unfold upper
      exact if_neg (by unfold In; omega)
    rw [Function.iterate_one, Function.comp_apply, lower, hug, hug]
    simp
  | succ r ih =>
    rw [unroll, swap hb, ih (h+1) (by omega)]
    funext i
    simp [lower]

def diag (n : ℕ) (x : Times) (i : ℤ) : ℝ :=
  a n x i (i+1) - b n x (i-1) i

lemma diag_step {x : Times} (hb : Balanced n x) {i : ℤ} (hi : 0 ≤ i) (hn : i+1 < n) :
    diag n x (i+1) ≤ diag n x i := by
  unfold diag
  rw [add_sub_cancel_right]
  apply sub_le_sub
  · by_cases hh : i+2 < n
    · rw [a, a, if_pos (by unfold In; omega), if_pos (by unfold In; omega),
        add_sub_cancel_right, add_sub_cancel_right, hb.1, hb.1, Real.exp_le_exp]
      exact sub_le_sub_left (shift_mono hb hi (by omega) (by omega)) _
    · rw [a, if_neg (by unfold In; omega)]
      exact a_nonneg ..
  · by_cases hh : 0 < i
    · rw [b, b, if_pos (by unfold In; omega), if_pos (by unfold In; omega),
        sub_add_cancel, hb.1, hb.1, Real.exp_le_exp]
      have he := shift_mono hb (r := i-1) (s := i) (by omega) hn (by omega)
      rw [sub_add_cancel] at he
      exact sub_le_sub_right he _
    · rw [b, if_neg (by unfold In; omega)]
      exact b_nonneg ..

lemma diag_anti {x : Times} (hb : Balanced n x) {i j : ℕ}
    (hj : j < n) (h : i ≤ j) : diag n x j ≤ diag n x i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact le_trans (diag_step (i := j) hb (by omega) (by omega)) (ih (by omega))

def read (n : ℕ) (f : ℤ → ℝ) : Fin n → ℝ := fun i => f i.val

lemma skew_at (f : ℤ → ℝ) (i : Fin n) :
    (skew n).mulVec (read n f) i =
      (if In n (i.val:ℤ) (i.val+1) then f (i.val+1) else 0) -
      (if In n (i.val-1) (i.val:ℤ) then f (i.val-1) else 0) := by
  rw [Matrix.mulVec, dotProduct]
  have hs (j : Fin n) : skew n i j * read n f j =
      (if i.val+1=j.val then f (i.val+1) else 0) -
      (if j.val+1=i.val then f (i.val-1) else 0) := by
    simp only [skew, Matrix.of_apply,read]
    split
    · rw [if_neg (by omega), one_mul, sub_zero, show (i.val:ℤ)+1=j.val by omega]
    split
    · rw [neg_one_mul,zero_sub,show (i.val:ℤ)-1=j.val by omega]
    simp
  simp_rw [hs]
  rw [Finset.sum_sub_distrib]
  congr 1
  · split
    · rename_i he
      unfold In at he
      let j : Fin n := ⟨i.val+1,by omega⟩
      simp_rw [show ∀ z : Fin n, i.val+1=z.val ↔ j=z from fun z => ⟨fun hz => Fin.ext hz,fun hz => congrArg Fin.val hz⟩]
      simp
    · rename_i he
      unfold In at he
      exact sum_eq_zero fun j _ => if_neg (by omega)
  · split
    · rename_i he
      unfold In at he
      let j : Fin n := ⟨i.val-1,by omega⟩
      have heq (z : Fin n) : z.val+1=i.val ↔ j=z := by
        rw [Fin.ext_iff]
        dsimp [j]
        omega
      simp_rw [heq]
      simp
    · rename_i he
      unfold In at he
      exact sum_eq_zero fun j _ => if_neg (by omega)

def block (n : ℕ) (x : Times) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => -diag n x i.val) + skew n

lemma block_apply {x : Times} (hb : Balanced n x) (f : ℤ → ℝ) :
    (block n x).mulVec (read n f) = -read n (lower n x 0 (upper n x 0 f)) := by
  funext i
  rw [block, Matrix.add_mulVec, Pi.add_apply, Matrix.mulVec_diagonal, skew_at,
    Pi.neg_apply, read, read, lower_upper, diag]
  simp only [Nat.cast_zero,add_zero]
  have he (j : ℤ) : a n x (j-1) j * b n x (j-1) j =
      if In n (j-1) j then 1 else 0 := by
    by_cases h : In n (j-1) j
    · rw [a,b,if_pos h, if_pos h, if_pos h, sub_add_cancel, hb.1, hb.1, ← Real.exp_add]
      simp
    simp [a,b,h]
  rw [he, ite_mul, one_mul, zero_mul]
  ring

lemma iterate_block {x : Times} (hb : Balanced n x) (r : ℕ) (f : ℤ → ℝ) :
    ((-block n x)^r).mulVec (read n f) = read n (((lower n x 0 ∘ upper n x 0)^[r]) f) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.neg_mulVec, block_apply hb,
      neg_neg, Function.iterate_succ_apply']
    rfl

lemma nilpotent {x : Times} (hb : Balanced n x) : (block n x)^n = 0 := by
  cases n with
  | zero => exact Subsingleton.elim _ _
  | succ r =>
    have he : (-block (r+1) x)^(r+1) = 0 := by
      apply Matrix.mulVec_injective
      funext g
      let f : ℤ → ℝ := fun i => if h : i.toNat < r+1 then g ⟨_,h⟩ else 0
      have hr : read (r+1) f = g := by
        funext i
        simp only [read, f, Int.toNat_natCast, dif_pos i.isLt]
      rw [← hr, iterate_block hb, power_zero hb r 0 (by omega)]
      rw [Matrix.zero_mulVec]
      rfl
    rw [← neg_neg (block (r+1) x), neg_pow, he, mul_zero]

end Toda

open Toda in
theorem finite_model (n : ℕ) : Nonempty (Model n) := by
  obtain ⟨x, hb⟩ := has_balanced n
  let t := diag n x 0
  refine ⟨fun i => t - diag n x i.val, t, ?_, ?_, ?_, ?_⟩
  · intro i hi
    simp [hi, t]
  · intro i j hij
    exact sub_le_sub_left (diag_anti hb j.isLt hij) _
  · intro i
    exact sub_nonneg.mpr (diag_anti hb i.isLt (Nat.zero_le i.val))
  · simp only [sub_right_comm t _ t, sub_self, zero_sub]
    exact nilpotent hb



namespace TraceBound
open Matrix Finset
variable {n : ℕ}

-- The matrix step is I−h(diag(w)+K), with b(i)=1−h w(i). The free step omits the diagonal
-- potential. We only need entrywise estimates.

private abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

private def step (b : Fin n → ℝ) (h : ℝ) : Mat n :=
  diagonal b + (-h) • skew n

private def free (n : ℕ) (h : ℝ) : Mat n := 1 + (-h) • skew n

private theorem skew_split (i j : Fin n) :
    skew n i j = (if i.val + 1 = j.val then 1 else 0) -
      (if j.val + 1 = i.val then 1 else 0) := by
  simp only [skew, Matrix.of_apply]
  split_ifs <;> norm_num
  omega

private theorem skew_abs (i j : Fin n) :
    |skew n i j| = (if i.val + 1 = j.val then 1 else 0) +
      (if j.val + 1 = i.val then 1 else 0) := by
  rw [skew_split]
  split_ifs <;> norm_num
  omega

private theorem skew_abs_row (i : Fin n) : (∑ j, |skew n i j|) ≤ 2 := by
  simp only [skew_abs, sum_add_distrib]
  have hr : (∑ j : Fin n, if i.val + 1 = j.val then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : i.val + 1 < n
    · rw [sum_eq_single (⟨i.val + 1,h⟩ : Fin n)]
      · simp
      · intro j _ hj
        exact if_neg (fun e => hj (Fin.ext e.symm))
      · simp
    · simp [show ∀ j : Fin n, i.val + 1 ≠ j.val from fun j => by omega]
  have hl : (∑ j : Fin n, if j.val + 1 = i.val then (1:ℝ) else 0) ≤ 1 := by
    by_cases h : 0 < i.val
    · rw [sum_eq_single (⟨i.val - 1,by omega⟩ : Fin n)]
      · simp [Nat.sub_add_cancel h]
      · intro j _ hj
        apply if_neg
        intro e
        apply hj
        apply Fin.ext
        dsimp only
        omega
      · simp
    · simp [show ∀ j : Fin n, j.val + 1 ≠ i.val from fun j => by omega]
  linarith

private theorem skew_mul_le {M : Mat n} {c : ℝ} (hc : 0 ≤ c)
    (hM : ∀ i j, |M i j| ≤ c) (i j : Fin n) :
    |(skew n * M) i j| ≤ 2*c := by
  rw [Matrix.mul_apply]
  apply le_trans (abs_sum_le_sum_abs _ _)
  calc
    _ ≤ ∑ a, |skew n i a| * c := by
      apply sum_le_sum
      intro a _
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hM a j) (abs_nonneg _)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (skew_abs_row i) hc

private theorem one_le (i j : Fin n) : |(1 : Mat n) i j| ≤ 1 := by
  rw [Matrix.one_apply]
  split <;> norm_num

private theorem skew_pow_le (r : ℕ) (i j : Fin n) :
    |((skew n)^r) i j| ≤ (2:ℝ)^r := by
  induction r generalizing i j with
  | zero => rw [pow_zero, pow_zero]; exact one_le i j
  | succ r ih => rw [pow_succ',pow_succ']; exact skew_mul_le (by positivity) ih _ _

private theorem step_mul_le {M : Mat n} {c h : ℝ} {b : Fin n → ℝ}
    (hb : ∀ i, |b i| ≤ 1) (hh : 0 ≤ h)
    (hc : 0 ≤ c) (hM : ∀ i j, |M i j| ≤ c) (i j : Fin n) :
    |(step b h * M) i j| ≤ (1+2*h)*c := by
  rw [step, add_mul, smul_mul_assoc, Matrix.add_apply, diagonal_mul, Matrix.smul_apply,
    smul_eq_mul]
  apply le_trans (abs_add_le _ _)
  rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg hh]
  calc
    _ ≤ 1*c + h*(2*c) := add_le_add (mul_le_mul (hb i) (hM i j) (abs_nonneg _) zero_le_one)
      (mul_le_mul_of_nonneg_left (skew_mul_le hc hM i j) hh)
    _ = _ := by ring

private theorem step_pow_le {b : Fin n → ℝ} {h : ℝ}
    (hb : ∀ i, |b i| ≤ 1) (hh : 0 ≤ h) (r : ℕ) (i j : Fin n) :
    |(step b h ^ r) i j| ≤ (1+2*h)^r := by
  induction r generalizing i j with
  | zero => rw [pow_zero, pow_zero]; exact one_le i j
  | succ r ih => rw [pow_succ',pow_succ']; exact step_mul_le hb hh (by positivity) ih _ _

private theorem free_step_pow_le {b : Fin n → ℝ} {h : ℝ}
    (hb : ∀ i, |b i| ≤ 1) (hh : 0 ≤ h) (m r : ℕ) (i j : Fin n) :
    |(free n h ^ m * step b h ^ r) i j| ≤ (1+2*h)^(m+r) := by
  induction m generalizing i j with
  | zero =>
    rw [pow_zero, one_mul, zero_add]
    exact step_pow_le hb hh _ _ _
  | succ m ih =>
    have e : free n h = step (fun _ => 1 : Fin n → ℝ) h := by simp [free,step]
    rw [pow_succ',mul_assoc, Nat.succ_add, pow_succ']
    rw [show free n h * (free n h ^ m * step b h ^ r) =
      step (fun _ => 1 : Fin n → ℝ) h * (free n h ^ m * step b h ^ r) by rw [← e]]
    exact step_mul_le (by simp) hh (by positivity) ih _ _

-- A power bᵐ is still decreasing and bounded between zero and one. Summing its differences
-- along nearest-neighbor edges gives at most two. This keeps the trace error independent of
-- the dimension.

private theorem edges (b : Fin n → ℝ) (ha : Antitone b)
    (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    (∑ i : Fin n, ∑ j : Fin n, (if i.val + 1 = j.val then (1:ℝ) else 0) * |b j - b i|) ≤ 1 := by
  cases n with
  | zero => simp
  | succ n =>
    have el (j : Fin (n+1)) : (Fin.last n).val + 1 ≠ j.val := by simp; omega
    rw [Fin.sum_univ_castSucc]
    have e0 : (∑ j : Fin (n+1), (if (Fin.last n).val+1 = j.val then (1:ℝ) else 0) *
        |b j - b (Fin.last n)|) = 0 := by
          exact Finset.sum_eq_zero fun j _ => by rw [if_neg (el j),zero_mul]
    rw [e0, add_zero]
    have e1 (i : Fin n) : (∑ j : Fin (n+1),
        (if i.castSucc.val + 1 = j.val then (1:ℝ) else 0) * |b j - b i.castSucc|) =
        b i.castSucc - b i.succ := by
      rw [sum_eq_single i.succ]
      · have e : i.castSucc ≤ i.succ := by simp [Fin.le_def]
        rw [if_pos (show i.castSucc.val + 1 = i.succ.val from rfl), one_mul, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.mpr (ha e))]
      · intro j _ hj
        rw [if_neg (fun e => hj (Fin.ext e.symm)), zero_mul]
      · simp
    simp_rw [e1]
    rw [sum_sub_distrib]
    have e := (Fin.sum_univ_castSucc b).symm.trans (Fin.sum_univ_succ b)
    linarith [h0 (Fin.last n), h1 0]

private theorem variation (b : Fin n → ℝ) (ha : Antitone b)
    (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1) :
    (∑ i, ∑ j, |skew n i j| * |b j - b i|) ≤ 2 := by
  simp only [skew_abs, add_mul, sum_add_distrib]
  apply le_trans _ (show (1:ℝ)+1 ≤ 2 by norm_num)
  refine add_le_add (edges b ha h0 h1) ?_
  rw [sum_comm]
  simpa only [abs_sub_comm] using edges b ha h0 h1


private def defect (b : Fin n → ℝ) (h : ℝ) (m : ℕ) : Mat n :=
  step b h * diagonal (b^m) - diagonal (b^(m+1)) * free n h

private theorem defect_apply (b : Fin n → ℝ) (h : ℝ) (m : ℕ) (i j : Fin n) :
    defect b h m i j = (-h) * skew n i j * (b j ^ m - b i ^ (m+1)) := by
  have e : diagonal b * diagonal (b^m) = diagonal (b^(m+1)) := by
    rw [diagonal_mul_diagonal, pow_succ']
    rfl
  rw [defect,step,free,add_mul,e,mul_add,mul_one,add_sub_add_left_eq_sub,
    Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, Matrix.smul_apply,
    Matrix.mul_diagonal, Matrix.diagonal_mul, Pi.pow_apply, Pi.pow_apply, smul_eq_mul,
    smul_eq_mul]
  ring

private theorem defect_sum {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (ha : Antitone b) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1)
    (hs : ∑ i, (1-b i) ≤ 1) (m : ℕ) :
    (∑ i, ∑ j, |defect b h m i j|) ≤ h*4 := by
  have hp (i : Fin n) : 0 ≤ b i ^ m := pow_nonneg (h0 i) _
  have hu (i : Fin n) : b i ^ m ≤ 1 := pow_le_one₀ (h0 i) (h1 i)
  have hv := variation (fun i => b i ^ m) (fun i _ hi => pow_le_pow_left₀ (h0 _) (ha hi) m) hp hu
  have hrow : (∑ i, ∑ j, |skew n i j| * (1-b i)) ≤ 2 := by
    calc
      _ ≤ ∑ i, 2 * (1-b i) := by
        apply sum_le_sum
        intro i _
        rw [← sum_mul]
        exact mul_le_mul_of_nonneg_right (skew_abs_row i) (sub_nonneg.mpr (h1 i))
      _ ≤ _ := by rw [← mul_sum]; linarith
  have hloc (i j : Fin n) :
      |b j ^ m - b i ^ (m+1)| ≤ |b j ^ m - b i ^ m| + (1-b i) := by
    apply (abs_sub_le _ (b i ^ m) _).trans
    apply add_le_add le_rfl
    rw [pow_succ]
    rw [show b i ^ m - b i ^ m * b i = b i ^ m * (1-b i) by ring,
      abs_of_nonneg (mul_nonneg (hp i) (sub_nonneg.mpr (h1 i)))]
    exact mul_le_of_le_one_left (sub_nonneg.mpr (h1 i)) (hu i)
  calc
    _ ≤ ∑ i, ∑ j, h * (|skew n i j| * |b j ^ m - b i ^ m| + |skew n i j| * (1-b i)) := by
      apply sum_le_sum
      intro i _
      apply sum_le_sum
      intro j _
      rw [defect_apply, abs_mul, abs_mul, abs_neg, abs_of_nonneg hh, mul_assoc, ← mul_add]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hloc i j) (abs_nonneg _)) hh
    _ ≤ _ := by
      simp only [← mul_sum, sum_add_distrib]
      apply mul_le_mul_of_nonneg_left _ hh
      linarith

-- Interpolate between stepᴺ and diag(bᴺ) freeᴺ. At each stage rotate the trace to pair the
-- defect with a matrix of bounded entries.

private theorem trace_product (X Y : Mat n) (C : ℝ) (h : ∀ i j, |Y i j| ≤ C) :
    |(X * Y).trace| ≤ (∑ i, ∑ j, |X i j|) * C := by
  change |∑ i, (X * Y) i i| ≤ _
  apply (abs_sum_le_sum_abs _ _).trans
  rw [sum_mul]
  apply sum_le_sum
  intro i _
  rw [Matrix.mul_apply, sum_mul]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro j _
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

private def mixed (b : Fin n → ℝ) (h : ℝ) (r m : ℕ) : ℝ :=
  trace (step b h ^ r * diagonal (b^m) * (free n h ^ m))

private theorem mixed_diff (b : Fin n → ℝ) (h : ℝ) (r m : ℕ) :
    mixed b h (r+1) m - mixed b h r (m+1) =
      trace (defect b h m * (free n h ^ m * step b h ^ r)) := by
  have e : step b h ^ (r+1) * diagonal (b^m) * free n h ^ m -
      step b h ^ r * diagonal (b^(m+1)) * free n h ^ (m+1) =
      step b h ^ r * defect b h m * free n h ^ m := by
    rw [pow_succ, pow_succ' (free n h) m, defect, mul_sub, sub_mul]
    simp only [mul_assoc]
  rw [mixed,mixed,← Matrix.trace_sub,e,Matrix.trace_mul_cycle,Matrix.trace_mul_comm]

private theorem compare {b : Fin n → ℝ} {h : ℝ} (hh : 0 ≤ h)
    (ha : Antitone b) (h0 : ∀ i, 0 ≤ b i) (h1 : ∀ i, b i ≤ 1)
    (hs : ∑ i, (1-b i) ≤ 1) (r m : ℕ) :
    |trace (step b h ^ (r+m)) - mixed b h r m| ≤ (m:ℝ) * (h*4) * (1+2*h)^(r+m) := by
  have habs (i : Fin n) : |b i| ≤ 1 := by rw [abs_of_nonneg (h0 _)]; exact h1 i
  induction m generalizing r with
  | zero => simp [mixed]
  | succ m ih =>
    apply (abs_sub_le _ (mixed b h (r+1) m) _).trans
    have e := ih (r+1)
    rw [show r+1+m = r+(m+1) by omega] at e
    rw [mixed_diff]
    have ey : ∀ i j, |(free n h ^ m * step b h ^ r) i j| ≤ (1+2*h)^(r+(m+1)) := by
      intro i j
      exact (free_step_pow_le habs hh m r i j).trans
        (pow_le_pow_right₀ (by linarith) (by omega))
    have ed := (trace_product (defect b h m) _ _ ey).trans
      (mul_le_mul_of_nonneg_right (defect_sum hh ha h0 h1 hs m) (by positivity))
    apply (add_le_add e ed).trans
    push_cast
    exact le_of_eq (by ring)

-- Nilpotence makes the trace of the full step nonnegative. Expand the free step by the same
-- binomial identity.

private theorem binomial (A : Mat n) (t : ℝ) (N : ℕ) :
    (A + t • (1 : Mat n))^N =
      ∑ k ∈ range (N+1), ((N.choose k : ℝ) * t^(N-k)) • (A^k) := by
  rw [((Commute.one_right A).smul_right t).add_pow]
  apply sum_congr rfl
  intro k _
  rw [smul_pow, one_pow, Matrix.mul_smul, mul_one, ← nsmul_eq_mul',
    ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]

private theorem trace_nil (A : Mat n) (hn : IsNilpotent A) (t : ℝ) (N : ℕ) :
    trace ((A + t • (1 : Mat n))^N) = (n:ℝ) * t^N := by
  rw [binomial, trace_sum, sum_eq_single 0]
  · simp [trace_smul,trace_one,mul_comm]
  · intro k _ hk
    rw [trace_smul, (Matrix.isNilpotent_trace_of_isNilpotent (hn.pow_of_pos hk)).eq_zero,
      smul_zero]
  · simp

private theorem trace_nonneg (M : Model n) (h : ℝ) (ha : h*M.a ≤ 1) (N : ℕ) :
    0 ≤ trace (step (fun i => 1-h*M.w i) h ^ N) := by
  let A := diagonal (fun i => M.w i - M.a) + skew n
  have hn : IsNilpotent A := ⟨n,M.nil⟩
  have e : step (fun i => 1-h*M.w i) h =
      (-h) • A + (1-h*M.a) • (1 : Mat n) := by
    ext i j
    simp only [step,A,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,diagonal_apply,one_apply]
    split_ifs <;> ring
  rw [e,trace_nil _ (hn.smul _)]
  exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr ha) _)

private def weight (N : ℕ) (h : ℝ) (k : ℕ) := (N.choose k : ℝ)*h^k

private theorem free_power (h : ℝ) (N : ℕ) (i : Fin n) :
    (free n h ^ N) i i =
      ∑ k ∈ range (N+1), weight N h k * ((-1 : ℝ)^k * (skew n ^ k) i i) := by
  have e : free n h = (-h) • skew n + (1:ℝ) • (1 : Mat n) := by rw [one_smul,add_comm]; rfl
  rw [e, binomial, Matrix.sum_apply]
  apply sum_congr rfl
  intro k _
  rw [smul_pow, Matrix.smul_apply, Matrix.smul_apply, smul_eq_mul, smul_eq_mul, one_pow,
    weight, neg_pow]
  ring

-- Choose hN=3/2 with h very small. The terms after degree eight are dominated by a geometric
-- series.

private structure Mesh (N : ℕ) (h : ℝ) : Prop where
  pos : 0 ≤ h
  small : h ≤ 1/10000
  total : (N:ℝ)*h = 3/2
  enough : 9 ≤ N

variable {N : ℕ} {h : ℝ}

private theorem weight_nonneg (H : Mesh N h) (k : ℕ) : 0 ≤ weight N h k :=
  mul_nonneg (Nat.cast_nonneg _) (pow_nonneg H.pos _)

private theorem weight_rec (N k : ℕ) (h : ℝ) :
    weight N h (k+1) * ((k:ℝ)+1) = weight N h k * ((↑(N-k) : ℝ)*h) := by
  have hrec := congrArg (Nat.cast : ℕ → ℝ) (Nat.choose_succ_right_eq N k)
  push_cast at hrec
  unfold weight
  rw [pow_succ]
  calc
    _ = ((N.choose (k+1) : ℝ) * (k+1)) * (h^k*h) := by ring
    _ = _ := by rw [hrec]; ring

private theorem weight_upper (H : Mesh N h) (k : ℕ) :
    weight N h k ≤ (3/2 : ℝ)^k / (k.factorial:ℝ) := by
  induction k with
  | zero => norm_num [weight]
  | succ k ih =>
    have hx : (↑(N-k):ℝ)*h ≤ 3/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N k)) H.pos).trans_eq H.total
    have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
    rw [weight_rec]
    calc
      _ ≤ ((3/2 : ℝ)^k / (k.factorial:ℝ)) * (3/2) :=
        mul_le_mul ih hx (mul_nonneg (Nat.cast_nonneg _) H.pos) (by positivity)
      _ = _ := by field_simp

private theorem weight_lower (H : Mesh N h) (k : ℕ) (hk : k ≤ 9) :
    (1499/1000 : ℝ)^k / (k.factorial:ℝ) ≤ weight N h k := by
  induction k with
  | zero => norm_num [weight]
  | succ k ih =>
    have hx : 1499/1000 ≤ (↑(N-k):ℝ)*h := by
      have hk' : k ≤ N := (Nat.le_of_succ_le hk).trans H.enough
      have h9 : (k:ℝ) ≤ 9 := by exact_mod_cast Nat.le_of_succ_le hk
      rw [Nat.cast_sub hk', sub_mul, H.total]
      linarith [mul_le_mul_of_nonneg_right h9 H.pos, H.small]
    have hf : (k.factorial:ℝ) ≠ 0 := by positivity
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
    apply le_of_mul_le_mul_right _ (show 0 < (k:ℝ)+1 by positivity)
    rw [weight_rec]
    calc
      _ = ((1499/1000 : ℝ)^k / (k.factorial:ℝ)) * (1499/1000) := by field_simp
      _ ≤ _ := mul_le_mul (ih (by omega)) hx (by positivity) (weight_nonneg H k)

private theorem tail_term (H : Mesh N h) (k : ℕ) :
    weight N h (9+k) * (2:ℝ)^(9+k) ≤ (11/200) * (1/2)^k := by
  induction k with
  | zero =>
    apply (mul_le_mul_of_nonneg_right (weight_upper H _) (by positivity)).trans
    norm_num [Nat.factorial]
  | succ k ih =>
    have hx : (↑(N-(9+k)):ℝ)*h ≤ 3/2 :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.sub_le N (9+k))) H.pos).trans_eq H.total
    have hr : weight N h (9+k+1) ≤ weight N h (9+k) / 4 := by
      apply le_of_mul_le_mul_right _ (show 0 < ((9+k:ℕ):ℝ)+1 by positivity)
      rw [weight_rec]
      apply (mul_le_mul_of_nonneg_left hx (weight_nonneg H _)).trans
      have h9 : (6:ℝ) ≤ ((9+k:ℕ):ℝ)+1 := by push_cast; linarith
      linarith [mul_le_mul_of_nonneg_left h9 (weight_nonneg H (9+k))]
    rw [← Nat.add_assoc, pow_succ, pow_succ]
    linarith [mul_le_mul_of_nonneg_right hr (show 0 ≤ (2:ℝ)^(9+k) by positivity)]


private def term (N : ℕ) (h : ℝ) (i : Fin n) (k : ℕ) : ℝ :=
  weight N h k * ((-1 : ℝ)^k * (skew n ^ k) i i)

private theorem remainder (H : Mesh N h) (i : Fin n) (r : ℕ) :
    (∑ k ∈ range r, term N h i (9+k)) ≤ 11/100 := by
  calc
    _ ≤ ∑ k ∈ range r, (11/200 : ℝ) * (1/2)^k := by
      apply sum_le_sum
      intro k _
      apply le_trans _ (tail_term H k)
      apply (le_abs_self _).trans
      rw [term, abs_mul, abs_of_nonneg (weight_nonneg H _), abs_mul, abs_pow, abs_neg,
        abs_one, one_pow, one_mul]
      exact mul_le_mul_of_nonneg_left (skew_pow_le _ i i) (weight_nonneg H _)
    _ ≤ _ := by
      rw [← mul_sum, geom_sum_eq (by norm_num : (1:ℝ)/2 ≠ 1)]
      rw [show (1:ℝ) / 2 - 1 = -(1/2) by norm_num, div_neg, div_div_eq_mul_div]
      linarith [show (0:ℝ) ≤ (1/2:ℝ)^r by positivity]

private theorem truncate (H : Mesh N h) (i : Fin n) :
    (free n h ^ N) i i ≤ (∑ k ∈ range 9, term N h i k) + 11/100 := by
  rw [free_power]
  change (∑ k ∈ range (N+1), term N h i k) ≤ _
  rw [show N+1 = 9+(N+1-9) from (Nat.add_sub_of_le (H.enough.trans (Nat.le_succ _))).symm,
    sum_range_add]
  exact add_le_add le_rfl (remainder H i _)

-- Away from endpoints the first eight powers of K have the same diagonal entries as on the
-- whole integer line. They imply a strictly negative diagonal for the free evolution.

private def walk : ℕ → ℤ → ℤ
  | 0, x => if x = 0 then 1 else 0
  | k+1, x => walk k (x+1) - walk k (x-1)

private theorem interior_step (M : Mat n) (i j : Fin n)
    (hl : 0 < i.val) (hr : i.val+1 < n) :
    (skew n * M) i j =
      M ⟨i.val+1,hr⟩ j - M ⟨i.val-1,by omega⟩ j := by
  simp only [Matrix.mul_apply, skew_split, sub_mul, sum_sub_distrib]
  congr 1
  · rw [sum_eq_single (⟨i.val+1,hr⟩ : Fin n)]
    · simp
    · intro a _ ha
      rw [if_neg (fun e => ha (Fin.ext e.symm)),zero_mul]
    · simp
  · rw [sum_eq_single (⟨i.val-1,by omega⟩ : Fin n)]
    · simp [Nat.sub_add_cancel hl]
    · intro a _ ha
      have hh : a.val + 1 ≠ i.val := by
        intro h
        apply ha
        apply Fin.ext
        dsimp only
        omega
      rw [if_neg hh,zero_mul]
    · simp

private theorem walk_power (k : ℕ) (i j : Fin n)
    (hl : k ≤ i.val) (hr : i.val+k < n) :
    (skew n ^ k) i j = (walk k ((i.val:ℤ) - j.val) : ℝ) := by
  induction k generalizing i with
  | zero =>
    rw [pow_zero, Matrix.one_apply, walk]
    by_cases e : i = j
    · simp [e]
    · have h : (i.val:ℤ)-j.val ≠ 0 := by
        intro he
        exact e (Fin.ext (by omega))
      simp [e,h]
  | succ k ih =>
    rw [pow_succ', interior_step _ _ _ (by omega) (by omega),
      ih _ (by dsimp only; omega) (by dsimp only; omega),
      ih _ (by dsimp only; omega) (by dsimp only; omega), walk]
    dsimp only
    rw [show (((i.val+1:ℕ):ℤ)-j.val) = (i.val:ℤ)-j.val+1 by omega,
      show (((i.val-1:ℕ):ℤ)-j.val) = (i.val:ℤ)-j.val-1 by omega, Int.cast_sub]

private theorem walk_values :
    walk 0 0 = 1 ∧ walk 1 0 = 0 ∧ walk 2 0 = -2 ∧ walk 3 0 = 0 ∧
    walk 4 0 = 6 ∧ walk 5 0 = 0 ∧ walk 6 0 = -20 ∧ walk 7 0 = 0 ∧
    walk 8 0 = 70 := by decide


private theorem first_terms (H : Mesh N h) (i : Fin n) (hl : 8 ≤ i.val) (hr : i.val+8 < n) :
    (∑ k ∈ range 9, term N h i k) ≤ -1/4 := by
  have e (k : ℕ) (hk : k ≤ 8) : term N h i k =
      weight N h k * ((-1 : ℝ)^k * (walk k 0 : ℝ)) := by
    rw [term, walk_power k _ _ (by omega) (by omega), sub_self]
  obtain ⟨v0,v1,v2,v3,v4,v5,v6,v7,v8⟩ := walk_values
  have h2 := weight_lower H 2 (by norm_num)
  have h4 := weight_upper H 4
  have h6 := weight_lower H 6 (by norm_num)
  have h8 := weight_upper H 8
  have h0 := weight_upper H 0
  rw [show 9 = 8+1 by rfl]
  norm_num [Finset.sum_range_succ, e 0 (by decide), e 1 (by decide), e 2 (by decide),
    e 3 (by decide), e 4 (by decide), e 5 (by decide), e 6 (by decide), e 7 (by decide),
    e 8 (by decide), v0,v1,v2,v3,v4,v5,v6,v7,v8]
  norm_num [Nat.factorial] at h2 h4 h6 h8 h0
  linarith

private theorem free_negative (H : Mesh N h) (i : Fin n) (hl : 8 ≤ i.val) (hr : i.val+8 < n) :
    (free n h ^ N) i i ≤ -1/8 := by
  linarith [truncate H i, first_terms H i hl hr]

-- The first and last eight indices contribute a bounded error. Combining the remaining
-- negative diagonal with the two trace bounds gives a uniform estimate.

private theorem exp_factor (H : Mesh N h) : (1 + 2*h)^N ≤ Real.exp 3 := by
  have ht : (N:ℝ)*(2*h) = 3 := by linarith [H.total]
  rw [← ht, Real.exp_nat_mul, add_comm]
  exact pow_le_pow_left₀ (by linarith [H.pos]) (Real.add_one_le_exp _) _

private theorem free_bound (H : Mesh N h) (i : Fin n) :
    |(free n h ^ N) i i| ≤ Real.exp 3 := by
  have e : free n h = step (fun _ => 1 : Fin n → ℝ) h := by simp [free,step]
  rw [e]
  exact (step_pow_le (by simp) H.pos _ _ _).trans (exp_factor H)

private theorem exp_weight (H : Mesh N h) {x : ℝ} (hx : 0 ≤ x) (hsmall : h*x ≤ 1/4) :
    Real.exp (-2*x) ≤ (1-h*x)^N := by
  have e : -2*x = (N:ℝ)*(-(4/3*h*x)) := by
    linear_combination 4/3*x * H.total
  rw [e, Real.exp_nat_mul]
  apply pow_le_pow_left₀ (Real.exp_pos _).le
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
  calc
    1 ≤ (1-h*x)*(4/3*h*x + 1) := by
      nlinarith [mul_nonneg (mul_nonneg H.pos hx) (sub_nonneg.mpr hsmall)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp _) (by linarith)

private def boundary (n : ℕ) : Finset (Fin n) :=
  univ.filter fun i => i.val < 8 ∨ n ≤ i.val+8

private theorem boundary_size (n : ℕ) : (boundary n).card ≤ 16 := by
  let f := fun i : Fin n => if i.val < 8 then i.val else n-i.val+7
  rw [← Finset.card_range 16]
  apply Finset.card_le_card_of_injOn f
  · intro i hi
    have hi' := (mem_filter.mp (show i ∈ boundary n from hi)).2
    apply mem_range.mpr
    dsimp only [f]
    split <;> omega
  · intro i _ j _ e
    dsimp only [f] at e
    apply Fin.ext
    split_ifs at e <;> omega

private theorem upper_trace (M : Model n) (H : Mesh N h) (hs : ∀ i, h*M.w i ≤ 1/4) :
    (∑ i, Real.exp (-2*M.w i)) / 8 +
      mixed (fun i => 1-h*M.w i) h 0 N ≤ 16 * (1+Real.exp 3) := by
  let b := fun i => 1-h*M.w i
  have e : mixed b h 0 N = ∑ i, b i ^ N * (free n h ^ N) i i := by
    rw [mixed,pow_zero,one_mul]
    change (∑ i, (diagonal (b^N) * free n h ^ N) i i) = _
    simp only [diagonal_mul,Pi.pow_apply]
  rw [e, Finset.sum_div, ← sum_add_distrib]
  have hpos := Real.exp_pos 3
  calc
    _ ≤ ∑ i : Fin n, if i ∈ boundary n then 1+Real.exp 3 else 0 := by
      apply sum_le_sum
      intro i _
      have h0 : 0 ≤ b i ^ N := pow_nonneg (by dsimp [b]; linarith [hs i]) _
      have h1 : b i ^ N ≤ 1 := by
        apply pow_le_one₀ (by dsimp [b]; linarith [hs i])
        exact sub_le_self _ (mul_nonneg H.pos (M.nonneg _))
      split
      · have he : Real.exp (-2*M.w i) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by linarith [M.nonneg i])
        have ha := (le_abs_self _).trans (free_bound H i)
        linarith [mul_le_mul_of_nonneg_left ha h0, mul_le_mul_of_nonneg_right h1 hpos.le]
      · next hi =>
        simp only [boundary,mem_filter,mem_univ,true_and,not_or,not_lt,not_le] at hi
        have ha := free_negative H i hi.1 hi.2
        have he : Real.exp (-2*M.w i) ≤ b i ^ N := exp_weight H (M.nonneg i) (hs i)
        linarith [mul_le_mul_of_nonneg_left ha h0]
    _ ≤ _ := by
      rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast boundary_size n) (by positivity)


private theorem lower_trace (M : Model n) (H : Mesh N h) (hs : ∀ i, h*M.w i ≤ 1/4)
    (hB : h * (∑ i, M.w i) ≤ 1) (ha : h*M.a ≤ 1) :
    -(6 * Real.exp 3) ≤ mixed (fun i => 1-h*M.w i) h 0 N := by
  let b := fun i => 1-h*M.w i
  have hb : Antitone b := by
    intro i j hij
    exact sub_le_sub_left (mul_le_mul_of_nonneg_left (M.hmono hij) H.pos) _
  have h0 : ∀ i, 0 ≤ b i := by intro i; dsimp only [b]; linarith [hs i]
  have h1 : ∀ i, b i ≤ 1 := fun i => sub_le_self _ (mul_nonneg H.pos (M.nonneg _))
  have hm : (∑ i, (1-b i)) ≤ 1 := by
    simpa only [b,sub_sub_cancel,mul_sum] using hB
  have hcmp := (le_abs_self _).trans (compare H.pos hb h0 h1 hm 0 N)
  rw [zero_add, ← mul_assoc, H.total] at hcmp
  have hnil : 0 ≤ trace (step b h ^ N) := trace_nonneg M h ha N
  change -(6 * Real.exp 3) ≤ mixed b h 0 N
  linarith [exp_factor H]

private theorem scale (M : Model n) :
    ∃ (N : ℕ) (h : ℝ), Mesh N h ∧ (∀ i, h*M.w i ≤ 1/4) ∧
      h * (∑ i, M.w i) ≤ 1 ∧ h*M.a ≤ 1 := by
  let W := ∑ i, M.w i
  have hw : 0 ≤ W := Finset.sum_nonneg (fun i _ => M.nonneg i)
  have ha := abs_nonneg M.a
  obtain ⟨N,hN⟩ := exists_nat_gt (15000 + 6*(W+|M.a|))
  have hn : 15000 ≤ (N:ℝ) := by linarith
  have hn' : 0 < (N:ℝ) := by linarith
  let h : ℝ := (3/2)/N
  have hp : 0 ≤ h := by dsimp only [h]; positivity
  have he : (N:ℝ)*h = 3/2 := by dsimp only [h]; field_simp
  have hs : h*W ≤ 1/4 := by
    have hb : 6*W ≤ (N:ℝ) := by linarith
    linarith [mul_le_mul_of_nonneg_left hb hp]
  refine ⟨N,h,⟨hp,?_,he,?_⟩,?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left hn hp]
  · exact_mod_cast (show (9:ℝ) ≤ N by linarith)
  · intro i
    apply le_trans _ hs
    exact mul_le_mul_of_nonneg_left (single_le_sum (f:=M.w)
      (fun j _ => M.nonneg j) (mem_univ i)) hp
  · exact hs.trans (by norm_num)
  · have hb : 6*M.a ≤ (N:ℝ) := by linarith [le_abs_self M.a]
    linarith [mul_le_mul_of_nonneg_left hb hp]

end TraceBound

theorem heat : Heat := by
  refine ⟨8 * (16 * (1 + Real.exp 3) + 6 * Real.exp 3),?_⟩
  intro n M
  obtain ⟨N,h,H,hs,hB,ha⟩ := TraceBound.scale M
  linarith [TraceBound.lower_trace M H hs hB ha, TraceBound.upper_trace M H hs]

open Filter Topology

/-- Resolvent equation written with the inverse diagonal. It still makes sense if some
entries of the inverse diagonal vanish. -/
def DiagInverse (d : ℕ → ℝ) (X : Half →L[ℂ] Half) : Prop :=
  ∀ y x : Half, X y = x ↔
    ∀ j : ℕ, x j = (d j : ℂ) * (y j - (x (j+1) - if j = 0 then 0 else x (j-1)))

namespace Operators

private abbrev Op := Half →L[ℂ] Half

private theorem hp : 0 < (2 : ENNReal).toReal := by norm_num

private theorem contraction (a : Half → ℕ → ℂ)
    (ha : ∀ x y i, a (x + y) i = a x i + a y i)
    (hs : ∀ (c : ℂ) x i, a (c • x) i = c * a x i)
    (hn : ∀ x, ∃ b : ℝ, HasSum (fun i ↦ ‖a x i‖ ^ (2 : ENNReal).toReal) b ∧
      b ≤ ‖x‖ ^ (2 : ENNReal).toReal) :
    ∃ T : Op, ‖T‖ ≤ 1 ∧ ∀ x i, T x i = a x i := by
  have hm (x : Half) : Memℓp (a x) 2 := by
    obtain ⟨b, hb, -⟩ := hn x
    exact (memℓp_gen_iff hp).mpr hb.summable
  let L : Half →ₗ[ℂ] Half :=
    { toFun := fun x ↦ ⟨a x, hm x⟩
      map_add' := fun x y ↦ lp.ext (funext (ha x y))
      map_smul' := fun c x ↦ lp.ext (funext (hs c x)) }
  have hL (x : Half) : ‖L x‖ ≤ 1 * ‖x‖ := by
    obtain ⟨b, hb, hb'⟩ := hn x
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp]
    exact ((lp.hasSum_norm hp (L x)).unique hb).le.trans hb'
  exact ⟨L.mkContinuous 1 hL, L.mkContinuous_norm_le (by norm_num) hL, fun _ _ ↦ rfl⟩

/-- The two unilateral shifts are contractions, so the skew hopping has norm at most two. -/
private theorem skew_op :
    ∃ K : Op, ‖K‖ ≤ 2 ∧ ∀ (x : Half) (i : ℕ),
      K x i = x (i+1) - if i = 0 then 0 else x (i-1) := by
  obtain ⟨L, hL, hL'⟩ := contraction (fun x i ↦ x (i+1))
    (by intros; rfl) (by intros; rfl) (by
      intro x
      refine ⟨_, (hasSum_nat_add_iff' 1).mpr (lp.hasSum_norm hp x), ?_⟩
      apply sub_le_self
      exact Finset.sum_nonneg fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
  obtain ⟨R, hR, hR'⟩ := contraction (fun x i ↦ if i = 0 then 0 else x (i-1))
    (by intro x y i; split <;> simp) (by intro c x i; split <;> simp) (by
      intro x
      refine ⟨_, ?_, le_rfl⟩
      rw [← hasSum_nat_add_iff' 1]
      simpa [Real.zero_rpow hp.ne'] using lp.hasSum_norm hp x)
  refine ⟨L - R, (norm_sub_le _ _).trans (by linarith), ?_⟩
  intro x i
  simp [hL', hR']

private theorem coord_bound (x y : Half) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ i : ℕ, ‖y i‖ ≤ c * ‖x i‖) : ‖y‖ ≤ c * ‖x‖ := by
  calc
    ‖y‖ ≤ ‖(c : ℂ) • x‖ := by
      apply lp.norm_mono (by norm_num)
      intro i
      simpa only [lp.coeFn_smul, Pi.smul_apply, norm_smul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_nonneg hc] using h i
    _ = _ := by rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]

private theorem diagonal (d : ℕ → ℝ) (hd : ∀ i, |d i| ≤ 1 / 3) :
    ∃ D : Op, ‖D‖ ≤ 1 / 3 ∧ ∀ x i, D x i = (d i : ℂ) * x i := by
  have hv (x : Half) (i : ℕ) : ‖(d i : ℂ) * x i‖ ≤ (1 / 3 : ℝ) * ‖x i‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (hd i) (norm_nonneg _)
  have hm (x : Half) : Memℓp (fun i ↦ (d i : ℂ) * x i) 2 := by
    apply (lp.memℓp x).norm.mono
    intro i
    exact (hv x i).trans (mul_le_of_le_one_left (norm_nonneg _) (by norm_num))
  let L : Half →ₗ[ℂ] Half :=
    { toFun := fun x ↦ ⟨fun i ↦ (d i : ℂ) * x i, hm x⟩
      map_add' := fun x y ↦ lp.ext (funext fun i ↦ mul_add _ _ _)
      map_smul' := fun c x ↦ lp.ext (funext fun i ↦ mul_left_comm _ _ _) }
  have hL (x : Half) : ‖L x‖ ≤ (1 / 3 : ℝ) * ‖x‖ :=
    coord_bound x (L x) _ (by norm_num) (hv x)
  exact ⟨L.mkContinuous _ hL, L.mkContinuous_norm_le (by norm_num) hL, fun _ _ ↦ rfl⟩

private theorem diag_tendsto (f : Filter ℕ) (s : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in f, ∀ i, |s n i - d i| ≤ ε)
    (D : Op) (hD : ∀ x i, D x i = (d i : ℂ) * x i)
    (U : ℕ → Op) (hU : ∀ n x i, U n x i = (s n i : ℂ) * x i) :
    Tendsto U f (𝓝 D) := by
  refine Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  filter_upwards [hu (ε / 2) (half_pos hε)] with n hn
  rw [dist_eq_norm]
  have hc := (half_pos hε).le
  refine lt_of_le_of_lt ((U n - D).opNorm_le_bound hc ?_) (half_lt_self hε)
  intro x
  refine coord_bound _ _ _ hc fun i ↦ ?_
  rw [sub_apply, lp.coeFn_sub, Pi.sub_apply, hD, hU, ← sub_mul,
    ← Complex.ofReal_sub, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hn i) (norm_nonneg _)

private theorem finite_compact (D : Op) (n : ℕ)
    (hz : ∀ (x : Half) (i : ℕ), n ≤ i → D x i = 0) : IsCompactOperator D := by
  let V := LinearMap.range D.toLinearMap
  let L : V →ₗ[ℂ] (Fin n → ℂ) :=
    { toFun := fun x i ↦ (x.val : Half) i.val
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  have hL : Function.Injective L := by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩ h
    apply Subtype.ext
    apply lp.ext
    funext i
    by_cases hi : i < n
    · exact congrFun h ⟨i, hi⟩
    · exact (hz x i (le_of_not_gt hi)).trans (hz y i (le_of_not_gt hi)).symm
  have hV : IsCompactOperator (id : V → V) :=
    isCompactOperator_id_iff_finiteDimensional.mpr (FiniteDimensional.of_injective L hL)
  exact (hV.comp_clm D.rangeRestrict).clm_comp V.subtypeL

private theorem inv_apply (A : Op) (h : IsUnit A) (x y : Half) :
    Ring.inverse A x = y ↔ x = A y := by
  constructor
  · rintro rfl
    rw [← mul_apply_eq_comp, Ring.mul_inverse_cancel A h]
    rfl
  · rintro rfl
    rw [← mul_apply_eq_comp, Ring.inverse_mul_cancel A h]
    rfl

private theorem inv_unit (K D : Op) (hK : ‖K‖ ≤ 2) (hD : ‖D‖ ≤ 1 / 3) :
    IsUnit (1 - D * (-K)) := by
  apply isUnit_one_sub_of_norm_lt_one
  apply lt_of_le_of_lt (norm_mul_le _ _)
  rw [norm_neg]
  exact lt_of_le_of_lt (mul_le_mul hD hK (norm_nonneg _) (by norm_num)) (by norm_num)

/-- The Neumann series gives an inverse for 1 + D K since its perturbation
has norm at most 2/3. -/
private def res (K D : Op) : Op := Ring.inverse (1 - D * (-K)) * D

private theorem res_diag (K D : Op) (d : ℕ → ℝ)
    (hK : ‖K‖ ≤ 2) (hD : ‖D‖ ≤ 1 / 3)
    (hk : ∀ (x : Half) (i : ℕ), K x i = x (i+1) - if i = 0 then 0 else x (i-1))
    (hd : ∀ x i, D x i = (d i : ℂ) * x i) : DiagInverse d (res K D) := by
  intro y x
  rw [res, mul_apply_eq_comp, inv_apply _ (inv_unit K D hK hD),
    sub_apply, one_apply_eq_self, mul_apply_eq_comp, neg_apply,
    map_neg, sub_neg_eq_add, ← sub_eq_iff_eq_add, ← map_sub, eq_comm]
  constructor
  · intro h j
    simpa only [hd, hk, lp.coeFn_sub, Pi.sub_apply] using congrArg (fun u : Half ↦ u j) h
  · intro h
    exact lp.ext (funext fun j ↦ by simpa only [hd, hk, lp.coeFn_sub, Pi.sub_apply] using h j)

private theorem res_tendsto (K D : Op) (f : Filter ℕ) (U : ℕ → Op)
    (hK : ‖K‖ ≤ 2) (hD : ‖D‖ ≤ 1 / 3) (hu : Tendsto U f (𝓝 D)) :
    Tendsto (fun n ↦ res K (U n)) f (𝓝 (res K D)) := by
  have hinv : ContinuousAt Ring.inverse (1 - D * (-K)) := by
    obtain ⟨u, e⟩ := inv_unit K D hK hD
    rw [← e]
    exact NormedRing.inverse_continuousAt u
  have h : Tendsto (fun n ↦ 1 - U n * (-K)) f (𝓝 (1 - D * (-K))) :=
    tendsto_const_nhds.sub (hu.mul tendsto_const_nhds)
  exact (hinv.tendsto.comp h).mul hu

end Operators

open Operators

/-- Uniform diagonal convergence implies operator norm convergence of the resolvents.
Each truncated map factors through a finite-dimensional space. -/
theorem operator_limit (f : Filter ℕ) [f.NeBot] (s : ℕ → ℕ → ℝ) (d : ℕ → ℝ)
    (hb : ∀ n i, |s n i| ≤ 1 / 3)
    (hz : ∀ n i, n ≤ i → s n i = 0)
    (hu : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in f, ∀ i, |s n i - d i| ≤ ε) :
    ∃ (Y : ℕ → Half →L[ℂ] Half) (X : Half →L[ℂ] Half),
      (∀ n, DiagInverse (s n) (Y n)) ∧ DiagInverse d X ∧
      Filter.Tendsto Y f (nhds X) ∧ IsCompactOperator X ∧
      (∀ n, IsCompactOperator (Y n)) := by
  have hd (i : ℕ) : |d i| ≤ 1 / 3 := by
    by_contra! he
    obtain ⟨n, hn⟩ := (hu ((|d i| - 1 / 3) / 2) (by linarith)).exists
    have := abs_sub_abs_le_abs_sub (d i) (s n i)
    rw [abs_sub_comm (d i)] at this
    linarith [hb n i, hn i]
  obtain ⟨K, hK, hk⟩ := skew_op
  obtain ⟨D, hD, he⟩ := diagonal d hd
  choose U hU hu' using fun n ↦ diagonal (s n) (hb n)
  have hl := diag_tendsto f s d hu D he U hu'
  have hc (n : ℕ) : IsCompactOperator (res K (U n)) := by
    have hm : IsCompactOperator (U n) := by
      apply finite_compact _ n
      intro x i hi
      rw [hu', hz n i hi, Complex.ofReal_zero, zero_mul]
    exact hm.clm_comp (Ring.inverse (1 - U n * (-K)))
  have hy := res_tendsto K D f U hK hD hl
  exact ⟨fun n ↦ res K (U n), res K D,
    fun n ↦ res_diag K (U n) (s n) hK (hU n) hk (hu' n),
    res_diag K D d hK hD hk he, hy,
    isCompactOperator_of_tendsto hy (Eventually.of_forall hc), hc⟩

private theorem coord_res (x y u v d z : ℂ) (hd : d ≠ 0) :
    x = d * (y + (z + 3) * x - (u - v)) ↔
      (d⁻¹ - 3 - z) * x + u - v = y := by
  rw [← inv_mul_eq_iff_eq_mul₀ hd]
  constructor <;> intro h <;> linear_combination h

/-- Undo the shift by 3. The coordinate equation characterizes the inverse on the
maximal domain, with no boundedness hypothesis on the reciprocal diagonal. -/
theorem half_of_diag (d : ℕ → ℝ) (X : Half →L[ℂ] Half)
    (hd : ∀ i, 0 < d i) (hX : DiagInverse d X)
    (hi : ∀ c : ℂ, IsUnit (1 - c • X)) : HalfSol := by
  let w := fun i ↦ (d i)⁻¹ - 3
  refine ⟨w, fun z ↦ ?_⟩
  let R : Op := Ring.inverse (1 - (z + 3) • X) * X
  have hR (x y : Half) : R y = x ↔ ∀ j, acts w z x j = y j := by
    dsimp only [R]
    rw [mul_apply_eq_comp, inv_apply _ (hi (z + 3)),
      sub_apply, one_apply_eq_self, smul_apply, eq_sub_iff_add_eq, ← map_smul,
      ← map_add, hX]
    apply forall_congr'
    intro i
    have h0 : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i).ne'
    simp only [acts, w, Complex.ofReal_sub, Complex.ofReal_inv, Complex.ofReal_ofNat,
      lp.coeFn_add, lp.coeFn_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact coord_res _ _ _ _ _ _ h0
  exact ⟨R, fun y ↦ (hR _ _).mp rfl, fun x y ↦ (hR x y).mpr⟩

namespace Operators

/-- Extend a vector supported on the first n sites by zero. -/
private def front (n : ℕ) : (Fin n → ℂ) →ₗ[ℂ] (ℕ → ℂ) where
  toFun x i := if h : i < n then x ⟨i, h⟩ else 0
  map_add' x y := by
    ext i
    by_cases h : i < n <;> simp [h]
  map_smul' c x := by
    ext i
    by_cases h : i < n <;> simp [h]

private theorem front_val {n : ℕ} (x : Fin n → ℂ) (i : Fin n) :
    front n x i.val = x i := dif_pos i.isLt

private theorem front_zero {n : ℕ} (x : Fin n → ℂ) {i : ℕ} (hi : n ≤ i) :
    front n x i = 0 := dif_neg (not_lt.mpr hi)

private theorem front_mem {n : ℕ} (x : Fin n → ℂ) : Memℓp (front n x) 2 := by
  rw [memℓp_gen_iff hp]
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro i hi
  rw [front_zero _ (not_lt.mp (mt Finset.mem_range.mpr hi)), norm_zero, Real.zero_rpow hp.ne']

private def finite_chain (d : ℕ → ℝ) (n : ℕ) : Module.End ℂ (Fin n → ℂ) where
  toFun x i := (d i.val : ℂ)⁻¹ * x i + front n x (i.val + 1)
    - if i.val = 0 then 0 else front n x (i.val - 1)
  map_add' x y := by
    funext i
    simp only [map_add, Pi.add_apply]
    split <;> ring
  map_smul' c x := by
    funext i
    simp only [map_smul, Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split <;> ring

/-- A zero inverse diagonal would cut off a nonempty finite chain.
An eigenvector of this chain extends by zero to a forbidden vector. -/
private theorem block_eigen (d : ℕ → ℝ) {n : ℕ} (hn : n ≠ 0) (hd : ∀ i < n, 0 < d i)
    (hz : d n = 0) (X : Op) (hX : DiagInverse d X) :
    ∃ (c : ℂ) (y : Half), y ≠ 0 ∧ X (c • y) = y := by
  let : NeZero n := ⟨hn⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (finite_chain d n)
  obtain ⟨x, hx⟩ := hc.exists_hasEigenvector
  let y : Half := ⟨front n x, front_mem x⟩
  have hy (i : ℕ) : y i = front n x i := rfl
  refine ⟨c, y, ?_, (hX _ _).mpr ?_⟩
  · intro h
    apply hx.2
    funext i
    rw [← front_val x i, ← hy, h]
    rfl
  intro i
  rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, hy, hy, hy]
  rcases lt_trichotomy i n with h | h | h
  · have h₀ : (d i : ℂ) ≠ 0 := by exact_mod_cast (hd i h).ne'
    rw [← inv_mul_eq_iff_eq_mul₀ h₀, front_val x ⟨i, h⟩]
    have H := congrFun hx.apply_eq_smul ⟨i, h⟩
    change (d i : ℂ)⁻¹ * x ⟨i, h⟩ + front n x (i + 1) -
      (if i = 0 then 0 else front n x (i - 1)) = c * x ⟨i, h⟩ at H
    linear_combination H
  · rw [h, hz, front_zero x le_rfl, Complex.ofReal_zero, zero_mul]
  · rw [front_zero x h.le, front_zero x (i := i+1) (by omega),
      front_zero x (i := i-1) (by omega)]
    simp

end Operators

/-- Rule out a first zero of the limiting inverse diagonal. -/
theorem pos_diag (d : ℕ → ℝ) (X : Half →L[ℂ] Half)
    (hn : ∀ i, 0 ≤ d i) (h₀ : 0 < d 0) (hX : DiagInverse d X)
    (hi : ∀ c : ℂ, IsUnit (1 - c • X)) : ∀ i, 0 < d i := by
  intro i
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_contra! hn'
    have he := le_antisymm hn' (hn i)
    have hne : i ≠ 0 := by rintro rfl; exact h₀.ne' he
    obtain ⟨c, y, hy, h⟩ := block_eigen d hne ih he X hX
    apply hy
    have hg : (1 - c • X) y = 0 := by
      rw [sub_apply, one_apply_eq_self, smul_apply, ← map_smul, h, sub_self]
    have := (inv_apply _ (hi c) 0 y).mpr hg.symm
    simpa using this.symm


open Filter Set Metric Topology
open scoped ComplexConjugate

namespace Spectral

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]


/-- The spectrum of a compact operator away from zero is finite. -/
theorem away (T : E →L[ℂ] E) (hT : IsCompactOperator T) {δ : ℝ} (hδ : 0 < δ) :
    {μ : ℂ | μ ∈ spectrum ℂ T ∧ δ ≤ ‖μ‖}.Finite := by
  by_contra h
  let e := Set.Infinite.natEmbedding _ h
  let a (n : ℕ) : ℂ := (e n).val
  have ha (n : ℕ) : δ ≤ ‖a n‖ := (e n).property.2
  have nz (n : ℕ) : a n ≠ 0 := norm_pos_iff.mp (hδ.trans_le (ha n))
  have hv (n : ℕ) := ((hT.hasEigenvalue_iff_mem_spectrum (nz n)).mpr
    (e n).property.1).exists_hasEigenvector
  choose v hv using hv
  have li := Module.End.eigenvectors_linearIndependent' T.toLinearMap a
    (Subtype.val_injective.comp e.injective) v hv
  let V (n : ℕ) := Submodule.span ℂ (v '' Iio n)
  have inc : Monotone V := fun _ _ hmn =>
    Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio hmn))
  have shift (n : ℕ) (x : E) (hx : x ∈ V (n+1)) : T x - a n • x ∈ V n := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i, hi, rfl⟩ := hx
      rw [show T (v i) = a i • v i from (hv i).apply_eq_smul]
      rcases (Nat.le_of_lt_succ hi).eq_or_lt with heq|hlt
      · rw [heq, sub_self]
        exact (V n).zero_mem
      · rw [← sub_smul]
        exact (V n).smul_mem _ (Submodule.subset_span ⟨i, hlt, rfl⟩)
    | zero => simp
    | add x y _ _ h₁ h₂ =>
      rw [map_add, smul_add, add_sub_add_comm]
      exact (V n).add_mem h₁ h₂
    | smul b x _ h₁ =>
      rw [map_smul, smul_comm (a n), ← smul_sub]
      exact (V n).smul_mem _ h₁
  have aux (n : ℕ) : ∃ x ∈ V (n+1), ‖x‖ ≤ 3 ∧ ∀ y ∈ V n, 1 ≤ ‖x-y‖ := by
    have : FiniteDimensional ℂ (V n) := FiniteDimensional.span_of_finite ℂ
      ((Set.finite_Iio _).image v)
    let W := (V n).comap (V (n+1)).subtype
    have closed : IsClosed (W : Set ↥(V (n+1))) :=
      (V n).closed_of_finiteDimensional.preimage_val
    have proper : ∃ x, x ∉ W :=
      ⟨⟨v n, Submodule.subset_span ⟨n, Nat.lt_succ_self _, rfl⟩⟩,
        li.notMem_span_image (show n ∉ Iio n by simp)⟩
    obtain ⟨x, hx, hh⟩ := riesz_lemma_of_norm_lt (c := (2 : ℂ)) (R := 3)
      (by norm_num) (by norm_num) closed proper
    exact ⟨x, x.property, hx, fun y hy => hh ⟨y, inc (Nat.le_succ _) hy⟩ hy⟩
  choose x mem bd sep using aux
  have gap {m n : ℕ} (hmn : m < n) : δ ≤ ‖T (x n) - T (x m)‖ := by
    let y := (a n)⁻¹ • (T (x m) - (T (x n) - a n • x n))
    have hmem : x m ∈ V n := inc hmn (mem m)
    have him : T (x m) ∈ V n := by
      simpa using (V n).add_mem (shift n _ (inc (Nat.le_succ _) hmem))
        ((V n).smul_mem (a n) hmem)
    have hy : y ∈ V n := (V n).smul_mem _ ((V n).sub_mem him (shift n _ (mem n)))
    have eq : a n • (x n - y) = T (x n) - T (x m) := by
      unfold y
      rw [smul_sub, smul_inv_smul₀ (nz n)]
      abel
    rw [← eq, norm_smul]
    exact (ha n).trans (le_mul_of_one_le_right (norm_nonneg _) (sep n y hy))
  obtain ⟨K, hK, sub⟩ := hT.image_closedBall_subset_compact 3
  obtain ⟨_, _, ψ, hψ, hlim⟩ := hK.tendsto_subseq
    (fun n => sub ⟨x n, mem_closedBall_zero_iff.mpr (bd n), rfl⟩)
  obtain ⟨N, hN⟩ := (Metric.cauchySeq_iff'.mp hlim.cauchySeq) δ hδ
  have far := gap (hψ (Nat.lt_succ_self N))
  apply far.not_gt
  simpa [dist_eq_norm_sub] using hN (N+1)


omit [CompleteSpace E] in
theorem rescale (X : E →L[ℂ] E) {z : ℂ} (hz : z ≠ 0) :
    IsUnit (1 - z • X) ↔ z⁻¹ ∉ spectrum ℂ X := by
  rw [spectrum.mem_iff, not_not, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro h
    have hu := h.smul (Units.mk0 (z⁻¹) (inv_ne_zero hz))
    change IsUnit (z⁻¹ • (1 - z • X)) at hu
    rwa [smul_sub, inv_smul_smul₀ hz] at hu
  · intro h
    have hu := h.smul (Units.mk0 z hz)
    change IsUnit (z • (z⁻¹ • 1 - X)) at hu
    rwa [smul_sub, smul_inv_smul₀ hz] at hu

theorem circle (X : E →L[ℂ] E) (hX : IsCompactOperator X) (b : ℂ) :
    ∃ r : ℝ, ‖b‖ < r ∧ ∀ z ∈ sphere (0 : ℂ) r, IsUnit (1 - z • X) := by
  have fin := away X hX (δ := (‖b‖+1)⁻¹) (by positivity)
  obtain ⟨r, ⟨hbr,hrb⟩, miss⟩ := (Set.Ioo_infinite (show ‖b‖ < ‖b‖+1 by linarith)).exists_notMem_finite
    (fin.image fun z => ‖z‖⁻¹)
  have hr : 0 < r := (norm_nonneg b).trans_lt hbr
  refine ⟨r, hbr, fun z hz => ?_⟩
  have eq : ‖z‖ = r := by simpa [mem_sphere, dist_zero_right] using hz
  apply (rescale X (norm_pos_iff.mp (eq.symm ▸ hr))).mpr
  intro mem
  apply miss
  refine ⟨z⁻¹, ⟨mem, ?_⟩, ?_⟩
  · rw [norm_inv, eq]
    simpa only [one_div] using one_div_le_one_div_of_le hr hrb.le
  · simp only [norm_inv, inv_inv, eq]


/-- A compact norm limit of operators whose spectra shrink to zero is quasinilpotent. -/
theorem transfer {ι : Type*} {f : Filter ι} [f.NeBot] (Y : ι → E →L[ℂ] E)
    (X : E →L[ℂ] E) (lim : Tendsto Y f (𝓝 X)) (hx : IsCompactOperator X)
    (safe : ∀ r : ℝ, ∀ᶠ n in f, ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • Y n)) :
    ∀ b : ℂ, IsUnit (1 - b • X) := by
  intro b
  obtain ⟨r, br, free⟩ := circle X hx b
  have hr : 0 < r := (norm_nonneg b).trans_lt br
  let G (A : E →L[ℂ] E) (z : ℂ) := Ring.inverse (1 - z • A) * (z • (X - A))
  let U : Set ((E →L[ℂ] E) × ℂ) := {p | ‖G p.1 p.2‖ < 1/2}
  have cover : {X} ×ˢ sphere (0 : ℂ) r ⊆ interior U := by
    rintro ⟨A,z⟩ ⟨ha,hz⟩
    change A = X at ha
    subst A
    have g₁ : ContinuousAt (fun p : (E →L[ℂ] E) × ℂ => 1 - p.2 • p.1) (X,z) := by
      fun_prop
    have g₂ : ContinuousAt (fun p : (E →L[ℂ] E) × ℂ => p.2 • (X - p.1)) (X,z) := by
      fun_prop
    have g₃ : ContinuousAt Ring.inverse ((fun p : (E →L[ℂ] E) × ℂ => 1 - p.2 • p.1) (X,z)) :=
      (differentiableAt_inverse (𝕜 := ℂ) (free z hz)).continuousAt
    have hcont : ContinuousAt (fun p : (E →L[ℂ] E) × ℂ => G p.1 p.2) (X,z) :=
      (g₃.comp (f := fun p : (E →L[ℂ] E) × ℂ => 1 - p.2 • p.1) g₁).mul g₂
    rw [mem_interior_iff_mem_nhds]
    exact hcont.norm (gt_mem_nhds (by norm_num [G]))
  obtain ⟨s, t, hs, _, hxs, hzt, hst⟩ :=
    generalized_tube_lemma isCompact_singleton (isCompact_sphere _ _) isOpen_interior cover
  obtain ⟨n, hn, sf⟩ := ((lim.eventually (hs.eventually_mem (hxs (mem_singleton X)))).and
    (safe r)).exists
  have bound : ∀ z ∈ frontier (ball (0 : ℂ) r), ‖G (Y n) z‖ ≤ 1/2 := by
    rw [frontier_ball _ hr.ne']
    intro z hz
    exact le_of_lt (show ‖G (Y n) z‖ < 1/2 from
      (show (Y n,z) ∈ U from interior_subset (hst (show (Y n,z) ∈ s ×ˢ t from ⟨hn, hzt hz⟩))))
  have diff : DifferentiableOn ℂ (G (Y n)) (closure (ball (0 : ℂ) r)) := by
    rw [closure_ball _ hr.ne']
    intro z hz
    have h₁ : Differentiable ℂ fun w : ℂ => 1 - w • Y n :=
      (differentiable_id.smul_const _).const_sub _
    exact ((DifferentiableAt.comp z (differentiableAt_inverse (sf z hz)) (h₁ z)).mul
      ((differentiable_id.smul_const (X - Y n)) z)).differentiableWithinAt
  have hb := subset_closure (mem_ball_zero_iff.mpr br)
  have hsmall := Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    diff.diffContOnCl bound hb
  have hunit := isUnit_one_sub_of_norm_lt_one (hsmall.trans_lt (by norm_num))
  rw [closure_ball _ hr.ne'] at hb
  have hh := (sf b hb).mul hunit
  unfold G at hh
  rw [mul_sub, mul_one, ← mul_assoc, Ring.mul_inverse_cancel _ (sf b hb), one_mul, smul_sub,
    sub_sub_sub_cancel_right] at hh
  exact hh

end Spectral

namespace Passage

variable {n : ℕ}

def s (M : Model n) (j : ℕ) : ℝ :=
  if h : j < n then (3 + M.w ⟨j,h⟩)⁻¹ else 0

def W (M : Model n) := Matrix.diagonal (fun i => M.w i - M.a) + skew n

def V (x : Half) : Fin n → ℂ := fun i => x i.val

theorem mul (M : Model n) (x : Half) (hs : ∀ j, n ≤ j → x j = 0) (i : Fin n) :
    ((W M).map Complex.ofRealHom).mulVec (V x) i =
      ((M.w i : ℂ) - M.a) * x i.val + x (i.val+1) -
        (if i.val = 0 then 0 else x (i.val-1)) := by
  simp only [W, Matrix.mulVec, dotProduct, Matrix.map_apply, Matrix.add_apply,
    Complex.ofRealHom_eq_coe, Complex.ofReal_add, add_mul, Finset.sum_add_distrib, V]
  have diag : ∑ j : Fin n,
      ((Matrix.diagonal (fun k => M.w k - M.a) i j : ℝ) : ℂ) * x j.val =
      ((M.w i : ℂ) - M.a) * x i.val := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji
      simp [Matrix.diagonal_apply_ne _ hji.symm]
    · simp
  rw [diag]
  have edge (j : Fin n) :
      (skew n i j : ℂ) * x j.val =
      (if i.val + 1 = j.val then x (i.val+1) else 0) -
      (if j.val + 1 = i.val then x (i.val-1) else 0) := by
    simp only [skew, Matrix.of_apply]
    by_cases h : i.val + 1 = j.val
    · simp [h, show j.val + 1 ≠ i.val by omega]
    · by_cases g : j.val + 1 = i.val
      · simp [h, g, show i.val-1 = j.val by omega]
      · simp [h, g]
  simp_rw [edge]
  rw [Finset.sum_sub_distrib]
  have next : ∑ j : Fin n, (if i.val + 1 = j.val then x (i.val+1) else 0) = x (i.val+1) := by
    by_cases h : i.val+1 < n
    · rw [Finset.sum_eq_single (⟨i.val+1,h⟩ : Fin n)]
      · simp
      · intro j _ g
        exact if_neg (fun he => g (Fin.ext he.symm))
      · simp
    · simp [hs _ (le_of_not_gt h)]
  have prev : ∑ j : Fin n, (if j.val + 1 = i.val then x (i.val-1) else 0) =
      if i.val = 0 then 0 else x (i.val-1) := by
    by_cases h : i.val = 0
    · simp [h]
    rw [Finset.sum_eq_single (⟨i.val-1,by omega⟩ : Fin n)]
    · simp [h, show i.val - 1 + 1 = i.val by omega]
    · intro j _ g
      exact if_neg (fun he => g (Fin.ext (by simp only; omega)))
    · simp
  rw [next, prev]
  abel


theorem eigen (M : Model n) (Y : Half →L[ℂ] Half) (hy : DiagInverse (s M) Y)
    (x : Half) (hn : x ≠ 0) (z : ℂ) (h : Y (z • x) = x) : z = 3 + M.a := by
  have act := (hy _ _).mp h
  have hs (j : ℕ) (hj : n ≤ j) : x j = 0 := by
    simpa [s, Nat.not_lt.mpr hj] using act j
  have v0 : V (n := n) x ≠ 0 := by
    intro he
    apply hn
    ext j
    by_cases hj : j < n
    · exact congrFun he ⟨j,hj⟩
    · exact hs j (le_of_not_gt hj)
  let A := (W M).map Complex.ofRealHom
  let c : ℂ := z - (3 + M.a)
  have lin : A.mulVec (V x) = c • V x := by
    funext i
    rw [show A = _ from rfl, mul M x hs i]
    have h₁ := act i.val
    have h₂ : (3 : ℂ) + M.w i ≠ 0 := by
      exact_mod_cast (show (3 : ℝ) + M.w i ≠ 0 by linarith [M.nonneg i])
    simp only [s, dif_pos i.isLt, Fin.eta, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
      Complex.ofReal_inv, Complex.ofReal_add, Complex.ofReal_ofNat] at h₁
    replace h₁ := congrArg (fun u : ℂ => (3 + M.w i) * u) h₁
    simp only [mul_inv_cancel_left₀ h₂] at h₁
    change _ = (z - (3 + M.a)) * x i.val
    linear_combination h₁
  have iter (k : ℕ) : (A ^ k).mulVec (V x) = c ^ k • V x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, Matrix.mulVec_smul, lin, smul_smul, pow_succ]
  have nil : A ^ n = 0 := by
    unfold A
    rw [← Matrix.map_pow, show W M ^ n = 0 from M.nil]
    exact Matrix.map_zero _ (map_zero _)
  have eq := iter n
  rw [nil, Matrix.zero_mulVec, eq_comm, smul_eq_zero] at eq
  by_contra ne
  exact (pow_ne_zero n (show c ≠ 0 from sub_ne_zero.mpr ne)) (eq.resolve_right v0)

theorem disk (M : Model n) (Y : Half →L[ℂ] Half) (hy : DiagInverse (s M) Y)
    (hc : IsCompactOperator Y) (r : ℝ) (hr : r < M.a + 3) :
    ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • Y) := by
  intro z hz
  by_cases h : z = 0
  · simp [h]
  rw [Spectral.rescale Y h]
  intro hmem
  obtain ⟨x, hx⟩ := ((hc.hasEigenvalue_iff_mem_spectrum (inv_ne_zero h)).mpr hmem).exists_hasEigenvector
  have ey : Y (z • x) = x := by
    rw [map_smul, show Y x = z⁻¹ • x from hx.apply_eq_smul, smul_inv_smul₀ h]
  have ez := eigen M Y hy x hx.2 z ey
  replace hz := mem_closedBall_zero_iff.mp hz
  have hz' := (Complex.re_le_norm z).trans hz
  rw [ez] at hz'
  norm_num at hz'
  linarith


theorem escape (model : ∀ n, Model n) {C : ℝ}
    (hc : ∀ n, ∑ i, Real.exp (-2 * (model n).w i) ≤ C) (r : ℝ) :
    ∀ᶠ n in atTop, r < (model n).a + 3 := by
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.exp (2*r) * C)
  filter_upwards [eventually_ge_atTop N] with n hn
  let M := model n
  by_contra! hn'
  have tr : (W M).trace = 0 :=
    (Matrix.isNilpotent_trace_of_isNilpotent (show IsNilpotent (W M) from ⟨n, M.nil⟩)).eq_zero
  have sum : ∑ i, M.w i = n * M.a := by
    have hskew : (skew n).trace = 0 := by simp [Matrix.trace, skew]
    rw [W, Matrix.trace_add, hskew, add_zero, Matrix.trace_diagonal, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, sub_eq_zero] at tr
    exact tr
  have tot : ∑ i : Fin n, (2*r + -2*M.w i + 1) ≤ Real.exp (2*r) * C := by
    calc
      _ ≤ ∑ i : Fin n, Real.exp (2*r) * Real.exp (-2*M.w i) := by
        apply Finset.sum_le_sum
        intro i _
        rw [← Real.exp_add]
        exact Real.add_one_le_exp _
      _ ≤ _ := by
        rw [← Finset.mul_sum]
        exact mul_le_mul_of_nonneg_left (hc n) (Real.exp_pos _).le
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, sum] at tot
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at tot
  have hn₁ : (N : ℝ) ≤ n := by exact_mod_cast hn
  have hn₂ : M.a ≤ r := by change M.a + 3 ≤ r at hn'; linarith
  linarith [mul_le_mul_of_nonneg_left hn₂ (Nat.cast_nonneg (α := ℝ) n)]

theorem range_s (M : Model n) (j : ℕ) : s M j ∈ Icc (0 : ℝ) (1/3) := by
  unfold s
  split
  next h =>
    have h₁ : (3:ℝ) ≤ 3 + M.w ⟨j,h⟩ := le_add_of_nonneg_right (M.nonneg _)
    refine ⟨inv_nonneg.mpr (by linarith), ?_⟩
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num : (0:ℝ)<3) h₁
  next => norm_num


theorem small (model : ∀ n, Model n) {C : ℝ}
    (hc : ∀ n, ∑ i, Real.exp (-2 * (model n).w i) ≤ C) {ε : ℝ} (hε : 0 < ε) :
    ∃ J, ∀ n j : ℕ, J ≤ j → s (model n) j ≤ ε := by
  obtain ⟨J, hj⟩ := exists_nat_gt (C / Real.exp (-2 * ε⁻¹))
  refine ⟨J, fun n j hj' => ?_⟩
  let M := model n
  by_cases h : j < n
  · let i : Fin n := ⟨j,h⟩
    have big : ε⁻¹ ≤ M.w i := by
      by_contra! bad
      have hsum : (∑ _k ∈ Finset.Iio i, Real.exp (-2 * ε⁻¹)) ≤ C := by
        refine le_trans (b := ∑ k ∈ Finset.Iio i, Real.exp (-2 * M.w k)) ?_ (le_trans ?_ (hc n))
        · refine Finset.sum_le_sum (g := fun k => Real.exp (-2 * M.w k)) ?_
          intro k hk
          apply Real.exp_le_exp.mpr
          linarith [M.hmono (Finset.mem_Iio.mp hk).le]
        · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
            fun _ _ _ => (Real.exp_pos _).le
      have e : (Finset.Iio i).card = j := by simp [i]
      rw [Finset.sum_const, e, nsmul_eq_mul] at hsum
      exact ((div_lt_iff₀ (Real.exp_pos _)).mp (hj.trans_le
        (Nat.cast_le.mpr hj'))).not_ge hsum
    simp only [s, dif_pos h]
    have ha : ε⁻¹ ≤ 3 + M.w i := by linarith
    simpa only [one_div, inv_inv] using one_div_le_one_div_of_le (inv_pos.mpr hε) ha
  · simpa only [s, dif_neg h] using hε.le


theorem extract (model : ∀ n, Model n) {C : ℝ}
    (hc : ∀ n, ∑ i, Real.exp (-2 * (model n).w i) ≤ C) :
    ∃ (f : Filter ℕ) (_ : f.NeBot) (d : ℕ → ℝ), f ≤ atTop ∧ (∀ i, 0 ≤ d i) ∧
      0 < d 0 ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in f, ∀ i, |s (model n) i - d i| ≤ ε := by
  have hK : IsCompact {x : ℕ → ℝ | ∀ i, x i ∈ Icc (0 : ℝ) (1/3)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  obtain ⟨d, hd, φ, hφ, hlim⟩ := hK.tendsto_subseq (x := fun n => s (model n))
    (fun n => range_s (model n))
  let f := Filter.map φ atTop
  have fle : f ≤ atTop := hφ.tendsto_atTop
  have lim : ∀ i, Tendsto (fun n => s (model n) i) f (𝓝 (d i)) := by
    intro i
    exact tendsto_map'_iff.mpr (tendsto_pi_nhds.mp hlim i)
  refine ⟨f, inferInstance, d, fle, fun i => (hd i).1, ?_, ?_⟩
  · have hzero : (fun n => s (model n) 0) =ᶠ[f] fun _ => (3 : ℝ)⁻¹ := by
      filter_upwards [(eventually_gt_atTop 0).filter_mono fle] with n hn
      simp [s, hn, (model n).hzero _ (show (⟨0, hn⟩ : Fin n).val = 0 from rfl)]
    rw [tendsto_nhds_unique_of_eventuallyEq (lim 0) tendsto_const_nhds hzero]
    norm_num
  · intro ε hε
    obtain ⟨J, hJ⟩ := small model hc hε
    have earlier : ∀ᶠ n in f, ∀ j ∈ Iio J, |s (model n) j - d j| < ε := by
      rw [eventually_all_finite (Set.finite_Iio J)]
      intro j _
      simpa only [Real.dist_eq] using Metric.tendsto_nhds.mp (lim j) ε hε
    filter_upwards [earlier] with n hn j
    rcases lt_or_ge j J with lt | le
    · exact (hn j lt).le
    have hdj := le_of_tendsto (lim j) (Eventually.of_forall fun m => hJ m j le)
    rw [abs_le]
    constructor <;> linarith [(range_s (model n) j).1, (hd j).1, hJ n j le]

end Passage

theorem halfSol (model : ∀ n, Nonempty (Model n)) (heatBound : Heat) : HalfSol := by
  let M (n : ℕ) := Classical.choice (model n)
  obtain ⟨C, hC⟩ := heatBound
  have hc (n : ℕ) := hC n (M n)
  obtain ⟨f, hf, d, fle, dn, d0, conv⟩ := Passage.extract M hc
  obtain ⟨Y, X, hY, hX, lim, comp, compY⟩ := operator_limit f (fun n => Passage.s (M n)) d
    (fun n i => by
      obtain ⟨l, h⟩ := Passage.range_s (M n) i
      exact (abs_of_nonneg l).le.trans h)
    (fun n i h => by simp [Passage.s, not_lt.mpr h]) conv
  have safe (r : ℝ) : ∀ᶠ n in f, ∀ z ∈ closedBall (0 : ℂ) r, IsUnit (1 - z • Y n) := by
    filter_upwards [(Passage.escape M hc r).filter_mono fle] with n hn
    exact Passage.disk (M n) (Y n) (hY n) (compY n) r hn
  have un := Spectral.transfer Y X lim comp safe
  exact half_of_diag d X (pos_diag d X dn d0 hX un) hX un



namespace Fold

open OMA.S_mo_383477 (shifted)


private abbrev Sq (α : Type) := lp (fun _ : α => ℂ) 2
private abbrev Full := OMA.S_mo_383477.H

private lemma hp : 0 < (2 : ENNReal).toReal := by norm_num

private def lift {α β : Type} (a : Sq α → β → ℂ)
    (ha : ∀ x y i, a (x + y) i = a x i + a y i)
    (hs : ∀ (c : ℂ) x i, a (c • x) i = c * a x i)
    (hn : ∀ x, ∃ b : ℝ, HasSum (fun i ↦ ‖a x i‖ ^ (2 : ENNReal).toReal) b ∧
      b ≤ ‖x‖ ^ (2 : ENNReal).toReal) :
    Sq α →L[ℂ] Sq β := by
  have hm (x : Sq α) : Memℓp (a x) 2 := by
    obtain ⟨b, hb, -⟩ := hn x
    exact (memℓp_gen_iff hp).mpr hb.summable
  let L : Sq α →ₗ[ℂ] Sq β :=
    { toFun := fun x ↦ ⟨a x, hm x⟩
      map_add' := fun x y ↦ lp.ext (funext (ha x y))
      map_smul' := fun c x ↦ lp.ext (funext (hs c x)) }
  have hL (x : Sq α) : ‖L x‖ ≤ 1 * ‖x‖ := by
    obtain ⟨b, hb, hb'⟩ := hn x
    rw [one_mul, ← Real.rpow_le_rpow_iff (norm_nonneg _) (norm_nonneg _) hp]
    exact ((lp.hasSum_norm hp (L x)).unique hb).le.trans hb'
  exact L.mkContinuous 1 hL

private def site (b : Bool) (j : ℕ) : ℤ :=
  if b then Int.ofNat j else Int.negSucc j

private theorem site_inj (b : Bool) : Function.Injective (site b) := by
  intro i j
  cases b <;> simp [site]

/-- Restrict to either half-line, in order away from the seam, and remove the phase. -/
private def pull (b : Bool) : Full →L[ℂ] Half :=
  lift (fun (x : Full) j ↦ (-Complex.I)^j * x (site b j))
    (fun x y j ↦ mul_add _ _ _) (fun c x j ↦ mul_left_comm _ _ _)
    (by
      intro x
      simp only [norm_mul, norm_pow, norm_neg, Complex.norm_I, one_pow, one_mul]
      have hx := (lp.hasSum_norm hp x).summable
      have hy := hx.comp_injective (site_inj b)
      refine ⟨_, hy.hasSum, ?_⟩
      rw [← (lp.hasSum_norm hp x).tsum_eq]
      exact hy.tsum_le_tsum_of_inj _ (site_inj b)
        (fun i _ ↦ Real.rpow_nonneg (norm_nonneg _) _) (fun _ ↦ le_rfl) hx)

private theorem pull_val (b : Bool) (x : Full) (i : ℕ) :
    pull b x i = (-Complex.I)^i * x (site b i) := rfl

private def extend (b : Bool) (x : Half) : ℤ → ℂ
  | .ofNat j => if b then Complex.I^j * x j else 0
  | .negSucc j => if b then 0 else Complex.I^j * x j

private lemma extend_site (b : Bool) (x : Half) (j : ℕ) :
    extend b x (site b j) = Complex.I^j * x j := by cases b <;> simp [extend, site]

private lemma extend_other (b : Bool) (x : Half) (j : ℕ) :
    extend b x (site (!b) j) = 0 := by cases b <;> simp [extend, site]

private def push (b : Bool) : Half →L[ℂ] Full :=
  lift (extend b)
    (by intro x y i; cases b <;> cases i <;> simp [extend, mul_add])
    (by intro c x i; cases b <;> cases i <;> simp [extend, mul_left_comm])
    (by
      intro x
      refine ⟨_, ?_, le_rfl⟩
      apply ((site_inj b).hasSum_iff ?_).mp
      · simpa [Function.comp_def, extend_site] using lp.hasSum_norm hp x
      · intro i hi
        have h : extend b x i = 0 := by
          cases b <;> cases i <;> simp [Set.mem_range, site, extend] at *
        rw [h, norm_zero, Real.zero_rpow hp.ne'])

private lemma push_val (b : Bool) (x : Half) (i : ℤ) :
    push b x i = extend b x i := rfl

private theorem pull_push (b : Bool) (x : Half) : pull b (push b x) = x := by
  apply lp.ext
  funext j
  rw [pull_val, push_val, extend_site, ← mul_assoc, ← mul_pow]
  simp

private theorem pull_other (b : Bool) (x : Half) : pull (!b) (push b x) = 0 := by
  apply lp.ext
  funext j
  rw [pull_val, push_val, extend_other, mul_zero]
  rfl

private theorem pull_inj {x y : Full} (hp : pull true x = pull true y)
    (hq : pull false x = pull false y) : x = y := by
  have h (b : Bool) (j : ℕ) : x (site b j) = y (site b j) := by
    have h' : pull b x = pull b y := by cases b <;> assumption
    apply mul_left_cancel₀ (pow_ne_zero j (neg_ne_zero.mpr Complex.I_ne_zero))
    exact congrArg (fun u : Half ↦ u j) h'
  apply lp.ext
  funext i
  cases i with
  | ofNat j => exact h true j
  | negSucc j => exact h false j

private def proj : Half →L[ℂ] Half :=
  (lp.singleContinuousLinearMap ℂ (fun _ : ℕ ↦ ℂ) 2 0).comp
    (lp.evalCLM ℂ (fun _ : ℕ ↦ ℂ) 2 0)

private theorem proj_val (x : Half) (j : ℕ) :
    proj x j = if j = 0 then x 0 else 0 := by
  change lp.single (E := fun _ : ℕ ↦ ℂ) 2 0 (x 0) j = _
  split
  · subst j; exact lp.single_apply_self _ _ _
  · rename_i h; exact lp.single_apply_ne _ _ _ h

private def data (b : Bool) : Full →L[ℂ] Half := (-Complex.I) • pull b

private def seam : Full →L[ℂ] Half := proj.comp (pull true - Complex.I • pull false)

private theorem seam_val (x : Full) (j : ℕ) :
    seam x j = if j = 0 then x 0 - Complex.I * x (-1) else 0 := by
  rw [seam, ContinuousLinearMap.comp_apply, proj_val, sub_apply, smul_apply]
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, pull_val, pull_val]
  rw [pow_zero, one_mul, one_mul]
  rfl

private def c (b : Bool) : ℂ := if b then 1 else -Complex.I

private def pot (w : ℕ → ℝ) : ℤ → ℂ
  | .ofNat j => Complex.I * (w j : ℂ) + if j = 0 then Complex.I else 0
  | .negSucc j => Complex.I * (w j : ℂ) - if j = 0 then Complex.I else 0

private theorem shifted_succ (w : ℕ → ℝ) (z : ℂ) (x : Full) (b : Bool) (k : ℕ) :
    shifted (pot w) z x (site b (k+1)) =
      x (site b k) + (Complex.I * (w (k+1) : ℂ) - z) * x (site b (k+1)) + x (site b (k+2)) := by
  have eh : pot w (site b (k+1)) = Complex.I * (w (k+1) : ℂ) := by
    cases b
    · change Complex.I * (w (k+1) : ℂ) - (if k+1 = 0 then Complex.I else 0) = _
      simp
    · change Complex.I * (w (k+1) : ℂ) + (if k+1 = 0 then Complex.I else 0) = _
      simp
  rw [shifted, eh]
  cases b
  · have he₁ : site false (k+1) - 1 = site false (k+2) := by simp [site]
    have he₂ : site false (k+1) + 1 = site false k := by simp [site]; omega
    rw [he₁, he₂]
    ring
  · have he₁ : site true (k+1) - 1 = site true k := by simp [site]
    have he₂ : site true (k+1) + 1 = site true (k+2) := by simp [site]; omega
    rw [he₁, he₂]

private theorem interior (u v t r q z : ℂ) :
    (q - -Complex.I * z) * (r * -Complex.I * u) + r * -Complex.I * -Complex.I * v - r * t =
    -Complex.I * (r * -Complex.I) * (t + (Complex.I * q - z) * u + v) := by
  ring_nf
  simp [Complex.I_sq]
  ring

private theorem shifted_eq (w : ℕ → ℝ) (z : ℂ) (x : Full) (b : Bool) (j : ℕ) :
    acts w (-Complex.I * z) (pull b x) j + c b * seam x j =
      -Complex.I * (-Complex.I)^j * shifted (pot w) z x (site b j) := by
  cases j with
  | zero =>
    rw [acts, seam_val, pull_val, pull_val, shifted]
    simp only [if_true, Nat.zero_add, pow_zero, one_mul, pow_one, mul_one, sub_zero]
    cases b
    · change _ * x (-1) + _ * x (-2) + -Complex.I * _ =
        -Complex.I * (x (-2) + (Complex.I * (w 0 : ℂ) - Complex.I - z) * x (-1) + x 0)
      ring_nf
      simp [Complex.I_sq]
    · change _ * x 0 + _ * x 1 + 1 * _ =
        -Complex.I * (x (-1) + (Complex.I * (w 0 : ℂ) + Complex.I - z) * x 0 + x 1)
      ring_nf
      simp [Complex.I_sq]
  | succ k =>
    rw [acts, seam_val, pull_val, pull_val, pull_val, shifted_succ]
    simp only [Nat.succ_ne_zero, if_false, mul_zero, add_zero, Nat.succ_sub_one, pow_succ]
    exact interior _ _ _ _ _ _

private theorem acts_iff (w : ℕ → ℝ) (z : ℂ) (x y : Full) (b : Bool) (j : ℕ) :
    acts w (-Complex.I * z) (pull b x) j = (data b y - c b • seam x : Half) j ↔
      shifted (pot w) z x (site b j) = y (site b j) := by
  rw [lp.coeFn_sub, Pi.sub_apply, lp.coeFn_smul, Pi.smul_apply, smul_eq_mul,
    eq_sub_iff_add_eq, shifted_eq, data, smul_apply, lp.coeFn_smul, Pi.smul_apply,
    smul_eq_mul, pull_val, ← mul_assoc]
  exact mul_right_inj' (mul_ne_zero (neg_ne_zero.mpr Complex.I_ne_zero)
    (pow_ne_zero _ (neg_ne_zero.mpr Complex.I_ne_zero)))

private abbrev Op := Half →L[ℂ] Half

private def corr (R : Op) : Full →L[ℂ] Half :=
  proj.comp ((R.comp (data true)) - Complex.I • (R.comp (data false)))

private def part (R : Op) (b : Bool) : Full →L[ℂ] Half :=
  R.comp (data b) - c b • (R.comp (corr R))

private def solve (R : Op) : Full →L[ℂ] Full :=
  (push true).comp (part R true) + (push false).comp (part R false)

private theorem solve_pull (R : Op) (y : Full) (b : Bool) :
    pull b (solve R y) = R (data b y) - c b • R (corr R y) := by
  rw [solve, add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    map_add]
  cases b
  · rw [show pull false (push true _) = _ from pull_other true _, zero_add, pull_push]
    rfl
  · rw [show pull true (push false _) = _ from pull_other false _, add_zero, pull_push]
    rfl

/-- The rank-one correction is unchanged by the correction term itself, since
its two scalar coefficients annihilate the linear form (1, -i). -/
private theorem seam_cancel (R : Op) (x y : Full) (v : Half)
    (h : ∀ b, pull b x = R (data b y) - c b • R v) :
    seam x = corr R y := by
  rw [seam, corr, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    sub_apply, sub_apply, smul_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.comp_apply, h, h, show c true = 1 from rfl,
    show c false = -Complex.I from rfl, one_smul, smul_sub, smul_smul, mul_neg,
    Complex.I_mul_I, neg_neg, one_smul]
  congr 1
  abel

private theorem solve_iff (w : ℕ → ℝ) (z : ℂ) (R : Op)
    (hR : ∀ (y x : Half), R y = x ↔ ∀ j, acts w (-Complex.I * z) x j = y j)
    (x y : Full) :
    solve R y = x ↔ ∀ n, shifted (pot w) z x n = y n := by
  constructor
  · rintro rfl
    have h := seam_cancel R (solve R y) y (corr R y) (solve_pull R y)
    have hg (b : Bool) (j : ℕ) :
        shifted (pot w) z (solve R y) (site b j) = y (site b j) := by
      apply (acts_iff w z _ y b j).mp
      apply (hR _ _).mp
      rw [map_sub, map_smul, h, solve_pull]
    intro n
    cases n with
    | ofNat j => exact hg true j
    | negSucc j => exact hg false j
  · intro h
    have hg (b : Bool) : pull b x = R (data b y) - c b • R (seam x) := by
      rw [← map_smul, ← map_sub, eq_comm]
      exact (hR _ _).mpr fun j ↦ (acts_iff w z x y b j).mpr (h _)
    have hx := seam_cancel R x y (seam x) hg
    apply pull_inj <;> rw [solve_pull, hg, hx]

end Fold

open Fold in
theorem doubled (h : HalfSol) : type_of% @OMA.S_mo_383477.main := by
  obtain ⟨w, hw⟩ := h
  refine ⟨pot w, fun z ↦ ?_⟩
  obtain ⟨R, hR, hR'⟩ := hw (-Complex.I * z)
  have he (y x : Half) : R y = x ↔ ∀ j, acts w (-Complex.I * z) x j = y j :=
    ⟨by rintro rfl; exact hR y, hR' x y⟩
  exact ⟨solve R, fun y ↦ (solve_iff w z R he _ y).mp rfl,
    fun x y ↦ (solve_iff w z R he x y).mpr⟩
end EmptySpec
end

theorem OMA.solution : type_of% @OMA.S_mo_383477.main :=
  EmptySpec.doubled (EmptySpec.halfSol EmptySpec.finite_model EmptySpec.heat)

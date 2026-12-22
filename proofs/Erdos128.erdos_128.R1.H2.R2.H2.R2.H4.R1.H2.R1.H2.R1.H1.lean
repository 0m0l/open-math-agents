import OMAReductions.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic

/-!
# A heavy edge with a 3-coloured rest: order-four flag certificate

`V` splits into five independent cells: `N u`, `N v` (for the heavy edge `u v`) and the colour classes
`A`, `B`, `D` of the rest. If no half of `V` is sparse, then these homogeneous facts hold.

* Mass: `∑ w, μ (cell w) = ∑ i, sᵢ μ i`, where `sᵢ` is the size of cell `i`.
* Triple unions: `2 |N t ∪ N x ∪ N y| < n` for independent `t, x, y`, with `t ∈ {u, v}`.
* Four-colour floor: `W = V \ (N t ∪ N x ∪ N y)` has `2 |W| > n` and is 4-coloured,
  so `8 |W|² - 4 n |W| + n² < 50 e(W)`.
* Half-cuts: a union of cells `S` with `2 |S| ≤ n`, completed to a half by a fraction of one more cell.
* `d x < 355 n / 1000`, because neighbourhoods are independent.
* Sums of squares over rooted flags (types of order 0, 1 and 2).

A fixed non-negative integer combination of these facts, symmetrised over the 24 orders of four vertices,
is negative on each of the coloured triangle-free graphs of order four. The value is linear in the sizes `sᵢ`,
so the kernel checks it only at the vertices of a polytope. Two polytopes cover all sizes: `2 (|N v| + |A|) ≤ n`
(certificate `A`, 9 vertices) and `n ≤ 2 (|N v| + |A|)` (certificate `B`, 13 vertices).
-/

open scoped BigOperators
open Finset
open OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2

namespace OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H1

/-! ## Section A: the four-vertex functional with five independent cells -/

private def iv (b : Bool) : ℤ := cond b 1 0
private def bn (b : Bool) : ℕ := cond b 1 0
/-- `z` lies outside cell `t`, outside `N x` and outside `N y`. -/
private def Wo (t cz : ℕ) (p q : Bool) : Bool := !(Nat.beq cz t || (p || q))
private def okp (t cx cy : ℕ) (axy : Bool) : Bool := !(Nat.beq cx t || (Nat.beq cy t || axy))
private def qv (p q a : Bool) : ℤ := 25 * (iv p * iv q * iv a) - 8 * (iv p * iv q) + 4 * iv p - 1
private def T2 (c0 c1 : ℕ) (a : Bool) : ℕ := (c0 * 5 + c1) * 2 + bn a
private def TB (a01 a02 a12 : Bool) : ℕ := (bn a01 * 2 + bn a02) * 2 + bn a12
private def F2 (c : ℕ) (p q : Bool) : ℕ := (c * 2 + bn p) * 2 + bn q
private def F1 (c : ℕ) (p : Bool) : ℕ := c * 2 + bn p

/-- Multipliers of a certificate, as functions of the colour and adjacency codes. -/
private structure Dat where
  mu : ℕ → ℕ → ℕ → ℕ → ℕ → ℤ
  lu : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  lq : ℕ → ℕ → ℕ
  M2 : ℕ → ℕ → ℕ → ℤ
  M0 : ℕ → ℕ → ℤ
  MW : ℕ → ℕ → ℕ → ℕ → ℤ
  K0 : ℕ → ℕ → ℤ
  K1 : ℕ → ℕ → ℕ → ℕ → ℤ

private def sg (D : Dat) (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : ℤ :=
  (D.lu 0 c0 c1 c2 (TB a01 a02 a12) : ℤ) * (iv (okp 0 c0 c1 a01) * (2 * iv (Wo 0 c3 a03 a13) - 1)) +
  (D.lu 1 c0 c1 c2 (TB a01 a02 a12) : ℤ) * (iv (okp 1 c0 c1 a01) * (2 * iv (Wo 1 c3 a03 a13) - 1)) +
  (D.lq 0 (T2 c0 c1 a01) : ℤ) * (iv (okp 0 c0 c1 a01) * qv (Wo 0 c2 a02 a12) (Wo 0 c3 a03 a13) a23) +
  (D.lq 1 (T2 c0 c1 a01) : ℤ) * (iv (okp 1 c0 c1 a01) * qv (Wo 1 c2 a02 a12) (Wo 1 c3 a03 a13) a23) +
  (D.lq 2 (T2 c0 c1 a01) : ℤ) * (iv (okp 0 c0 c0 false) * qv (Wo 0 c2 a02 a02) (Wo 0 c3 a03 a03) a23) +
  (D.lq 3 (T2 c0 c1 a01) : ℤ) * (iv (okp 1 c0 c0 false) * qv (Wo 1 c2 a02 a02) (Wo 1 c3 a03 a03) a23) +
  D.M2 (T2 c0 c1 a01) (F2 c2 a02 a12) (F2 c3 a03 a13) +
  D.M0 (T2 c0 c1 a01) (T2 c2 c3 a23) +
  D.MW 0 c0 (F1 c1 a01) (F1 c2 a02) * (iv (okp 0 c0 c0 false) * (2 * iv (Wo 0 c3 a03 a03) - 1)) +
  D.MW 1 c0 (F1 c1 a01) (F1 c2 a02) * (iv (okp 1 c0 c0 false) * (2 * iv (Wo 1 c3 a03 a03) - 1)) +
  D.MW 2 c0 (F1 c1 a01) (F1 c2 a02) * (355 - 1000 * iv a03)

private def af (D : Dat) (i c0 c1 c2 c3 : ℕ) (a01 a02 _a03 a12 _a13 a23 : Bool) : ℤ :=
  (D.mu c0 c1 c2 (TB a01 a02 a12) c3 - D.mu c0 c1 c2 (TB a01 a02 a12) i) +
  (iv a23 * D.K1 (T2 c0 c1 a01) c2 c3 i - D.K0 (T2 c0 c1 a01) i)

/-- Sum over the 24 orders of the four vertices. -/
private def sy (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ)
    (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : ℤ :=
  f c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 +
  f c0 c1 c3 c2 a01 a03 a02 a13 a12 a23 +
  f c0 c2 c1 c3 a02 a01 a03 a12 a23 a13 +
  f c0 c2 c3 c1 a02 a03 a01 a23 a12 a13 +
  f c0 c3 c1 c2 a03 a01 a02 a13 a23 a12 +
  f c0 c3 c2 c1 a03 a02 a01 a23 a13 a12 +
  f c1 c0 c2 c3 a01 a12 a13 a02 a03 a23 +
  f c1 c0 c3 c2 a01 a13 a12 a03 a02 a23 +
  f c1 c2 c0 c3 a12 a01 a13 a02 a23 a03 +
  f c1 c2 c3 c0 a12 a13 a01 a23 a02 a03 +
  f c1 c3 c0 c2 a13 a01 a12 a03 a23 a02 +
  f c1 c3 c2 c0 a13 a12 a01 a23 a03 a02 +
  f c2 c0 c1 c3 a02 a12 a23 a01 a03 a13 +
  f c2 c0 c3 c1 a02 a23 a12 a03 a01 a13 +
  f c2 c1 c0 c3 a12 a02 a23 a01 a13 a03 +
  f c2 c1 c3 c0 a12 a23 a02 a13 a01 a03 +
  f c2 c3 c0 c1 a23 a02 a12 a03 a13 a01 +
  f c2 c3 c1 c0 a23 a12 a02 a13 a03 a01 +
  f c3 c0 c1 c2 a03 a13 a23 a01 a02 a12 +
  f c3 c0 c2 c1 a03 a23 a13 a02 a01 a12 +
  f c3 c1 c0 c2 a13 a03 a23 a01 a12 a02 +
  f c3 c1 c2 c0 a13 a23 a03 a12 a01 a02 +
  f c3 c2 c0 c1 a23 a03 a13 a02 a12 a01 +
  f c3 c2 c1 c0 a23 a13 a03 a12 a02 a01

section Sums
variable {V : Type} [Fintype V]

private lemma nb (a b : ℕ) : Nat.beq a b = decide (a = b) := by
  rw [Bool.eq_iff_iff]; simp
private lemma iv_nonneg (b : Bool) : 0 ≤ iv b := by cases b <;> simp [iv]
private lemma iv_mul_self (b : Bool) : iv b * iv b = iv b := by cases b <;> simp [iv]
private lemma iv_and (p q : Bool) : iv (p && q) = iv p * iv q := by cases p <;> cases q <;> simp [iv]
private lemma iv_not (p : Bool) : iv (!p) = 1 - iv p := by cases p <;> simp [iv]

private lemma sum4_nonneg {f : V → V → V → V → ℤ} (h : ∀ x y z, 0 ≤ ∑ w, f x y z w) :
    0 ≤ ∑ x, ∑ y, ∑ z, ∑ w, f x y z w :=
  Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => h x y z

private lemma cell_expand (m : ℕ → ℤ) {k : ℕ} (hk : k < 5) :
    m k = ∑ i ∈ range 5, iv (Nat.beq k i) * m i := by
  interval_cases k <;> simp [Finset.sum_range_succ, iv, nb]

/-- Mass rows: they sum to zero. -/
private lemma mass_zero (c : V → ℕ) (hc : ∀ x, c x < 5) (s : ℕ → ℤ)
    (hs : ∀ i, s i = ∑ x, iv (Nat.beq (c x) i)) (m : ℕ → ℤ) :
    ∑ w, ∑ i ∈ range 5, s i * (m (c w) - m i) = 0 := by
  have h1 : ∑ w, m (c w) = ∑ i ∈ range 5, s i * m i := by
    rw [Finset.sum_congr rfl fun w _ => cell_expand m (hc w), Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hs, Finset.sum_mul]
  have hn : ∑ i ∈ range 5, s i = ∑ _w : V, (1 : ℤ) := by
    simp_rw [hs]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    have := cell_expand (fun _ => 1) (hc w)
    simpa using this.symm
  have h2 : ∀ w, ∑ i ∈ range 5, s i * (m (c w) - m i) =
      (∑ i ∈ range 5, s i) * m (c w) - ∑ i ∈ range 5, s i * m i := by
    intro w; simp only [mul_sub, Finset.sum_sub_distrib, Finset.sum_mul]
  simp_rw [h2]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, h1, hn]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  ring

private def dotL (r : ℕ → ℕ → ℤ) (l : List (ℕ × ℕ)) (i j : ℕ) : ℤ :=
  (l.map fun p => (p.1 : ℤ) * (r p.2 i * r p.2 j)).sum

private lemma dotL_nonneg {ι : Type} [Fintype ι] (r : ℕ → ℕ → ℤ) (g : ι → ℕ) :
    ∀ l : List (ℕ × ℕ), 0 ≤ ∑ a, ∑ b, dotL r l (g a) (g b)
  | [] => by simp [dotL]
  | p :: l => by
    have ih := dotL_nonneg r g l
    have h : ∑ a, ∑ b, dotL r (p :: l) (g a) (g b) =
        (p.1 : ℤ) * ((∑ a, r p.2 (g a)) * (∑ b, r p.2 (g b))) +
          ∑ a, ∑ b, dotL r l (g a) (g b) := by
      simp only [dotL, List.map_cons, List.sum_cons, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
    rw [h]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) (mul_self_nonneg _)) ih

/-- `M` is a sum of weighted squares on the indices below `n`. -/
private def Psd (M : ℕ → ℕ → ℤ) (n : ℕ) : Prop :=
  ∃ (r : ℕ → ℕ → ℤ) (l : List (ℕ × ℕ)), ∀ i < n, ∀ j < n, M i j = dotL r l i j

private lemma Psd.nonneg {ι : Type} [Fintype ι] {M : ℕ → ℕ → ℤ} {n : ℕ} (h : Psd M n)
    (g : ι → ℕ) (hg : ∀ a, g a < n) : 0 ≤ ∑ a, ∑ b, M (g a) (g b) := by
  obtain ⟨r, l, h⟩ := h
  simp_rw [fun a b => h (g a) (hg a) (g b) (hg b)]
  exact dotL_nonneg r g l

/-- One half-cut `(S, g)`: coefficient of the size of cell `i`. -/
private def cv (S : ℕ → Bool) (g p q : ℕ) (a : Bool) (i : ℕ) : ℤ :=
  iv a * (25 * (iv (Nat.beq i g) * (iv (S p) * iv (S q)) +
    (1 - 2 * iv (S i)) * (iv (S p) * iv (Nat.beq q g)))) - iv (Nat.beq i g)

private lemma cut_sum (c : V → ℕ) (a : V → V → Bool) (s : ℕ → ℤ) (n : ℤ)
    (hn : ∑ i ∈ range 5, s i = n) (hcard : (Fintype.card V : ℤ) = n) (S : ℕ → Bool) (g : ℕ) (hg : g < 5)
    (hcut : s g * n ^ 2 ≤ 25 * (n - 2 * ∑ i ∈ range 5, s i * iv (S i)) *
        (∑ z, ∑ w, iv (S (c z)) * iv (Nat.beq (c w) g) * iv (a z w)) +
      25 * s g * (∑ z, ∑ w, iv (S (c z)) * iv (S (c w)) * iv (a z w))) :
    0 ≤ ∑ z, ∑ w, ∑ i ∈ range 5, s i * cv S g (c z) (c w) (a z w) i := by
  have hg1 : ∑ i ∈ range 5, s i * iv (Nat.beq i g) = s g := by
    interval_cases g <;> simp [Finset.sum_range_succ, iv, nb]
  have h : ∀ z w, ∑ i ∈ range 5, s i * cv S g (c z) (c w) (a z w) i =
      25 * (n - 2 * ∑ i ∈ range 5, s i * iv (S i)) *
        (iv (S (c z)) * iv (Nat.beq (c w) g) * iv (a z w)) +
      25 * s g * (iv (S (c z)) * iv (S (c w)) * iv (a z w)) - s g := by
    intro z w
    rw [← hn, ← hg1]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, cv]
    ring
  simp_rw [h, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard]
  linarith

end Sums


section Sound
variable {V : Type} [Fintype V]

/-- The functional at the tuple `(x, y, z, w)`, for cell sizes `s`. -/
private def Fs (D : Dat) (s : ℕ → ℤ) (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : ℤ :=
  ∑ i ∈ range 5, s i * (sg D c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 + af D i c0 c1 c2 c3 a01 a02 a03 a12 a13 a23)

private def ev (c : V → ℕ) (a : V → V → Bool)
    (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x y z w : V) : ℤ :=
  f (c x) (c y) (c z) (c w) (a x y) (a x z) (a x w) (a y z) (a y w) (a z w)

private lemma T2_lt {p q : ℕ} (hp : p < 5) (hq : q < 5) (b : Bool) : T2 p q b < 50 := by
  cases b <;> simp only [T2, bn, cond] <;> omega
private lemma F2_lt {p : ℕ} (hp : p < 5) (a b : Bool) : F2 p a b < 20 := by
  cases a <;> cases b <;> simp only [F2, bn, cond] <;> omega
private lemma F1_lt {p : ℕ} (hp : p < 5) (a : Bool) : F1 p a < 10 := by
  cases a <;> simp only [F1, bn, cond] <;> omega

private theorem sound (D : Dat) (c : V → ℕ) (hc : ∀ x, c x < 5) (a : V → V → Bool)
    (s : ℕ → ℤ) (hs : ∀ i, s i = ∑ x, iv (Nat.beq (c x) i))
    (hU : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ w, (2 * iv (Wo t (c w) (a x w) (a y w)) - 1))
    (hQ : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ z, ∑ w, qv (Wo t (c z) (a x z) (a y z)) (Wo t (c w) (a x w) (a y w)) (a z w))
    (hα : ∀ x, 0 ≤ ∑ w, (355 - 1000 * iv (a x w)))
    (hirr : ∀ x, a x x = false)
    (hM2 : ∀ t < 50, Psd (D.M2 t) 20) (hM0 : Psd D.M0 50) (hMW : ∀ j < 3, ∀ k < 5, Psd (D.MW j k) 10)
    (hK : ∀ t < 50, 0 ≤ ∑ z, ∑ w, ∑ i ∈ range 5,
      s i * (iv (a z w) * D.K1 t (c z) (c w) i - D.K0 t i)) :
    0 ≤ ∑ x, ∑ y, ∑ z, ∑ w, ev c a (Fs D s) x y z w := by
  have hs0 : 0 ≤ ∑ i ∈ range 5, s i := Finset.sum_nonneg fun i _ => by
    rw [hs]; exact Finset.sum_nonneg fun x _ => iv_nonneg _
  have key : ∀ x y z w, ev c a (Fs D s) x y z w =
      (∑ i ∈ range 5, s i) * ev c a (sg D) x y z w +
      (∑ i ∈ range 5, s i * (D.mu (c x) (c y) (c z) (TB (a x y) (a x z) (a y z)) (c w) -
          D.mu (c x) (c y) (c z) (TB (a x y) (a x z) (a y z)) i)) +
      ∑ i ∈ range 5, s i * (iv (a z w) * D.K1 (T2 (c x) (c y) (a x y)) (c z) (c w) i -
          D.K0 (T2 (c x) (c y) (a x y)) i) := by
    intro x y z w
    simp only [ev, Fs, af, mul_add, Finset.sum_add_distrib, Finset.sum_mul]
    ring
  simp_rw [key, Finset.sum_add_distrib, mass_zero c hc s hs, Finset.sum_const_zero, add_zero,
    ← Finset.mul_sum]
  refine add_nonneg (mul_nonneg hs0 ?_) (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
    hK _ (T2_lt (hc x) (hc y) _))
  have hUU : ∀ t < 2, ∀ x y z, 0 ≤ ∑ w,
      (D.lu t (c x) (c y) (c z) (TB (a x y) (a x z) (a y z)) : ℤ) *
        (iv (okp t (c x) (c y) (a x y)) * (2 * iv (Wo t (c w) (a x w) (a y w)) - 1)) := by
    intro t ht x y z
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    rcases hb : okp t (c x) (c y) (a x y) with _ | _
    · simp [iv]
    · simpa [iv] using hU t ht x y hb
  have hQQ : ∀ t < 2, ∀ x y, 0 ≤ ∑ z, ∑ w,
      (D.lq t (T2 (c x) (c y) (a x y)) : ℤ) * (iv (okp t (c x) (c y) (a x y)) *
        qv (Wo t (c z) (a x z) (a y z)) (Wo t (c w) (a x w) (a y w)) (a z w)) := by
    intro t ht x y
    simp_rw [← Finset.mul_sum]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    rcases hb : okp t (c x) (c y) (a x y) with _ | _
    · simp [iv]
    · simpa [iv] using hQ t ht x y hb
  have hQ1 : ∀ t < 2, ∀ j x y, 0 ≤ ∑ z, ∑ w,
      (D.lq j (T2 (c x) (c y) (a x y)) : ℤ) * (iv (okp t (c x) (c x) false) *
        qv (Wo t (c z) (a x z) (a x z)) (Wo t (c w) (a x w) (a x w)) (a z w)) := by
    intro t ht j x y
    simp_rw [← Finset.mul_sum]
    refine mul_nonneg (Int.natCast_nonneg _) ?_
    rcases hb : okp t (c x) (c x) false with _ | _
    · simp [iv]
    · simpa [iv] using hQ t ht x x (by rw [hirr]; exact hb)
  have hWW : ∀ j < 3, ∀ (g : V → V → ℤ), (∀ x, 0 ≤ ∑ w, g x w) →
      0 ≤ ∑ x, ∑ y, ∑ z, ∑ w, D.MW j (c x) (F1 (c y) (a x y)) (F1 (c z) (a x z)) * g x w := by
    intro j hj g hg
    refine Finset.sum_nonneg fun x _ => ?_
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    exact mul_nonneg ((hMW j hj (c x) (hc x)).nonneg (fun y => F1 (c y) (a x y))
      (fun y => F1_lt (hc y) _)) (hg x)
  have hwt : ∀ t < 2, ∀ x, 0 ≤ ∑ w, iv (okp t (c x) (c x) false) *
      (2 * iv (Wo t (c w) (a x w) (a x w)) - 1) := by
    intro t ht x
    rw [← Finset.mul_sum]
    rcases hb : okp t (c x) (c x) false with _ | _
    · simp [iv]
    · simpa [iv] using hU t ht x x (by rw [hirr]; exact hb)
  simp only [ev, sg, Finset.sum_add_distrib]
  refine add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg ?_ ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_) ?_
  · exact sum4_nonneg (hUU 0 (by norm_num))
  · exact sum4_nonneg (hUU 1 (by norm_num))
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hQQ 0 (by norm_num) x y
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hQQ 1 (by norm_num) x y
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hQ1 0 (by norm_num) 2 x y
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => hQ1 1 (by norm_num) 3 x y
  · exact Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      (hM2 _ (T2_lt (hc x) (hc y) _)).nonneg (fun z => F2 (c z) (a x z) (a y z))
        (fun z => F2_lt (hc z) _ _)
  · have h := hM0.nonneg (fun p : V × V => T2 (c p.1) (c p.2) (a p.1 p.2))
      (fun p => T2_lt (hc _) (hc _) _)
    simp only [Fintype.sum_prod_type] at h
    exact h
  · exact hWW 0 (by norm_num) _ (hwt 0 (by norm_num))
  · exact hWW 1 (by norm_num) _ (hwt 1 (by norm_num))
  · exact hWW 2 (by norm_num) _ hα

/-! ### Symmetrisation -/

private lemma sum_sy (c : V → ℕ) (a : V → V → Bool) (ha : ∀ x y, a x y = a y x)
    (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) :
    ∑ x, ∑ y, ∑ z, ∑ w, ev c a (sy f) x y z w = 24 * ∑ x, ∑ y, ∑ z, ∑ w, ev c a f x y z w := by
  set P : V → V → V → V → ℤ := fun x y z w => ev c a f x y z w with hP
  have hsy : ∀ x y z w, ev c a (sy f) x y z w =
      P x y z w +
      P x y w z +
      P x z y w +
      P x z w y +
      P x w y z +
      P x w z y +
      P y x z w +
      P y x w z +
      P y z x w +
      P y z w x +
      P y w x z +
      P y w z x +
      P z x y w +
      P z x w y +
      P z y x w +
      P z y w x +
      P z w x y +
      P z w y x +
      P w x y z +
      P w x z y +
      P w y x z +
      P w y z x +
      P w z x y +
      P w z y x := by
    intro x y z w
    simp only [hP, ev, sy]
    rw [ha y x, ha z x, ha w x, ha z y, ha w y, ha w z]
  have s01 : ∀ Q : V → V → V → V → ℤ, ∑ x, ∑ y, ∑ z, ∑ w, Q y x z w = ∑ x, ∑ y, ∑ z, ∑ w, Q x y z w :=
    fun Q => Finset.sum_comm
  have s12 : ∀ Q : V → V → V → V → ℤ, ∑ x, ∑ y, ∑ z, ∑ w, Q x z y w = ∑ x, ∑ y, ∑ z, ∑ w, Q x y z w :=
    fun Q => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have s23 : ∀ Q : V → V → V → V → ℤ, ∑ x, ∑ y, ∑ z, ∑ w, Q x y w z = ∑ x, ∑ y, ∑ z, ∑ w, Q x y z w :=
    fun Q => Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  simp_rw [hsy, Finset.sum_add_distrib]
  have h1023 : ∑ x, ∑ y, ∑ z, ∑ w, P y x z w = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P x y z w)
  have h0213 : ∑ x, ∑ y, ∑ z, ∑ w, P x z y w = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P x y z w)
  have h0132 : ∑ x, ∑ y, ∑ z, ∑ w, P x y w z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P x y z w)
  have h2013 : ∑ x, ∑ y, ∑ z, ∑ w, P z x y w = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P y x z w).trans h1023
  have h1032 : ∑ x, ∑ y, ∑ z, ∑ w, P y x w z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P y x z w).trans h1023
  have h1203 : ∑ x, ∑ y, ∑ z, ∑ w, P y z x w = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P x z y w).trans h0213
  have h0312 : ∑ x, ∑ y, ∑ z, ∑ w, P x w y z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P x z y w).trans h0213
  have h0231 : ∑ x, ∑ y, ∑ z, ∑ w, P x z w y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P x y w z).trans h0132
  have h2103 : ∑ x, ∑ y, ∑ z, ∑ w, P z y x w = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P z x y w).trans h2013
  have h3012 : ∑ x, ∑ y, ∑ z, ∑ w, P w x y z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P z x y w).trans h2013
  have h2031 : ∑ x, ∑ y, ∑ z, ∑ w, P z x w y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P y x w z).trans h1032
  have h1302 : ∑ x, ∑ y, ∑ z, ∑ w, P y w x z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P y z x w).trans h1203
  have h0321 : ∑ x, ∑ y, ∑ z, ∑ w, P x w z y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P x w y z).trans h0312
  have h1230 : ∑ x, ∑ y, ∑ z, ∑ w, P y z w x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P x z w y).trans h0231
  have h3102 : ∑ x, ∑ y, ∑ z, ∑ w, P w y x z = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s23 fun x y z w => P z y x w).trans h2103
  have h3021 : ∑ x, ∑ y, ∑ z, ∑ w, P w x z y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P w x y z).trans h3012
  have h2130 : ∑ x, ∑ y, ∑ z, ∑ w, P z y w x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P z x w y).trans h2031
  have h2301 : ∑ x, ∑ y, ∑ z, ∑ w, P z w x y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P y w x z).trans h1302
  have h1320 : ∑ x, ∑ y, ∑ z, ∑ w, P y w z x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P x w z y).trans h0321
  have h3201 : ∑ x, ∑ y, ∑ z, ∑ w, P w z x y = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s12 fun x y z w => P w y x z).trans h3102
  have h3120 : ∑ x, ∑ y, ∑ z, ∑ w, P w y z x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P w x z y).trans h3021
  have h2310 : ∑ x, ∑ y, ∑ z, ∑ w, P z w y x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P z w x y).trans h2301
  have h3210 : ∑ x, ∑ y, ∑ z, ∑ w, P w z y x = ∑ x, ∑ y, ∑ z, ∑ w, P x y z w :=
    (s01 fun x y z w => P w z x y).trans h3201
  linarith

end Sound


/-! ## Section B: packed tables and the Boolean checker -/

private def zz (d : ℕ) : ℤ :=
  cond (Nat.beq (Nat.mod d 2) 0) (Int.ofNat (Nat.div d 2)) (Int.negSucc (Nat.div d 2))
private def ez : ℤ → ℕ
  | .ofNat n => Nat.mul 2 n
  | .negSucc n => Nat.add (Nat.mul 2 n) 1
private lemma zz_ez (x : ℤ) : zz (ez x) = x := by
  rcases x with n | n
  · have h1 : Nat.mod (Nat.mul 2 n) 2 = 0 := Nat.mul_mod_right 2 n
    have h2 : Nat.div (Nat.mul 2 n) 2 = n := Nat.mul_div_cancel_left n (by norm_num)
    simp only [ez, zz, h1, h2]; rfl
  · have h1 : Nat.mod (Nat.add (Nat.mul 2 n) 1) 2 = 1 := by
      change (2 * n + 1) % 2 = 1; omega
    have h2 : Nat.div (Nat.add (Nat.mul 2 n) 1) 2 = n := by
      change (2 * n + 1) / 2 = n; omega
    simp only [ez, zz, h1, h2]; rfl

/-- Digit `i` of `T` in base `2 ^ w`. -/
private def dig (w T i : ℕ) : ℕ := Nat.mod (Nat.shiftRight T (Nat.mul w i)) (Nat.pow 2 w)
private def pk (w : ℕ) (f : ℕ → ℕ) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun k r => Nat.add r (Nat.shiftLeft (f k) (Nat.mul w k))) n
private def gt {α : Type} (d : α) (l : List α) (i : ℕ) : α :=
  List.rec (fun _ => d) (fun a _ ih i => Nat.rec a (fun k _ => ih k) i) l i
private def allB (n : ℕ) (f : ℕ → Bool) : Bool := Nat.rec true (fun k r => f k && r) n
private def bb (f : Bool → Bool) : Bool := f true && f false

private lemma allB_spec {f : ℕ → Bool} : ∀ {n : ℕ}, allB n f = true → ∀ i < n, f i = true
  | 0, _, i, hi => absurd hi (Nat.not_lt_zero i)
  | n + 1, h, i, hi => by
    have h' : (f n && allB n f) = true := h
    rw [Bool.and_eq_true] at h'
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h1 | h1
    · exact allB_spec h'.2 i h1
    · rw [h1]; exact h'.1
private lemma bb_spec {f : Bool → Bool} (h : bb f = true) (b : Bool) : f b = true := by
  rw [bb, Bool.and_eq_true] at h; cases b; exacts [h.2, h.1]

/-- Entries of integer square vectors: base `2 ^ 10`, offset `512`. -/
private def vr (T i : ℕ) : ℤ := (dig 10 T i : ℤ) - 512
/-- Positive and negative parts of `dotL vr l i j`. -/
private def dp (l : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  List.rec 0 (fun p _ r => Nat.add (Nat.mul p.1 (Nat.add (Nat.mul (dig 10 p.2 i) (dig 10 p.2 j)) 262144)) r) l
private def dq (l : List (ℕ × ℕ)) (i j : ℕ) : ℕ :=
  List.rec 0 (fun p _ r => Nat.add (Nat.mul p.1 (Nat.mul 512 (Nat.add (dig 10 p.2 i) (dig 10 p.2 j)))) r) l
private lemma dotL_vr (i j : ℕ) : ∀ l : List (ℕ × ℕ), dotL vr l i j = (dp l i j : ℤ) - (dq l i j : ℤ)
  | [] => by simp [dotL, dp, dq]
  | p :: l => by
    have h1 : dp (p :: l) i j = p.1 * (dig 10 p.2 i * dig 10 p.2 j + 262144) + dp l i j := rfl
    have h2 : dq (p :: l) i j = p.1 * (512 * (dig 10 p.2 i + dig 10 p.2 j)) + dq l i j := rfl
    have h3 : dotL vr (p :: l) i j = (p.1 : ℤ) * (vr p.2 i * vr p.2 j) + dotL vr l i j := by
      simp [dotL]
    rw [h1, h2, h3, dotL_vr i j l]; push_cast; rw [vr, vr]; ring
/-- Zigzag code of `p - q`. -/
private def es (p q : ℕ) : ℕ :=
  cond (Nat.ble q p) (Nat.mul 2 (Nat.sub p q)) (Nat.sub (Nat.mul 2 (Nat.sub q p)) 1)
private lemma zz_es (p q : ℕ) : zz (es p q) = (p : ℤ) - q := by
  rcases h : Nat.ble q p with _ | _
  · have h' : p < q := by
      by_contra hc
      rw [Nat.ble_eq_true_of_le (not_lt.mp hc)] at h; exact absurd h (by simp)
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt h'
    have h1 : es p (p + k + 1) = Nat.add (Nat.mul 2 k) 1 := by
      rw [es, h]; change 2 * (p + k + 1 - p) - 1 = 2 * k + 1; omega
    rw [h1]; have := zz_ez (Int.negSucc k); rw [ez] at this; rw [this, Int.negSucc_eq]; push_cast; ring
  · have h' : q ≤ p := Nat.le_of_ble_eq_true h
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h'
    have h1 : es (q + k) q = Nat.mul 2 k := by
      rw [es, h]; change 2 * (q + k - q) = 2 * k; omega
    rw [h1]; have := zz_ez (Int.ofNat k); rw [ez] at this; rw [this]; push_cast; simp

private def dc (l : List (ℕ × ℕ)) (i j : ℕ) : ℕ := es (dp l i j) (dq l i j)
/-- The packed `n × n` matrix of `dotL vr l`. -/
private def mat (n : ℕ) (l : List (ℕ × ℕ)) : ℕ := pk 56 (fun k => dc l (Nat.div k n) (Nat.mod k n)) (Nat.mul n n)
private def look (n T i j : ℕ) : ℤ := zz (dig 56 T (Nat.add (Nat.mul i n) j))
private def psdB (n T : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  allB n fun i => allB n fun j => Nat.beq (dig 56 T (Nat.add (Nat.mul i n) j)) (dc l i j)

private lemma psdB_spec {n T : ℕ} {l : List (ℕ × ℕ)} (h : psdB n T l = true) : Psd (look n T) n :=
  ⟨vr, l, fun i hi j hj => by
    have h1 := Nat.eq_of_beq_eq_true (allB_spec (allB_spec h i hi) j hj)
    rw [look, h1, dc, zz_es, dotL_vr]⟩

private lemma Psd.comp {M : ℕ → ℕ → ℤ} {n m : ℕ} (h : Psd M n) (g : ℕ → ℕ) (hg : ∀ i < m, g i < n) :
    Psd (fun i j => M (g i) (g j)) m := by
  obtain ⟨r, l, h⟩ := h
  exact ⟨fun T i => r T (g i), l, fun i hi j hj => h _ (hg i hi) _ (hg j hj)⟩

/-- Access by a pair code `T2 c0 c1 a`. -/
private def g3 {α : Type} (d : α) (T : List (List (List α))) (t : ℕ) : α :=
  gt d (gt [] (gt [] T (Nat.div t 10)) (Nat.mod (Nat.div t 2) 5)) (Nat.mod t 2)

/-- Cell set given by a bit mask. -/
private def ms (m p : ℕ) : Bool := Nat.beq (Nat.mod (Nat.shiftRight m p) 2) 1
private def kp (l : List (ℕ × ℕ × ℕ)) (p q i : ℕ) : ℤ :=
  (l.map fun e => (e.2.2 : ℤ) * (25 * (iv (Nat.beq i e.2.1) * (iv (ms e.1 p) * iv (ms e.1 q)) +
    (1 - 2 * iv (ms e.1 i)) * (iv (ms e.1 p) * iv (Nat.beq q e.2.1))))).sum
private def kc (l : List (ℕ × ℕ × ℕ)) (i : ℕ) : ℤ :=
  (l.map fun e => (e.2.2 : ℤ) * iv (Nat.beq i e.2.1)).sum
private def krow (l : List (ℕ × ℕ × ℕ)) : ℕ :=
  pk 56 (fun k => ez (kp l (Nat.div k 25) (Nat.mod (Nat.div k 5) 5) (Nat.mod k 5))) 125
private def kcrow (l : List (ℕ × ℕ × ℕ)) : ℕ := pk 56 (fun k => ez (kc l k)) 5
private def kix (p q i : ℕ) : ℕ := Nat.add (Nat.mul (Nat.add (Nat.mul p 5) q) 5) i

/-- Raw certificate data. `mass` packs `mu` (digits 0..4) and `lu` (digits 5, 6) for each triple type;
`ix` numbers the sorted pair types. -/
private structure Raw where
  mass : List (List (List ℕ))
  lq : List ℕ
  sq2 : List (List (List (List (ℕ × ℕ))))
  ix : List (List (List ℕ))
  sq0 : List (ℕ × ℕ)
  sqW : List (List (List (ℕ × ℕ)))
  cuts : List (List (List (List (ℕ × ℕ × ℕ))))

private def m3 (T : List (List (List ℕ))) (c0 c1 c2 i : ℕ) : ℕ :=
  cond (Nat.ble c0 c1) (dig 56 (gt 0 (gt [] (gt [] T c0) c1) c2) i) 0

private def Raw.t2 (R : Raw) (t : ℕ) : ℕ := g3 0 (R.sq2.map (List.map (List.map (mat 20)))) t
private def Raw.t0 (R : Raw) : ℕ := mat 26 R.sq0
private def Raw.tW (R : Raw) (j k : ℕ) : ℕ := gt 0 (gt [] (R.sqW.map (List.map (mat 10))) j) k
private def Raw.tK (R : Raw) (t : ℕ) : ℕ := g3 0 (R.cuts.map (List.map (List.map krow))) t
private def Raw.tC (R : Raw) (t : ℕ) : ℕ := g3 0 (R.cuts.map (List.map (List.map kcrow))) t

private def Raw.dat (R : Raw) : Dat where
  mu c0 c1 c2 b i := cond (Nat.ble c1 c2) (zz (m3 R.mass c0 c1 c2 (Nat.add (Nat.mul b 7) i))) 0
  lu t c0 c1 c2 b := m3 R.mass c0 c1 c2 (Nat.add (Nat.mul b 7) (Nat.add 5 t))
  lq j t := dig 56 (gt 0 R.lq j) t
  M2 t := look 20 (R.t2 t)
  M0 i j := look 26 R.t0 (g3 25 R.ix i) (g3 25 R.ix j)
  MW j k := look 10 (R.tW j k)
  K0 t i := zz (dig 56 (R.tC t) i)
  K1 t p q i := zz (dig 56 (R.tK t) (kix p q i))

private def Raw.okT (R : Raw) (cp : List (ℕ × ℕ)) : Bool :=
  (allB 50 fun t => psdB 20 (R.t2 t) (g3 [] R.sq2 t)) &&
  ((allB 50 fun t => Nat.blt (g3 25 R.ix t) 26) &&
  (psdB 26 R.t0 R.sq0 &&
  ((allB 3 fun j => allB 5 fun k => psdB 10 (R.tW j k) (gt [] (gt [] R.sqW j) k)) &&
  ((allB 50 fun t => allB 5 fun p => allB 5 fun q => allB 5 fun i =>
    Nat.beq (dig 56 (R.tK t) (kix p q i)) (ez (kp (g3 [] R.cuts t) p q i))) &&
  ((allB 50 fun t => allB 5 fun i => Nat.beq (dig 56 (R.tC t) i) (ez (kc (g3 [] R.cuts t) i))) &&
  (allB 50 fun t => (g3 [] R.cuts t).all fun e =>
    cp.any fun p => Nat.beq p.1 e.1 && Nat.beq p.2 e.2.1))))))

private def isNeg : ℤ → Bool
  | .ofNat _ => false
  | .negSucc _ => true
private lemma isNeg_spec {x : ℤ} (h : isNeg x = true) : x < 0 := by
  rcases x with n | n
  · exact absurd h (by simp [isNeg])
  · exact Int.negSucc_lt_zero n

/-- Colour classes are independent and there is no triangle. -/
private def val4 (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : Bool :=
  !(a01 && Nat.beq c0 c1 || (a02 && Nat.beq c0 c2 || (a03 && Nat.beq c0 c3 ||
    (a12 && Nat.beq c1 c2 || (a13 && Nat.beq c1 c3 || (a23 && Nat.beq c2 c3 ||
    (a01 && a02 && a12 || (a01 && a03 && a13 || (a02 && a03 && a23 || a12 && a13 && a23)))))))))

private def lin (v : List ℕ) (b0 b1 b2 b3 b4 : ℤ) : ℤ :=
  (gt 0 v 0 : ℤ) * b0 + (gt 0 v 1 : ℤ) * b1 + (gt 0 v 2 : ℤ) * b2 + (gt 0 v 3 : ℤ) * b3 + (gt 0 v 4 : ℤ) * b4

private def bt (D : Dat) (i c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : ℤ :=
  sy (sg D) c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 + sy (af D i) c0 c1 c2 c3 a01 a02 a03 a12 a13 a23

private def neg4 (D : Dat) (vs : List (List ℕ)) (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) : Bool :=
  vs.all fun v => isNeg (lin v (bt D 0 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23)
    (bt D 1 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23) (bt D 2 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23)
    (bt D 3 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23) (bt D 4 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23))

/-- All sorted colour quadruples that start with `c0`. -/
private def chk (D : Dat) (vs : List (List ℕ)) (c0 : ℕ) : Bool :=
  allB 5 fun c1 => !Nat.ble c0 c1 || (allB 5 fun c2 => !Nat.ble c1 c2 || (allB 5 fun c3 => !Nat.ble c2 c3 ||
    (bb fun a01 => bb fun a02 => bb fun a03 => bb fun a12 => bb fun a13 => bb fun a23 =>
      !val4 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 || neg4 D vs c0 c1 c2 c3 a01 a02 a03 a12 a13 a23)))


/-! ## Section C: one certified piece refutes every graph whose cell sizes lie in it -/

section Piece
variable {V : Type} [Fintype V]

private lemma sort4 (c : V → ℕ) (P : V → V → V → V → Prop)
    (h01 : ∀ x y z w, P y x z w → P x y z w) (h12 : ∀ x y z w, P x z y w → P x y z w)
    (h23 : ∀ x y z w, P x y w z → P x y z w)
    (hs : ∀ x y z w, c x ≤ c y → c y ≤ c z → c z ≤ c w → P x y z w) : ∀ x y z w, P x y z w := by
  have A1 : ∀ x y z w, c y ≤ c z → c z ≤ c w → P x y z w := by
    intro x y z w h1 h2
    rcases le_total (c x) (c y) with h | h
    · exact hs x y z w h h1 h2
    refine h01 _ _ _ _ ?_
    rcases le_total (c x) (c z) with h' | h'
    · exact hs y x z w h h' h2
    refine h12 _ _ _ _ ?_
    rcases le_total (c x) (c w) with h'' | h''
    · exact hs y z x w h1 h' h''
    · exact h23 _ _ _ _ (hs y z w x h1 h2 h'')
  have A2 : ∀ x y z w, c z ≤ c w → P x y z w := by
    intro x y z w h1
    rcases le_total (c y) (c z) with h | h
    · exact A1 x y z w h h1
    refine h12 _ _ _ _ ?_
    rcases le_total (c y) (c w) with h' | h'
    · exact A1 x z y w h h'
    · exact h23 _ _ _ _ (A1 x z w y h1 h')
  intro x y z w
  rcases le_total (c z) (c w) with h | h
  · exact A2 x y z w h
  · exact h23 _ _ _ _ (A2 x y w z h)

private lemma ev_sy_01 (c : V → ℕ) (a : V → V → Bool) (ha : ∀ x y, a x y = a y x)
    (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x y z w : V) :
    ev c a (sy f) y x z w = ev c a (sy f) x y z w := by
  simp only [ev, sy]; rw [ha y x]; ring
private lemma ev_sy_12 (c : V → ℕ) (a : V → V → Bool) (ha : ∀ x y, a x y = a y x)
    (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x y z w : V) :
    ev c a (sy f) x z y w = ev c a (sy f) x y z w := by
  simp only [ev, sy]; rw [ha z y]; ring
private lemma ev_sy_23 (c : V → ℕ) (a : V → V → Bool) (ha : ∀ x y, a x y = a y x)
    (f : ℕ → ℕ → ℕ → ℕ → Bool → Bool → Bool → Bool → Bool → Bool → ℤ) (x y z w : V) :
    ev c a (sy f) x y w z = ev c a (sy f) x y z w := by
  simp only [ev, sy]; rw [ha w z]; ring

private lemma sy_Fs (D : Dat) (s : ℕ → ℤ) (c0 c1 c2 c3 : ℕ) (a01 a02 a03 a12 a13 a23 : Bool) :
    sy (Fs D s) c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 =
      ∑ i ∈ range 5, s i * bt D i c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 := by
  have h : ∀ i, s i * bt D i c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 =
      sy (fun c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 => s i * (sg D c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 +
        af D i c0 c1 c2 c3 a01 a02 a03 a12 a13 a23)) c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 := by
    intro i; simp only [bt, sy]; ring
  simp_rw [h]
  simp only [sy, Fs, Finset.sum_add_distrib]

private lemma cuts_nonneg (c : V → ℕ) (a : V → V → Bool) (s : ℕ → ℤ) (n : ℤ)
    (hn : ∑ i ∈ range 5, s i = n) (hcard : (Fintype.card V : ℤ) = n) :
    ∀ l : List (ℕ × ℕ × ℕ), (∀ e ∈ l, e.2.1 < 5 ∧
      s e.2.1 * n ^ 2 ≤ 25 * (n - 2 * ∑ i ∈ range 5, s i * iv (ms e.1 i)) *
        (∑ z, ∑ w, iv (ms e.1 (c z)) * iv (Nat.beq (c w) e.2.1) * iv (a z w)) +
      25 * s e.2.1 * (∑ z, ∑ w, iv (ms e.1 (c z)) * iv (ms e.1 (c w)) * iv (a z w))) →
    0 ≤ ∑ z, ∑ w, ∑ i ∈ range 5, s i * (iv (a z w) * kp l (c z) (c w) i - kc l i)
  | [], _ => by simp [kp, kc]
  | e :: l, h => by
    have ih := cuts_nonneg c a s n hn hcard l fun e' he' => h e' (List.mem_cons_of_mem _ he')
    have h0 := h e List.mem_cons_self
    have h1 := cut_sum c a s n hn hcard (ms e.1) e.2.1 h0.1 h0.2
    have h2 : ∑ z, ∑ w, ∑ i ∈ range 5, s i * (iv (a z w) * kp (e :: l) (c z) (c w) i - kc (e :: l) i) =
        (e.2.2 : ℤ) * (∑ z, ∑ w, ∑ i ∈ range 5, s i * cv (ms e.1) e.2.1 (c z) (c w) (a z w) i) +
        ∑ z, ∑ w, ∑ i ∈ range 5, s i * (iv (a z w) * kp l (c z) (c w) i - kc l i) := by
      simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
        Finset.sum_congr rfl fun i _ => ?_
      simp only [kp, kc, cv, List.map_cons, List.sum_cons]
      ring
    rw [h2]
    exact add_nonneg (mul_nonneg (Int.natCast_nonneg _) h1) ih

private lemma val4_true (c : V → ℕ) (a : V → V → Bool)
    (hcell : ∀ x y, a x y = true → c x ≠ c y)
    (htri : ∀ x y z, a x y = true → a x z = true → a y z = true → False) (x y z w : V) :
    val4 (c x) (c y) (c z) (c w) (a x y) (a x z) (a x w) (a y z) (a y w) (a z w) = true := by
  have h1 : ∀ x y, (a x y && Nat.beq (c x) (c y)) = false := by
    intro x y
    rcases h : a x y with _ | _
    · rfl
    · have := hcell x y h
      simp [nb, this]
  have h2 : ∀ x y z, (a x y && a x z && a y z) = false := by
    intro x y z
    by_contra h
    simp only [Bool.not_eq_false, Bool.and_eq_true] at h
    exact htri x y z h.1.1 h.1.2 h.2
  simp only [val4, h1, h2, Bool.false_or, Bool.not_false]

private lemma chk_spec {D : Dat} {vs : List (List ℕ)} (h : ∀ c0 < 5, chk D vs c0 = true)
    {c0 c1 c2 c3 : ℕ} (h0 : c0 < 5) (h1 : c1 < 5) (h2 : c2 < 5) (h3 : c3 < 5)
    (h01 : c0 ≤ c1) (h12 : c1 ≤ c2) (h23 : c2 ≤ c3) (a01 a02 a03 a12 a13 a23 : Bool)
    (hv : val4 c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 = true) :
    neg4 D vs c0 c1 c2 c3 a01 a02 a03 a12 a13 a23 = true := by
  have hb : ∀ {p q : ℕ}, p ≤ q → (!Nat.ble p q) = false := fun h => by
    rw [Nat.ble_eq_true_of_le h]; rfl
  have k1 := allB_spec (h c0 h0) c1 h1
  rw [hb h01, Bool.false_or] at k1
  have k2 := allB_spec k1 c2 h2
  rw [hb h12, Bool.false_or] at k2
  have k3 := allB_spec k2 c3 h3
  rw [hb h23, Bool.false_or] at k3
  have k4 := bb_spec (bb_spec (bb_spec (bb_spec (bb_spec (bb_spec k3 a01) a02) a03) a12) a13) a23
  simpa only [hv, Bool.not_true, Bool.false_or] using k4

private theorem piece (R : Raw) (cp : List (ℕ × ℕ)) (vs : List (List ℕ))
    (hT : R.okT cp = true) (hC : ∀ c0 < 5, chk R.dat vs c0 = true)
    [Nonempty V] (c : V → ℕ) (hc : ∀ x, c x < 5) (a : V → V → Bool)
    (ha : ∀ x y, a x y = a y x) (hirr : ∀ x, a x x = false)
    (hcell : ∀ x y, a x y = true → c x ≠ c y)
    (htri : ∀ x y z, a x y = true → a x z = true → a y z = true → False)
    (s : ℕ → ℤ) (hs : ∀ i, s i = ∑ x, iv (Nat.beq (c x) i)) (n : ℤ)
    (hn : ∑ i ∈ range 5, s i = n) (hcard : (Fintype.card V : ℤ) = n)
    (hU : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ w, (2 * iv (Wo t (c w) (a x w) (a y w)) - 1))
    (hQ : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ z, ∑ w, qv (Wo t (c z) (a x z) (a y z)) (Wo t (c w) (a x w) (a y w)) (a z w))
    (hα : ∀ x, 0 ≤ ∑ w, (355 - 1000 * iv (a x w)))
    (hcut : ∀ p ∈ cp, p.2 < 5 ∧
      s p.2 * n ^ 2 ≤ 25 * (n - 2 * ∑ i ∈ range 5, s i * iv (ms p.1 i)) *
        (∑ z, ∑ w, iv (ms p.1 (c z)) * iv (Nat.beq (c w) p.2) * iv (a z w)) +
      25 * s p.2 * (∑ z, ∑ w, iv (ms p.1 (c z)) * iv (ms p.1 (c w)) * iv (a z w)))
    (hreg : ∀ b : ℕ → ℤ, (∀ v ∈ vs, lin v (b 0) (b 1) (b 2) (b 3) (b 4) < 0) →
      ∑ i ∈ range 5, s i * b i < 0) : False := by
  rw [Raw.okT] at hT
  simp only [Bool.and_eq_true] at hT
  obtain ⟨t2, tix, t0, tW, tK, tC, tcp⟩ := hT
  have hK : ∀ t < 50, 0 ≤ ∑ z, ∑ w, ∑ i ∈ range 5,
      s i * (iv (a z w) * R.dat.K1 t (c z) (c w) i - R.dat.K0 t i) := by
    intro t ht
    have h1 := cuts_nonneg c a s n hn hcard (g3 [] R.cuts t) (by
      intro e he
      have := List.all_eq_true.mp (allB_spec tcp t ht) e he
      obtain ⟨p, hp, hpe⟩ := List.any_eq_true.mp this
      rw [Bool.and_eq_true] at hpe
      have e1 := Nat.eq_of_beq_eq_true hpe.1
      have e2 := Nat.eq_of_beq_eq_true hpe.2
      rw [← e1, ← e2]; exact hcut p hp)
    refine h1.trans_eq (Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun w _ =>
      Finset.sum_congr rfl fun i hi => ?_)
    have hi' := Finset.mem_range.mp hi
    have k1 := Nat.eq_of_beq_eq_true
      (allB_spec (allB_spec (allB_spec (allB_spec tK t ht) _ (hc z)) _ (hc w)) i hi')
    have k2 := Nat.eq_of_beq_eq_true (allB_spec (allB_spec tC t ht) i hi')
    simp only [Raw.dat]
    rw [k1, k2, zz_ez, zz_ez]
  have hsound := sound R.dat c hc a s hs hU hQ hα hirr
    (fun t ht => psdB_spec (allB_spec t2 t ht)) ((psdB_spec t0).comp _ fun i hi => Nat.le_of_ble_eq_true (allB_spec tix i hi))
    (fun j hj k hk => psdB_spec (allB_spec (allB_spec tW j hj) k hk)) hK
  have hneg : ∀ x y z w, ev c a (sy (Fs R.dat s)) x y z w < 0 := by
    apply sort4 c
    · intro x y z w h; rwa [ev_sy_01 c a ha] at h
    · intro x y z w h; rwa [ev_sy_12 c a ha] at h
    · intro x y z w h; rwa [ev_sy_23 c a ha] at h
    · intro x y z w h1 h2 h3
      have h4 := chk_spec hC (hc x) (hc y) (hc z) (hc w) h1 h2 h3 _ _ _ _ _ _
        (val4_true c a hcell htri x y z w)
      rw [ev, sy_Fs]
      refine hreg (fun i => bt R.dat i (c x) (c y) (c z) (c w) (a x y) (a x z) (a x w) (a y z) (a y w) (a z w)) ?_
      intro v hv
      exact isNeg_spec (List.all_eq_true.mp h4 v hv)
  have hsum := sum_sy c a ha (Fs R.dat s)
  have hlt : ∑ x, ∑ y, ∑ z, ∑ w, ev c a (sy (Fs R.dat s)) x y z w < 0 := by
    have : ∀ {f : V → ℤ}, (∀ x, f x < 0) → ∑ x, f x < 0 := fun {f} hf => by
      have := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset V)) (f := f) (g := fun _ => 0)
        Finset.univ_nonempty fun x _ => hf x
      simpa using this
    exact this fun x => this fun y => this fun z => this fun w => hneg x y z w
  rw [hsum] at hlt
  linarith

end Piece


/-! ## Section D: the cell sizes lie in the convex hull of the certified vertices -/

private lemma negd {K E : ℤ} (hK : 0 < K) (h : K * E < 0) : E < 0 := by
  by_contra h'; push Not at h'
  exact absurd h (not_lt.mpr (mul_nonneg hK.le h'))

private lemma comb3 {p q r x y z : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (hr : 0 ≤ r) (h : 0 < p + q + r)
    (hx : x < 0) (hy : y < 0) (hz : z < 0) : p * x + q * y + r * z < 0 := by
  have h1 := mul_nonneg hp (show 0 ≤ -x - 1 by omega)
  have h2 := mul_nonneg hq (show 0 ≤ -y - 1 by omega)
  have h3 := mul_nonneg hr (show 0 ≤ -z - 1 by omega)
  nlinarith

private lemma comb2 {p q x y : ℤ} (hp : 0 ≤ p) (hq : 0 ≤ q) (h : 0 < p + q)
    (hx : x < 0) (hy : y < 0) : p * x + q * y < 0 := by
  have := comb3 hp hq le_rfl (by linarith) hx hy (show (-1 : ℤ) < 0 by norm_num)
  linarith

private lemma regA (n a b A B D x0 x1 x2 x3 x4 : ℤ)
    (hsum : a + b + A + B + D = n) (hn : 0 < n) (hab : a ≤ b) (hhalf : n ≤ 2 * (a + b))
    (hb : 10000 * b < 2632 * n) (hD : 0 ≤ D) (hDB : D ≤ B) (hBA : B ≤ A) (hbA : 2 * (b + A) ≤ n)
    (h0 : 888 * x0 + 987 * x1 + 625 * x2 + 625 * x3 + 625 * x4 < 0)
    (h1 : 592 * x0 + 658 * x1 + 592 * x2 + 329 * x3 + 329 * x4 < 0)
    (h2 : 296 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 33 * x4 < 0)
    (h3 : 3 * x0 + 3 * x1 + 2 * x2 + 2 * x3 + 2 * x4 < 0)
    (h4 : 2 * x0 + 2 * x1 + 2 * x2 + 1 * x3 + 1 * x4 < 0)
    (h5 : 1 * x0 + 1 * x1 + 1 * x2 + 1 * x3 + 0 * x4 < 0)
    (h6 : 987 * x0 + 987 * x1 + 592 * x2 + 592 * x3 + 592 * x4 < 0)
    (h7 : 329 * x0 + 329 * x1 + 296 * x2 + 148 * x3 + 148 * x4 < 0)
    (h8 : 329 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 0 * x4 < 0) :
    a * x0 + b * x1 + A * x2 + B * x3 + D * x4 < 0 := by
  obtain rfl : D = n - a - b - A - B := by linarith
  have hC : 3 * a * x0 + 3 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + (n - a - b) * x4 < 0 := by
    refine negd (K := 528) (by norm_num) ?_
    have e : (528 : ℤ) * (3 * a * x0 + 3 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + (n - a - b) * x4) = (1 * (2632 * n - 10000 * b)) * (3 * x0 + 3 * x1 + 2 * x2 + 2 * x3 + 2 * x4) + (16 * (b - a)) * (888 * x0 + 987 * x1 + 625 * x2 + 625 * x3 + 625 * x4) + (8 * (2 * (a + b) - n)) * (987 * x0 + 987 * x1 + 592 * x2 + 592 * x3 + 592 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h3 h0 h6
  have hP : 4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4 < 0 := by
    refine negd (K := 264) (by norm_num) ?_
    have e : (264 : ℤ) * (4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4) = (1 * (2632 * n - 10000 * b)) * (2 * x0 + 2 * x1 + 2 * x2 + 1 * x3 + 1 * x4) + (16 * (b - a)) * (592 * x0 + 658 * x1 + 592 * x2 + 329 * x3 + 329 * x4) + (16 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 296 * x2 + 148 * x3 + 148 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h4 h1 h7
  have hQ : 2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4 < 0 := by
    refine negd (K := 264) (by norm_num) ?_
    have e : (264 : ℤ) * (2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4) = (1 * (2632 * n - 10000 * b)) * (1 * x0 + 1 * x1 + 1 * x2 + 1 * x3 + 0 * x4) + (16 * (b - a)) * (296 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 33 * x4) + (8 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 0 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h5 h2 h8
  refine negd (K := n + 2 * a - 4 * b) (by linarith) ?_
  have e : (n + 2 * a - 4 * b) * (a * x0 + b * x1 + A * x2 + B * x3 + (n - a - b - A - B) * x4) = (n - 2 * b - 2 * A) * (3 * a * x0 + 3 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + (n - a - b) * x4) + (A - B) * (4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4) + (B - (n - a - b - A - B)) * (2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4) := by ring
  rw [e]
  exact comb3 (by linarith) (by linarith) (by linarith) (by linarith) hC hP hQ

private lemma regB (n a b A B D x0 x1 x2 x3 x4 : ℤ)
    (hsum : a + b + A + B + D = n) (hn : 0 < n) (hab : a ≤ b) (hhalf : n ≤ 2 * (a + b))
    (hb : 10000 * b < 2632 * n) (hD : 0 ≤ D) (hDB : D ≤ B) (hBA : B ≤ A) (hbA : n ≤ 2 * (b + A)) (hA : 1000 * A < 332 * n)
    (h0 : 592 * x0 + 658 * x1 + 592 * x2 + 329 * x3 + 329 * x4 < 0)
    (h1 : 296 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 33 * x4 < 0)
    (h2 : 592 * x0 + 658 * x1 + 625 * x2 + 625 * x3 + 0 * x4 < 0)
    (h3 : 296 * x0 + 329 * x1 + 415 * x2 + 105 * x3 + 105 * x4 < 0)
    (h4 : 296 * x0 + 329 * x1 + 415 * x2 + 210 * x3 + 0 * x4 < 0)
    (h5 : 2 * x0 + 2 * x1 + 2 * x2 + 1 * x3 + 1 * x4 < 0)
    (h6 : 1 * x0 + 1 * x1 + 1 * x2 + 1 * x3 + 0 * x4 < 0)
    (h7 : 125 * x0 + 125 * x1 + 166 * x2 + 42 * x3 + 42 * x4 < 0)
    (h8 : 125 * x0 + 125 * x1 + 166 * x2 + 84 * x3 + 0 * x4 < 0)
    (h9 : 329 * x0 + 329 * x1 + 296 * x2 + 148 * x3 + 148 * x4 < 0)
    (h10 : 329 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 0 * x4 < 0)
    (h11 : 658 * x0 + 658 * x1 + 830 * x2 + 177 * x3 + 177 * x4 < 0)
    (h12 : 329 * x0 + 329 * x1 + 415 * x2 + 177 * x3 + 0 * x4 < 0) :
    a * x0 + b * x1 + A * x2 + B * x3 + D * x4 < 0 := by
  obtain rfl : D = n - a - b - A - B := by linarith
  have hP : 4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4 < 0 := by
    refine negd (K := 264) (by norm_num) ?_
    have e : (264 : ℤ) * (4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4) = (1 * (2632 * n - 10000 * b)) * (2 * x0 + 2 * x1 + 2 * x2 + 1 * x3 + 1 * x4) + (16 * (b - a)) * (592 * x0 + 658 * x1 + 592 * x2 + 329 * x3 + 329 * x4) + (16 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 296 * x2 + 148 * x3 + 148 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h5 h0 h9
  have hQ : 2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4 < 0 := by
    refine negd (K := 264) (by norm_num) ?_
    have e : (264 : ℤ) * (2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4) = (1 * (2632 * n - 10000 * b)) * (1 * x0 + 1 * x1 + 1 * x2 + 1 * x3 + 0 * x4) + (16 * (b - a)) * (296 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 33 * x4) + (8 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 0 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h6 h1 h10
  have hT : 2 * a * x0 + 2 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + 0 * x4 < 0 := by
    refine negd (K := 264) (by norm_num) ?_
    have e : (264 : ℤ) * (2 * a * x0 + 2 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + 0 * x4) = (1 * (2632 * n - 10000 * b)) * (1 * x0 + 1 * x1 + 1 * x2 + 1 * x3 + 0 * x4) + (8 * (b - a)) * (592 * x0 + 658 * x1 + 625 * x2 + 625 * x3 + 0 * x4) + (8 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 296 * x2 + 296 * x3 + 0 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h6 h2 h10
  have hX : 2000 * a * x0 + 2000 * b * x1 + 664 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + (668 * n - 1000 * a - 1000 * b) * x4 < 0 := by
    refine negd (K := 33) (by norm_num) ?_
    have e : (33 : ℤ) * (2000 * a * x0 + 2000 * b * x1 + 664 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + (668 * n - 1000 * a - 1000 * b) * x4) = (1 * (2632 * n - 10000 * b)) * (125 * x0 + 125 * x1 + 166 * x2 + 42 * x3 + 42 * x4) + (2000 * (b - a)) * (296 * x0 + 329 * x1 + 415 * x2 + 105 * x3 + 105 * x4) + (500 * (2 * (a + b) - n)) * (658 * x0 + 658 * x1 + 830 * x2 + 177 * x3 + 177 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h7 h3 h11
  have hU : 1000 * a * x0 + 1000 * b * x1 + 332 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + 0 * x4 < 0 := by
    refine negd (K := 66) (by norm_num) ?_
    have e : (66 : ℤ) * (1000 * a * x0 + 1000 * b * x1 + 332 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + 0 * x4) = (1 * (2632 * n - 10000 * b)) * (125 * x0 + 125 * x1 + 166 * x2 + 84 * x3 + 0 * x4) + (2000 * (b - a)) * (296 * x0 + 329 * x1 + 415 * x2 + 210 * x3 + 0 * x4) + (1000 * (2 * (a + b) - n)) * (329 * x0 + 329 * x1 + 415 * x2 + 177 * x3 + 0 * x4) := by ring
    rw [e]
    exact comb3  (by linarith) (by linarith) (by linarith) (by linarith) h8 h4 h12
  have hLow : 2 * a * x0 + 2 * b * x1 + 2 * A * x2 + (n - a - b - A) * x3 + (n - a - b - A) * x4 < 0 := by
    refine negd (K := 2 * (1000 * b - 168 * n)) (by linarith) ?_
    have e : 2 * (1000 * b - 168 * n) * (2 * a * x0 + 2 * b * x1 + 2 * A * x2 + (n - a - b - A) * x3 + (n - a - b - A) * x4) = (332 * n - 1000 * A) * (4 * a * x0 + 4 * b * x1 + 2 * (n - 2 * b) * x2 + (n - 2 * a) * x3 + (n - 2 * a) * x4) + (2 * A - n + 2 * b) * (2000 * a * x0 + 2000 * b * x1 + 664 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + (668 * n - 1000 * a - 1000 * b) * x4) := by ring
    rw [e]
    exact comb2 (by linarith) (by linarith) (by linarith) hP hX
  rcases lt_or_ge (2 * A) (n - a - b) with hc | hc
  · have hTop : a * x0 + b * x1 + A * x2 + A * x3 + (n - a - b - 2 * A) * x4 < 0 := by
      refine negd (K := 2 * (b - a)) (by linarith) ?_
      have e : 2 * (b - a) * (a * x0 + b * x1 + A * x2 + A * x3 + (n - a - b - 2 * A) * x4) = (n - a - b - 2 * A) * (2 * a * x0 + 2 * b * x1 + (n - 2 * b) * x2 + (n - 2 * b) * x3 + 2 * (b - a) * x4) + (2 * A - n + 2 * b) * (2 * a * x0 + 2 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + 0 * x4) := by ring
      rw [e]
      exact comb2 (by linarith) (by linarith) (by linarith) hQ hT
    refine negd (K := 3 * A - (n - a - b)) (by linarith) ?_
    have e : (3 * A - (n - a - b)) * (a * x0 + b * x1 + A * x2 + B * x3 + (n - a - b - A - B) * x4) = (A - B) * (2 * a * x0 + 2 * b * x1 + 2 * A * x2 + (n - a - b - A) * x3 + (n - a - b - A) * x4) + (B - (n - a - b - A - B)) * (a * x0 + b * x1 + A * x2 + A * x3 + (n - a - b - 2 * A) * x4) := by ring
    rw [e]
    exact comb2 (by linarith) (by linarith) (by linarith) hLow hTop
  · have hTop : a * x0 + b * x1 + A * x2 + (n - a - b - A) * x3 + 0 * x4 < 0 := by
      refine negd (K := 664 * n - 1000 * (n - a - b)) (by linarith) ?_
      have e : (664 * n - 1000 * (n - a - b)) * (a * x0 + b * x1 + A * x2 + (n - a - b - A) * x3 + 0 * x4) = (332 * n - 1000 * A) * (2 * a * x0 + 2 * b * x1 + (n - a - b) * x2 + (n - a - b) * x3 + 0 * x4) + (2 * A - (n - a - b)) * (1000 * a * x0 + 1000 * b * x1 + 332 * n * x2 + (668 * n - 1000 * a - 1000 * b) * x3 + 0 * x4) := by ring
      rw [e]
      exact comb2 (by linarith) (by linarith) (by linarith) hT hU
    refine negd (K := n - a - b - A) (by linarith) ?_
    have e : (n - a - b - A) * (a * x0 + b * x1 + A * x2 + B * x3 + (n - a - b - A - B) * x4) = (n - a - b - A - B) * (2 * a * x0 + 2 * b * x1 + 2 * A * x2 + (n - a - b - A) * x3 + (n - a - b - A) * x4) + (B - (n - a - b - A - B)) * (a * x0 + b * x1 + A * x2 + (n - a - b - A) * x3 + 0 * x4) := by ring
    rw [e]
    exact comb2 (by linarith) (by linarith) (by linarith) hLow hTop


/-! ## Section E: graph counting, half-cuts and the four-colour floor (copied from the parent reductions) -/
section Helpers
private lemma not_adj_of_common_nbr {V : Type} {G : SimpleGraph V}
    (hTF : G.CliqueFree 3) {a b c : V} (hab : G.Adj a b) (hac : G.Adj a c) : ¬ G.Adj b c :=
  not_adj_of_cliqueFree_three hTF hab.symm hac

private def crossEdges {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) : ℕ :=
  ∑ x ∈ A, #(B.filter (G.Adj x))

private lemma crossEdges_eq_sum_ite {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
  simp only [crossEdges, Finset.card_filter]

private lemma crossEdges_comm {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) :
    crossEdges G A B = crossEdges G B A := by
  rw [crossEdges_eq_sum_ite, crossEdges_eq_sum_ite, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
  simp [G.adj_comm]

private lemma crossEdges_self_eq_two_mul_induce {V : Type} [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset V) :
    crossEdges G S S = 2 * (G.induce (S : Set V)).edgeSet.ncard := by
  exact (two_mul_induce_edgeSet_ncard G S).symm

private lemma crossEdges_univ_eq_two_mul {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    crossEdges G Finset.univ Finset.univ = 2 * G.edgeSet.ncard := by
  rw [two_mul_edgeSet_ncard G]
  dsimp only [crossEdges]
  refine Finset.sum_congr rfl fun v _ => (ncard_neighborSet_eq_card_filter G v).symm

private lemma crossEdges_union_left {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hAB : Disjoint A B) :
    crossEdges G (A ∪ B) C = crossEdges G A C + crossEdges G B C := by
  simp only [crossEdges, Finset.sum_union hAB]

private lemma crossEdges_union_right {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hBC : Disjoint B C) :
    crossEdges G A (B ∪ C) = crossEdges G A B + crossEdges G A C := by
  rw [crossEdges_comm, crossEdges_union_left G hBC, crossEdges_comm, crossEdges_comm G C A]

private lemma crossEdges_indep_self {V : Type} [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset V} (hS : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) :
    crossEdges G S S = 0 := by
  rw [crossEdges_eq_sum_ite]
  refine Finset.sum_eq_zero fun x hx => Finset.sum_eq_zero fun y hy => ?_
  simp [hS x hx y hy]

/-- Unified fractional cut for an independent set `I` and disjoint `S` with `2*|S| ≤ n` and
`n ≤ 2*(|I| + |S|)`: forces `2 * |I| * n^2 ≤ 50 * e(I, S) * (n - 2*|S|) + 50 * (2*e(G[S])) * |I|`. -/
private lemma indep_bipartite_cut {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2)
    (I S : Finset V)
    (hdisj : Disjoint I S)
    (hI : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (hS_le : 2 * #S ≤ Fintype.card V)
    (hcov : Fintype.card V ≤ 2 * (#I + #S)) :
    2 * (#I : ℤ) * (Fintype.card V : ℤ) ^ 2 ≤
      50 * (crossEdges G I S : ℤ) * ((Fintype.card V : ℤ) - 2 * (#S : ℤ)) +
      50 * (crossEdges G S S : ℤ) * (#I : ℤ) := by
  set n := Fintype.card V
  by_cases hI0 : #I = 0
  · have hI_empty : I = ∅ := Finset.card_eq_zero.mp hI0
    subst hI_empty; simp [crossEdges]
  · have hI_pos : 0 < #I := Nat.pos_of_ne_zero hI0
    have hIq_pos : (0 : ℚ) < (#I : ℚ) := by exact_mod_cast hI_pos
    have hS_le_q : 2 * (#S : ℚ) ≤ (n : ℚ) := by exact_mod_cast hS_le
    have hcov_q : (n : ℚ) ≤ 2 * ((#I : ℚ) + (#S : ℚ)) := by exact_mod_cast hcov
    let w : ℚ := ((n : ℚ) - 2 * (#S : ℚ)) / (2 * (#I : ℚ))
    have hw0 : 0 ≤ w := div_nonneg (by linarith) (by linarith)
    have hw1 : w ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
    let x : V → ℚ := fun v => if v ∈ S then 1 else if v ∈ I then w else 0
    have hbox : ∀ v, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
      dsimp only [x]; split_ifs <;> constructor <;> linarith
    have hsum : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
      rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I)) (fun v _ hv => by
        simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2])]
      rw [Finset.sum_union hdisj.symm]
      have h1 : ∑ v ∈ S, x v = (#S : ℚ) := by
        trans ∑ _v ∈ S, (1 : ℚ)
        · exact Finset.sum_congr rfl fun v hv => by simp [x, hv]
        · simp
      have h2 : ∑ v ∈ I, x v = (#I : ℚ) * w := by
        trans ∑ _v ∈ I, w
        · exact Finset.sum_congr rfl fun v hv => by
            have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
            simp [x, hv, hvS]
        · simp
      rw [h1, h2]; dsimp only [w]; field_simp [ne_of_gt hIq_pos]; linarith
    have hedge_gt : (n : ℚ) ^ 2 < 25 * (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) := by
      by_contra hle; push Not at hle
      obtain ⟨V', h1, h2⟩ := fractional_sparse_half_half G x hbox hsum hle
      exact absurd h2 (not_le.mpr (hH V' h1))
    have hquad : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
        (crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ) := by
      have houter : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
          ∑ u ∈ S ∪ I, ∑ v ∈ S ∪ I, if G.Adj u v then x u * x v else 0 := by
        rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I))]
        · refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_subset (Finset.subset_univ (S ∪ I))]
          intro v _ hv; simp only [Finset.mem_union, not_or] at hv; simp [x, hv.1, hv.2]
        · intro u _ hu; simp only [Finset.mem_union, not_or] at hu
          exact Finset.sum_eq_zero fun v _ => by simp [x, hu.1, hu.2]
      rw [houter, Finset.sum_union hdisj.symm]
      simp_rw [Finset.sum_union hdisj.symm]
      have hSS : (∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = (crossEdges G S S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast
        exact Finset.sum_congr rfl fun u hu => Finset.sum_congr rfl fun v hv => by simp [x, hu, hv]
      have hSI : (∑ u ∈ S, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_comm G I S, crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have hvS : v ∉ S := Finset.disjoint_left.mp hdisj hv
        simp only [x, hu, hv, hvS, ↓reduceIte, one_mul, mul_ite, mul_one, mul_zero]
      have hIS : (∑ u ∈ I, ∑ v ∈ S, if G.Adj u v then x u * x v else 0) = w * (crossEdges G I S : ℚ) := by
        rw [crossEdges_eq_sum_ite]; push_cast; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun u hu => ?_; rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v hv => ?_
        have huS : u ∉ S := Finset.disjoint_left.mp hdisj hu
        simp only [x, hu, hv, huS, ↓reduceIte, mul_one, mul_ite, mul_zero]
      have hII : (∑ u ∈ I, ∑ v ∈ I, if G.Adj u v then x u * x v else 0) = 0 :=
        Finset.sum_eq_zero fun u hu => Finset.sum_eq_zero fun v hv => by simp [hI u hu v hv]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, hSS, hSI, hIS, hII]; ring
    rw [hquad] at hedge_gt
    have hmul : 2 * (#I : ℚ) * (n : ℚ) ^ 2 <
        2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) := by nlinarith
    have hsimp : 2 * (#I : ℚ) * (25 * ((crossEdges G S S : ℚ) + 2 * w * (crossEdges G I S : ℚ))) =
        50 * (crossEdges G I S : ℚ) * ((n : ℚ) - 2 * (#S : ℚ)) +
        50 * (crossEdges G S S : ℚ) * (#I : ℚ) := by
      dsimp only [w]; field_simp [ne_of_gt hIq_pos]; ring
    rw [hsimp] at hmul
    exact_mod_cast le_of_lt hmul

/-- Exact independent-set / edge-density coupling: for any independent set `I` with `2*|I| < n`,
`4 * n * (n - |I|)^2 < 50 * (n - 2*|I|) * e`. -/
private lemma k_color_subset_Q0 {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 0 < Fintype.card V)
    (hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2) :
    ∀ (k : ℕ), k ≤ 4 →
    ∀ (W : Finset V) (col : V → Fin k),
      (∀ x ∈ W, ∀ y ∈ W, G.Adj x y → col x ≠ col y) →
      Fintype.card V ≤ 2 * #W →
      8 * (#W : ℚ) ^ 2 - 4 * (#W : ℚ) * (Fintype.card V : ℚ) + (Fintype.card V : ℚ) ^ 2 <
        50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
  set n := Fintype.card V
  have hn_pos : (0 : ℚ) < (n : ℚ) := by exact_mod_cast hn
  intro k
  induction k with
  | zero =>
    intro _ W col _ hW
    have hpos : 0 < #W := by omega
    obtain ⟨w, _⟩ := Finset.card_pos.mp hpos
    exact Fin.elim0 (col w)
  | succ k ih =>
    intro hk W col hcol hW
    by_cases hk0 : k = 0
    · subst hk0
      have hind : ∀ u ∈ W, ∀ v ∈ W, ¬ G.Adj u v := fun u hu v hv huv =>
        hcol u hu v hv huv (Fin.ext (by have := (col u).isLt; have := (col v).isLt; omega))
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G W hind (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    by_cases hWeq : 2 * #W = n
    · have h1 := hH (W : Set V) (by rw [Set.ncard_coe_finset]; omega)
      have h1q : ((n : ℚ) ^ 2) < 50 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) := by
        exact_mod_cast h1
      have hWq : 2 * (#W : ℚ) = (n : ℚ) := by exact_mod_cast hWeq
      nlinarith
    have hWgt : n < 2 * #W := by omega
    let M : ℚ := (#W : ℚ) / (n : ℚ)
    let t : ℚ := M - 1 / 2
    have ht_pos : 0 < t := by
      dsimp [t, M]
      rw [sub_pos, lt_div_iff₀ hn_pos]
      have : (n : ℚ) < 2 * (#W : ℚ) := by exact_mod_cast hWgt
      linarith
    have hM_le1 : M ≤ 1 := by
      dsimp [M]; rw [div_le_one hn_pos]
      exact_mod_cast Finset.card_le_univ W
    have ht_le_half : t ≤ 1 / 2 := by dsimp [t]; linarith
    let C : Fin (k + 1) → Finset V := fun i => W.filter (fun v => col v = i)
    let s : Fin (k + 1) → ℚ := fun i => (#(C i) : ℚ) / (n : ℚ)
    let d : Fin (k + 1) → ℚ := fun i => max 0 (t - s i)
    let E : ℚ := ((G.induce (W : Set V)).edgeSet.ncard : ℚ)
    let degC : Fin (k + 1) → ℚ := fun i => (crossEdges G (C i) (W \ C i) : ℚ)
    have hC_ind : ∀ i : Fin (k + 1), ∀ u ∈ C i, ∀ v ∈ C i, ¬ G.Adj u v := by
      intro i u hu v hv huv
      have hu' := Finset.mem_filter.mp hu
      have hv' := Finset.mem_filter.mp hv
      exact hcol u hu'.1 v hv'.1 huv (hu'.2.trans hv'.2.symm)
    have hs_lt_half : ∀ i : Fin (k + 1), s i < 1 / 2 := by
      intro i; by_contra hge; push Not at hge
      have h2 : (n : ℚ) ≤ 2 * (#(C i) : ℚ) := by
        dsimp [s] at hge; rw [le_div_iff₀ hn_pos] at hge; linarith
      have h2n : n ≤ 2 * #(C i) := by exact_mod_cast h2
      obtain ⟨V', hV1, hV2⟩ := sparse_of_indep_ge_half G (C i) (hC_ind i) (by omega)
      exact absurd hV2 (not_le.mpr (hH V' hV1))
    have hsum_card : (∑ i : Fin (k + 1), #(C i)) = #W := by
      have h := Finset.card_biUnion (s := (Finset.univ : Finset (Fin (k + 1)))) (t := C) (by
        intro i _ j _ hij
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]; intro v h1 h2
        exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))
      have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by
        ext v; simp [C]
      rw [hunion] at h; exact h.symm
    have hsum_s : (∑ i : Fin (k + 1), s i) = 1 / 2 + t := by
      dsimp [s, t, M]
      rw [← Finset.sum_div]
      have hq : (∑ i : Fin (k + 1), (#(C i) : ℚ)) = (#W : ℚ) := by exact_mod_cast hsum_card
      rw [hq]; ring
    have hsum_deg : (∑ i : Fin (k + 1), degC i) = 2 * E := by
      have hnat : (∑ i : Fin (k + 1), crossEdges G (C i) (W \ C i)) = crossEdges G W W := by
        have hpart : ∀ i : Fin (k + 1), crossEdges G (C i) (W \ C i) = crossEdges G (C i) W := by
          intro i
          have hsub : C i ⊆ W := Finset.filter_subset _ W
          have hunion : (W \ C i) ∪ C i = W := Finset.sdiff_union_of_subset hsub
          have hdisj : Disjoint (W \ C i) (C i) := Finset.sdiff_disjoint
          conv_rhs => rw [← hunion]
          rw [crossEdges_union_right G hdisj, crossEdges_indep_self G (hC_ind i), add_zero]
        simp_rw [hpart, crossEdges_eq_sum_ite]
        rw [← Finset.sum_biUnion (by
          intro i _ j _ hij
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]; intro v h1 h2
          exact hij ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2))]
        have hunion : (Finset.univ : Finset (Fin (k + 1))).biUnion C = W := by ext v; simp [C]
        rw [hunion]
      rw [crossEdges_self_eq_two_mul_induce] at hnat
      dsimp [degC, E]; exact_mod_cast hnat
    -- Per-color inequality:
    have hper : ∀ i : Fin (k + 1),
        (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) <
          50 * ((s i + d i) * E - t * degC i) := by
      intro i
      let U : Finset V := W \ C i
      have hCsub : C i ⊆ W := Finset.filter_subset _ W
      have hdisjCU : Disjoint (C i) U := Finset.disjoint_sdiff
      have hCU_union : C i ∪ U = W := Finset.union_sdiff_of_subset hCsub
      have hcardCU : #(C i) + #U = #W := by
        rw [← Finset.card_union_of_disjoint hdisjCU, hCU_union]
      have hedgeU : ((G.induce (U : Set V)).edgeSet.ncard : ℚ) = E - degC i := by
        have h1 : crossEdges G W W = crossEdges G U U + 2 * crossEdges G (C i) U := by
          rw [← hCU_union, crossEdges_union_left G hdisjCU, crossEdges_union_right G hdisjCU,
              crossEdges_union_right G hdisjCU, crossEdges_indep_self G (hC_ind i),
              crossEdges_comm G U (C i)]
          omega
        rw [crossEdges_self_eq_two_mul_induce, crossEdges_self_eq_two_mul_induce] at h1
        have hq : 2 * ((G.induce (W : Set V)).edgeSet.ncard : ℚ) =
            2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) + 2 * (crossEdges G (C i) U : ℚ) := by
          exact_mod_cast h1
        dsimp [E, degC, U] at hq ⊢; linarith
      by_cases hst : t ≤ s i
      · -- Branch 1: M - s i <= 1/2, put x = 1 on U and x = (s i - t) / s i on C i
        have hdi : d i = 0 := max_eq_left (by linarith)
        have hsi_pos : 0 < s i := lt_of_lt_of_le ht_pos hst
        let r : ℚ := (s i - t) / s i
        have hr0 : 0 ≤ r := div_nonneg (by linarith) hsi_pos.le
        have hr1 : r ≤ 1 := (div_le_one hsi_pos).mpr (by linarith)
        let x : V → ℚ := fun v => if v ∈ U then 1 else if v ∈ C i then r else 0
        have hbox : ∀ v : V, 0 ≤ x v ∧ x v ≤ 1 := fun v => by
          dsimp [x]; split_ifs <;> constructor <;> linarith
        have hsum_x : (n : ℚ) / 2 ≤ ∑ v : V, x v := by
          have h1 : ∀ v : V, x v = (if v ∈ U then (1 : ℚ) else 0) + (if v ∈ C i then r else 0) := by
            intro v; dsimp [x]
            by_cases hU : v ∈ U
            · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
              simp [hU, hC]
            · simp [hU]
          simp_rw [h1, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
            Finset.sum_const, nsmul_eq_mul, mul_one]
          have hUq : (#U : ℚ) = (#W : ℚ) - (#(C i) : ℚ) := by
            have : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            linarith
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hUq, hWq, hCiq]; dsimp [r]; field_simp [hsi_pos.ne']; linarith
        have hquad_x : (∑ u : V, ∑ v : V, if G.Adj u v then x u * x v else 0) =
            2 * ((E - degC i) + r * degC i) := by
          have hsplit : ∀ u : V, (∑ v : V, if G.Adj u v then x u * x v else 0) =
              x u * ((∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) +
                     r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0)) := by
            intro u
            have h2 : ∀ v : V, (if G.Adj u v then x u * x v else 0) =
                (if v ∈ U then (if G.Adj u v then x u else 0) else 0) +
                (if v ∈ C i then (if G.Adj u v then x u * r else 0) else 0) := by
              intro v; dsimp [x]
              by_cases hU : v ∈ U
              · have hC : v ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
              · by_cases hC : v ∈ C i <;> by_cases hadj : G.Adj u v <;> simp [hU, hC, hadj]
            simp_rw [h2, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter]
            have ha : (∑ v ∈ U, if G.Adj u v then x u else 0) = x u * (∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            have hb : (∑ v ∈ C i, if G.Adj u v then x u * r else 0) =
                x u * r * (∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun v _ => by split_ifs <;> ring
            rw [ha, hb]; ring
          simp_rw [hsplit]
          have houter : ∀ f : V → ℚ, (∑ u : V, x u * f u) = (∑ u ∈ U, f u) + r * (∑ u ∈ C i, f u) := by
            intro f
            have h3 : ∀ u : V, x u * f u =
                (if u ∈ U then f u else 0) + (if u ∈ C i then r * f u else 0) := by
              intro u; dsimp [x]
              by_cases hU : u ∈ U
              · have hC : u ∉ C i := Finset.disjoint_right.mp hdisjCU hU
                simp [hU, hC]
              · by_cases hC : u ∈ C i <;> simp [hU, hC]
            simp_rw [h3, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum]
          rw [houter]
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          have hUU : (∑ u ∈ U, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = 2 * (E - degC i) := by
            rw [← hedgeU]
            have h1 : (crossEdges G U U : ℚ) = 2 * ((G.induce (U : Set V)).edgeSet.ncard : ℚ) := by
              rw [crossEdges_self_eq_two_mul_induce]; push_cast; rfl
            rw [← h1, crossEdges_eq_sum_ite]; push_cast; rfl
          have hUC : (∑ u ∈ U, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_comm, crossEdges_eq_sum_ite]; push_cast; rfl
          have hCU : (∑ u ∈ C i, ∑ v ∈ U, if G.Adj u v then (1 : ℚ) else 0) = degC i := by
            dsimp [degC, U]; rw [crossEdges_eq_sum_ite]; push_cast; rfl
          have hCC : (∑ u ∈ C i, ∑ v ∈ C i, if G.Adj u v then (1 : ℚ) else 0) = 0 := by
            have : crossEdges G (C i) (C i) = 0 := crossEdges_indep_self G (hC_ind i)
            rw [crossEdges_eq_sum_ite] at this; exact_mod_cast this
          rw [hUU, hUC, hCU, hCC]; ring
        have hgt : (n : ℚ) ^ 2 < 25 * (2 * ((E - degC i) + r * degC i)) := by
          by_contra hle; push Not at hle
          obtain ⟨V', hV1, hV2⟩ := fractional_sparse_half_half G x hbox hsum_x
            (by rw [hquad_x]; exact hle)
          exact absurd hV2 (not_le.mpr (hH V' hV1))
        have hmul := mul_lt_mul_of_pos_right hgt hsi_pos
        rw [hdi]
        have hR : 25 * (2 * ((E - degC i) + r * degC i)) * s i = 50 * ((s i + 0) * E - t * degC i) := by
          dsimp [r]; field_simp [hsi_pos.ne']; ring
        linarith
      · -- Branch 2: s i < t, so U = W \ C i has size > n/2 and is k-colorable!
        push Not at hst
        have hdi : d i = t - s i := max_eq_right (by linarith)
        have hU_ge : n ≤ 2 * #U := by
          have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
            have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
            have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
            have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
              dsimp [t, M]; field_simp [hn_pos.ne']; ring
            rw [hdi]; linarith
          have hdi_pos : 0 < d i := by rw [hdi]; linarith
          have : (n : ℚ) ≤ 2 * (#U : ℚ) := by rw [hUq]; nlinarith
          exact_mod_cast this
        -- Construct k-coloring on U by removing color i!
        let colU : V → Fin k := fun v =>
          if hlt : (col v).val < i.val then ⟨(col v).val, by omega⟩
          else if hgt : i.val < (col v).val then ⟨(col v).val - 1, by omega⟩
          else ⟨0, by omega⟩
        have hcolU : ∀ x ∈ U, ∀ y ∈ U, G.Adj x y → colU x ≠ colU y := by
          intro x hx y hy hxy heq
          have hxW : x ∈ W := (Finset.mem_sdiff.mp hx).1
          have hyW : y ∈ W := (Finset.mem_sdiff.mp hy).1
          have hxi : col x ≠ i := fun h => (Finset.mem_sdiff.mp hx).2 (Finset.mem_filter.mpr ⟨hxW, h⟩)
          have hyi : col y ≠ i := fun h => (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨hyW, h⟩)
          have hxyne : col x ≠ col y := hcol x hxW y hyW hxy
          have hval := congrArg Fin.val heq
          dsimp [colU] at hval
          have hxne : (col x).val ≠ i.val := fun h => hxi (Fin.ext h)
          have hyne : (col y).val ≠ i.val := fun h => hyi (Fin.ext h)
          by_cases hxi_lt : (col x).val < i.val <;> by_cases hyi_lt : (col y).val < i.val
          · simp only [hxi_lt, hyi_lt, ↓reduceDIte] at hval; exact hxyne (Fin.ext hval)
          · have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_y, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, ↓reduceDIte] at hval; omega
          · have hgt_x : i.val < (col x).val := by omega
            have hgt_y : i.val < (col y).val := by omega
            simp only [hxi_lt, hyi_lt, hgt_x, hgt_y, ↓reduceDIte] at hval
            exact hxyne (Fin.ext (by omega))
        have hih := ih (by omega) U colU hcolU hU_ge
        rw [hedgeU] at hih
        have hUq : (#U : ℚ) = (1 / 2 + d i) * (n : ℚ) := by
          have h1 : (#(C i) : ℚ) + (#U : ℚ) = (#W : ℚ) := by exact_mod_cast hcardCU
          have hCiq : (#(C i) : ℚ) = s i * (n : ℚ) := (div_mul_cancel₀ _ hn_pos.ne').symm
          have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
            dsimp [t, M]; field_simp [hn_pos.ne']; ring
          rw [hdi]; linarith
        have hih' : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) < 50 * (E - degC i) := by
          rw [hUq] at hih; linarith
        have hmul := mul_lt_mul_of_pos_right hih' ht_pos
        have hsidi : s i + d i = t := by rw [hdi]; ring
        have hL : (n : ℚ) ^ 2 * (1 + 4 * d i + 8 * d i ^ 2) * t =
            (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2) := by
          rw [← hsidi]; ring
        have hR : 50 * (E - degC i) * t = 50 * ((s i + d i) * E - t * degC i) := by
          rw [hsidi]; ring
        linarith
    -- Sum hper over all i : Fin (k + 1)!
    have hsum_per : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) <
        ∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i) :=
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun i _ => hper i)
    let Dsum : ℚ := ∑ i : Fin (k + 1), d i
    have hDsum_nn : 0 ≤ Dsum := Finset.sum_nonneg fun i _ => le_max_left _ _
    have hLHS_simp : (∑ i : Fin (k + 1), 50 * ((s i + d i) * E - t * degC i)) =
        50 * ((1 / 2 - t + Dsum) * E) := by
      simp_rw [← Finset.mul_sum, Finset.sum_sub_distrib, add_mul, Finset.sum_add_distrib,
        ← Finset.sum_mul, ← Finset.mul_sum, hsum_s, hsum_deg]
      dsimp [Dsum]; ring
    have hden_pos : 0 < 1 / 2 - t + Dsum := by
      by_cases hth : t < 1 / 2
      · linarith
      · have hteq : t = 1 / 2 := le_antisymm ht_le_half (not_lt.mp hth)
        have h0 : 0 < d ⟨0, Nat.succ_pos k⟩ := by
          dsimp [d]; rw [lt_max_iff]; right
          have hlt := hs_lt_half ⟨0, Nat.succ_pos k⟩
          change 0 < t - s ⟨0, Nat.succ_pos k⟩
          linarith
        have hle : d ⟨0, Nat.succ_pos k⟩ ≤ Dsum :=
          Finset.single_le_sum (f := d) (fun i _ => le_max_left _ _) (Finset.mem_univ _)
        linarith
    have hsq_sum : 0 ≤ ∑ i : Fin (k + 1), (d i - t / 2) ^ 2 :=
      Finset.sum_nonneg fun i _ => sq_nonneg _
    have hsq_exp : (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) =
        (∑ i : Fin (k + 1), d i ^ 2) - t * Dsum + ((k + 1 : ℕ) : ℚ) * (t ^ 2 / 4) := by
      have h1 : ∀ i : Fin (k + 1), (d i - t / 2) ^ 2 = d i ^ 2 - t * d i + t ^ 2 / 4 := fun i => by ring
      dsimp [Dsum]
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hRHS_ge : (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) ≤
        (1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2) := by
      have hk4 : ((k + 1 : ℕ) : ℚ) ≤ 4 := by exact_mod_cast hk
      have hdiff : ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) -
          (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) =
          (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) + 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by
        rw [hsq_exp]; ring
      have ht3 : 0 ≤ (4 - ((k + 1 : ℕ) : ℚ)) * (2 * t ^ 3) := by positivity
      have ht8 : 0 ≤ 8 * t * (∑ i : Fin (k + 1), (d i - t / 2) ^ 2) := by positivity
      linarith
    have hRHS_eq : (∑ i : Fin (k + 1), (n : ℚ) ^ 2 * (s i + d i + 4 * t * d i + 8 * t * d i ^ 2)) =
        (n : ℚ) ^ 2 * ((1 / 2 + t) + Dsum + 4 * t * Dsum + 8 * t * (∑ i : Fin (k + 1), d i ^ 2)) := by
      dsimp [Dsum]
      simp_rw [← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_s]
    rw [hRHS_eq, hLHS_simp] at hsum_per
    have hcomb : (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) * (1 / 2 - t + Dsum) <
        (50 * E) * (1 / 2 - t + Dsum) := by
      have hn2 : 0 ≤ (n : ℚ) ^ 2 := sq_nonneg _
      nlinarith only [hsum_per, hRHS_ge, hn2]
    have hdiv := lt_of_mul_lt_mul_right hcomb hden_pos.le
    have hWq : (#W : ℚ) = (1 / 2 + t) * (n : ℚ) := by
      dsimp [t, M]; field_simp [hn_pos.ne']; ring
    rw [hWq]; dsimp [E] at hdiv
    have hpoly : 8 * ((1 / 2 + t) * (n : ℚ)) ^ 2 - 4 * ((1 / 2 + t) * (n : ℚ)) * (n : ℚ) + (n : ℚ) ^ 2 =
        (n : ℚ) ^ 2 * (1 + 4 * t + 8 * t ^ 2) := by ring
    rw [hpoly]; exact hdiv


end Helpers

private def rawA : Raw where
  mass := [[[0x2fa95f500000005a51b8f00000000000000000000005f90460000000448f1e1, 0x3d796020000000000000000000003855e1400000059460d2e0000000c23500e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ef18ed00000000000000000000224395be0000001fdab55200000028c5b3ba000000c03a997200000000000000000000000000000000000000000000000042a80e8900000049a6281b0000003cf076d7000000000000000000007a8c2241, 0x37a9a7725000000000000000000005bbf2e430000000a9820ee000001b3418b6500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000819d8db7f000002463cf19b0000014fe2469d00000000000000000003e95457e70000000000000000000000000000000002c9d50b33000000d5c4967a000001818e7130000003502fe37200000000000000, 0x31fdeb3500000000000000000003387daae500000000000000000000933351b0000000b2b238a1000003edaaeaa70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023cb528010000049c43097c0000058c34ad640000065670144e0000000000000000000000000000000000000000000000044aba56d7000000bf2856a7000000000000000000013419c84a000002394aa299, 0x478d55bc60000053d5b7a7800000524f8f866000002f2e4651a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000183059db8000002513e0396000001d530f098000006bead332500000000000000000000000000000000020b926832000002f771768e0000041e0756c0000003fb2c247000000000000000], [0, 0x11ff5e4000000015fc86a000000000000000000000c95ffa00000001109e43600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e71348b00000034c1550700000033bbe6c70000000000000000000028abe60900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022f033a90000002753566d000000212f39d1000000000000000000004202b40b, 0x75da5b471000000b49ad41d00000000000000000001759836d6000003c16d9bed0000000000000000000000000000000006c35fd5c30000000000000000000101618fbc000001ab1b3e1c000002184a5a690000000000000000000000000000000008ad1f6db30000015e3f6f6700000000000000000002972ee3aa0000025c4a022700000000000000000000000000000000059e4f1cc300000000000000000000e5dc4c18000000033818fc00000329e31c41000000000000000000000000000000000451a552af000001f067bec4000002f6b7c6340000052c1bdf9c00000000000000000000000000000000000000000000000819fc12dd0000018e21b06f0000007d9e2f7f000000000000000000038d8fc8f300000000000000000000000000000000089322b6b30000014ca713a900000000000000000002b2a177b4000002464c4faf, 0x73deb81a500000101cb660b0000000eeb8736000000000000000000048797965f0000000000000000000000000000000007ce352b2900000199ad10db000000000000000000001dc996f3000006121130e3000000000000000000000000000000000888311eb5000001697ab4e7000000000000000000026fdd3106000004303600db00000000000000000000000000000000070c0d220100000116d719ed0000000000000000000345e413bb000006ea12703b0000000000000000000000000000000008c3dfcd81000002a30f6e1b000001bdda36ab00000000000000000005b2be4f190000000000000000000000000000000007e28188590000019cee4db70000003e708b990000000000000000000611a104d7000000000000000000000000000000000ac05f4cad000003a41f07e700000230c3a149000000000000000000069372b961, 0x2cf48f789000002049027b50000000000000000000265ab6bf10000085e0772f700000000000000000000000000000000037f220afb0000021887bc81000000000000000000021849a6a90000088844b7d5000000000000000000000000000000000410bfc581000002447eef0b000000000000000000006b57bc6100000845dde4a300000000000000000000000000000000089c3f056b000004bc36d5b2000000000000000000034705a951000008a576fb190000000000000000000000000000000000d46aeb0700000000000000000001fbb03d960000016a7c1fea0000050514dc23000000000000000000000000000000000107f33883000000000000000000022bd4d1180000001f3e54cd000006ae28e461000000000000000000000000000000000000000000000001c23055d60000041df5b45a000003f09730c20000044622911d], [0x5bfed5ee000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x8321ab2f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022a516bf00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000156e3ef860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001878f996000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1db03b714600000000000000000001140dc46e0000c7150d54b600004de877b0d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ffe4c8c39000000000000000000b6300813f10000cc9ed7ff730000ca3c9e4e1b0000000000000000007f3665239d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007416b85c3000000000000000000014e2becea000004db8b36ec0000019f4c0eaf, 0x2e45e27fb00000000000000000000221c781280001bda17ef4e60000b4548bcbcc00000000000000000000000000000000028bd86f1a00000000000000000003e448dc9d0001024403a0700000772943ed12000000000000000000000000000000000e97f70cae000000000000000000019762c8fc0000fbf8f5a75a00007405d8aa5c000061b4a1deb0000000000000000000047299725600000000000000000002e164f4a90000dac913464e00003ae1b4d926000015961818e7000000000000000000bc1a30f1d70000cdf4f870ff0000cb6a48db3b0000000000000000008e1058e43f000025e864b4970000000000000000000000000000000018b3cb6584000016c63da07c0000862fc0b5340000536052f17a000000000000000000000000000000000a009f6869000003c167072200000663704dd000000d0e283d7000000000000000, 0xa804ec3ad10000bdca85581f0000cbc234ec41000151ef0a88540000000000000000000000000000000000000000000000bcfae5687d0000c294eb042f0000c8f286a29b00008c8b76e39c00000000000000000000000000000000000000000000000781229fe9000000000000000000071d62b9410001383902a0060000bd57204fb000005dd2eeab440000000000000000002025bb01c400000129ac6009000003d93f95bf0000f50c9d920c0000000000000000000320ba3b6500000000000000000015b9c9a088000000000000000000026cfbdd890000eccd994b1e00000b2211815f00001e4b3e3cd100000000000000000003d18a2b1a0000000000000000000507637c0000004ef3d5b94600000ff5ecc0500000000000000000000000000000000009462439a50000000000000000000376a27db40000088ebdce0e000006042d0b2f], [0x6848f27a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008208f70000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x636c70950000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a5a8782000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001555ac45f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000056887895000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x56d3c8de010000000000000000000000000000000000000000000000000000000000000000000000000000000000000000172861b9860000000000000000000000000000000000000000000000000000000000000000000000000000000000000000357c26182700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x552fa83e6f00007fda0c0bf900004a6641085900008f99e7a2cc00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014501e6404000000000000000000086083457400000000000000000001298655ea0000f9a24af5640000614da747d200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000092514700000000000000000000000000000000007135bbc140000088ab8f56a00000aedfd56620000046e01a254, 0xc9627c9c730000d0fad515650000deb8d7fcf500016f21e97c9c00000000000000000000000000000000000000000000007f2a40534500007c4b8ec67700008a47fc2c430001066113bab200000000000000000000000000000000000000000000000ee3cc33db000000000000000000068905d5b100013ab6f7ebb60000a33bead0540000615183741b0000000000000000001c8cd3b2280000013176f39a0000080560097b00015550b5cfe400000000000000000007715536630000000000000000000e2739078c00000000000000000001b891f1bf00010f9cc8883a00002460b1d5f400002d9d20264e0000000000000000003756f5417800003401eaddea000030d7cbe1fe00008a52b18a240000000000000000000000000000000000000000000000090a700c2d00000000000000000003b8ea763e000007afb5889a000008162fb19f], [0, 0xdc13194a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007cf8ff5d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ee0328310000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008bc1fdbd000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x5ab6500637000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012462ab3a70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000372f63798800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x648fcf890300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d7af3336600000000000000000000000000000000000000000000000000000000000000000000000000000000000000002ffacfd07700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x9463ded9b10000861537ea2f000097d5f311730000a507887f5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011453ded3e000000000000000000300bcb8339000000000000000000212fcedf3700011da0d5d1660000701d4dc478000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003f6307740000005c30c91380000080fd17fca0000087697455600000000000000]], [[0, 0, 0, 0, 0], [0x462eb5a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x101390d00000001c1265f000000014ce26d0000000000000000000006dcef59, 0x324ed6835000000000000000000004dd00522000001266221d4000002309d7f3b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003b9a530d5000002f52b5c62000003f2ddf0c2000005e856ab66000000000000000000000000000000000000000000000006308c0c6b00000289714889000001e82a88bd0000000000000000000388200cfb, 0x13113f6a00000000000000000002b25ad9f400000408e06faa000005ff21a688000003ed4d61a500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d21493900000bd5e4f8eb00000533f2a3b5000003ec904b850000000000000000000cd70039df000000000000000000000000000000000445839de9000000b49c96cf0000000000000000000131f1b93a00000238737c2f, 0x4b69ed96e00000510765a0c000006010cab2c000003d5bd090e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000545256634000006980a6aa6000008778e91e00000049e2166840000000000000000000000000000000000000000000000021c1b97f4000002ff2b298400000428b59b38000004042b34d600000000000000], [0x1db4d7c70000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e0d9edb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017feaf5f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008b36beea0000000000000000000000000000000000000000000000000000000000000000000000, 0x8a3e64d0000000000000000000000000000000000000000000000000000000000000000000000, 0x1e46f3d9840000000000000000000465e3370b0000248edc1c0400003183c0cbd4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000095a2d87610000180d3aa6ec0000000000000000000296651ee50000291afce3c8000031127a8f2200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bd4aed9a50000048dacc9f300000344d3205900000000000000000005abb86fa1, 0x3235a1e55e000000000000000000086e77a83f000055d9336f34000081f280efde000000000000000000000000000000000f3200342e000000000000000000086dfe000d000044c0f72578000053563f987e000000000000000000000000000000001bf1fb251200000000000000000002817e37a700004368d97d6e00004714ddfcf400000000000000000028d45a737600000079c7c2150000000000000000000554fa60110000231b3c2f2e0000414394282400000000000000000007a7bc6f4c00002dd0b20d27000037c315676100003a065fea7100001c2926ae99000000000000000000000000000000000a2c85d25b00002725974c8700000db1bcefef00000ffeba5047000000000000000000041b4f827300000000000000000000000000000000162349666d00000860c5af33000005c527bb9f0000000000000000000b8347a9a9, 0xa6c0562bf70000b5e02bdbad0000cb048b86bd00007236d77ebf000000000000000000000000000000000000000000000072f554959d000078cfe011670000783c3cf97500000895a797f5000000000000000000000000000000000000000000000006b02cb377000000000000000000005e50e7980000676efd7f9400006610d9a5fc00000000000000000030dec3500600002f5ac12b0b00004a905c7cbd00005984917043000044da12eaf10000000000000000000000000000000003736bcb0100000e16dcb33200000000000000000010edb1b533000018c85cedad00004a8cdc4eee0000000000000000000a97f714450000032b2f7850000000000000000000048909367e00001457ec203800000f42dfe472000000000000000000000000000000000f82e2c9fd00000657ea845b000002d370ac690000000000000000000d8a5942eb], [0x8cbedb160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004b3efe850000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007ec26c8e0000000000000000000000000000000000000000000000000000000000000000000000, 0, 0x264b392536000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009b9eeeffb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011eb2d3a77000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1b52a233fa0000169873a11f000000000000000000281fbda8fc000044f3a9f72c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000746a2651500001d7cb1924400000000000000000002a4c63e0900003342f9edfe00004aa70bb0a200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b42263ba90000042b6010f5000002b95dbfdb000000000000000000072d259193, 0xb65a6581390000fd03818cf10000ca8f3b000700009195367b6300000000000000000000000000000000000000000000007490ac84810000805109088300008814ec16770000233b5d87470000000000000000000000000000000000000000000000000000000000000150d23d37000000de9444bc0000587e0719de0000662e48d30a0000000000000000002f0da6ec97000051aa1dab07000081beae496d000088324ba2f700006f749e753f00000000000000000000000000000000040d9fe179000022942f08aa000000000000000000005962b1ec00000090fb009c0000705af6b49c0000000000000000000715caa50e00000747df7e1a0000032770caf4000000000000000000179fe4fbb800001033748dcc0000000000000000000000000000000000744004450000088e544da600000c4a4f4eae00000e6a07857a00000000000000], [0x43d6c594000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000346f4b14000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000a8bce78c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003adbd0010000000000000000000000000000000000000000000000000000000000000000000000, 0x23a81735000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x220af507da000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005ab9108d8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000018a7d9a9bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2584498e4c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052e39dac10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000126e979ee1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7d4c5f141f00006014aa9a1700006c0e78447d000026d16f87e10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005420314fb000004f5adddf400000000000000000007823e6efe00004e0c4c0cfe00006b266db28e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d1a0a6ef000001fa8e60cb0000004fe3d64600000000000000000007ea328f5f]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0xf4f39b800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001fcbee80f00000006edd22a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004740230000000000000000000000000000000000000000000000000000000000000000000000, 0x1651a62000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000631be3b8000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x9d2b8c8000000000000000000057aad94d5000001d291ef870000012f04e52d00000000000000000002fa74eeeb, 0x19b4cf18a800000c5a07dabd00007f7ec99b0f0000390092684300006cd820e725000044832169ec00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000224dc1c65900000ae4e90aac0001810db8db2d000188d3c4294300018d29821db900000000000000000076214986e3000000000000000000000000000000000c0feb8d5b000001ff3eec03000000000000000000147603f8f200000b8fe5e65c, 0x2633fd396800000fbcff3eb3000008e559d84500002b327605a0000031d24ff3f10000dcec967362000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003530d11aef000015014368a50000622a115469000000000000000000a6204816e70001868951d83a0000fe1366f46000000002b9ca120000000000000000000b0ab67a690000023e0f6559000000000000000000061238dc300000034abbcc13], [0x1689807b9300000843523ac400000000000000000000000000000000000000000000000000000000000000000000000000078879822200000e4925bcd700000000000000000000000000000000000000000000000000000000000000000000000000087fb3607300000d499a5efa00000000000000000000000000000000000000000000000000000000000000000000000000003b25098b00000b1f518eec0000000000000000000000000000000000000000000000000000000000000000000000, 0x22b4e6f992000006c99968f800000000000000000000000000000000000000000000000000000000000000000000000000294a058f6c00000000beb131000000000000000000000000000000000000000000000000000000000000000000000000002a42c6b8cf0000021ff15f70000000000000000000000000000000000000000000000000000000000000000000000000002b29179213000000ec10d3550000000000000000000000000000000000000000000000000000000000000000000000, 0x1f73e0ef610000138d44052e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x729416a5a300007b477fef0300008b84bd560d00004790ee0daa0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001bbb8560c600000f54c8616500000cce95694a000000000000000000087682d813000220118c654400019c1173f5b200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000925735830000004917d741000009f9ddefd1000000000000000000020e9ecf2200001817c4f35200000f1c25cb42, 0x199d0186db50001e1f578201300016a77e70a6f0000bd23f579b60000000000000000000000000000000000000000000001797a6ae6c300015f64e9d53b0000f4e78f1caf0001980cb13c640000000000000000000000000000000000000000000000006f04665d000000000000000000102fff53990002b9b6ab47ea00022db892447c0000532f725a7b00003238c7c9fc0001ae571b93b9000193809c5eb1000186337d7a8f0001180ed6729200000000000000000015f0874ddd0000112c8a2d780000414e64fc340000a14931c30c00000000000000000318799239ca0002a12fc593600000201455399700001d133d89b300025acbe3e8e100028e403dd6eb0001e02e0a0c9d0000ff930bbfa400000000000000000000000000000000000000000000000fa7b2490b00000000000000000004eba4000a0000298a3476620000158c0a7a38], [0x1cd5ec9c9f00000075222900000000000000000000000000000000000000000000000000000000000000000000000000000ea9a663d1000008af57f23c000000000000000000000000000000000000000000000000000000000000000000000000001643cc16ad000007987cc160000000000000000000000000000000000000000000000000000000000000000000000000000593d6d2870000100c91b2a90000000000000000000000000000000000000000000000000000000000000000000000, 0x22973b9a2800000e9c0a1ca6000000000000000000000000000000000000000000000000000000000000000000000000002f2bfbe89a00000511eb39560000000000000000000000000000000000000000000000000000000000000000000000000032d0ad674200000ce0db98c300000000000000000000000000000000000000000000000000000000000000000000000000365c5e2158000002f41c249a0000000000000000000000000000000000000000000000000000000000000000000000, 0x10ed847c4100001e97906e03000000000000000000000000000000000000000000000000000000000000000000000000000002bf5e7a000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4cadca6d4a00001e2ba4e3fa0000000000000000000000000000000000000000000000000000000000000000000000000011426d1a9000000b64a8db7800000000000000000000000000000000000000000000000000000000000000000000000000285a4bb58a000014bf9996b5000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x101d21eff4000020f42bb9520000e9c8fe4e3e00010c3b08eb4800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0341019700000105d2bcee000227bc3bc35f0001df397407c9000230652742e5000018b6afc48a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000144c95200000085cb7c905000002edb38317000000000000000000051ada70e0000005a5ffddad]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0x8e421644400000264a07aa5000000000000000000000000000000000000000000000000000000000000000000000000000016e4e81e000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x9147a66e3000000d54fb9940000000000000000000000000000000000000000000000000000000000000000000000000001d9e5145100000027d13f4c0000000000000000000000000000000000000000000000000000000000000000000000, 0xaff86cf1d0000033aef9ddc000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030fbc109920000140e0b384c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1cce7c5200000000000000000004547cd1f5000000ac5660cb000000000000000000012371334c00000281fe44d3, 0x1a8043087f00001191bc51fa00009fc4b23c6d0000e5d81ef23f000030a6fffe65000026fccc90f1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002877c73d42000015e113184a00014729e86bad0001850d3ac4850000cd4c094f0700005107f57e380000000000000000000027260ef90000000000000000000a8f08dc5f000002c13683e1000000000000000000020a56fae200000824052855], [0x165baccd6300000c42b0c6f7000000000000000000000000000000000000000000000000000000000000000000000000000d81a41d86000010da0cde39000000000000000000000000000000000000000000000000000000000000000000000000000e9e43c9150000121188c1820000000000000000000000000000000000000000000000000000000000000000000000000003062aafce00001cc917a1910000000000000000000000000000000000000000000000000000000000000000000000, 0x2a9f9b67c4000007c0892f5e00000000000000000000000000000000000000000000000000000000000000000000000000376d135ac200000066d2bedb000000000000000000000000000000000000000000000000000000000000000000000000003bbf10cb92000001e4e745e7000000000000000000000000000000000000000000000000000000000000000000000000003580d815b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3a61810afc00000bdb17b34700000000000000000000000000000000000000000000000000000000000000000000000000107daac68d0000124945ffd900000000000000000000000000000000000000000000000000000000000000000000000000239a8d273600001b0d0063d10000000000000000000000000000000000000000000000000000000000000000000000000000df614fdf0000009166a1390000000000000000000000000000000000000000000000000000000000000000000000, 0x14472c82e700000477cf89460000000000000000000000000000000000000000000000000000000000000000000000000000c3514ce8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xf73262f7df00010169195ea100008e73d7774f00003cbbdd776500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014782235240000050c9caf980001e941590e010001edf8e0043500017802ecf881000077de0822a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e83634900000000000000000000000000000000056a20370a0000087558f82e000009097840e80000026227dc9d]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0x833364fb0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000975808e830000096faade8e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x24687241000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000016e3a5f8e9000003fbe2b24c000000000000000000000000000000000000000000000000000000000000000000000000000dc71400bc000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x59c12fc3e0000011069981600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ebc50ec490000225c854a3f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xa1fa111ab000007543cc96300000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002c97cdf725000016d4dc11d4000000000000000000000000000000000000000000000000000000000000000000000000000027f759150000000a879f510000000000000000000000000000000000000000000000000000000000000000000000, 0x38309cac00000008362bb6000000ceeb02e30000067f298eb6000004731cb2da0000048e5fb9e800000000000000]]]
  lq := [0x3e9f3a9f0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000383fef5000000000000000000002f88eced0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000679f40d0000000000000000000009a2e4d1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008e2a8000000000000000000000b5be5d8c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1531d19fb00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000009f5e55f000000000000000000009734139b00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000072239430000000000000000000004a6f6ca000000000000000000005ab77ebd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ee44bf0000000000000000000000000000000000000000000000000000000000000000000000000001920df980, 0x103188eea000000000000000000013ddb4ffd00000000000000000000000000000000000000000000000000000000000000000000000000011876645f000000000000000000000000000000000000000000000000fc968a23000000000000000000000000000000000000000000000000000000000000000000000000000139bf7d020000000000000000000113a83e040000000000000000000000000000000000000000000000000000000000000000a7559c0000000000000000000000000000000000034d0dc2000000000000000000000147433500000000000000000000036dcd5d000000000000000000000000000000000000000000000000000000000000000015562400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x31ee90f4800000000000000000002ef53c3ec000000000000000000000000000000000000000000000000000000000000000000000000000355de5168000000000000000000000000000000000000000000000002cb231c7e0000000000000000000000000000000000002e315a00000000000000000000000000000000033a6cbec600000000000000000002fc7cdddf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fbea4a00000000000000000000000000000000000000000000000004603200000000000000000000000000000000000000064dc60000000000000000000000000000]
  sq2 := [[[[(0xeed21, 0x945f57d6126724390dde8d20280a14832008020280200801ec), (0x176ce2, 0x80df87e1fd672288a1e2941cf73e1d80a08822078020080200), (0xf61fa, 0x991cf73e2874205815f473e15855f27fe0380e008020080200), (0x2eb6, 0x672308cdd88c1fa7f60c8c5eb7b20e805fa802008020080200), (93, 0x8e9f07c217855f67d9ff672008020080200802008020080200), (0x23ae, 0x991d775e236722388de1802008020080200802008020080200)], []], [[(0x642d1, 0x809ce7460f829a46721778db36e200801d1801e8802008b64a), (0xc6d35, 0x93dae6722e791dd7860473ddc789ee802128021d802007d200), (0x8d6c2, 0x87a32882167e65e991fb83e50955f4801cd801cd8020080200), (0x71873, 0x825fb7f1fd6722f901bd971de73a3f80200802008020080200), (732, 0x7822f8c9ea8020080200802008020080200802008020080200)], [(0x32d41, 0x8019c6ee36801ae7221a801ed679f4801d3801f5802008b658), (0x5edb9, 0x802156fe1d8021b6ee048019c8da068020680213802007ca00), (0x566e1, 0x80238752018019c901f68022b7c20f801fb801ff8020080200), (0xf3b, 0x8023278a19802386d1ed8019c9620080200802008020080200), (0x1864, 0x8023b7b6248019c851db802298020080200802008020080200), (0x5fd, 0x8019c95e018025f6ae00802008020080200802008020080200)]], [[(0xc0e1cb, 0x936268ee03992489461180257801ff781fb781fa802008bdaf), (0x20d94b, 0x991f192e299821196a358024c801b087dbe83dc48020083200), (0x244bc8, 0x6724e7f1ef855b8745f0801e2802197ca197d2178020080200), (0xdec8, 0x95d9c77e016c25e84df980201802077f600812008020080200), (385, 0x72664832038e9c97de09801c78020080200802008020080200), (246, 0x992088e63a6aa0a72dbf802008020080200802008020080200), (325, 0x95de87de0c6720080200802008020080200802008020080200)], [(0x45d352, 0x8024f8e5dc8020f6ea1d8023580232801a16799c8020087e3b), (0xb291ba, 0x8022371e0c8023878e1e802648020a801ef799ef802006c600), (0x63c36e, 0x8023a8da168022c889c18022e80264801b96bdb78020080200), (0x461da, 0x80231991ed801ce6a238801f080202801cf83e008020080200), (0xe7e, 0x801b96720580233991fd8020a8020080200802008020080200), (0x602f, 0x801c0695ff8023599200802008020080200802008020080200)]], [[(0xa14070, 0x69dd871dfb801a6801ff671ac69df188a0888a098020074653), (0x3898c2, 0x97e078ce158024c801c397e2199228811be7d5c2802008a200), (0x3520f, 0x991ce8020d8021c801fc7762c869ff829eb819ed8020080200), (285, 0x991c280219801fc802216c2267d9e47b5d9802008020080200), (0x2eb0, 0x991ba7b205802058021c676397cde47de00802008020080200), (0x3c5f, 0x67243851fb801fb801e696dce8361b80200802008020080200), (614, 0x6723083df8801f6801fb97e008020080200802008020080200), (107, 0x711eb671b3801ee80262802008020080200802008020080200), (153, 0x856477f6168019c80200802008020080200802008020080200)], [(0x6c06b8, 0x8023288def8023380221801ff6ea0d801a46719e802008da4c), (0x133e527, 0x801d9865e78019c801e4801ea8d20080213862158020090a00), (0x553325, 0x801bb6ade9801d68019c801cf796398025093e518020080200), (0x255dd, 0x801db671f380213801f78022e96ddd8023b7d2008020080200), (0x5ea8, 0x801d4671f18020a801f28022b98de18023d802008020080200), (0xc08, 0x801e875e1f801eb8020c8022b991b780200802008020080200), (0x167a, 0x8022b94a008020c80209801c66720080200802008020080200), (207, 0x8021a859f0801b5801f4802648020080200802008020080200), (173, 0x801ca7619c8022b80254802008020080200802008020080200), (134, 0x80227991b88020080200802008020080200802008020080200)]], [[(0x936c06, 0x8025b802179823c90e049925793607775f9775f880200891a3), (0x232dd5, 0x8021e801a99921b8e62493a2493e237f9cf7b5d5802008e200), (0x919, 0x801ed80256671ef73dd16d1e46d1d3746317b62c8020080200), (202, 0x80206801ce6e5ed6d5d494df998a6480200802008020080200), (200, 0x801ec801fe849bc7c2037da648020080200802008020080200), (225, 0x80204801e3965f585a21672008020080200802008020080200)], [(0xa46252, 0x8020c802238022f8e5fe802067b5ff801a8671a68020092637), (0x14bceb8, 0x8026480234802317d61380228775f7801da769d98020071200), (0x1880c, 0x8021e802018023b991f7801d36ae03802137a5ed8020080200), (0x792b6, 0x801dc802138022a99214801da731ef801d682a008020080200), (0x2c92, 0x8022e801cd802128add6801c86ca1d80264802008020080200), (0x15984, 0x801f5802028023199206801d26e5f380200802008020080200), (0x85f3, 0x801fc802008022e991ff801cd6be0080200802008020080200), (163, 0x8023b8020d8019c80200802008020080200802008020080200)]]], [[], [[(0x46dbb, 0x6721384de1931d87621680ded7b60480200801fb82a1485212), (0xaccf, 0x71a64991d28fa388e1fb8c24e93a1680200801d487de679a00), (0x83c9, 0x801fe7f9f667226899e3971da76a1e80200802047fa0080200), (0x32ae2, 0x7ea0280a08991d97661e6a222889e480200801fd8020080200), (0x9d35, 0x7d20380e06991d675a1d6a61f87de380200802008020080200), (0x827, 0x6fe14849ea991d8756167761186a0080200802008020080200), (860, 0x6e61a869ea991e17861b76e008020080200802008020080200), (0xc5e, 0x67220881dd991e378e20802008020080200802008020080200), (119, 0x98dbd6b6036723596e00802008020080200802008020080200)], []], [[(0x1d2e69, 0x841e38321b841e083620801ec801be8020085664821a97e9ae), (0x3afb23, 0x705d772dfe671d26f9f2801ac801f5802007be518120182a00), (0x2c21b6, 0x992058b60193a5093a0f8025e8020e8020081da9815ff80200), (0x798b6, 0x671fd752006d1af6c9f1801a2801f2802007ea577ee0080200), (0x9e9d, 0x991f788e008d6579220d802558021080200815b18020080200), (461, 0x875b5745fa67228795f180210802478020070e008020080200), (811, 0x9599c74def6764e7edea802098022a80200802008020080200), (142, 0x6ba648520a92dcb7c20c801b28020080200802008020080200), (0x524, 0x97d9c7ba056ba5e80200802008020080200802008020080200), (366, 0x96de37e20d6720080200802008020080200802008020080200)], [(0x30f3ae, 0x80235991ee801e672a02801f28021d802008fe31801b7709b7), (0x5d4af3, 0x801dc87dff801db8a5db8019c801eb8020091a1d801f586e00), (0x11d02a, 0x8020c7521980254991c28021e8024a802006f5c98020b80200), (0x1771fb, 0x8019f671ff8020295a04801d1801c18020090a358020080200), (0x12f0, 0x801cc7a5ff80211991d9801c58020b802008c6008020080200)]], [[(0x31bc8c, 0x7b9fa7ca08801e8801c4895d487a278020088264801ac7b5af), (0xa9469, 0x72e508ce0380219801ff991f783a048020086dde7960479600), (0x4fa7e0, 0x992228e604802638020398a469621180200829a282a0080200), (0x2c00, 0x992178ce068025c8020992e4b93e0c80200821a98020080200), (547, 0x7664989a03801f0801b3991e38ae15802008de008020080200), (0x697, 0x991b1729f3802098020d6b23d87e0080200802008020080200), (0x431, 0x672578a20780201801f0961b98020080200802008020080200), (667, 0x991d979e00802078020c676008020080200802008020080200), (87, 0x8fa3f99252801f28019d802008020080200802008020080200)], [(0x610382, 0x801ca7060f801dd801c2801ee869ff80200751ce8025f98264), (0x8c0e3c, 0x801de889ed8019c801e6801eb8bdf8802008f218801f586600), (0x2ab385, 0x80251982058025b80258801fc67206802006b1bb801fb80200), (0x1fb25b, 0x801e48e1ee801d3801b98019c6862c80200956368020080200), (0x17dbc, 0x801e970e06801e68020280234991e480200802008020080200), (0x2f92, 0x801df6da01801ed801f5802359920080200802008020080200), (0x42c, 0x801e77b62380231801f6801ce8020080200802008020080200), (105, 0x80225991b98020080200802008020080200802008020080200)]], [[(0x206a18, 0x8023d802238ce368de038ee3b889f8802007d19c7ee208061e), (0x4122d6, 0x80250802099923f93a1298a5091e09802008219f7f6007d600), (964, 0x8022c801eb992259061c912328f60c8020083dc1825ef80200), (0x13ad, 0x802568021098a3d94a1397a5191206802007ed9c8020080200), (245, 0x8021480264709df77df5761ee729f2802006ba008020080200), (236, 0x801f2801ed6a1fd671bf95e009825e80200802008020080200), (151, 0x802318025f6d5dd6cd9c802008020080200802008020080200)], [(0x5b03fb, 0x801cd801c6801c5735f2801f186e0180200771e58025099252), (0xdb967d, 0x80264802318020e75a06802247c20a80200701d9802087ca00), (0x23576a, 0x801b3801b3801cc891f8801b47de1280200992308020980200), (0x41aea2, 0x8020880217802519920a801ec6c9ef80200775ed8020080200), (168, 0x8024d80201801d1872168019c8020080200802008020080200), (150, 0x801c9801f08026480200802008020080200802008020080200)]]], [[], [], [[(0x471485, 0x74655955d8991ce73a3480200802077fa0a829ef805f87e1eb), (0xcb10c, 0x991d675a2e7e204811ee80200801fa73e0c831e98361886200), (0x8cf, 0x7e642909e8991e07822d80200801fe75a14851d089e0080200), (0x66c, 0x991f27ca26895f67da05802008020074626899cd8020080200), (984, 0x7ce5898601825ae67200802008020080200802008020080200)], []], [[(0x1bc9860, 0x671d76fdeb801ba8020c80200766147bdf37c2087f1f57e634), (0x10762e5, 0x8e99c6ce0e8020a801db80200852038020d846107de1188600), (0xb28b39, 0x78a3f9920280205801e68020076a227e5ec7c5f384ded80200), (0x1bf15, 0x72db6671f3801cb8020a802007d6057e2017fe357ce0080200), (0x1ad86, 0x671c86adea801b3802128020075a0c7a5f17b6458020080200), (0x50a, 0x76dce6aded801e3801c6802009924f80200802008020080200), (0xb39, 0x8622a97e108020b801f1802006720080200802008020080200), (661, 0x7e59c795fd8026180200802008020080200802008020080200), (245, 0x83d9c6da2c8020080200802008020080200802008020080200)], [(0x965768, 0x8019c6adf7801cf801de80200815f6801f881242801fb82e3c), (0x2becad, 0x802077f6008022680213802007a1fc8025f949f1801a767200), (0x6b143b, 0x8022887e0c802638022480200671df801ec74de68023680200), (0x5a5, 0x8022c87dfd802328020c80200671d18023e802008020080200), (0x4bc, 0x801cf689e6801e2801d0802009925380200802008020080200), (180, 0x801d771e08801d680204802009920080200802008020080200)]], [[(0x75bce8, 0x8023d801d394a3e9921c8020088e0b92a2c9121d725d4711a7), (0x992ae5, 0x80228801d798dd48a61f80200719f171de2769fb8fa4399200), (0x4d87d9, 0x8023f8022c9199c6f9fe80200859d383e1c8a5ed7821780200), (0x1428c1a, 0x801fa80204802649660980200785f17e9f27a9f48720080200), (0x264147, 0x80260801eb9563392a0c802009861c831fd8019c8020080200), (0x2dda96, 0x801f3802226f5d0671de802009221d7adf079a008020080200), (0x6fc, 0x802148026482600771ea802007b9a681631802008020080200), (0x946, 0x802028022d799b2671e6802008820a77600802008020080200), (0xc1f, 0x801eb801c177dda6e9ed802009924b80200802008020080200), (698, 0x801d0801a99924192e4f802008020080200802008020080200), (368, 0x801e8801df8525999200802008020080200802008020080200), (612, 0x80232801ef8020080200802008020080200802008020080200)], [(0x116218d, 0x80264802218022283a08802007d61b8021a84df5801f56f5ac), (0x66386c, 0x8022080208801f683e17802006f9dd8023793a24801c867200), (0x4b0867, 0x80235802118021b8ca2780200671ca801ed776128021d80200), (0x6a971e, 0x801f7801f6802649522e8020074deb8020a7c5d78020080200), (0x4ae9, 0x801d1801ea802649923a80200715d380200802008020080200), (0x1788, 0x8023180220801ce77de2802008020080200802008020080200), (766, 0x8025c8021d8019c6b600802008020080200802008020080200), (349, 0x801c5801f18026480200802008020080200802008020080200)]]], [[], [], [], [[(0x461574, 0x991e278a2680200801f77ce4791de780a0e839f280e0380deb), (0x53f20, 0x6be4f911d08020080206965c96f6317ddc6979f281a4367200), (0x132686, 0x69651951ca8020080206991ba6f6377da26811f081ddb80200), (0x6aa5, 0x72e49925d78020080200991d47522e7b20e839e28560080200), (0x6539, 0x965ad6b63580200801f86724c931c9821fc7f2118020080200), (0xe8d, 0x991b76fe2d80200801ef70a4a929d38260e866008020080200), (995, 0x991c96b62d80200801ef70a4b925d382627802008020080200), (0x4642, 0x67249925ca8020080205945b66da3180200802008020080200), (101, 0x905de77a1e80200801fd672008020080200802008020080200), (44, 0x962649925380200801a9802008020080200802008020080200)], []], [[(0xe29c65, 0x801ae80229802007f5ff672096fdf07a9ee781fa7fdf17a637), (0x14b07fd, 0x8020a801f480200789f97fa519920889e10851f87d1d975e00), (0x1b080b, 0x801e2801fb80200709f575664992057d1e876e148a1f480200), (0xacc7b9, 0x801f4801e68020087e307cd9c6a5f38120b84a1078e0080200), (0x50c10, 0x801b28020c8020081a1e695cb671ec785ec786368020080200), (0x1624, 0x801d580264802008a1d574a1568dfd755ed72a008020080200), (0x7f4, 0x801f680239802008519c86e587ba0285a32802008020080200), (0x57d, 0x801f3802418020084dee7cdc5671f974a00802008020080200), (574, 0x802128021580200671ae92a369363e80200802008020080200), (868, 0x80223801c2802006ce35829f69920080200802008020080200), (0x504, 0x801d28024380200805b77ee648020080200802008020080200), (150, 0x80209801b6802008ca2d992008020080200802008020080200), (0xb60, 0x801e7802088020080200802008020080200802008020080200)], [(0xb8941b, 0x8025a8021a802008fe3a801e878df98021b881ff801e47259c), (0x406b3a, 0x802328020a802007ee12801c2729e2802309461d801cd67200), (0x8b252b, 0x802468021480200671d98022889211801eb795f78023280200), (0x889ad4, 0x801f680207802008f61c8019c68dca801db7e64b8020080200), (0xf4e, 0x8024180214802009062f8019c671c580200802008020080200), (405, 0x8019c801a78020096a5a802008020080200802008020080200)]]], [[], [], [], [], [[(0x6d2764, 0x80200801dd9921b86e1692a54952078021a869de85616859d7), (0x45e577, 0x802008021a7c9a869e1467a2488de48da2b8d2286f1a567200), (0x10f86f, 0x802008020e7e5ce75a0a73210855f18724c79a157759c80200), (0x1a3c63, 0x802008020274660981e28cd9c672177fa0681a0180a0080200), (0x492fe, 0x80200802037425b96de38bd9c672167fe05816048020080200), (0x2609, 0x802008020877a51945ef88d9c672127c600802008020080200), (0xe3f, 0x80200801fe825a7672037ce5698e0080200802008020080200), (117, 0x80200802017422e8b9e0992008020080200802008020080200), (55, 0x80200802516f5cd7359c802008020080200802008020080200), (207, 0x80200802147cdf367200802008020080200802008020080200)], []]]]
  ix := [[[0, 25], [1, 2], [3, 4], [5, 6], [7, 8]], [[25, 25], [9, 25], [10, 11], [12, 13], [14, 15]], [[25, 25], [25, 25], [16, 25], [17, 18], [19, 20]], [[25, 25], [25, 25], [25, 25], [21, 25], [22, 23]], [[25, 25], [25, 25], [25, 25], [25, 25], [24, 25]]]
  sq0 := [(0x28de46, 0x801c17c2247bd78771ac801d98ba667ca388522c8456c7d1607b978761e478264), (0x539260, 0x80230a12568728a91ac89da16709a4771b07e1b87ee246fa286f22c6ca2489a00), (0x36633, 0x802308b9fa90d8c5e1c06c200b0a40aba68a5a446718e7c18c6e20e8d1da80200), (0x4be40, 0x80237871d88ca12749a066211b0a6a8f228912426719c6123a7e2448720080200), (0x1f3a21, 0x8021ab227a836b49ba4a8b1dd701e25d19e6399c8c9fe5da6c7d2a28020080200), (0x29a5, 0x80215619807b6728d94c5823aa627c7ea068225c6a1d063ac89b2008020080200), (0x730, 0x8022f749b488204751be6ba2aaaa4c9622e97250671c26f232802008020080200), (108, 0x80231b22828d9f26da1c819c4781ac6d9bcaea008020080200802008020080200), (42, 0x80211769e2709e27e156671fd6aa1681ac8802008020080200802008020080200), (37, 0x801cb5099a7f15267a768e9f4872c880200802008020080200802008020080200), (29, 0x8025e4e15a94e0080200802008020080200802008020080200802008020080200), (132, 0x801ce8423a8020080200802008020080200802008020080200802008020080200)]
  sqW := [[[], [(0x18fda8, 0x72a336ee646fa3b801d7779dc), (0xad3a7, 0x7a60c79e18991c5802047fa00), (0x120c5c, 0x6724e89deb8260f801e480200), (0x58cd, 0x87dee861e8672388020080200), (999, 0x67249945a4932008020080200), (0x6a7, 0x961ae67255802008020080200), (318, 0x73def99200802008020080200)], [(0x5753e, 0x79d9c9524a801e682df486a1d), (0x1a462e, 0x681e96720c8021b68e2c87200), (0x925, 0x695f7671fc802147163180200), (0xc1d, 0x90ddc99209801d39360080200), (0x4524, 0x829fd80200802008020080200)], [(0xd9c78, 0x7019f802347f1ea6edcd99259), (0x41dd3c, 0x909fc801eb99204909e17b600), (0x1e95, 0x901f6801ef992088b5df80200), (0xce9, 0x8ede7801dc991f69120080200), (284, 0x8ce42802276a99c8020080200), (0x6f8, 0x80a0d8020173a008020080200), (343, 0x6c59c8025d802008020080200), (0x33f4, 0x7da0380200802008020080200)], [(0x18c099, 0x801e98523c8662f8c21e671b4), (0x2f3b3c, 0x801f1991fa98def969e277600), (0x12fc59, 0x8020f75de9671bd8664780200), (0x71f, 0x801fe991d5975c798e0080200), (334, 0x801e96c9b693e648020080200)]], [[(0x33eed3, 0x6ba6469a5069e3b779dc801d4), (0x114286, 0x6ea619019c6d2407b9ef80200), (0x10b4de, 0x686648a9e498dac8020080200), (0x8ee44, 0x6926189de7991ab8020080200), (0x13b2, 0x929a76be6478a008020080200), (363, 0x789e999200802008020080200)], [], [(0x270718, 0x991ba975d1801ff8f64f8d9b5), (0xef824, 0x695e16fe038022b8962067200), (383, 0x6721073228802116ee0080200), (0x498, 0x7e1f78b632801d98020080200), (0x3d54, 0x7da0380200802008020080200)], [(0x52ff9f, 0x6ca2e8020067215739c47764e), (0x29a48d, 0x93a2c801c594a276fdcf99200), (0x995, 0x7f264801ea7ba506adb880200), (137, 0x8b631802306f59c8020080200), (312, 0x84df8801eb992008020080200), (202, 0x6e59c8025c802008020080200), (0x3458, 0x7da0380200802008020080200)], [(0x6cfa43, 0x802106de196720f739d07ba41), (0x4193be, 0x8021d769f8709f18fe1867200), (0x132c83, 0x802287ad9c76da397a5180200), (273, 0x801e8711b59925b8020080200), (613, 0x801d58d20c992008020080200), (321, 0x8021767200802008020080200)]], [[], [], [(0x10d3, 0x671e16fe058020a779f56fe56), (739, 0x9221b92a18801d6991cc7a200), (1, 0x74df7735f4802496720080200)], [(0xfec, 0x99217801dc91e0b8c5fd8e1c5), (3, 0x6d1f3802267520180a2167200), (2, 0x671e0802246edf36924080200), (1, 0x70df5802327ca116720080200)], [(0xfe2, 0x80219671e76a5f77460671a46), (7, 0x802027860b79e0f8661167200), (1, 0x801dc9923b97a2a87da780200)]]]
  cuts := [[[[(28, 0, 0x2544114), (10, 2, 0x2fc823), (5, 3, 0x51409), (17, 3, 0x2fd41e2), (5, 4, 0x945695), (9, 4, 0x118bc89)], []], [[(2, 0, 0x1f1258e), (6, 0, 0x38a7e), (28, 0, 0x6fd7b25), (1, 1, 0x3fa44ce), (28, 1, 0x8e94ef), (9, 2, 0x4f8d1a), (17, 2, 0x11ed5ad), (10, 2, 0x16503f), (17, 3, 0x39d0677), (18, 3, 0xbf98e3), (5, 4, 0xee6392), (9, 4, 0x19ca10f)], [(28, 0, 0x3c83b08), (28, 1, 0x10d71f4), (9, 2, 0x1facd28), (10, 2, 0x38b1681), (18, 2, 0x3329fdd), (5, 3, 0x1176b88), (6, 3, 0x2b78fe8), (18, 3, 0x3556274), (5, 4, 0xf2e66e), (6, 4, 0x2d8e6cd), (10, 4, 0x2c20875)]], [[(24, 0, 0x4ac6d7), (28, 0, 0x2028fa9fd), (28, 1, 0x93c334ab), (9, 2, 0x64a71172), (17, 2, 0xcc099fda), (10, 2, 0x51380d8), (18, 2, 0x29c9b946), (5, 3, 0x642be6ac), (17, 3, 0xee7d5621), (6, 3, 0x1169713e), (18, 3, 0x4f4ca2da), (5, 4, 0x127d0c3d1), (9, 4, 0x13a41879b), (6, 4, 0x97a0e135), (10, 4, 0x89502c1b)], [(2, 0, 0xef5981), (28, 0, 0x172551432), (1, 1, 0x2bda4f), (28, 1, 0xbb81b144), (9, 2, 0xef1d87e), (17, 2, 0x149ad39), (5, 3, 0xe76adb7), (17, 3, 0x187c4338), (18, 3, 0xa3d0026), (5, 4, 0x5d10d130), (9, 4, 0x65d88f2a), (6, 4, 0x6fbd8035), (10, 4, 0x395734ba)]], [[(28, 0, 0x278315865), (28, 1, 0xcfc8dbf9), (9, 2, 0x757d29a2), (17, 2, 0xcc7f5075), (10, 2, 0x13f6f43), (18, 2, 0x206f52a7), (5, 3, 0x78bc602a), (17, 3, 0xf0ba26e5), (6, 3, 0xef29548), (18, 3, 0x4803bd37), (5, 4, 0x1149e8ac1), (9, 4, 0x126cccb8c), (6, 4, 0x96553379), (10, 4, 0xb5ca92ad)], [(28, 0, 0x1d2dd3aa4), (28, 1, 0xdf357f00), (17, 2, 0xc1443a5), (10, 2, 0x1eea4f9), (5, 3, 0x26f4a8f), (17, 3, 0x1d14b00b), (6, 3, 0x50ef0b3), (5, 4, 0x529eedd3), (9, 4, 0x53c5c98e), (6, 4, 0x6f4fcc45), (10, 4, 0x5844b7de)]], [[(28, 0, 0x320a78c9a), (28, 1, 0x12565bb76), (9, 2, 0x5278a115), (17, 2, 0xa87a2f62), (10, 2, 0x5ace41), (18, 2, 0x18bf78ad), (5, 3, 0x6d0bd90a), (17, 3, 0xee4f4c9b), (6, 3, 0x8128a9c), (18, 3, 0x413b543a), (5, 4, 0xc4ac18a2), (9, 4, 0xd9836749), (6, 4, 0x259d84e7), (10, 4, 0x570b7c6c)], [(28, 0, 0x26547720f), (28, 1, 0x10e6f345f), (5, 3, 0x1cf3632e), (17, 3, 0x28c5aac4), (6, 3, 0x69985d5), (5, 4, 0x1bc1e814), (9, 4, 0x13010419), (6, 4, 0xe00c145)]]], [[], [[(28, 0, 0x3e4aa68), (28, 1, 0x7632bb), (17, 2, 0x98b2de), (18, 2, 0x83f114), (18, 3, 0x156c5eb), (6, 4, 0x6c3cb0), (10, 4, 0x8a9292)], []], [[(28, 0, 0x1ff5aaafe), (28, 1, 0x96157c9c), (9, 2, 0x676b1067), (17, 2, 0xc55673a9), (18, 2, 0x31149b7d), (5, 3, 0x6699a73e), (17, 3, 0xe8a50f27), (6, 3, 0xc6c40a4), (18, 3, 0x53536c56), (5, 4, 0x11fbf42c2), (9, 4, 0x1366391fb), (6, 4, 0x9ebc5aa6), (10, 4, 0x8c8e80ca)], [(24, 0, 0x111c23), (28, 0, 0x13852549b), (1, 1, 0x2a1034f), (28, 1, 0x96cabebb), (9, 2, 0x1540313), (17, 2, 0xe0992a3), (18, 2, 0x2d68b0df), (5, 3, 0xc973681), (17, 3, 0x50800f0), (6, 3, 0xc6c40a4), (18, 3, 0x4b388b03), (5, 4, 0x664ab5a8), (9, 4, 0x4e91f5b1), (6, 4, 0x9b107007), (10, 4, 0x9bec9f41)]], [[(28, 0, 0x27800cb2e), (28, 1, 0xd0dd2978), (9, 2, 0x75b610f0), (17, 2, 0xcacfc3df), (18, 2, 0x23597f66), (5, 3, 0x78a033e7), (17, 3, 0xeddab25b), (6, 3, 0xde3c2ed), (18, 3, 0x4994d476), (5, 4, 0x111aa4df7), (9, 4, 0x125797d53), (6, 4, 0x992d76c8), (10, 4, 0xb675b5c8)], [(28, 0, 0x196826424), (1, 1, 0x3b6aaa8), (28, 1, 0xc7f2e94b), (9, 2, 0x123a1f9), (10, 2, 0x6749795), (18, 2, 0xec4984c), (5, 3, 0xedbcdde), (17, 3, 0x96b22b8), (6, 3, 0x1448f3da), (18, 3, 0x32f5ac21), (5, 4, 0x5d0d29cd), (9, 4, 0x5615adff), (6, 4, 0x6d880e4e), (10, 4, 0x9fde40c7)]], [[(28, 0, 0x31cd2e67c), (28, 1, 0x122a7153a), (9, 2, 0x528bb890), (17, 2, 0xa13143c2), (18, 2, 0x1a0588fc), (5, 3, 0x6cb8d683), (17, 3, 0xed093380), (6, 3, 0x8305e64), (18, 3, 0x40a1c37f), (5, 4, 0xbc3e739a), (9, 4, 0xda642a26), (6, 4, 0x26e65688), (10, 4, 0x55979ff3)], [(28, 0, 0x23dc31279), (28, 1, 0x11e96b39f), (18, 2, 0x1a52486), (5, 3, 0xc761994), (17, 3, 0x24cde70), (6, 3, 0x1e94d8a7), (18, 3, 0x51c3b937), (5, 4, 0x19293d9c), (9, 4, 0x388aaaa), (6, 4, 0xea6acab), (10, 4, 0x66e24bde)]]], [[], [], [[(2, 0, 0x17edfb), (24, 0, 0x2cde40), (28, 0, 0x1fe022370), (28, 1, 0x90f8a3c6), (9, 2, 0x66eb4030), (17, 2, 0xc91943b1), (18, 2, 0x2b5600c7), (5, 3, 0x667b9cde), (17, 3, 0xe7d51390), (6, 3, 0xc77b6c1), (18, 3, 0x5317a88c), (5, 4, 0x124432da7), (9, 4, 0x135c02b63), (6, 4, 0x9909fe36), (10, 4, 0x8d627f55)], []], [[(28, 0, 0x4a2f49da4), (28, 1, 0x1c7d25dcd), (9, 2, 0xfa6c540e), (17, 2, 0x17789824b), (10, 2, 0x47cee089), (18, 2, 0x6be16c1a), (5, 3, 0xfc3c115b), (17, 3, 0x1be0d658c), (6, 3, 0x620f7d72), (18, 3, 0xb26e9cfd), (5, 4, 0x21a0ebb0f), (9, 4, 0x243eaa25e), (6, 4, 0x14f84d817), (10, 4, 0x15a2aacc9)], [(12, 0, 0x49dde23), (28, 0, 0x8514dab), (17, 1, 0x21ff912), (9, 2, 0x9321500e), (17, 2, 0x332a652da), (10, 2, 0x3f78a878), (18, 2, 0x2563080a0), (5, 3, 0xa1ca880c), (17, 3, 0x2345cc0b8), (6, 3, 0x51fc411f), (18, 3, 0x182dd299b), (5, 4, 0x43115a8b6), (9, 4, 0x323a3a2b0), (6, 4, 0x3905d4f81), (10, 4, 0x293e0a350)]], [[(28, 0, 0x51bb0f1a5), (28, 1, 0x1ca98bdd8), (9, 2, 0xb0fa3f46), (17, 2, 0x167888f91), (10, 2, 0x45517de), (18, 2, 0x4fefd6ef), (5, 3, 0xc9f14079), (17, 3, 0x1d83d9fdf), (6, 3, 0x1807ada5), (18, 3, 0x8dce9b95), (5, 4, 0x1dee6a55a), (9, 4, 0x2149730da), (6, 4, 0xcb3b5be3), (10, 4, 0xdea5c817)], [(24, 0, 0xa992723), (9, 2, 0x4225aeedd), (17, 2, 0x109f1b36), (10, 2, 0x224d3f3b3), (18, 2, 0x3c5083a), (5, 3, 0x42bf9330d), (17, 3, 0x1a05232e), (6, 3, 0x2fd5ff79c), (18, 3, 0x6db12a7b), (5, 4, 0x17f83905a), (9, 4, 0x17e9daf6b), (6, 4, 0x8514b477), (10, 4, 0x11eba10f)]]], [[], [], [], [[(2, 0, 0x16b0ec), (28, 0, 0x273a1c9a6), (1, 1, 0x9e5a3), (28, 1, 0xd023bf62), (9, 2, 0x749bf08e), (17, 2, 0xc7ea45e5), (10, 2, 0x2e56d3b), (18, 2, 0x1fb05abf), (5, 3, 0x775751b7), (17, 3, 0xefae3cb9), (6, 3, 0x10ccd635), (18, 3, 0x463698e6), (5, 4, 0x10f6d09a8), (9, 4, 0x127a1864e), (6, 4, 0x95c4c13e), (10, 4, 0xb3c5477c)], []], [[(2, 0, 0x4918f2), (6, 0, 0xf04c2), (28, 0, 0x594fea8f9), (28, 1, 0x1f286a41c), (9, 2, 0xc3b42c55), (17, 2, 0x167d007b5), (10, 2, 0x3478f43), (18, 2, 0x3b3d0691), (5, 3, 0xe13543b9), (17, 3, 0x1e273e879), (6, 3, 0x1a672f9c), (18, 3, 0x845b67b7), (5, 4, 0x1caab873d), (9, 4, 0x208382dc2), (6, 4, 0xbe138737), (10, 4, 0x107967313)], [(28, 0, 0x12f2139b), (9, 2, 0x505d7cc42), (17, 2, 0x1577544f7), (10, 2, 0x356e00f3d), (18, 2, 0xd23ddb72), (5, 3, 0x3f357103a), (17, 3, 0x95f218bd), (6, 3, 0x283401221), (18, 3, 0xefe4eb44), (5, 4, 0xaf905e47), (9, 4, 0xce5c73b4), (6, 4, 0x7b3b47c2), (10, 4, 0x15f153be7)]]], [[], [], [], [], [[(28, 0, 0x31eadba96), (28, 1, 0x11f44f2ad), (9, 2, 0x5290381b), (17, 2, 0x9f05096b), (10, 2, 0x20b9162), (18, 2, 0x18825ee0), (5, 3, 0x6cdb718f), (17, 3, 0xf4418ebc), (6, 3, 0x95894b3), (18, 3, 0x38324cdf), (5, 4, 0xbac05d10), (9, 4, 0xe195b0b5), (6, 4, 0x257daf60), (10, 4, 0x4df9f9cf)], []]]]
private def cpA : List (ℕ × ℕ) := [(1, 1), (2, 0), (5, 3), (5, 4), (6, 0), (6, 3), (6, 4), (9, 2), (9, 4), (10, 2), (10, 4), (12, 0), (17, 1), (17, 2), (17, 3), (18, 2), (18, 3), (24, 0), (28, 0), (28, 1)]
private def vsA : List (List ℕ) := [[888, 987, 625, 625, 625], [592, 658, 592, 329, 329], [296, 329, 296, 296, 33], [3, 3, 2, 2, 2], [2, 2, 2, 1, 1], [1, 1, 1, 1, 0], [987, 987, 592, 592, 592], [329, 329, 296, 148, 148], [329, 329, 296, 296, 0]]

private def rawB : Raw where
  mass := [[[0x1035fb000000000e49c30000000022674f, 0x23b6d0000000010067f000000004ce237000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c6ef0000000000000000000000000000000000000000000000000032249f000000001e5c270000000093ad4d00000000000000000000000000000000000046156a0000000046156a000000001bdcc00000000037251c00000000000000, 0x11e00800000000000000000000000000000000000000000000000002c0bff6000000096517a2000000065c4b4400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002fb5e9700000002fb5e97000000000000000000000701fa3a000000034750be0000000000000000000000000000000000004080f7000000004080f70000000073b0290000000033e1ca00000000000000, 0x1809d70000000000000000000002ccee4400000006834ac400000006e8541e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296cfab0000000296cfab000000006e48ee000000081332920000000000000000000000000000000000000000000000000055ae000000000055ae000000000000000000000000aae45000000000519c64, 0x61c6db900000005650f5500000002a261930000000007ea0c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cae9f6000000090f94f800000004063d0400000000000000000000000000000000000050b4100000000050b410000000000000000000000073eb46000000002309e8], [0, 0x5ff14000000001d4734000000002fe7590000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c563d00000000000000000000002a21290000000003219d000000006831db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000248d6a00000000248d6a000000000000000000000021c622000000000ebc6b, 0x2d3cdc900000002d3cdc900000000fe98b1000000000000000000000295489900000000000000000000000000000000000007e7320000000000000000000000269d5900000001c00abe00000001401bc4000000000000000000000000000000000000452a5e00000000452a5e00000000204113000000003ebb2600000000000000000000000000000000000000000000000003eb75c30000000400c4c10000000217286d00000000000000000000027eadf3000000000000000000000000000000000002be32cd000000026f786700000000c6fb1100000000000000000000023bb0a90000000000000000000000000000000000005e7f44000000006764040000000000000000000001e2b3ec00000001a8196c00000000000000000000000000000000000030e06b0000000030e06b000000009052b700000000000000000000004cada9, 0x1188dd50000000125f5a1000000017417fc00000000000000000000010404290000000000000000000000000000000000004e249100000000582069000000000000000000000139ab1a0000000071a33c00000000000000000000000000000000000180ffb50000000180ffb5000000011ed16d0000000000000000000001e62d91000000000000000000000000000000000002e30cdf00000002eb614b00000000000000000000014d0f930000000147069b000000000000000000000000000000000000379f0f00000000379f0f000000021c0f260000000078e6740000000000000000000000000000000000000000000000000106898700000000e829330000000154eedd0000000018fb88000000000000000000000000000000000000000000000000009f83c0000000009f83c00000000000000000000000497cf8000000002f919b, 0x216e5100000000216e5100000002baa0a40000000108426400000000000000000000000000000000000000000000000000f3b1ad00000000f0962900000000b5ddad00000000e4860600000000000000000000000000000000000000000000000000b94d8500000000b75ce1000000007c0cff00000000000000000000013d20530000000000000000000000000000000000017310cd00000001792aa3000000008ee8de00000000936cc6000000000000000000000000000000000000000000000000005346090000000031aabd000000026673a40000000012c82600000000000000000000000000000000000000000000000000f852cb00000000eb0181000000016d0a7d000000002afa7e000000000000000000000000000000000000000000000000007cb8c0000000007cb8c0000000001f76d000000000f11c3400000000000000], [0xc67c1c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000edcee000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xcd7ad000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003d68c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbf98000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x32dc8cc0000000368ec6a00000000130d7500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001101b2a000000000000000000000000000000000000000000000000033634c00000000381bac00000000038eb59000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003470ae000000003470ae000000000000000000000004c5b3000000000be22a, 0xa47140d0000000a7d7e3900000000000000000000062c1b4800000002661c6500000000000000000000000000000000000ea43fff0000000ea43fff000000045737d7000000076666cc000000000000000000000000000000000000000000000000072e9ef9000000072e9ef90000000000000000000009ac579a0000000160c4e8000000013dbc47000000000000000000000059d8f7000000000000000000000682e49600000004849a4000000007736616000000002929ad0000000000000000000002f17fad00000002f17fad00000000000000000000021a1d7d000000041555d5000000000000000000000000000000000002fc924700000002fc92470000000000000000000002fefa0200000003e7168000000000078fde0000000000000000000000bb08b800000000bb08b800000000000000000000014b9d08000000009b87a2, 0x8fbcb410000000921f0e100000002167a9400000008e502ca0000000000000000000000000000000000000000000000000f8c18f50000000fceea5d000000058f0d5900000004323f1c000000000000000000000000000000000000000000000000079b3dcf00000007e36efd000000000000000000000866b226000000001e104900000000992f3a000000000000000000000700c4bd00000006d9c7bd000000007fa4b9000000018cfb6500000000000000000000000000000000000000000000000000033cd200000000033cd200000002918d5e00000000ed371c00000000000000000000000000000000000000000000000000055fc600000000000000000000035990b2000000091f3de60000000a2c33b40000000012dccd00000000000000000000000000000000000000000000000000bade67000000000904f100000000bff89d], [0x23add27000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001e6f9c000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x6c9168000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019b88cb000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006db6c90000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000128496a000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x28495260000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c26b9200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000472d88000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x6d7071d000000071f28af00000000c49dce000000041e361c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001243800000000000000000000007db808900000007f9e0dd0000000000000000000007cbf84a0000000286855900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000703d8200000000703d820000000000000000000001307e30000000005b9d90, 0xbc1a4ff0000000bc1a4ff00000004312be2000000094fed9c0000000000000000000000000000000000000000000000000bca31990000000bdffb95000000015c5d5f000000009aff00000000000000000000000000000000000000000000000000036e9e630000000320851900000004c8d6f40000000a45164a00000000000000000000003f3fed000000000000000000000c435ec30000000c4647a100000000569d2e00000004680e8800000000000000000000000529fe000000000000000000000714d27b000000071be0cd00000002ac592400000008dd5b3a0000000000000000000000a94f490000000000000000000009f9d1df00000009f6e9010000000530e21700000000c80d75000000000000000000000000000000000000000000000000000000000000000000000000000000a95d69000000047cc9c400000001dd20b1], [0x1c599b900000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7037c200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001b1f23a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e65a600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001ab71d3000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x25dc33b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022085f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001a4923800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000296cfb000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4b3152000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ebbd6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012ed7c7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b93e8000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4f8bdff0000000482451300000001a73ab400000005b20bf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000d0263d0000000034fdd70000000717221000000010779f82000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000166198000000000000000000000049f3170000000049f3170000000027a9cb000000010b6b7200000000000000]], [[0, 0, 0, 0, 0], [0x27fc1000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7004100000000070041000000001263f100000000000000000000000497bf, 0xa3cb60000000007e250000000001a1bef0000000000000000000000022a4a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000169ec30000000018f929000000006dc3df00000000683d55000000000000000000000000000000000000000000000000002e0d2e000000002e0d2e0000000000000000000000014d240000000021bf08, 0xaef51300000000af3ad100000000bc6b670000000000000000000000d4c66f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004a96ff000000004cf16300000000a06c850000000000000000000000ba2a950000000000000000000000000000000000006259170000000062591700000000a696810000000000000000000000a0ce65, 0x151e7300000000444ce6000000004ba0f8000000001260da000000011810c60000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000052c7490000000008732600000000c8646d000000000000000000000000000000000000000000000000000000000000000041d7eb0000000070e2d4000000002d5f85], [0x2124c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000116c0e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000028e688000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001271ef0000000000000000000000000000000000000000000000000000000000000000000000, 0x5ede02000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004c46760000000000000000000000000000000000000000000000000000000000000000000000, 0x2dd3de0000000032228e0000000000000000000001723d4600000001d2958800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d34ec000000019710930000000192c1e300000001f5a873000000008c1dd30000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000017655f0000000030c4020000000030c402000000000000000000000042956c0000000043eb64, 0xfdfef0000000000000000000000acc2dd0000000203eab400000001d43de4000000000000000000000000000000000002334b7b000000022ad1d70000000000000000000001e76eba000000009ec9e50000000000000000000000000000000000003d0f160000000053f862000000006b53f10000000000000000000000e14cf20000000000000000000000b408bc00000001e877fb00000001920af50000000000000000000001cd82000000000067bf2e000000000000000000000000000000000001356ba5000000013525e700000001e79b0d000000003a6e56000000000000000000000000000000000000040da100000001a61abf00000001a61abf00000000000000000000014d8b76000000004cad87000000000000000000000004c848000000000000000000000000000000000000b09eb70000000047523d0000000027003f, 0x33f6219000000029746b7000000037b431f00000000637abe0000000000000000000000000000000000000000000000000186da1900000000ee9127000000010111da00000002f547d80000000000000000000000000000000000000000000000000181304500000000e2270d00000001a0ea1b00000000000000000000009e03fc000000000000000000000084694a00000001f376b100000001f8d67700000000a8425b00000001ef9b6800000000000000000000000000000000000000000000000000000000000000000000000000000062634b000000022c9b7000000001dc7652000000000000000000000015a9480000000008a7d10000000000000000000001ca347400000003203fb200000000bcf1fc000000000000000000000000000000000000ef00fd00000000ef00fd00000001a23c57000000008dba0200000000000000], [0x72680000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008489600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000cbb880000000000000000000000000000000000000000000000000000000000000000000000, 0xc945a0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000adc10000000000000000000000000000000000000000000000000000000000000000000000, 0x4322e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006e63e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x7be055000000007becc100000000000000000000007999660000000004755500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000078197800000000781978000000007221ba000000000000000000000076dc2e000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005d7cb8000000005d7cb80000000000000000000000f721ae000000007bb500, 0x18d2a6b000000019438bf00000000c4b29700000000296663000000000000000000000000000000000000000000000000020588bb000000022febff00000001154daa000000015fe72a00000000000000000000000000000000000000000000000001131e190000000110c3b50000000079f51b000000005614940000000000000000000000000000000000000a23b60000000368ea6b000000029a63db0000000013dcae00000000b37cc50000000000000000000000000000000000001001b800000000b395e900000000b395e9000000005e817b000000002862b8000000000000000000000000000000000000000000000000021a78e7000000021a78e70000000006f3b20000000139387000000000000000000000000000000000000009cc53000000000000000000000000000000000000d10dbd00000001bc1dbe00000000e71de4], [0x19b47a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000066e4b0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022b3cf000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x32db00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x4ce5930000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000182c2d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xbb1b6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x3d87f5000000003444b7000000002bfb2300000000e3233f00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b266c7000000009f8f6d000000000a21b100000000ff0fa9000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000b3a5e00000000e409e00000000059b9fa]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0x55e560000000000000000000000000000000000000000000000000000000000000000000000, 0x126cf000000000000000000000000000000000000000000000000000000000000000000000000000000065042000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x95b3a00000000095b3a000000000000000000000003835c000000000d422a, 0x5fe31000000001ab0a000000002e8d8bd00000002e8d8bd000000000000000000000162d1c2000000022ac1f10000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000003987f0000000003987f0000000271d1c4000000058bf9420000000000000000000000000000000000000000000000000081ea3b0000000081ea3b00000000f558b50000000006381a00000000000000, 0xcfa2a000000001813790000000012b3b300000002e68ebc000000045e8bd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c680f0000000015b2c300000000055fc500000000000000000000028dd8e40000000550e38a00000000af9de8000000000000000000000000000000000000000000000000000000000000000048d08b00000000b97bde000000004c7d66], [0x227eb80000000001322430000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002a48d000000000000000000000000000000000000000000000000000000000000000000000000000001c27837000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002e63ae000000008a46cf0000000000000000000000000000000000000000000000000000000000000000000000, 0xb08a9d000000009921ed00000000000000000000000000000000000000000000000000000000000000000000000000000062310c0000000036473200000000000000000000000000000000000000000000000000000000000000000000000000000179d6fe000000001293aa000000000000000000000000000000000000000000000000000000000000000000000000000001409c4f000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x22519f6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000bbc3800000000021dc80000000000000000000000000000000000000000000000000000000000000000000000, 0x5bf6dcd00000005b835f900000002338dbc00000004683da4000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000046fc70000000778493500000007784935000000000000000000000679d7d2000000004d3cf6000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000030591b0000000006e86400000003c2495300000003c24953000000043d1b7900000000000000000000012e5575, 0xee14c2b0000000eed5f7500000001232bc60000000a49ecfc0000000000000000000000000000000000000000000000000a43d6d10000000a7c0fc100000000f7e91a000000052340c60000000000000000000000000000000000000000000000000c3b042d0000000c70544100000004a7e8670000000541c52a0000000000000000000000534335000000008f65ae0000000a7b81cd0000000a6d33e90000000053b3be0000000375f078000000000000000000000000000000000000000000000000001136c30000000000000000000007557b14000000115444620000000c2e96e800000001bfbef1000000000e2e2600000007b24bc100000007af62e1000000036f58df00000005129072000000000000000000000031df8400000000000000000000050d04a5000000050d04a5000000062f068d000000051f9b7e00000000000000], [0x2ad33fd00000000201451000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000019834080000000014e2660000000000000000000000000000000000000000000000000000000000000000000000000000006fd38000000000720e390000000000000000000000000000000000000000000000000000000000000000000000, 0xd082630000000079e3dd00000000000000000000000000000000000000000000000000000000000000000000000000000096d2620000000017000f00000000000000000000000000000000000000000000000000000000000000000000000000000188735e00000000036884000000000000000000000000000000000000000000000000000000000000000000000000000001b58dd2000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x17db5b4000000000c1e6d00000000000000000000000000000000000000000000000000000000000000000000000000000042a270000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xe2099b00000000bc917500000000000000000000000000000000000000000000000000000000000000000000000000000001b23e0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000175a5d9000000005abce900000000000000000000000000000000000000000000000000000000000000000000000000000043a6d5000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x5cf80a70000000523a7ff00000002028cfc00000003faf6e800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022fa94000000081a7949000000075f3885000000003ba412000000084f3ae0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000698f4000000021ac6cd000000021ac6cd00000002aaf9130000000051824300000000000000]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0x3e8fe800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000099d9d4000000000cbadb0000000000000000000000000000000000000000000000000000000000000000000000, 0xa897d000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001feddd00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e4180c000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2f2b4700000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000014f7896000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x62e347000000000000000000000269e56d0000000269e56d0000000213888700000000000000000000018a407f, 0x412ffa00000000236bd8000000025a4a030000000257612300000006f0186e00000008f75b000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004f8d59300000004f5ecb5000000091e8af80000000bf857cc000000000000000000000000fbac0000000000000000000000c006bd00000000c006bd0000000000000000000003934be200000000506dbc], [0xc4cb240000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000005f0f80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000076bba000000000000000000000000000000000000000000000000000000000000000000000000000002c701bd000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xc1dc000000002968cd000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006d4d960000000002ec4f0000000000000000000000000000000000000000000000000000000000000000000000000000019ebb03000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xa02fb6000000001382bf0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033157f000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000033b2657000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x1252cc0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000040928d000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0xbe925200000000d45c4e0000000792036600000008ff682200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002cc749b00000002cf5d7b00000006ba91560000000cbe0b5a00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000025b3420000000000000000000000000000000000000000000000000055af99000000030c9b1000000001866734]], [[0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0, 0, 0, 0, 0], [0x480c42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000e23c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088a064000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x2ab6eb00000000089f4d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000aad819000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000012a85620000000016486b0000000000000000000000000000000000000000000000000000000000000000000000, 0x3ffdd7000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000006974c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000fed68b000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x742d6400000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000007e8f9000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x29c8cf00000000000000000000016171870000000124d38f000000012b014100000000ac0a7a00000000000000]]]
  lq := [0x40de0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000ff00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000370000000000000000000000000000000000000000000000000006a9f600000000000000000000000000000000000000000000000000000000000000000000000000000006906800000000000000000000000509eb000000000000000000000000866f0000000000000000000000047f22000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000, 0x12e83800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000253d160000000000000000000000191b8d00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002d61c600000000000000000000002d36c600000000000000000000000a4317000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002b0919000000000000000000000025c87d00000000000000000000000107ef0000000000000000000000000000000000000000000000000008c953, 0, 0]
  sq2 := [[[[(391, 0x80e0a829fd806088220081608821ff801fc7f1ff80200801fc), (7, 0x8120a829ff80e0982600805ff7fdf981200802008020080200), (2, 0x7e1f67d9fe7e1f97e5fd7f60280a0880200802008020080200)], []], [[(0x400a, 0x815f67de02811f77de01819f8806058020080203802007f1fd), (0x6776, 0x7fa02829ff7fa03829ff80202809ff801fe801fe8020080a00), (0x64cc, 0x829f97e603819fe7fa02819f77f602801fe801ff8020080200), (89, 0x81df87da028020280e00809fb7fe0180200802008020080200), (520, 0x829fc7ea038160180202811f87f20080200802008020080200), (3, 0x81e017da008020080200802008020080200802008020080200)], [(0x5f1a, 0x80207821ff8020682600802017f1f680201801fe8020081203), (0x69bc, 0x802047da01802027de01801fe7f5ff8020480203802007fa00), (0x78a2, 0x801fb7f602801fc7f602801f67f5fb80205802078020080200), (0x44f, 0x8020a7ddfd802097ddfe801ff80dfe80203802008020080200), (0x28ef, 0x80202801fd80203801fa801f982a0380200802008020080200), (0x168a, 0x802097d9fd801f881204802027fa0080200802008020080200), (6, 0x8020a805fc8020080200802008020080200802008020080200), (0x8fc, 0x802017fe008020080200802008020080200802008020080200)]], [[(0x374dd, 0x7edf77d9ff7e9f87d9fe801f98020080a0380a02802007f607), (0x3ec42, 0x7edf67e5ff7e9f87e9fe801fc8020680a0180e02802007ee00), (0x1457, 0x829f67ea057f60981dfd801fd801fd8120180a018020080200), (0x86e6, 0x815f77e6047e20a81dfc80200802007fe017fe008020080200), (0x889, 0x819f77ea047e60a81dfd80200801ff80200802008020080200), (126, 0x825f67e6057ee0a81dfd801ff801ff80a00802008020080200), (216, 0x811f67e6037e606815fc801ff8020180200802008020080200), (382, 0x819f67e6047e60981dfd801ff8020080200802008020080200), (0x40a, 0x7ea0a81dfc81df77e604802008020080200802008020080200)], [(0x21de3, 0x802037e600802037ee008020a80202801fa7e9fa802007f604), (0x14667, 0x802067e200802047ee008020a802018020080200802007da00), (0x1964f, 0x801f6801ff801f87fdff801ff80205801fc806008020080200), (192, 0x801f67fdfe801f87fa008020080206801fc802008020080200), (15, 0x801f67e601801f87e201802008020480200802008020080200), (7, 0x802057fdfc801fd82a00802008020080200802008020080200), (20, 0x802007f603801fb80200802008020080200802008020080200), (4, 0x801f77da078020080200802008020080200802008020080200)]], [[(0xc6c38, 0x80e09816008020a801ff80e0a80dfd7fa007f9ff80200811fc), (0x1d71b, 0x829fd80203802038020080601801ff801fe7fdff8020080600), (0x17256, 0x7da0a80dfc801fd802037fa0380a01805fe805fe8020080200), (0x1b48, 0x82a01802038020580200815fc7f5ff7fe017fa008020080200), (0x4689, 0x7da08809fd801ff80201802008020080200802008020080200), (16, 0x7d9fc7fdfd80201801fd7f60881e0080200802008020080200), (47, 0x829f980a0680208801fc815fb8020080200802008020080200), (102, 0x825f67fe0580207801fc802008020080200802008020080200), (103, 0x829f77f6038020080200802008020080200802008020080200), (16, 0x7da01812008020080200802008020080200802008020080200), (16, 0x7f205802008020080200802008020080200802008020080200)], [(0x16d90, 0x8020a816058020880203802067f5fb801fb7e9fb8020080602), (0x726a7, 0x801f87f1fb801f6801fc801f98120380204812048020080a00), (784, 0x8020a816058020880204802077f5fd801fb7e9fb8020080200), (128, 0x801f67f9fc801f7801fd801fa816078020181a008020080200), (3, 0x802068060280203801fa802027ddff8020a802008020080200)]], [[(0xbf675, 0x802098020080e098160080a0a80dfd7fa007fa0080200811fc), (0x214f6, 0x80203801fe829f67f604809fe7fa008020180201802007fe00), (0xf8aa, 0x801fb802007da007fdfc7f5ff806007fe03806038020080200), (0x3357, 0x801f6801ff7fdf67f6007ea0581602805fe80a008020080200), (0x1fb3, 0x80201802017e20a809fd805fe7fe0080201802008020080200), (447, 0x80204801ff829f87fe04802007fdff80200802008020080200), (17, 0x801f6802007f1fb7f5fd7e20a8220080200802008020080200), (11, 0x80206801fb8060480a0082a008020080200802008020080200), (36, 0x80204802007fdfb80200802008020080200802008020080200), (14, 0x801f6802038020080200802008020080200802008020080200)], [(0x6e178, 0x80209802048020a81605802067edfa801fc7edfc8020080201), (0x1d925, 0x8020a80201802047fe03802057e9fe801ff7fdff802007ee00), (615, 0x801f8801fc801f67e9fb801fa80e0480205816048020080200), (15, 0x801fb80200801fe80dff801f982a0080200802008020080200), (8, 0x801fc801fa802027f2018020a8020080200802008020080200), (24, 0x8020380201801fb80200802008020080200802008020080200)]]], [[], [[(339, 0x7ea0a829fc7fe0781dfd81a0681a0180200801fe7fdfc7f1fe), (0xa1b, 0x801f682a00801f782600801fc812008020080200801fc81200), (1, 0x80a04811ff80e0380e0182a088220580200801f88020080200), (2, 0x7f6057fe0180e027da00802008020080200802008020080200), (3, 0x819fd7f6027da0080200802008020080200802008020080200), (1, 0x7fe0a829fa8020080200802008020080200802008020080200)], []], [[(0x106d1, 0x8020a82a008060a8260080207801fb8020081a007fdfd7fdfc), (0x4c67, 0x81606815ff81209819fe8020a80204802007fdf68060080200), (0x957, 0x801f67e6037e9fe7f600801f8801fd80200806088020080200), (10, 0x825fa7f2037fa0a80dff801fc8020080200802008020080200), (6, 0x7f20580a0180df680200802008020080200802008020080200), (4, 0x7fe0080e017da0080200802008020080200802008020080200)], [(0x2a25, 0x8020a809fe8020a805ff8020980202802007f602801fb7e9f9), (0x13832, 0x802047f1fe802047f5fe8020a80204802007e1fd801ff7fa00), (23, 0x8020a801fd8020a7f9ff80206801ff802007e5ff8020480200), (21, 0x801fa81602801fa81601801f7801fe8020082a008020080200), (2, 0x8020a812038020880e02801fe801fb80200802008020080200), (4, 0x801ff7edff801fe7f600802048020080200802008020080200), (3, 0x801fc7edfb801fd7ee0a802008020080200802008020080200), (2, 0x80206829f98020080200802008020080200802008020080200)]], [[(0x1a870, 0x81609812028020a8020180e0280201802007f5f880e0380602), (0x9c10, 0x829fc7f200801ff8020080200801ff802007fa028060080a00), (0x26f3, 0x8120a81601802088020181e0180203802007f9fa80a0080200), (66, 0x7e5f97f1fe801f6801fe7f1fd7f9fe8020080e078020080200), (53, 0x829ff7edff802038020180a0180601802007f2008020080200), (6, 0x7f6027f9fd8020a80200802008020080200802008020080200), (57, 0x82a007f6008020080200802008020080200802008020080200)], [(0x13c7f, 0x802087f6008020a802018020780602802007ddfc802017f200), (0xa675, 0x801fc7e9fb801fc801fc801f87e9ff8020081a0a801ff80200), (10, 0x8020282606801fd801fd80207811f680200802008020080200), (8, 0x801fa80e02801fc801f98020a8020080200802008020080200), (4, 0x8020182a07801ff801f9802008020080200802008020080200), (3, 0x801fd7fdfc8020a80200802008020080200802008020080200), (5, 0x801f67f6068020080200802008020080200802008020080200)]], [[(0x1f71a, 0x801f6801fe7f9f87f1ff7fdfd802008020080a087f9fd801fe), (0xc12e, 0x801fe802007da0080e007fa00802008020080e007fa007fe00), (0x9d8c, 0x801fa801ff7edf67f5ff7e5ff809fe8020080a057f20080200), (237, 0x801f8801fe7d9fd7fdfe7f9fd7fdff8020080a058020080200), (192, 0x8020280200829fe7f2008060180600802007fa008020080200), (6, 0x80200802007da0481e01809fa8020080200802008020080200), (5, 0x801fd80202801f680200802008020080200802008020080200), (18, 0x801ff801ff82a0080200802008020080200802008020080200), (9, 0x801f6802038020080200802008020080200802008020080200)], [(0x1276, 0x801f7801fc801fb81601802007fdfd8020082a0a801f87f5f9), (0x14783, 0x8020a80202802067fe008020780602802007e5fc802017f600), (0x7d40, 0x8020480206802008260580208811ff802007f1f68020280200), (353, 0x8020280207801fe822058020681a01802007f5f68020080200), (85, 0x80206801fd8020a7e9fe8020580a03802007da008020080200), (22, 0x8020a80206801fd7fdff801fe7e20080200802008020080200)]]], [[], [], [[(0x742e, 0x7fe0280a017fa0380e0080200801fe80e0a82a01809f77ddff), (4, 0x7fdff80e017fe0080e0080200801ff8060681600809f680200), (3, 0x7f5fa7e9ff7f1fa7e9fe8020080204809fd7f6017da0080200), (2, 0x7f201806007f2008020080200801f881a0781e0a8020080200), (1, 0x80e05805ff812058020080200801fc81a0a802008020080200), (1, 0x7de05815f7821f97e60a802008020080200802008020080200)], []], [[(0x73aaf, 0x80a08815ff80208801ff80200811fa801ff8020380a0a811fb), (0x9d14, 0x816037f5fe801f68020880200801fe81a0480a007e1fd7ee00), (0x62050, 0x8120981a018020a8020080200811fc801ff805fc80e0680200), (0x2f131, 0x829f87f6038020180200802007fdfe80602802018020080200), (0xaeb, 0x829f87f6038020180200802007fdff802017fe008020080200), (0x4a9d, 0x7da0880dfc801fe8020080200806017fdff802008020080200), (531, 0x829f77f60480202801ff802007fdff80600802008020080200), (606, 0x7da0a811fc801ff80200802008060080200802008020080200), (294, 0x7de0a809fc801fb80203802008020080200802008020080200), (94, 0x825f67f2038020080200802008020080200802008020080200), (4, 0x81df6802008020080200802008020080200802008020080200)], [(0x50036, 0x8020a812048020a80204802007fa00802007f1fd802047f5fa), (0x204f7, 0x8020680e048020980205802007d9fc801fd80dff802077fa00), (0x357a7, 0x802078160580205802038020080600801f67e9fa8020980200), (937, 0x801fe7f5ff8020180200802007d9fb8020781a088020080200), (168, 0x801fd7fe00801fa801fd8020082a04801fc7ea008020080200), (51, 0x801fd81203801f7801fe8020082a02801f7802008020080200), (17, 0x801ff80e00801f8801fc8020082a0080200802008020080200)]], [[(0x8c8fa, 0x80208801ff80e08812008020080dfb801ff8020380a0a80dfc), (0x60cee, 0x8020a8020181a068120280200809fc80601809fe80e037fa00), (0x33ff1, 0x801fc801fe809f67ee01802007f60180602802047fdfd80200), (0x364e, 0x80208801fc7da09819fe80200805ff7f9fe8060181e0080200), (0x13a1, 0x801fd802027e20a809fc80200801ff80200806018020080200), (0x18870, 0x801fd802027e20a80dfc802008060080200802008020080200), (0x84e, 0x80203801fe821f67f604802007fe0080201802008020080200), (213, 0x80205801fd825f67fe0580200801ff80a00802008020080200), (0x432, 0x801fe802037e60a809fc80200805ff80200802008020080200), (411, 0x801fe802017e20a80dfc8020080a0080200802008020080200), (707, 0x80204801fd821f67fa04802008020080200802008020080200), (13, 0x801fa80203829fa7e600802008020080200802008020080200), (7, 0x80206801ff7da0080200802008020080200802008020080200), (13, 0x8020a801fd8020080200802008020080200802008020080200)], [(0x4cc38, 0x8020a802048020880a03802007f200802017f5ff802037f5fa), (0xbfb4, 0x8020680200802007fa03802007d9ff8020382a03802007e200), (0x2fa62, 0x80208802048020881606802007f5fe801f77f1fb8020a80200), (0xa7cd, 0x8020280200801ff7fa00802007d9fb8020681a078020080200), (53, 0x80205802038020581204802007d9fc80201822008020080200), (29, 0x801f6801ff801fe822038020082a01801f6802008020080200), (13, 0x8020980203802027fa02802007da0080200802008020080200)]]], [[], [], [], [[(0x3147b, 0x81606819fe80200801fd80e0781dfb801fe7fa0380e0a829fa), (0xd99f, 0x821ff80e03802008020180dfc816017f6057edfa805fd82a00), (0xd061, 0x7e5fb7edff8020080200815f67da077fe0280a007e20080200), (0x22d7, 0x7da04811fd802008020281df87e2047e602809fe8020080200), (0x2d3a, 0x801fb816008020080200801fc81200801f682a008020080200), (6, 0x7d9ff7fdfd80200801ff80dfb7ee0680200802008020080200), (14, 0x811fa7f20080200801fd8020482a0080200802008020080200), (12, 0x7f205815fd8020080200802008020080200802008020080200)], []], [[(0x3ee10, 0x801f780204802007e2057f5f97e60480202805fa801f67e207), (0x41758, 0x80205801fb80200829ff7fe05829fd7f9ff7fdfe8060281e00), (0x27912, 0x801f6801fd802007fe06801f88060280a01802027f1f780200), (0x819c, 0x801fd80200802007fe007ea0a81df8815fb7f20781e0080200), (0x4ce1, 0x801f9801fd8020082a0280df67f2037f5fe816008020080200), (0xe642, 0x8020a80203802007ddfd7fa037fe00802047f6008020080200), (590, 0x801fe80201802008020280df67e6037f600802008020080200), (146, 0x801fa80200802007ea0280df67e20580200802008020080200), (54, 0x80202801fb80200809fd7fe0882a0080200802008020080200), (28, 0x8020680202802007e1fb7fe0a8020080200802008020080200)], [(0x77b0, 0x801fa802018020082a04801fa821f9801f87f5fc801fa82a08), (0x40a8f, 0x80200801fd802007ddfc802047e9ff8020682207802027da00), (0x60aea, 0x80208802028020080a03802047f1fe801fb7edfc8020a80200), (0x2b04, 0x801f7801fc8020081e04801fe81202801f681dff8020080200), (0x16156, 0x801fa801ff8020081601801fe80601801f682a008020080200), (0x12fa, 0x8020a80207802007e5fa802027e5ff80205802008020080200), (890, 0x801f6801f88020080601801fe8160580200802008020080200), (129, 0x801f6801f78020082207801fc81e0080200802008020080200), (25, 0x801f7801f68020081e09802008020080200802008020080200), (8, 0x8020280203802007ee00802008020080200802008020080200)]]], [[], [], [], [], [[(0x455ed, 0x80200801fe81e05815fe80e05815fc7fdfe7fa0280e0a829fb), (0x1ebdd, 0x80200801ff7e5fa7e600801f97da0580e00812047e1fe7ea00), (0x7281, 0x8020080202829fb7ee06811fa7ea077f20380df87ea0080200), (0x1cfe2, 0x80200802037da04811fc811fd7f6027fa00801ff8020080200), (0xb89, 0x80200802027da0380dfc811fd7f6027fa00802008020080200), (232, 0x80200801fe815fe7f6027fe038020080200802008020080200)], []]]]
  ix := [[[0, 25], [1, 2], [3, 4], [5, 6], [7, 8]], [[25, 25], [9, 25], [10, 11], [12, 13], [14, 15]], [[25, 25], [25, 25], [16, 25], [17, 18], [19, 20]], [[25, 25], [25, 25], [25, 25], [21, 25], [22, 23]], [[25, 25], [25, 25], [25, 25], [25, 25], [24, 25]]]
  sq0 := [(0x14a0a, 0x802078220881e0e80a0c801f97d9f87e9fa80a008060a8020a80214811fe7f9fa), (0x3a12, 0x801f97e9fe7ee0483a06842017fa067ea067b1f87fdfc7c9fa7c1fc7e21284a00), (0x4f3e, 0x8020182a00805ec7c1ec7c2038020680a06812067ee0a8220a821fa7fa0680200), (0x1722, 0x801fb801ee7e9f2811f6811f77fa127e2147ba0280e0a7c20a7ca1082a0080200), (0x719d, 0x8020081a1480a027f1fc7e205809fe809fe801fe7f1fc7fa00812048020080200), (0x1353, 0x8020a809fc7f9fc7fa08809ff829fc7ea0280a00801fc7fa02802008020080200), (32, 0x8020183a14811fc7e1f67d2077fa0081202812007ea0080200802008020080200), (13, 0x802057d1ec7fe0080208819f6802067f9fe81a0a8020080200802008020080200), (2, 0x8020a7e9f07e9fc802067e9ff841f87ea14802008020080200802008020080200), (6, 0x8020a812007f9f27ea0c81200849fa7c200802008020080200802008020080200), (3, 0x802078320e80604819fe7fa017f9ec80200802008020080200802008020080200), (2, 0x801fc82a14805f67e9f67e2048020080200802008020080200802008020080200)]
  sqW := [[[], [(0x60f7, 0x801fe801ff825f68020380a03), (24, 0x7f6007f6007ee038020080200), (2, 0x7f5fd7f5fd82a008020080200), (12, 0x809fe81600802008020080200), (2, 0x7da0380200802008020080200)], [(0x61df, 0x7fe037fe03801fe7da06805fe), (216, 0x7fe017fe01802017ee0080200), (4, 0x8160381203801fd8020080200), (4, 0x815fe80200802008020080200), (100, 0x7fe0080200802008020080200)], [(0xda67, 0x80204802047f20a7edfd7e5f9), (0x3a15, 0x7fa00801ff805f77e60a80a00), (144, 0x80a00802017fe09811f680200), (33, 0x809fe801fe811ff82a0080200)], [(0xee43, 0x802047fa047ee0a7edfe7e1f9), (0x44c3, 0x801ff809ff80607829f87fa00), (7, 0x801fc7d9fa7e2098020080200), (5, 0x802047fe027da008020080200)]], [[(0x18fdb, 0x819fa819fc829fa8060180203), (26, 0x802077fa067da027f5fc80200), (13, 0x80dfb811fc82a008020080200), (3, 0x816027da00802008020080200)], [], [(0x18133, 0x811fa815fb8020080e04829fc), (755, 0x805fa809fb801ff80a0282a00), (2, 0x80e0480e04802057e1f680200), (1, 0x7ddf87e9f6802098020080200), (1, 0x7da0380200802008020080200), (100, 0x7fe0080200802008020080200)], [(0x16f42, 0x7ee00802017e2027e9f87fe0a), (0x383be, 0x805fd801fd80dfe8060182a00), (0x8323, 0x7e9ff802007da0a7ddfc80200), (160, 0x7e5ff802007da077e20080200), (5, 0x8260780206819f68020080200), (1, 0x7d9f980207802008020080200)], [(0x26159, 0x802017f1ff7e6007f1fa8020a), (0x27c6b, 0x802047fa037f2037f9fe7da00), (0x77bf, 0x802007ee007e60a7e5fb80200), (4, 0x8020682606819f68020080200), (4, 0x802057f1fb802008020080200)]], [[], [], [(34, 0x815fe815fe801fc82a01819ff)], [(25, 0x7e1fd801fd7f1fe7da0981600)], [(25, 0x801fe7ddfd7edfb7da0981602)]]]
  cuts := [[[[(28, 0, 0x1133a8), (12, 1, 0x1738), (20, 1, 765), (25, 1, 0x6f49), (28, 1, 0x4c10e), (25, 2, 0x81afe)], []], [[(2, 0, 0xa4c2), (28, 0, 0x128cbf), (1, 1, 0x438f), (20, 1, 0xa2b), (25, 1, 0xe9fa), (28, 1, 0x39eb6), (2, 2, 0x18b9), (18, 2, 0x694), (25, 2, 0xe4165)], [(12, 0, 0x2515), (28, 0, 0x12be4e), (12, 1, 0x1a42), (25, 1, 0xdc23), (28, 1, 0x3fab5), (25, 2, 0xed895)]], [[(28, 0, 0x11e1ad), (4, 1, 0x17a1), (12, 1, 0x934), (25, 1, 0x6a71), (28, 1, 0x81ec5), (2, 2, 0x1403d), (25, 2, 0x103c5e)], [(28, 0, 0x1199dc), (28, 1, 0x6c6ea), (18, 2, 0x481a), (25, 2, 0x110f1d)]], [[(12, 0, 0x8b4d), (28, 0, 0x29bd86), (4, 1, 0x320c), (12, 1, 0x19af), (20, 1, 0x1a05), (25, 1, 0x266af), (28, 1, 0x90858), (2, 2, 0x5a48a), (18, 2, 0x27f4), (25, 2, 0x1d5bfc)], [(2, 0, 0xe342), (18, 0, 0x404e), (12, 0, 0x4dc3), (28, 0, 0xdb35e), (1, 1, 159), (18, 2, 0x5f9)]], [[(18, 0, 0x4f7), (12, 0, 0x3055), (28, 0, 0x26fbd5), (25, 1, 0x287a0), (28, 1, 0x9fc44), (2, 2, 0x139ad), (9, 2, 0x887b), (18, 2, 0x16788), (25, 2, 0x1d1559)], [(28, 0, 0xf415a), (20, 1, 0x491), (28, 1, 0x101f4), (9, 2, 0xb8d0), (18, 2, 0x1b0f0), (25, 2, 0x65a36)]]], [[], [[(12, 0, 350), (28, 0, 0x16304), (12, 1, 0x606), (25, 1, 0x7885), (28, 1, 0x45a8), (25, 2, 0x5b1d8)], []], [[(28, 0, 0x22a0f), (20, 1, 0x501), (25, 1, 0x7610), (28, 1, 0x4e2c9), (2, 2, 0x304c1), (25, 2, 0xe4fff)], [(28, 0, 0x2e72b), (20, 1, 0x501), (25, 1, 0x26cc), (28, 1, 0x415c8), (9, 2, 0x514e), (25, 2, 0xd5b9e)]], [[(12, 0, 0xdaf9), (28, 0, 0x1847a6), (4, 1, 0x1ffd), (12, 1, 0x626), (25, 1, 0x24d71), (28, 1, 0x361bb), (2, 2, 0x12c6c), (18, 2, 0x3ac7), (25, 2, 0x1b05aa)], [(2, 0, 0xbf5e), (28, 0, 0x1856bc), (1, 1, 0x4225), (25, 1, 0x244a8), (28, 1, 0x17363), (25, 2, 0x1976fa)]], [[(28, 0, 0x15b90b), (12, 1, 0x6d36), (20, 1, 0x303c), (25, 1, 0x323fc), (28, 1, 0x50340), (9, 2, 0x8fee), (18, 2, 0x1ce16), (25, 2, 0x1989bb)], [(12, 0, 0x70485), (28, 0, 0x151af5), (20, 1, 0xacc6), (25, 1, 0x1f3b4), (28, 1, 0x458a8), (2, 2, 0x433d2), (9, 2, 0x43205), (25, 2, 0x1abcd4)]]], [[], [], [[(28, 0, 0x390f), (12, 1, 699), (25, 1, 833), (28, 1, 0x43caa), (2, 2, 0x6ab5), (18, 2, 0xdc2), (25, 2, 0x84345)], []], [[(12, 0, 0x8b4d), (28, 0, 0x1e86f8), (4, 1, 0x4896), (9, 1, 478), (25, 1, 0x20456), (28, 1, 0x109147), (2, 2, 0xf3c9a), (18, 2, 0x39d3), (25, 2, 0x1d76f6)], [(2, 0, 0x3f28d), (18, 0, 0xc3b1), (28, 0, 0x2650d), (25, 1, 0x12d0e), (18, 2, 0x7208), (25, 2, 0x1b7b2a)]], [[(28, 0, 0x18a2f1), (9, 1, 0x23ea), (12, 1, 0x4e4f), (20, 1, 0x2eef), (25, 1, 0x1f6ee), (28, 1, 0x1116c0), (2, 2, 0xe3e54), (9, 2, 0xb8d0), (18, 2, 0x1c189), (25, 2, 0x1afae1)], [(12, 0, 0x9800), (28, 0, 0x133e5), (25, 1, 0xcede), (9, 2, 0x68ea), (18, 2, 0x9df0), (25, 2, 0x1e83ff)]]], [[], [], [], [[(12, 0, 0x6c88), (28, 0, 0xc5fdc), (4, 1, 0x19a7), (25, 1, 0x223ef), (28, 1, 0x136aa), (18, 2, 0x282d), (25, 2, 0x1461a1)], []], [[(12, 0, 0x8434), (28, 0, 0x229bf4), (4, 1, 0x6887), (9, 1, 0x1210), (25, 1, 0x6170b), (28, 1, 0x80e54), (2, 2, 0x694a2), (9, 2, 0x349c), (18, 2, 0x1d1c9), (25, 2, 0x2ad51a)], [(18, 0, 0x17b24), (28, 0, 0xb19c4), (9, 1, 0x479f6), (12, 1, 0x5119f), (20, 1, 0x2b080), (28, 1, 0x4061f), (9, 2, 0x1d1e5), (18, 2, 0x40b77), (25, 2, 0x25e5e)]]], [[], [], [], [], [[(18, 0, 0x4f7), (28, 0, 0x89dfc), (4, 1, 0xc376), (2, 2, 0x2f356), (9, 2, 0x887b), (18, 2, 0x19722), (25, 2, 0x74b9f)], []]]]
private def cpB : List (ℕ × ℕ) := [(1, 1), (2, 0), (2, 2), (4, 1), (9, 1), (9, 2), (12, 0), (12, 1), (18, 0), (18, 2), (20, 1), (25, 1), (25, 2), (28, 0), (28, 1)]
private def vsB : List (List ℕ) := [[592, 658, 592, 329, 329], [296, 329, 296, 296, 33], [592, 658, 625, 625, 0], [296, 329, 415, 105, 105], [296, 329, 415, 210, 0], [2, 2, 2, 1, 1], [1, 1, 1, 1, 0], [125, 125, 166, 42, 42], [125, 125, 166, 84, 0], [329, 329, 296, 148, 148], [329, 329, 296, 296, 0], [658, 658, 830, 177, 177], [329, 329, 415, 177, 0]]


/-! Validity of the half-cuts used by the certificates. -/

private lemma cutA (s : ℕ → ℤ) (n : ℤ) (hsum : s 0 + s 1 + s 2 + s 3 + s 4 = n) (hn : 0 < n) (hab : s 0 ≤ s 1)
    (hhalf : n ≤ 2 * (s 0 + s 1)) (hb : 10000 * s 1 < 2632 * n) (hD : 0 ≤ s 4) (hDB : s 4 ≤ s 3) (hBA : s 3 ≤ s 2)
    (hbA : 2 * (s 1 + s 2) ≤ n) :
    ∀ p ∈ cpA, p.2 < 5 ∧ ms p.1 p.2 = false ∧
      2 * (s 0 * iv (ms p.1 0) + s 1 * iv (ms p.1 1) + s 2 * iv (ms p.1 2) + s 3 * iv (ms p.1 3) + s 4 * iv (ms p.1 4)) ≤ n ∧
      n ≤ 2 * (s p.2 + (s 0 * iv (ms p.1 0) + s 1 * iv (ms p.1 1) + s 2 * iv (ms p.1 2) + s 3 * iv (ms p.1 3) + s 4 * iv (ms p.1 4))) := by
  intro p hp
  simp only [cpA, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 3 + (s 0 * 1 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 4 + (s 0 * 1 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 3 + (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 4 + (s 0 * 0 + s 1 * 1 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 4 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 4 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 3 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 3 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1)); linarith⟩

private lemma cutB (s : ℕ → ℤ) (n : ℤ) (hsum : s 0 + s 1 + s 2 + s 3 + s 4 = n) (hn : 0 < n) (hab : s 0 ≤ s 1)
    (hhalf : n ≤ 2 * (s 0 + s 1)) (hb : 10000 * s 1 < 2632 * n) (hD : 0 ≤ s 4) (hDB : s 4 ≤ s 3) (hBA : s 3 ≤ s 2)
    (hbA : n ≤ 2 * (s 1 + s 2)) (hA : 1000 * s 2 < 332 * n) :
    ∀ p ∈ cpB, p.2 < 5 ∧ ms p.1 p.2 = false ∧
      2 * (s 0 * iv (ms p.1 0) + s 1 * iv (ms p.1 1) + s 2 * iv (ms p.1 2) + s 3 * iv (ms p.1 3) + s 4 * iv (ms p.1 4)) ≤ n ∧
      n ≤ 2 * (s p.2 + (s 0 * iv (ms p.1 0) + s 1 * iv (ms p.1 1) + s 2 * iv (ms p.1 2) + s 3 * iv (ms p.1 3) + s 4 * iv (ms p.1 4))) := by
  intro p hp
  simp only [cpB, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 0)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 0 + s 1 * 1 + s 2 * 0 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 0 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 2 + (s 0 * 1 + s 1 * 0 + s 2 * 0 + s 3 * 1 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 0 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1)); linarith⟩
  · exact ⟨by norm_num, rfl, by change 2 * (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1) ≤ n; linarith,
      by change n ≤ 2 * (s 1 + (s 0 * 0 + s 1 * 0 + s 2 * 1 + s 3 * 1 + s 4 * 1)); linarith⟩


private lemma lin5 (a0 a1 a2 a3 a4 : ℕ) (b0 b1 b2 b3 b4 : ℤ) : lin [a0, a1, a2, a3, a4] b0 b1 b2 b3 b4 =
    (a0 : ℤ) * b0 + (a1 : ℤ) * b1 + (a2 : ℤ) * b2 + (a3 : ℤ) * b3 + (a4 : ℤ) * b4 := rfl

private lemma hullA (s b : ℕ → ℤ) (n : ℤ) (hsum : s 0 + s 1 + s 2 + s 3 + s 4 = n) (hn : 0 < n) (hab : s 0 ≤ s 1)
    (hhalf : n ≤ 2 * (s 0 + s 1)) (hbn : 10000 * s 1 < 2632 * n) (hD : 0 ≤ s 4) (hDB : s 4 ≤ s 3) (hBA : s 3 ≤ s 2)
    (hbA : 2 * (s 1 + s 2) ≤ n)
    (hb : ∀ v ∈ vsA, lin v (b 0) (b 1) (b 2) (b 3) (b 4) < 0) : ∑ i ∈ range 5, s i * b i < 0 := by
  have h0 : (888 : ℤ) * b 0 + (987 : ℤ) * b 1 + (625 : ℤ) * b 2 + (625 : ℤ) * b 3 + (625 : ℤ) * b 4 < 0 := by
    have h := hb [888, 987, 625, 625, 625] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h1 : (592 : ℤ) * b 0 + (658 : ℤ) * b 1 + (592 : ℤ) * b 2 + (329 : ℤ) * b 3 + (329 : ℤ) * b 4 < 0 := by
    have h := hb [592, 658, 592, 329, 329] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h2 : (296 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (296 : ℤ) * b 3 + (33 : ℤ) * b 4 < 0 := by
    have h := hb [296, 329, 296, 296, 33] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h3 : (3 : ℤ) * b 0 + (3 : ℤ) * b 1 + (2 : ℤ) * b 2 + (2 : ℤ) * b 3 + (2 : ℤ) * b 4 < 0 := by
    have h := hb [3, 3, 2, 2, 2] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h4 : (2 : ℤ) * b 0 + (2 : ℤ) * b 1 + (2 : ℤ) * b 2 + (1 : ℤ) * b 3 + (1 : ℤ) * b 4 < 0 := by
    have h := hb [2, 2, 2, 1, 1] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h5 : (1 : ℤ) * b 0 + (1 : ℤ) * b 1 + (1 : ℤ) * b 2 + (1 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [1, 1, 1, 1, 0] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h6 : (987 : ℤ) * b 0 + (987 : ℤ) * b 1 + (592 : ℤ) * b 2 + (592 : ℤ) * b 3 + (592 : ℤ) * b 4 < 0 := by
    have h := hb [987, 987, 592, 592, 592] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h7 : (329 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (148 : ℤ) * b 3 + (148 : ℤ) * b 4 < 0 := by
    have h := hb [329, 329, 296, 148, 148] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have h8 : (329 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (296 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [329, 329, 296, 296, 0] (by simp [vsA])
    rw [lin5] at h; push_cast at h; exact h
  have := regA n (s 0) (s 1) (s 2) (s 3) (s 4) (b 0) (b 1) (b 2) (b 3) (b 4) hsum hn hab hhalf hbn hD hDB hBA hbA h0 h1 h2 h3 h4 h5 h6 h7 h8
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using this

private lemma hullB (s b : ℕ → ℤ) (n : ℤ) (hsum : s 0 + s 1 + s 2 + s 3 + s 4 = n) (hn : 0 < n) (hab : s 0 ≤ s 1)
    (hhalf : n ≤ 2 * (s 0 + s 1)) (hbn : 10000 * s 1 < 2632 * n) (hD : 0 ≤ s 4) (hDB : s 4 ≤ s 3) (hBA : s 3 ≤ s 2)
    (hbA : n ≤ 2 * (s 1 + s 2)) (hA : 1000 * s 2 < 332 * n)
    (hb : ∀ v ∈ vsB, lin v (b 0) (b 1) (b 2) (b 3) (b 4) < 0) : ∑ i ∈ range 5, s i * b i < 0 := by
  have h0 : (592 : ℤ) * b 0 + (658 : ℤ) * b 1 + (592 : ℤ) * b 2 + (329 : ℤ) * b 3 + (329 : ℤ) * b 4 < 0 := by
    have h := hb [592, 658, 592, 329, 329] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h1 : (296 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (296 : ℤ) * b 3 + (33 : ℤ) * b 4 < 0 := by
    have h := hb [296, 329, 296, 296, 33] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h2 : (592 : ℤ) * b 0 + (658 : ℤ) * b 1 + (625 : ℤ) * b 2 + (625 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [592, 658, 625, 625, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h3 : (296 : ℤ) * b 0 + (329 : ℤ) * b 1 + (415 : ℤ) * b 2 + (105 : ℤ) * b 3 + (105 : ℤ) * b 4 < 0 := by
    have h := hb [296, 329, 415, 105, 105] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h4 : (296 : ℤ) * b 0 + (329 : ℤ) * b 1 + (415 : ℤ) * b 2 + (210 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [296, 329, 415, 210, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h5 : (2 : ℤ) * b 0 + (2 : ℤ) * b 1 + (2 : ℤ) * b 2 + (1 : ℤ) * b 3 + (1 : ℤ) * b 4 < 0 := by
    have h := hb [2, 2, 2, 1, 1] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h6 : (1 : ℤ) * b 0 + (1 : ℤ) * b 1 + (1 : ℤ) * b 2 + (1 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [1, 1, 1, 1, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h7 : (125 : ℤ) * b 0 + (125 : ℤ) * b 1 + (166 : ℤ) * b 2 + (42 : ℤ) * b 3 + (42 : ℤ) * b 4 < 0 := by
    have h := hb [125, 125, 166, 42, 42] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h8 : (125 : ℤ) * b 0 + (125 : ℤ) * b 1 + (166 : ℤ) * b 2 + (84 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [125, 125, 166, 84, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h9 : (329 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (148 : ℤ) * b 3 + (148 : ℤ) * b 4 < 0 := by
    have h := hb [329, 329, 296, 148, 148] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h10 : (329 : ℤ) * b 0 + (329 : ℤ) * b 1 + (296 : ℤ) * b 2 + (296 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [329, 329, 296, 296, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h11 : (658 : ℤ) * b 0 + (658 : ℤ) * b 1 + (830 : ℤ) * b 2 + (177 : ℤ) * b 3 + (177 : ℤ) * b 4 < 0 := by
    have h := hb [658, 658, 830, 177, 177] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have h12 : (329 : ℤ) * b 0 + (329 : ℤ) * b 1 + (415 : ℤ) * b 2 + (177 : ℤ) * b 3 + (0 : ℤ) * b 4 < 0 := by
    have h := hb [329, 329, 415, 177, 0] (by simp [vsB])
    rw [lin5] at h; push_cast at h; exact h
  have := regB n (s 0) (s 1) (s 2) (s 3) (s 4) (b 0) (b 1) (b 2) (b 3) (b 4) hsum hn hab hhalf hbn hD hDB hBA hbA hA h0 h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] using this


/-! ## Section G: kernel evaluation of the two certificates -/

set_option maxRecDepth 100000 in
private theorem okA : rawA.okT cpA = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkA0 : chk rawA.dat vsA 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkA1 : chk rawA.dat vsA 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkA2 : chk rawA.dat vsA 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkA3 : chk rawA.dat vsA 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkA4 : chk rawA.dat vsA 4 = true := by decide +kernel
private theorem chkA : ∀ c0 < 5, chk rawA.dat vsA c0 = true := by
  intro c0 h
  interval_cases c0
  exacts [chkA0, chkA1, chkA2, chkA3, chkA4]
set_option maxRecDepth 100000 in
private theorem okB : rawB.okT cpB = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkB0 : chk rawB.dat vsB 0 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkB1 : chk rawB.dat vsB 1 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkB2 : chk rawB.dat vsB 2 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkB3 : chk rawB.dat vsB 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
private theorem chkB4 : chk rawB.dat vsB 4 = true := by decide +kernel
private theorem chkB : ∀ c0 < 5, chk rawB.dat vsB c0 = true := by
  intro c0 h
  interval_cases c0
  exacts [chkB0, chkB1, chkB2, chkB3, chkB4]


/-! ## Section F: the five cells of a heavy edge -/

section Graph
variable {V : Type} [Fintype V]

open scoped Classical in
private noncomputable def cel (G : SimpleGraph V) (u v : V) (A B : Set V) (x : V) : ℕ :=
  if G.Adj u x then 0 else if G.Adj v x then 1 else if x ∈ A then 2 else if x ∈ B then 3 else 4

private lemma sum_iv (p : V → Bool) : ∑ x, iv (p x) = (#(Finset.univ.filter fun x => p x = true) : ℤ) := by
  rw [Finset.card_filter]; push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  cases p x <;> simp [iv]

private lemma sum_iv2 [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] (p q : V → Bool) :
    ∑ z, ∑ w, iv (p z) * iv (q w) * iv (decide (G.Adj z w)) =
      (crossEdges G (Finset.univ.filter fun x => p x = true) (Finset.univ.filter fun x => q x = true) : ℤ) := by
  rw [crossEdges_eq_sum_ite]; push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun z _ => ?_
  rcases hp : p z with _ | _
  · simp [iv]
  · rw [if_pos rfl, Finset.sum_filter]
    refine Finset.sum_congr rfl fun w _ => ?_
    rcases hq : q w with _ | _
    · simp [iv]
    · by_cases h : G.Adj z w <;> simp [iv, h]

theorem cells_false (G : SimpleGraph V) (u v : V) (A B D : Set V)
    (hTF : G.CliqueFree 3)
    (hAlpha : ∀ I, G.IsIndepSet I → 1000 * I.ncard < 355 * Fintype.card V)
    (huv : G.Adj u v) (hduv : (G.neighborSet u).ncard ≤ (G.neighborSet v).ncard)
    (hhalf : Fintype.card V < 2 * ((G.neighborSet u).ncard + (G.neighborSet v).ncard))
    (hvHi : 10000 * (G.neighborSet v).ncard < 2632 * Fintype.card V)
    (hAi : G.IsIndepSet A) (hBi : G.IsIndepSet B) (hDi : G.IsIndepSet D)
    (hAB : Disjoint A B) (hAD : Disjoint A D) (hBD : Disjoint B D)
    (hcover : A ∪ B ∪ D = Set.univ \ (G.neighborSet u ∪ G.neighborSet v))
    (hDB : D.ncard ≤ B.ncard) (hBA : B.ncard ≤ A.ncard) (hAHi : 1000 * A.ncard < 332 * Fintype.card V)
    (hTriple : ∀ x y z, ¬ G.Adj x y → ¬ G.Adj x z → ¬ G.Adj y z →
      2 * (G.neighborSet x ∪ G.neighborSet y ∪ G.neighborSet z).ncard < Fintype.card V)
    (hNoCut : ∀ S : Set V, Fintype.card V ≤ 2 * S.ncard + 1 →
      Fintype.card V ^ 2 < 50 * (G.induce S).edgeSet.ncard) : False := by
  classical
  set n := Fintype.card V with hndef
  have hH : ∀ V' : Set V, 2 * V'.ncard + 1 ≥ Fintype.card V →
      50 * (G.induce V').edgeSet.ncard > Fintype.card V ^ 2 := fun S hS => hNoCut S hS
  have hn : 0 < n := Fintype.card_pos_iff.mpr ⟨u⟩
  have : Nonempty V := ⟨u⟩
  set c := cel G u v A B with hcdef
  have hvu : ∀ x, G.Adj u x → ¬ G.Adj v x := fun x h1 h2 =>
    not_adj_of_cliqueFree_three hTF huv h2 h1
  have hmemR : ∀ x, x ∈ A ∪ B ∪ D ↔ ¬ G.Adj u x ∧ ¬ G.Adj v x := by
    intro x; rw [hcover]; simp [SimpleGraph.mem_neighborSet, not_or]
  have c0 : ∀ x, c x = 0 ↔ G.Adj u x := by
    intro x; simp only [hcdef, cel]; split_ifs with h1 h2 h3 h4 <;> simp [h1]
  have c1 : ∀ x, c x = 1 ↔ G.Adj v x := by
    intro x; simp only [hcdef, cel]
    split_ifs with h1 h2 h3 h4
    · simp [hvu x h1]
    all_goals simp [h2]
  have c2 : ∀ x, c x = 2 ↔ x ∈ A := by
    intro x
    have hx := hmemR x
    simp only [hcdef, cel]
    split_ifs with h1 h2 h3 h4
    · simp only [h1, not_true_eq_false, false_and, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inl (Or.inl h))
    · simp only [h2, not_true_eq_false, and_false, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inl (Or.inl h))
    all_goals simp [h3]
  have c3 : ∀ x, c x = 3 ↔ x ∈ B := by
    intro x
    have hx := hmemR x
    simp only [hcdef, cel]
    split_ifs with h1 h2 h3 h4
    · simp only [h1, not_true_eq_false, false_and, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inl (Or.inr h))
    · simp only [h2, not_true_eq_false, and_false, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inl (Or.inr h))
    · exact iff_of_false (by norm_num) fun h => Set.disjoint_left.mp hAB h3 h
    all_goals simp [h4]
  have c4 : ∀ x, c x = 4 ↔ x ∈ D := by
    intro x
    have hx := hmemR x
    simp only [hcdef, cel]
    split_ifs with h1 h2 h3 h4
    · simp only [h1, not_true_eq_false, false_and, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inr h)
    · simp only [h2, not_true_eq_false, and_false, iff_false] at hx
      exact iff_of_false (by norm_num) fun h => hx (Or.inr h)
    · exact iff_of_false (by norm_num) fun h => Set.disjoint_left.mp hAD h3 h
    · exact iff_of_false (by norm_num) fun h => Set.disjoint_left.mp hBD h4 h
    · refine iff_of_true rfl ?_
      rcases hx.mpr ⟨h1, h2⟩ with (h | h) | h
      exacts [absurd h h3, absurd h h4, h]
  have hc : ∀ x, c x < 5 := by
    intro x; simp only [hcdef, cel]; split_ifs <;> norm_num
  have hcell : ∀ x y, G.Adj x y → c x ≠ c y := by
    intro x y hxy he
    have hlt := hc x
    have hNi : ∀ t, G.Adj t x → ¬ G.Adj t y := fun t h1 h2 => not_adj_of_cliqueFree_three hTF h1 hxy h2
    have h5 : c x = 0 ∨ c x = 1 ∨ c x = 2 ∨ c x = 3 ∨ c x = 4 := by omega
    rcases h5 with h | h | h | h | h <;> have h' := he.symm.trans h
    · exact hNi u ((c0 x).mp h) ((c0 y).mp h')
    · exact hNi v ((c1 x).mp h) ((c1 y).mp h')
    · exact hAi ((c2 x).mp h) ((c2 y).mp h') (G.ne_of_adj hxy) hxy
    · exact hBi ((c3 x).mp h) ((c3 y).mp h') (G.ne_of_adj hxy) hxy
    · exact hDi ((c4 x).mp h) ((c4 y).mp h') (G.ne_of_adj hxy) hxy
  let a : V → V → Bool := fun x y => decide (G.Adj x y)
  have ha1 : ∀ x y, a x y = true ↔ G.Adj x y := fun x y => decide_eq_true_iff
  let s : ℕ → ℤ := fun i => ∑ x, iv (Nat.beq (c x) i)
  have hsc : ∀ i, s i = (#(Finset.univ.filter fun x => Nat.beq (c x) i = true) : ℤ) := fun i => sum_iv _
  have hset : ∀ (i : ℕ) (S : Set V), (∀ x, c x = i ↔ x ∈ S) → s i = (S.ncard : ℤ) := by
    intro i S h
    have : S = ((Finset.univ.filter fun x => Nat.beq (c x) i = true : Finset V) : Set V) := by
      ext x; simp [nb, h x]
    rw [hsc, this, Set.ncard_coe_finset]
  have s0 : s 0 = ((G.neighborSet u).ncard : ℤ) := hset 0 _ fun x => c0 x
  have s1 : s 1 = ((G.neighborSet v).ncard : ℤ) := hset 1 _ fun x => c1 x
  have s2 : s 2 = (A.ncard : ℤ) := hset 2 _ c2
  have s3 : s 3 = (B.ncard : ℤ) := hset 3 _ c3
  have s4 : s 4 = (D.ncard : ℤ) := hset 4 _ c4
  have hsn : ∑ i ∈ range 5, s i = (n : ℤ) := by
    simp only [s]
    rw [Finset.sum_comm]
    have : ∀ x : V, ∑ i ∈ range 5, iv (Nat.beq (c x) i) = 1 := by
      intro x
      have := cell_expand (fun _ => 1) (hc x)
      simpa using this.symm
    rw [Finset.sum_congr rfl fun x _ => this x]; simp [hndef]
  have hsn' : s 0 + s 1 + s 2 + s 3 + s 4 = (n : ℤ) := by
    rw [← hsn]; simp [Finset.sum_range_succ]
  -- the set outside cell `t` and outside two neighbourhoods is large
  have hW : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      n < 2 * #(Finset.univ.filter fun w => Wo t (c w) (a x w) (a y w) = true) := by
    intro t ht x y hok
    simp only [okp, nb, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not, a] at hok
    obtain ⟨hx, hy, hxy⟩ := hok
    have key : ∀ r, (∀ w, c w = t ↔ G.Adj r w) →
        n < 2 * #(Finset.univ.filter fun w => Wo t (c w) (a x w) (a y w) = true) := by
      intro r hr
      have h3 := hTriple r x y (fun h => hx ((hr x).mpr h)) (fun h => hy ((hr y).mpr h)) hxy
      have h4 : G.neighborSet r ∪ G.neighborSet x ∪ G.neighborSet y =
          ((Finset.univ.filter fun w => ¬ Wo t (c w) (a x w) (a y w) = true : Finset V) : Set V) := by
        ext w
        simp only [Set.mem_union, SimpleGraph.mem_neighborSet, Finset.coe_filter, Finset.mem_univ, true_and,
          Set.mem_ofPred_eq, Wo, nb, a, hr w, Bool.not_eq_true', Bool.or_eq_false_iff, decide_eq_false_iff_not]
        tauto
      rw [h4, Set.ncard_coe_finset] at h3
      have h5 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset V))
        (fun w => Wo t (c w) (a x w) (a y w) = true)
      rw [Finset.card_univ] at h5
      omega
    interval_cases t
    · exact key u c0
    · exact key v c1
  have hU : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ w, (2 * iv (Wo t (c w) (a x w) (a y w)) - 1) := by
    intro t ht x y hok
    have h := hW t ht x y hok
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_iv]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    have : (n : ℤ) < 2 * (#(Finset.univ.filter fun w => Wo t (c w) (a x w) (a y w) = true) : ℤ) := by
      exact_mod_cast h
    linarith
  have hQ : ∀ t < 2, ∀ x y, okp t (c x) (c y) (a x y) = true →
      0 ≤ ∑ z, ∑ w, qv (Wo t (c z) (a x z) (a y z)) (Wo t (c w) (a x w) (a y w)) (a z w) := by
    intro t ht x y hok
    have h := hW t ht x y hok
    set W : Finset V := Finset.univ.filter fun w => Wo t (c w) (a x w) (a y w) = true with hWdef
    have hWt : ∀ w ∈ W, c w ≠ t := by
      intro w hw he
      have := (Finset.mem_filter.mp hw).2
      simp [Wo, he] at this
    let col : V → Fin 4 := fun w => ⟨if c w < t then c w else c w - 1, by
      have := hc w; split_ifs <;> omega⟩
    have hcol : ∀ p ∈ W, ∀ q ∈ W, G.Adj p q → col p ≠ col q := by
      intro p hp q hq hpq he
      have h1 := hWt p hp
      have h2 := hWt q hq
      have h3 := hcell p q hpq
      have h4 : (if c p < t then c p else c p - 1) = (if c q < t then c q else c q - 1) :=
        congrArg Fin.val he
      split_ifs at h4 <;> omega
    have hq := k_color_subset_Q0 G hn hH 4 (le_refl 4) W col hcol h.le
    have hE : ∑ z, ∑ w, iv (Wo t (c z) (a x z) (a y z)) * iv (Wo t (c w) (a x w) (a y w)) * iv (a z w) =
        2 * ((G.induce (W : Set V)).edgeSet.ncard : ℤ) := by
      have := sum_iv2 G (fun z => Wo t (c z) (a x z) (a y z)) (fun z => Wo t (c z) (a x z) (a y z))
      rw [this, crossEdges_self_eq_two_mul_induce]; push_cast; rfl
    have hq' : 8 * (#W : ℤ) ^ 2 - 4 * (#W : ℤ) * (n : ℤ) + (n : ℤ) ^ 2 <
        50 * ((G.induce (W : Set V)).edgeSet.ncard : ℤ) := by exact_mod_cast hq
    have hcW : ∑ w, iv (Wo t (c w) (a x w) (a y w)) = (#W : ℤ) := sum_iv _
    have hsum : ∑ z, ∑ w, qv (Wo t (c z) (a x z) (a y z)) (Wo t (c w) (a x w) (a y w)) (a z w) =
        25 * (∑ z, ∑ w, iv (Wo t (c z) (a x z) (a y z)) * iv (Wo t (c w) (a x w) (a y w)) * iv (a z w)) -
        8 * ((#W : ℤ) * (#W : ℤ)) + 4 * ((n : ℤ) * (#W : ℤ)) - (n : ℤ) * (n : ℤ) := by
      simp only [qv, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, hcW,
        ← Finset.sum_mul, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
      rw [← hndef]
    rw [hsum, hE]
    nlinarith
  have hα : ∀ x, 0 ≤ ∑ w, (355 - 1000 * iv (a x w)) := by
    intro x
    have h1 : G.IsIndepSet (G.neighborSet x) := by
      intro p hp q hq _ hpq
      exact not_adj_of_cliqueFree_three hTF hp hpq hq
    have h2 := hAlpha _ h1
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_iv]
    have h3 : (Finset.univ.filter fun w => a x w = true) = Finset.univ.filter (G.Adj x) := by
      ext w; simp [a]
    rw [h3, ← ncard_neighborSet_eq_card_filter]
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have : 1000 * ((G.neighborSet x).ncard : ℤ) < 355 * (n : ℤ) := by exact_mod_cast h2
    linarith
  have hcut : ∀ (m g : ℕ), g < 5 → ms m g = false →
      2 * ∑ i ∈ range 5, s i * iv (ms m i) ≤ (n : ℤ) →
      (n : ℤ) ≤ 2 * (s g + ∑ i ∈ range 5, s i * iv (ms m i)) → g < 5 ∧
      s g * (n : ℤ) ^ 2 ≤ 25 * ((n : ℤ) - 2 * ∑ i ∈ range 5, s i * iv (ms m i)) *
        (∑ z, ∑ w, iv (ms m (c z)) * iv (Nat.beq (c w) g) * iv (a z w)) +
      25 * s g * (∑ z, ∑ w, iv (ms m (c z)) * iv (ms m (c w)) * iv (a z w)) := by
    intro m g hg hmg h1 h2
    refine ⟨hg, ?_⟩
    set S : Finset V := Finset.univ.filter fun x => ms m (c x) = true
    set I : Finset V := Finset.univ.filter fun x => Nat.beq (c x) g = true
    have hSc : (#S : ℤ) = ∑ i ∈ range 5, s i * iv (ms m i) := by
      rw [← sum_iv (fun x => ms m (c x))]
      rw [Finset.sum_congr rfl fun x _ => cell_expand (fun i => iv (ms m i)) (hc x), Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_mul]
    have hIc : (#I : ℤ) = s g := (hsc g).symm
    have hdisj : Disjoint I S := by
      rw [Finset.disjoint_left]
      intro x hx hx'
      have e1 := (Finset.mem_filter.mp hx).2
      have e2 := (Finset.mem_filter.mp hx').2
      rw [nb, decide_eq_true_iff] at e1
      rw [e1, hmg] at e2
      exact absurd e2 (by simp)
    have hIi : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := by
      intro x hx y hy hxy
      have e1 := (Finset.mem_filter.mp hx).2
      have e2 := (Finset.mem_filter.mp hy).2
      rw [nb, decide_eq_true_iff] at e1 e2
      exact hcell x y hxy (e1.trans e2.symm)
    have hb := indep_bipartite_cut G hH I S hdisj hIi (by rw [← hSc] at h1; exact_mod_cast h1)
      (by rw [← hSc, ← hIc] at h2; exact_mod_cast h2)
    have e1 : ∑ z, ∑ w, iv (ms m (c z)) * iv (Nat.beq (c w) g) * iv (a z w) = (crossEdges G I S : ℤ) := by
      rw [crossEdges_comm]; exact sum_iv2 G (fun z => ms m (c z)) (fun z => Nat.beq (c z) g)
    have e2 : ∑ z, ∑ w, iv (ms m (c z)) * iv (ms m (c w)) * iv (a z w) = (crossEdges G S S : ℤ) :=
      sum_iv2 G (fun z => ms m (c z)) (fun z => ms m (c z))
    rw [e1, e2, ← hSc, ← hIc]
    rw [← hndef] at hb
    linarith
  have hs5 : ∀ m, ∑ i ∈ range 5, s i * iv (ms m i) =
      s 0 * iv (ms m 0) + s 1 * iv (ms m 1) + s 2 * iv (ms m 2) + s 3 * iv (ms m 3) + s 4 * iv (ms m 4) := by
    intro m; simp [Finset.sum_range_succ]
  have hnZ : (0 : ℤ) < n := by exact_mod_cast hn
  have r1 : s 0 ≤ s 1 := by rw [s0, s1]; exact_mod_cast hduv
  have r2 : (n : ℤ) < 2 * (s 0 + s 1) := by rw [s0, s1]; exact_mod_cast hhalf
  have r3 : 10000 * s 1 < 2632 * (n : ℤ) := by rw [s1]; exact_mod_cast hvHi
  have r4 : s 4 ≤ s 3 := by rw [s4, s3]; exact_mod_cast hDB
  have r5 : s 3 ≤ s 2 := by rw [s3, s2]; exact_mod_cast hBA
  have r6 : 1000 * s 2 < 332 * (n : ℤ) := by rw [s2]; exact_mod_cast hAHi
  have r7 : 0 ≤ s 4 := by rw [s4]; exact Int.natCast_nonneg _
  have run := fun (R : Raw) (cp : List (ℕ × ℕ)) (vs : List (List ℕ)) (hT : R.okT cp = true)
      (hC : ∀ c0 < 5, chk R.dat vs c0 = true) (hp) (hreg) =>
    piece R cp vs hT hC c hc a (fun x y => decide_eq_decide.mpr (G.adj_comm x y))
      (fun x => decide_eq_false_iff_not.mpr G.irrefl) (fun x y h => hcell x y ((ha1 x y).mp h))
      (fun x y z h1 h2 h3 => not_adj_of_cliqueFree_three hTF ((ha1 x y).mp h1) ((ha1 y z).mp h3) ((ha1 x z).mp h2))
      s (fun _ => rfl) (n : ℤ) hsn (by rw [hndef]) hU hQ hα hp hreg
  rcases le_total (2 * (s 1 + s 2)) (n : ℤ) with hbA | hbA
  · refine run rawA cpA vsA okA chkA ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := cutA s n hsn' hnZ r1 r2.le r3 r7 r4 r5 hbA p hp
      exact hcut _ _ h1 h2 (by rw [hs5]; exact h3) (by rw [hs5]; exact h4)
    · intro b hb
      exact hullA s b n hsn' hnZ r1 r2.le r3 r7 r4 r5 hbA hb
  · refine run rawB cpB vsB okB chkB ?_ ?_
    · intro p hp
      obtain ⟨h1, h2, h3, h4⟩ := cutB s n hsn' hnZ r1 r2.le r3 r7 r4 r5 hbA r6 p hp
      exact hcut _ _ h1 h2 (by rw [hs5]; exact h3) (by rw [hs5]; exact h4)
    · intro b hb
      exact hullB s b n hsn' hnZ r1 r2.le r3 r7 r4 r5 hbA r6 hb

end Graph

end OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1.H1 := by
  intro V _ G
  dsimp only
  intro hTF _ _ _ _ _ _ hAlpha _ _ _ _ _ _ _ hHeavy hTriple _
  obtain ⟨u, v, huv, hduv, hhalf, _, _, _, hvHi, _, _, _, _, _, A, B, D, hAi, hBi, hDi, hAB, hAD, hBD,
    hcover, hDB, hBA, hAHi⟩ := hHeavy
  by_contra! hNoCut
  exact OMA.P_Erdos128_erdos_128_R1_H2_R2_H2_R2_H4_R1_H2_R1_H2_R1_H1.cells_false G u v A B D hTF hAlpha huv hduv hhalf hvHi hAi hBi hDi hAB hAD hBD
    hcover hDB hBA hAHi hTriple fun S hS => hNoCut S hS

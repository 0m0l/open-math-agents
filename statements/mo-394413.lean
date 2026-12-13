import Mathlib

/-!
# Twice differentiable solutions of a diagonal wave equation

Source: https://mathoverflow.net/questions/394413

Use the Hilbert-basis coordinates on the given `L²` space. The two normalized
fundamental solutions give the scalar initial-value kernel by their determinant.
On the closed time triangle, continuous differentiability means that the
derivatives on the interior extend continuously to the edges.
-/

namespace OMA.S_mo_394413

open Set
open scoped ENNReal

abbrev Time := ℝ × ℝ
abbrev Coeff (E : Type) [NormedAddCommGroup E] := lp (fun _ : ℕ => E) 2

def timeInterval : Set ℝ := Icc 0 Real.pi
def triangle : Set Time := {p | p.1 ∈ timeInterval ∧ p.2 ∈ timeInterval ∧ p.2 ≤ p.1}
def timeInterior : Set Time := {p | 0 < p.2 ∧ p.2 < p.1 ∧ p.1 < Real.pi}

structure Oscillator (a : ℝ → ℝ) (n : ℕ) where
  y : ℝ → ℝ
  v : ℝ → ℝ
  dy : ∀ t ∈ timeInterval, HasDerivAt y (v t) t
  dv : ∀ t ∈ timeInterval, HasDerivAt v (-(n : ℝ)^2 * a t * y t) t

structure Fundamental (a : ℝ → ℝ) (n : ℕ) where
  u : Oscillator a n
  w : Oscillator a n
  u0 : u.y 0 = 0
  u1 : u.v 0 = 1
  w0 : w.y 0 = 1
  w1 : w.v 0 = 0

def kernel {a : ℝ → ℝ} (F : ∀ n : ℕ, Fundamental a n) (n : ℕ) (p : Time) : ℝ :=
  (F n).u.y p.1 * (F n).w.y p.2 - (F n).w.y p.1 * (F n).u.y p.2

noncomputable def spectralSum {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ → Time → ℝ) (c : Coeff E) (p : Time) : Coeff E :=
  ∑' n, lp.single 2 n (k n p • c n)

def Dt {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Time → E) : Prop :=
  ∀ p ∈ timeInterior, HasDerivAt (fun t => f (t, p.2)) (g p) p.1

def Ds {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f g : Time → E) : Prop :=
  ∀ p ∈ timeInterior, HasDerivAt (fun s => f (p.1, s)) (g p) p.2

def TwiceOnTriangle {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (f : Time → E) : Prop :=
  ∃ ft fs ftt fts fst fss : Time → E,
    ContinuousOn f triangle ∧ ContinuousOn ft triangle ∧ ContinuousOn fs triangle ∧
    ContinuousOn ftt triangle ∧ ContinuousOn fts triangle ∧ ContinuousOn fst triangle ∧
    ContinuousOn fss triangle ∧
    Dt f ft ∧ Ds f fs ∧ Dt ft ftt ∧ Ds ft fts ∧ Dt fs fst ∧ Ds fs fss

theorem main : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a a' : ℝ → ℝ) (ha : ∀ t ∈ timeInterval, HasDerivAt a (a' t) t)
    (hca : ContinuousOn a' timeInterval) (hpos : ∀ t ∈ timeInterval, 1 ≤ a t)
    (F : ∀ n : ℕ, Fundamental a n) (c : Coeff E),
    (∀ p ∈ triangle, HasSum (fun n => lp.single 2 n (kernel F n p • c n))
      (spectralSum (kernel F) c p)) ∧
    (TwiceOnTriangle (spectralSum (kernel F) c) ↔
      Summable (fun n : ℕ => (n : ℝ)^2 * ‖c n‖^2)) := by
  sorry

end OMA.S_mo_394413

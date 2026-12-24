import Mathlib

/-!
# Counting renormalizations by iterating points

Source: https://mathoverflow.net/questions/347886
Credit: @Cameron-Lyons

We use the usual continuous interval maps, with the question's stated
invariance condition and no extra first-return or disjointness requirement.
In particular this treats the requested logistic family. A conjugating
interval homeomorphism can preserve or reverse orientation, so on pulling
back to the original coordinates we allow either a peak or a trough.
An interval conjugate to [0,1] is compact. Level zero is the original map.
For each k take D = {0,...,k}. The answer is the largest k passing the
point test for some schedule, or unbounded if there is no largest k.
D = ℕ tests a single infinite chain as well. A separate conclusion rules
out a universal terminating decision from finite precision input.
For the tent family we also evaluate the maximum explicitly, obtaining
examples of every finite depth.
-/

namespace OMA.S_mo_347886

open Set Function

noncomputable section

def peak (f : ℝ → ℝ) (l t r : ℝ) : Prop :=
  StrictMonoOn f (Icc l t) ∧ StrictAntiOn f (Icc t r)

def turns (f : ℝ → ℝ) (l t r : ℝ) : Prop :=
  peak f l t r ∨ (StrictAntiOn f (Icc l t) ∧ StrictMonoOn f (Icc t r))

def unimodal (f : ℝ → ℝ) (c : ℝ) : Prop :=
  Continuous f ∧ MapsTo f (Icc 0 1) (Icc 0 1) ∧ c ∈ Ioo 0 1 ∧ peak f 0 c 1

/-- m i is the cumulative iterate, so each new factor is at least two. -/
def schedule (D : Set ℕ) (m : ℕ → ℕ) : Prop :=
  0 ∈ D ∧ m 0 = 1 ∧ ∀ i, i+1 ∈ D → i ∈ D ∧ ∃ n : ℕ, 2 ≤ n ∧ m (i+1) = m i * n

/-- The nested closed intervals of successive renormalizations. -/
def tower (f : ℝ → ℝ) (D : Set ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ l r t : ℕ → ℝ, l 0 = 0 ∧ r 0 = 1 ∧
    (∀ i ∈ D, 0 ≤ l i ∧ l i < t i ∧ t i < r i ∧ r i ≤ 1 ∧
      turns (f^[m i]) (l i) (t i) (r i) ∧
      MapsTo (f^[m i]) (Icc (l i) (r i)) (Icc (l i) (r i))) ∧
    ∀ i, i+1 ∈ D → l i ≤ l (i+1) ∧ r (i+1) ≤ r i ∧
      (l i < l (i+1) ∨ r (i+1) < r i)

/-- A finite set of cuts, found by inverse iteration on the two monotone arms. -/
def cuts (f : ℝ → ℝ) (c : ℝ) (m : ℕ) : Set ℝ :=
  {x ∈ Icc 0 1 | ∃ j < m, f^[j] x = c}

/-- Point generation uses only individual evaluations and translations.
The signed offset at level i witnesses slack at one of the parent's ends. -/
inductive Reach (f : ℝ → ℝ) (D : Set ℕ) (m : ℕ → ℕ) (t : ℕ → ℝ)
    (h s : ℕ → ℚ) : ℕ → ℝ → Prop
  | zero : Reach f D m t h s 0 0
  | one : Reach f D m t h s 0 1
  | mark (i : ℕ) (hi : i ∈ D) : Reach f D m t h s i (t i)
  | left (i : ℕ) (hi : i ∈ D) : Reach f D m t h s i (t i - h i)
  | right (i : ℕ) (hi : i ∈ D) : Reach f D m t h s i (t i + h i)
  | step {i x} : Reach f D m t h s i x → Reach f D m t h s i (f^[m i] x)
  | up {i x} : Reach f D m t h s (i+1) x → Reach f D m t h s i x
  | offset {i x} : Reach f D m t h s (i+1) x → Reach f D m t h s i (x + s (i+1))

/-- At each level select a cut and two rational numbers. Reject on escape
or when generated points straddle any other cut at their level. -/
def pointTest (f : ℝ → ℝ) (c : ℝ) (D : Set ℕ) (m : ℕ → ℕ) : Prop :=
  ∃ (t : ℕ → ℝ) (h s : ℕ → ℚ), ∀ i ∈ D,
    t i ∈ cuts f c (m i) ∧ 0 < h i ∧ s i ≠ 0 ∧
    (∀ x, Reach f D m t h s i x → x ∈ Icc 0 1) ∧
    ∀ x y, Reach f D m t h s i x → Reach f D m t h s i y →
      ∀ z ∈ cuts f c (m i), x < z → z < y → z = t i

def logistic (a x : ℝ) : ℝ := a*x*(1-x)

def tent (s x : ℝ) : ℝ := s * min x (1-x)

def once (a : ℝ) : Prop :=
  ∃ m, schedule (Iic 1) m ∧ tower (logistic a) (Iic 1) m

/-- A name gives the parameter to precision 2⁻ⁿ at index n.
An answer obtained after finitely many queries must be constant on
valid inputs agreeing with a sufficiently long finite prefix. -/
def nameOf (a : ℝ) (q : ℕ → ℚ) := ∀ n : ℕ, |(q n : ℝ)-a| < (1/2 : ℝ)^n

def decidableFromNames (P : ℝ → Prop) : Prop :=
  ∀ a ∈ Icc (2:ℝ) 4, ∀ q, nameOf a q → ∃ N : ℕ,
    ∀ b ∈ Icc (2:ℝ) 4, ∀ r, nameOf b r → (∀ n < N, r n = q n) → (P b ↔ P a)

theorem main :
    (∀ (f : ℝ → ℝ) (c : ℝ), unimodal f c →
      (∀ n, (cuts f c n).Finite) ∧
      ∀ D m, schedule D m → (tower f D m ↔ pointTest f c D m)) ∧
    (∀ a : ℝ, 0 < a → a ≤ 4 → unimodal (logistic a) (1/2)) ∧
    (∀ a : ℝ, 0 < a → a ≤ 2 → tower (logistic a) univ (fun i => 2^i)) ∧
    once 2 ∧ ¬ once 4 ∧ ¬ decidableFromNames once ∧
    (∀ s : ℝ, 1 < s → s ≤ 2 → unimodal (tent s) (1/2) ∧
      ∀ k : ℕ, (∃ m, schedule (Iic k) m ∧ tower (tent s) (Iic k) m) ↔
        s ^ (2^k : ℕ) ≤ 2) := by
  sorry

end

end OMA.S_mo_347886

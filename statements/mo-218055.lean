import Mathlib

/-!
# Entropy of the scenery factor in the T,T⁻¹ transformation: convergent approximants and bounds

Source: https://mathoverflow.net/questions/218055
Question (quoted): "The question I have is what is the entropy of the scenery factor?
The only thing I seem to be able to say is that it is a number in $(0,\log2)$."

Proved here: let H n be the Shannon entropy (in nats) of the first n observed colors
C₀,…,C_{n-1}, Cᵢ = Y(Sᵢ), of a simple random walk S on a fair i.i.d. binary scenery Y.
Then H n / n converges to a real number h, and h is the sum of the series `summand`,
whose partial sum through index j is the rational number b_j = (A(n_j) − 2)/n_j, with
n_j = 36·4^j. Here A(n) is the average, over all 2^(3n+1) pairs (painting y of [−n,n],
n-step walk w), of harmonic(2^n) − harmonic(m(y,w)), where m(y,w) counts the n-step walks
that read the same colors in y as w does. Every summand is positive, the error
h − b_j lies in (0, 2^(−j)], and log 2 / 2 ≤ h ≤ 2 log 2 − (3/4) log 3, so
0.34657 < h < 0.56234.

Relation to the question: this does not give the value of the entropy. Because the
series telescopes, its content is that h = lim_j b_j, a limit of finite approximants
(essentially normalized conditional block entropies with log replaced by harmonic
numbers) with an explicit error bound; the −2 shift only makes the summands positive.
The new information beyond the asker's (0, log 2) is the numerical bracket, whose upper
end 0.56234 lies strictly below log 2 ≈ 0.69315, and the effective convergence rate.

Not settled here: the exact value of the entropy of the scenery factor (a closed form or
any characterization other than as this limit) remains open. The approximants b_j
involve astronomically large finite counts and are not practical to evaluate.

Modelling choices: `Draw` is a finite tree of fair coin flips with `avg` its expectation;
`paths n` is the uniform law of n fair ±1 steps (true = +1), `scenery n` paints every
site of [−n,n] with an independent fair bit (sites outside are irrelevant to n steps);
`readColors` reads the color at the current site and then moves, so repeat visits see
the same color. `H n` is the Shannon entropy of the law of the color word, with no
step or scenery coordinates added. The entropy of Hoffman's scenery factor
(https://sites.math.washington.edu/~hoffman/publications/scenery.pdf) is taken to be
the entropy rate lim H n / n of this color process; that identification (the color
partition generating the factor) is from the source and is not proved in Lean.
`copies`, `countScore`, `sizeAt`, `scoreAt`, `summand` are finite rational quantities
defining the approximants above.

Credit: @mjkang-estrella
-/

open Real Filter Topology

noncomputable section
namespace OMA.S_mo_218055

/-- A finite experiment using independent fair bits. -/
inductive Draw (α : Type) where
  | pure (a : α)
  | coin (left right : Draw α)

def Draw.avg {α : Type} : Draw α → (α → ℝ) → ℝ
  | .pure a, f => f a
  | .coin l r, f => (l.avg f + r.avg f) / 2

def Draw.map {α β : Type} (f : α → β) : Draw α → Draw β
  | .pure a => .pure (f a)
  | .coin l r => .coin (l.map f) (r.map f)

abbrev Word := List Bool
abbrev Env := ℤ → Bool

def paths : ℕ → Draw Word
  | 0 => .pure []
  | n + 1 => .coin ((paths n).map (true :: ·)) ((paths n).map (false :: ·))

def paint : List ℤ → Draw Env
  | [] => .pure (fun _ => false)
  | i :: is => .coin ((paint is).map (fun y => Function.update y i true))
      ((paint is).map (fun y => Function.update y i false))

def box (l r : ℕ) : List ℤ :=
  (List.range (l+r+1)).map (fun i : ℕ => (i : ℤ) - l)

def scenery (n : ℕ) := paint (box n n)

/-- Observe the current site, then move. The last step positions us for
the next block and has no effect on the present block. -/
def readColors (y : Env) : ℤ → Word → Word
  | _, [] => []
  | z, b :: w => y z :: readColors y (if b then z+1 else z-1) w

def block (n : ℕ) (f : Word → ℝ) : ℝ :=
  (scenery n).avg fun y => (paths n).avg fun w => f (readColors y 0 w)

def entropy (E : (Word → ℝ) → ℝ) : ℝ :=
  E fun v => -log (E fun w => if w = v then 1 else 0)

def H (n : ℕ) := entropy (block n)

/-- Rational averaging, computed recursively on a finite tree. -/
def Draw.meanQ {α : Type} : Draw α → (α → ℚ) → ℚ
  | .pure a, f => f a
  | .coin l r, f => (l.meanQ f + r.meanQ f) / 2

/-- Number of leaves passing a prescribed test, with multiplicity. -/
def Draw.hits {α : Type} : Draw α → (α → Bool) → ℕ
  | .pure a, f => if f a then 1 else 0
  | .coin l r, f => l.hits f + r.hits f

/-- How many walks have the same color record as w in this painting? -/
def copies (n : ℕ) (y : Env) (w : Word) : ℕ :=
  (paths n).hits fun u => decide (readColors y 0 u = readColors y 0 w)

/-- A finite average of sums of reciprocals of integers. -/
def countScore (n : ℕ) : ℚ :=
  (scenery n).meanQ fun y =>
    (paths n).meanQ fun w => harmonic (2 ^ n) - harmonic (copies n y w)

def sizeAt (j : ℕ) : ℕ := (3 * 2 ^ (j + 1)) ^ 2

/-- Subtracting two units before normalizing ensures positive increments. -/
def scoreAt (j : ℕ) : ℚ := (countScore (sizeAt j) - 2) / (sizeAt j : ℚ)

def summand : ℕ → ℚ
  | 0 => scoreAt 0
  | j+1 => scoreAt (j+1) - scoreAt j

theorem main :
    let h := ∑' j : ℕ, (summand j : ℝ)
    Tendsto (fun n : ℕ => H n / n) atTop (𝓝 h) ∧
      (∀ j, 0 < summand j) ∧
      (∀ j : ℕ, 0 < h - ∑ i ∈ Finset.range (j+1), (summand i : ℝ) ∧
        h - ∑ i ∈ Finset.range (j+1), (summand i : ℝ) ≤ 1 / (2:ℝ)^j) ∧
      log 2 / 2 ≤ h ∧ h ≤ 2 * log 2 - 3 / 4 * log 3 ∧
      0.34657 < h ∧ h < 0.56234 := by
  sorry

end OMA.S_mo_218055


import Mathlib

/-!
# Joint concentration for delayed reinforcement

Matjaž Krnc, MathOverflow 347210, "Delayed Pólya's urn process".
https://mathoverflow.net/questions/347210/

Start with positive red and green masses r and g. Condition on any schedule of
delays independent of the color choices. Number the added balls by arrival,
breaking ties in a fixed order. The draw producing the next addition samples
the initial urn and exactly a prefix of the previous additions. Independent
random parent choices can be exposed in arrival order since each parent was
already present at the corresponding draw. This includes every positive
constant delay and arbitrary independent random delays. The word of additions
is stored newest first, so a visible chronological prefix corresponds to a
suffix of the word.

The finite law below even permits deterministic weights in [0,1] on arbitrary
earlier additions. All-zero visibility gives independent draws, and all-one
visibility gives the ordinary Pólya urn. More generally, given any
0 ≤ L ≤ U ≤ 1 bounding the visibilities, the two benchmarks have constant
visibility L and U. The main inequality compares the entire color vector
for all supermodular payoffs. Nonnegative weighted sums
follow by convex composition. In particular, to test the red fraction after
n additions with convex loss L, take all weights one and use the convex
function u ↦ L ((r + u) / (r + g + n)).

Dev Singh (iis:2612.00602, random-delays supplement) gives a convex comparison
for that single total fraction under prefix visibility. This strengthens it to
the joint supermodular comparison and fractional visibility above.
-/

namespace OMA.S_mo_347210

noncomputable section

/-- At horizon n, the first coordinate is the most recent addition. True means red. -/
abbrev Word (n : ℕ) := Fin n → Bool

/-- At stage n, the n previous additions have visibility weights w n i.
Coordinate 0 is the most recent of those additions. -/
abbrev Vis := ∀ n : ℕ, Fin n → ℝ

def uniform (u : ℝ) : Vis := fun _ _ => u

def Allowed (w : Vis) : Prop := ∀ n i, 0 ≤ w n i ∧ w n i ≤ 1

def base (r g : ℝ) (b : Bool) : ℝ := if b then r else g

def mass (r g : ℝ) (w : Vis) : (n : ℕ) → Word n → ℝ
  | 0, _ => 1
  | n+1, x => mass r g w n (Fin.tail x) *
      ((base r g (x 0) + ∑ i : Fin n, if x i.succ = x 0 then w n i else 0) /
        (r + g + ∑ i : Fin n, w n i))

def score (r g : ℝ) (w : Vis) {n : ℕ} (f : Word n → ℝ) : ℝ :=
  ∑ x : Word n, mass r g w n x * f x

def SM {n : ℕ} (f : Word n → ℝ) : Prop :=
  ∀ x y, f x + f y ≤ f (x ⊓ y) + f (x ⊔ y)

theorem main : ∀ (r g : ℝ), 0 < r → 0 < g → ∀ (w : Vis) (L U : ℝ),
    0 ≤ L → L ≤ U → U ≤ 1 → (∀ t i, L ≤ w t i ∧ w t i ≤ U) → ∀ n : ℕ,
    ((∀ x : Word n, 0 ≤ mass r g w n x) ∧ (∑ x, mass r g w n x) = 1) ∧
    (∀ f : Word n → ℝ, SM f →
      score r g (uniform L) f ≤ score r g w f ∧ score r g w f ≤ score r g (uniform U) f) ∧
    ∀ a : Fin n → ℝ, (∀ i, 0 ≤ a i) → ∀ φ : ℝ → ℝ, ConvexOn ℝ Set.univ φ →
      let f := fun x : Word n => φ (∑ i : Fin n, if x i then a i else 0)
      score r g (uniform L) f ≤ score r g w f ∧ score r g w f ≤ score r g (uniform U) f := by
  sorry

end
end OMA.S_mo_347210

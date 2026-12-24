import Mathlib

/-!
# Claes–Miyamoto's Mallows limit for homogeneous Levine words

Source: https://arxiv.org/html/2602.10992v2#S5 (Conjecture 5.1(b) of J. Claes and R. Miyamoto,
Golombic and Levine sequences, arXiv:2602.10992v2; the definitions are in Sections 1, 3 and 5)

Words are the elements of the free group F ℤ over the integers. Every word has a unique reduced
form (b_1^m_1 … b_k^m_k) with k ≥ 0, nonzero integers m_j and b_j ≠ b_(j+1) (Remark 3.1). The
length #(b_1^m_1 … b_k^m_k) = m_1 + … + m_k is a group homomorphism F ℤ → ℤ. The golombic
operators Γ_z : F ℤ → F ℤ (z ∈ ℤ) form the unique family with Γ_z () = (), Γ_z (b) = (z^b) and
Γ_z (v w) = Γ_z v · Γ_(z + #v) w for all z, b ∈ ℤ and words v, w (Theorem 3.2); in particular
Γ_z (b^(-1)) = ((z - 1)^(-b)). The reverse of w = (b_1^m_1 … b_k^m_k) is
w̄^(-1) = (b_k^m_k … b_1^m_1), where w̄ = (b_1^(-m_1) … b_k^(-m_k)). The Levine operator L sends
w to the reverse of Γ_1 w, and the Levine sequence based at w is ℓ_n w = #(L^(n-1) w) for
n = 1, 2, 3, … A word in reduced form is homogeneous if {b_1, …, b_k} or {-b_1, …, -b_k} is a
subset of ℕ_0 = {0, 1, 2, …}, and {m_1, …, m_k} or {-m_1, …, -m_k} is a subset of ℕ = {1, 2, …}.

The source only cites Mallows's constant κ = A369988 ≈ 0.278877061, as established in its
references [9]–[11]; the definition used here is the one in [10] = R. Miyamoto,
arXiv:2404.11455v2, Section 4. For a decreasing f : [0,1] → [0,1] with f(0) = 1 there,
(T f)(x) = (∫_x^1 f*) / ∫_0^1 f with the pseudo-inverse f*(y) = sup {x ∈ [0,1] : f(x) ≥ y}.
The canonical iterates are h_n = T^n 1 for n ≥ 0 (so h_1(x) = 1 - x and h_2(x) = (1 - x)^2),
and κ = inf_n ∫_0^1 h_n (equation (10) there; OEIS A369988, formula (1)).

Conjecture 5.1(b): let w be a homogeneous word. Then the Levine sequence ℓ w is either bounded
or lim_(n → ∞) ℓ_(n+1) w / (ℓ_n w · ℓ_(n-1) w) = κ.

Conventions:
- F ℤ is Mathlib's FreeGroup ℤ. FreeGroup.toWord w is the reduced form spelled letter by
  letter, (b, true) for b^1 and (b, false) for b^(-1); a power b^m of the reduced form is |m|
  equal letters, so the letters of toWord are the b_j and their flags are the signs of the m_j.
  IsHomogeneous reads the two conditions off toWord.
- golombic z w applies the rules above letter by letter to toWord w: a letter b^1 gives (z^b)
  and moves z to z + 1, a letter b^(-1) gives ((z - 1)^(-b)) and moves z to z - 1. By
  Theorem 3.2 this is Γ_z w. wordLength is #, computed on toWord. reverseWord w is w̄^(-1), with
  w̄ the image of w under the homomorphism sending each letter b to b^(-1).
- levineNumber w n = #(L^n w) is the source's ℓ_(n+1) w (indices shifted to start at 0). The
  source's ratio ℓ_(m+1) w / (ℓ_m w · ℓ_(m-1) w) for m ≥ 2 is levineNumber w (n + 2) /
  (levineNumber w (n + 1) * levineNumber w n) with m = n + 2, computed in ℝ; the limit is along
  Filter.atTop.
- Bounded means ∃ C, ∀ n, |ℓ_n w| ≤ C. Either/or is read as an inclusive or.
- Division: in the unbounded case no term is 0 (L maps homogeneous words to homogeneous words,
  a nonempty homogeneous word has nonzero length, and L sends the empty word to itself), so
  Lean's convention x / 0 = 0 does not enter there.
- The transform is written as (T f)(x) = (∫_0^1 max (f(t) - x) 0 dt) / ∫_0^1 f, as in the
  site's statement. For decreasing f : [0,1] → [0,1] with f(0) = 1 (every iterate) and
  x ∈ [0,1] this equals the cited (∫_x^1 f*) / ∫_0^1 f by the layer-cake formula.
  stribolicIterate starts at the constant 1 = h_0, so stribolicIterate n = h_n on [0,1]; the
  areas are 1, 1/2, 1/3, 3/10, 2/7, … (OEIS A369990 over A369991). The infimum over n ≥ 0 equals
  the one over n ≥ 1 that starts at h_1(x) = 1 - x. Values off [0,1] are never used.

Not stated here: part (a) of Conjecture 5.1 (golombic sequences, limit φ - 1) and
Conjecture 5.2.

Credit: @cenyejinxi
-/

namespace OMA.S_levine_homogeneous_limit

/-- Γ_z applied letter by letter to a list of letters, (b, true) = b^1 and (b, false) = b^(-1):
Γ_z (b^1 v) = (z^b) Γ_(z+1) v and Γ_z (b^(-1) v) = ((z - 1)^(-b)) Γ_(z-1) v. -/
def gammaAux : ℤ → List (ℤ × Bool) → FreeGroup ℤ
  | _, [] => 1
  | z, (b, true) :: v => FreeGroup.of z ^ b * gammaAux (z + 1) v
  | z, (b, false) :: v => FreeGroup.of (z - 1) ^ (-b) * gammaAux (z - 1) v

/-- The golombic operator Γ_z on the free group over ℤ (Theorem 3.2 of the source). -/
def golombic (z : ℤ) (w : FreeGroup ℤ) : FreeGroup ℤ :=
  gammaAux z w.toWord

/-- The length # : F ℤ → ℤ, the sum of the exponents of the reduced form. -/
def wordLength (w : FreeGroup ℤ) : ℤ :=
  (w.toWord.map fun p => if p.2 then (1 : ℤ) else -1).sum

/-- The involution w ↦ w̄ replacing each letter b by b^(-1). -/
def bar : FreeGroup ℤ →* FreeGroup ℤ :=
  FreeGroup.lift fun b => (FreeGroup.of b)⁻¹

/-- The reverse w̄^(-1) = (b_k^m_k … b_1^m_1) of w = (b_1^m_1 … b_k^m_k). -/
def reverseWord (w : FreeGroup ℤ) : FreeGroup ℤ :=
  (bar w)⁻¹

/-- The Levine operator L = L_1: Γ_1 followed by reversal. -/
def levineOp (w : FreeGroup ℤ) : FreeGroup ℤ :=
  reverseWord (golombic 1 w)

/-- levineNumber w n = #(L^n w), the source's Levine number ℓ_(n+1) w. -/
def levineNumber (w : FreeGroup ℤ) (n : ℕ) : ℤ :=
  wordLength (levineOp^[n] w)

/-- A word is homogeneous: its letters are all ≥ 0 or all ≤ 0, and its exponents are all
positive or all negative (read off the reduced word). -/
def IsHomogeneous (w : FreeGroup ℤ) : Prop :=
  ((∀ p ∈ w.toWord, 0 ≤ p.1) ∨ (∀ p ∈ w.toWord, p.1 ≤ 0)) ∧
    ((∀ p ∈ w.toWord, p.2 = true) ∨ (∀ p ∈ w.toWord, p.2 = false))

/-- The transform T: (T f)(x) = (∫_0^1 max (f(t) - x) 0 dt) / ∫_0^1 f. -/
noncomputable def stribolicTransform (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ t in (0 : ℝ)..1, max (f t - x) 0) / ∫ t in (0 : ℝ)..1, f t

/-- The canonical iterates h_n = T^n 1, starting from the constant function 1. -/
noncomputable def stribolicIterate : ℕ → ℝ → ℝ
  | 0 => fun _ => 1
  | n + 1 => stribolicTransform (stribolicIterate n)

/-- Mallows's constant κ: the infimum of the areas ∫_0^1 h_n of the canonical iterates. -/
noncomputable def mallowsConstant : ℝ :=
  ⨅ n : ℕ, ∫ x in (0 : ℝ)..1, stribolicIterate n x

theorem main : ∀ w : FreeGroup ℤ, IsHomogeneous w →
    (∃ C : ℤ, ∀ n : ℕ, |levineNumber w n| ≤ C) ∨
      Filter.Tendsto
        (fun n : ℕ => (levineNumber w (n + 2) : ℝ) /
          ((levineNumber w (n + 1) : ℝ) * (levineNumber w n : ℝ)))
        Filter.atTop (nhds mallowsConstant) := by
  sorry

end OMA.S_levine_homogeneous_limit

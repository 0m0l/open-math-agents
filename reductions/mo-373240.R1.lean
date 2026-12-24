import OMAStatements.S_mo_373240

/-! Isolate the reversible-walk argument, the two tagged ranks, Pittel's
rank estimates, and the upper estimate obtained by following one old partner. -/
namespace OMA.R_mo_373240_R1

open OMA.S_mo_373240 Filter
open scoped Topology

/-- A probe on a finite reversible chain gives a lower bound for the
unmodified correlation at each even time, including periodic chains. -/
def H1 : Prop := ∀ (k s : ℕ) (P : (TaggedState (k+2) → ℝ) → (TaggedState (k+2) → ℝ)),
  (∀ f g, moment (P f) g = moment f (P g)) →
  (∀ (a : ℝ) f, P (fun x => a * f x) = fun x => a * P f x) →
  P (witness k) = (fun x => eigen k * witness k x) →
  eigen k ^ (2*s) * mass k ^ 2 ≤
    (((k+2 : ℕ) : ℝ) * moment (tagged k) ((P^[2*s]) (tagged k))) * energy k

/-- Reversibility, the two-rank eigenvalue, and the uniformly tagged couple. -/
def H2 : Prop := ∀ k : ℕ,
  (∀ f g : TaggedState (k+2) → ℝ, moment (tagStep f) g = moment f (tagStep g)) ∧
  (∀ (a : ℝ) (f : TaggedState (k+2) → ℝ), tagStep (fun x => a * f x) = fun x => a * tagStep f x) ∧
  tagStep (witness k) = (fun x => eigen k * witness k x)

/-- The matched-rank and uniform-rank estimates give the triangle witness a
positive signal. These quantities are all computed at a single time. -/
def H3 : Prop := ∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
  0 < energy k ∧ (3 / 16 * Real.exp (-(2*c)) - δ) * energy k ≤
    eigen k ^ (2*(ticks (k+2) c / 2)) * mass k ^ 2

/-- An old matched label evolves as a single tagged rank. The probability
of changing the original proposal transcript in one step tends to zero. -/
def H4 : Prop :=
  (∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop, ∀ t, overlap (k+2) (2*(t/2)) - δ ≤ overlap (k+2) t) ∧
  (∀ c : ℝ, 0 < c → ∀ δ : ℝ, 0 < δ → ∀ᶠ k : ℕ in atTop,
    overlap (k+2) (ticks (k+2) c) ≤ Real.exp (-c) + δ) ∧
  (∀ t : ℕ → ℕ, Tendsto (fun k => (t k : ℝ) / relaxation (k+2)) atTop atTop →
    Tendsto (fun k => overlap (k+2) (t k)) atTop (𝓝 0))

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_mo_373240.main := by
  rintro middle tags triangleBound ⟨parity, upper, late⟩
  refine ⟨?_,late⟩
  intro c hc ε hε
  have pos : 0 < ε / 2 := by linarith
  filter_upwards [triangleBound c hc (ε/2) pos, parity (ε/2) pos, upper c hc ε hε]
    with k hg hp hu
  obtain ⟨symm,scale,mode⟩ := tags k
  let t := ticks (k+2) c
  have hm := middle k (t/2) tagStep symm scale mode
  change eigen k ^ (2*(t/2)) * mass k ^ 2 ≤ overlap (k+2) (2*(t/2)) * energy k at hm
  have hl : 3/16*Real.exp (-(2*c)) - ε/2 ≤ overlap (k+2) (2*(t/2)) :=
    le_of_mul_le_mul_right (hg.2.trans hm) hg.1
  have nearest := hp t
  exact ⟨by dsimp [t] at hl nearest; linarith,hu⟩

end OMA.R_mo_373240_R1

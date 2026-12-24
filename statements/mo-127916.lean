import Mathlib

/-!
# Central tails of weighted chi-squared variables
Source: https://mathoverflow.net/questions/127916
Credit: @seionwon

For either reading of the second displayed formula, two finite sums of
one-dimensional gamma probabilities enclose the exact tail. The upper
enclosures converge even if the window degenerates. Thus a strict
ordering certified by disjoint enclosures holds for the actual iid
variables, repeated or zero weights included. The final clause exhibits
the failure of the printed squared comparison at K=2.
-/
namespace OMA.S_mo_127916
open MeasureTheory ProbabilityTheory Set Finset Filter
open scoped ENNReal Topology
noncomputable section

def chi (K : ℕ) := gammaMeasure ((K:ℝ)/2) (1/2)
def score {N : ℕ} (w : Fin N → ℝ) (square : Bool) (x : Fin N → ℝ) :=
  ∑ i, w i*(if square then (x i)^2 else x i)
def tail {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square : Bool) (e : ℝ) :=
  (Measure.pi fun _ : Fin N => chi K).real {x | e*K ≤ |score w square x-K|}
def mesh (m : ℕ) := (1:ℝ)/(m+1:ℕ)
def corner {N : ℕ} (m : ℕ) (z : Fin N → ℤ) (i : Fin N) := ((z i:ℝ)+1)/(m+1:ℕ)
def error {N : ℕ} (w : Fin N → ℝ) (square : Bool) (m : ℕ) (z : Fin N → ℤ) :=
  ∑ i, |w i| * (if square then mesh m*(2*|corner m z i|+mesh m) else mesh m)
def fits {N : ℕ} (m : ℕ) (z : Fin N → ℤ) := ∀ i, |corner m z i| ≤ m+1
def passes {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square inside : Bool) (e : ℝ)
    (m : ℕ) (z : Fin N → ℤ) : Prop :=
  fits m z ∧ if inside then |score w square (corner m z)-K|+error w square m z < e*K
    else e*K+error w square m z ≤ |score w square (corner m z)-K|
def mass {N : ℕ} (K : ℕ) (w : Fin N → ℝ) (square inside : Bool) (e : ℝ) (m : ℕ) :=
  by classical exact (∑' z : Fin N → ℤ, if passes K w square inside e m z then
      ∏ i, chi K (Ioc ((z i:ℝ)/(m+1:ℕ)) (corner m z i)) else (0:ℝ≥0∞)).toReal

theorem main :
    (∀ N K : ℕ, 2 ≤ K → ∀ w : Fin N → ℝ, ∀ square : Bool, ∀ e : ℝ,
      (∀ m, mass K w square false e m ≤ tail K w square e ∧
        tail K w square e ≤ 1-mass K w square true e m) ∧
      Tendsto (fun m => 1-mass K w square true e m) atTop (𝓝 (tail K w square e))) ∧
    (let ν := chi 2
     ν.real {x : ℝ | 2 ≤ |x-2|} < ν.real {x : ℝ | 2 ≤ |x^2-2|}) := by
  sorry

end
end OMA.S_mo_127916

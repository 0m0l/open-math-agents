import Mathlib

/-!
For every integer p at least two, a jointly continuous family of real
maps has locally attracting cycles of successive least periods p, p²,
p³ and so on. The first cycle can be placed at any prescribed ordered
list of distinct real coordinates. The list supplies the placement
parameters, while one real parameter controls the cascade. At each
integer parameter value the new branches coalesce onto the preceding
orbit. This is a continuous piecewise linear construction in the state.

Source: https://mathoverflow.net/questions/428458
Credit: @dzako.
-/

namespace OMA.S_mo_428458

noncomputable section

def size (p k : ℕ) := p^(k+1)
def radius (p : ℕ) (d : ℝ) : ℕ → ℝ
  | 0 => d/8
  | k+1 => radius p d k/(16*((p:ℝ)+1))
def step (p : ℕ) (d : ℝ) (k : ℕ) := radius p d k/(4*((p:ℝ)+1))
def hat (a x : ℝ) := max 0 (min a (2*a-4*|x|))
def sites (p : ℕ) (d : ℝ) (v : ℕ → ℝ) : ℕ → ℝ → ℕ → ℝ
  | 0, s, i => s*v (i%p)
  | k+1, s, i =>
    let j := i%size p (k+1)
    sites p d v k 1 (j%size p k)+s*step p d k*((j/size p k:ℕ):ℝ)
def increment (p : ℕ) (d : ℝ) (v : ℕ → ℝ) : ℕ → ℝ → ℝ → ℝ
  | 0, s, x => ∑ i ∈ Finset.range p, v ((i+1)%p)*hat s ((x-sites p d v 0 s i)/d)
  | k+1, s, x => ∑ i ∈ Finset.range (size p (k+1)),
    (((((i+1)%size p (k+1))/size p k:ℕ):ℝ))*
      hat (s*step p d k) (x-sites p d v (k+1) s i)
def family (p : ℕ) (d : ℝ) (v : ℕ → ℝ) (t x : ℝ) :=
  ∑' k : ℕ, increment p d v k (max 0 (min 1 (t-k))) x

theorem main : ∀ p : ℕ, 2 ≤ p →
    (∀ d : ℝ, Continuous (fun z : (ℕ → ℝ)×ℝ×ℝ ↦ family p d z.1 z.2.1 z.2.2)) ∧
    ∀ v : ℕ → ℝ, (∀ i < p, ∀ j < p, i ≠ j → v i ≠ v j) →
    ∃ d : ℝ, 0 < d ∧
      (∀ x, family p d v 0 x = 0) ∧ (∀ i < p, sites p d v 0 1 i = v i) ∧
      (∀ i, sites p d v 0 0 i = 0) ∧
      (∀ k i, Continuous (fun s ↦ sites p d v k s i) ∧
        sites p d v (k+1) 0 i = sites p d v k 1 i) ∧
      ∀ k : ℕ, ∀ s ∈ Set.Ioc (0:ℝ) 1,
        let X := sites p d v k s
        let F := family p d v (k+s)
        (∀ i j, X i = X j ↔ i%size p k = j%size p k) ∧
        (∀ i, ∃ ε : ℝ, 0 < ε ∧ ∀ x, |x-X i| < ε → F x = X (i+1)) ∧
        (∀ n : ℕ, F^[n] (X 0) = X n) ∧
        (∀ n : ℕ, F^[n] (X 0) = X 0 ↔ size p k ∣ n) := by
  sorry

end

end OMA.S_mo_428458

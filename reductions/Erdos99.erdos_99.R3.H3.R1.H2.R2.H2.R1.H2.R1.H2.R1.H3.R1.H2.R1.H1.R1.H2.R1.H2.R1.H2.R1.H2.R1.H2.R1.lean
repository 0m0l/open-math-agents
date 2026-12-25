import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1)
-- Credit: @Stratkoss

/-!
# Path of near contacts from every rim vertex on `L2coreFullSmooth`

Idea and proof sketch: unreviewed preprint «What obstructs a contraction at a fixed size?»,
github.com/Bruhder101/erdos-99-partial-results, `papers/fixed-n.tex`, Theorem 1.1 (Anonymous, AI-assisted).
Variant used here: move the rim vertex `p = c (i+1)` by `s' ∈ (s, min path cost)` along the inner bisector
`w = c i + c (i+2) - 2 c (i+1)`, `s = ‖w‖`, and each interior site `x` by `max 0 (s' - (1-η) d x)`, where `d x`
is the cheapest directed cost from `p`; this is a pop with `S = {p}` (no Gordan step needed).
- `H1`: in every rim configuration without such a pop, from every rim vertex `p` a directed path
  `p = x 0, x 1, …, x m ∈ V \ {p}` through interior sites has `⟪d, w⟫ > 0`, `|d × w| ≤ ‖w‖` at each step `d`, and total
  cost `∑ (⟪d,w⟫ - √(‖w‖² - (d×w)²)) / ‖w‖ ≤ ‖w‖ = 2 sin(τ_p/2)`.
- `H2`: `L2coreFullSmooth` with this path condition added at every rim vertex.
-/

open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal

namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (fun p => ∃ q∈A, dist p q=D)
(∀ p∈A, ∀ q∈A, p≠q→1≤dist p q)→(∀ p∈A, ∀ q∈A, dist p q=1→p∈V)→π*D-1<V.card→
(¬∃ S⊂V, S.Nonempty∧∃ T : Finset ℝ², T.card=(A \ V).card+S.card∧
(∀ s∈T, ∀ t∈T, s≠t→1≤dist s t)∧(∀ t∈T, ∀ v∈V \ S, 1<dist t v)∧∀ t∈T, ∀ y∈(V \ S)∪T, dist t y<D)→
∀ c : ℕ → ℝ², ((∀ i, c (i+V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
(∀ i, dist (c i) (c (i+1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i+1) →
 0 < (c (i+1) 0-c i 0)*(r 1-c i 1)-(c (i+1) 1-c i 1)*(r 0-c i 0)) ∧
(∀ i, ⟪c (i+1)-c i, c (i+2)-c (i+1)⟫_ℝ ≤ 1-1/(2*D^2)) ∧
(∀ i, (1-⟪c (i+1)-c i, c (i+2)-c (i+1)⟫_ℝ)^2*D ≤ 5*10^7) ∧
(∀ i j k l, i < j → j ≤ k → k ≤ l → l < i+V.card → dist (c i) (c j) = D →
 dist (c i) (c l) = D → dist (c i) (c k) = D) ∧
∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = c i ∧ q = c (i+1)) ∨ (q = c i ∧ p = c (i+1)))→
∀ i, let w := c i+c (i+2)-2•c (i+1)
∃ m : ℕ, ∃ x : ℕ → ℝ², x 0 = c (i+1) ∧ x m ∈ V ∧ x m ≠ c (i+1) ∧ (m = 1 → x 1 ≠ c i ∧ x 1 ≠ c (i+2)) ∧ (∀ j, 0 < j → j < m → x j ∈ A \ V) ∧
(let d := fun j => x (j+1)-x j; let k := fun j => d j 0*w 1-d j 1*w 0
(∀ j < m, 0 < ⟪d j, w⟫_ℝ ∧ |k j| ≤ ‖w‖) ∧ ∑ j ∈ Finset.range m, (⟪d j, w⟫_ℝ-√(‖w‖^2-k j^2)) ≤ ‖w‖^2)

def H2 : Prop :=
∀ᶠ n : ℕ in atTop, ∀ A : Finset ℝ², A.card=n→let D := diam (A : Set ℝ²)
let V := A.filter (fun p => ∃ q∈A, dist p q=D)
(∀ p∈A, ∀ q∈A, p≠q→1≤dist p q)→D<√(2*√3/π*n)-43/1250→
(∀ p∈A, ∀ q∈A, dist p q=1→p∈V)→
(∃ ω lam : ℝ²→ℝ²→ℝ, (∀ p q, 0≤ω p q∧ω p q=ω q p)∧(∀ p∈A, ∀ q∈A, ω p q≠0↔dist p q=1)∧
 (∀ p q, 0≤lam p q∧lam p q=lam q p)∧(∀ p∈A, ∀ q∈A, lam p q≠0→dist p q=D)∧(∀ v∈V, ∃ q∈A, lam v q≠0)∧
 (∑ p∈A, ∑ q∈A, lam p q=1)∧(∑ p∈A, ∑ q∈A, ω p q=D^2)∧∀ p∈A, ∑ q∈A, ω p q•(p-q)=∑ q∈A, lam p q•(p-q))→
(¬∃ S⊂V, S.Nonempty∧∃ T : Finset ℝ², T.card=(A \ V).card+S.card∧
(∀ s∈T, ∀ t∈T, s≠t→1≤dist s t)∧(∀ t∈T, ∀ v∈V \ S, 1<dist t v)∧∀ t∈T, ∀ y∈(V \ S)∪T, dist t y<D)→
2≤D→π*D-1<V.card→(V.card : ℝ)<π*D→1/(2*sin (π/(2*V.card)))≤D→D≤1/sin (π/V.card)→
(V : Set ℝ²)=(convexHull ℝ (A : Set ℝ²)).extremePoints ℝ→
(∃ c : ℕ → ℝ², ((∀ i, c (i+V.card) = c i) ∧ (Finset.range V.card).image c = V ∧
(∀ i, dist (c i) (c (i+1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i+1) →
 0 < (c (i+1) 0-c i 0)*(r 1-c i 1)-(c (i+1) 1-c i 1)*(r 0-c i 0)) ∧
(∀ i, ⟪c (i+1)-c i, c (i+2)-c (i+1)⟫_ℝ ≤ 1-1/(2*D^2)) ∧
(∀ i, (1-⟪c (i+1)-c i, c (i+2)-c (i+1)⟫_ℝ)^2*D ≤ 5*10^7) ∧
(∀ i j k l, i < j → j ≤ k → k ≤ l → l < i+V.card → dist (c i) (c j) = D →
 dist (c i) (c l) = D → dist (c i) (c k) = D) ∧
∀ p ∈ A, ∀ q ∈ A, dist p q = 1 → ∃ i, (p = c i ∧ q = c (i+1)) ∨ (q = c i ∧ p = c (i+1)))∧
 ∀ i, let w := c i+c (i+2)-2•c (i+1)
 ∃ m : ℕ, ∃ x : ℕ → ℝ², x 0 = c (i+1) ∧ x m ∈ V ∧ x m ≠ c (i+1) ∧ (m = 1 → x 1 ≠ c i ∧ x 1 ≠ c (i+2)) ∧ (∀ j, 0 < j → j < m → x j ∈ A \ V) ∧
 (let d := fun j => x (j+1)-x j; let k := fun j => d j 0*w 1-d j 1*w 0
 (∀ j < m, 0 < ⟪d j, w⟫_ℝ ∧ |k j| ≤ ‖w‖) ∧ ∑ j ∈ Finset.range m, (⟪d j, w⟫_ℝ-√(‖w‖^2-k j^2)) ≤ ‖w‖^2))→
∃ B : Finset ℝ², B.card=n∧(∀ p∈B, ∀ q∈B, p≠q→1≤dist p q)∧diam (B : Set ℝ²)<D

theorem main : H1 → H2 → OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2
  filter_upwards [h1, h2] with n hn1 hn2
  dsimp only at hn1 hn2 ⊢
  intro A hcard hsep hD hunit hstress hpop hD2 hV1 hV2 hlo hhi hext hc
  obtain ⟨c, hc⟩ := hc
  exact hn2 A hcard hsep hD hunit hstress hpop hD2 hV1 hV2 hlo hhi hext
    ⟨c, hc, hn1 A hcard hsep hunit hV1 hpop c hc⟩

end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1

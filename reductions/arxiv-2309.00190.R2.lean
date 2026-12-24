import OMAStatements.S_arxiv_2309_00190
import Mathlib

namespace OMA.R_arxiv_2309_00190_R2
open Filter Finset Topology

private noncomputable def regularGraphs (n d : ℕ) : Finset (SimpleGraph (Fin n)) := by
  classical
  exact Finset.univ.filter fun G => ∀ v, (G.neighborSet v).ncard = d

private noncomputable def orderedPairs (n k l : ℕ) := by
  classical
  exact ((regularGraphs n k).product (regularGraphs n l)).filter
    fun pair => Disjoint pair.1 pair.2

private noncomputable def mass (n k l : ℕ) (g : SimpleGraph (Fin n)) : ℝ := by
  classical
  let pairs := orderedPairs n k l
  exact ((pairs.filter fun pair => pair.1 ⊔ pair.2 = g).card : ℝ) / pairs.card

/-- Transfer a mean-square estimate through a bounded second moment density. -/
def H1 : Prop :=
  ∀ (I : Type) (s : Finset I) (w L y : I → ℝ) (e : ℝ), 0 < e →
    (∀ i ∈ s, 0 ≤ w i) → (∑ i ∈ s, w i * (L i)^2) ≤ 4 →
    (∑ i ∈ s, w i * (y i - 1)^2) ≤ e^2 →
    (∑ i ∈ s, w i * L i * |y i - 1|) ≤ 2*e

/-- Two refinements of the same colour law have matching weighted row totals.
The discrepancy can be bounded by the two column errors and a row error. -/
def H2 : Prop :=
  ∀ (I J : Type) (s : Finset I) (t : Finset J)
    (P Q : I → J → ℝ) (x y : J → ℝ) (u z : I → ℝ),
    (∀ i ∈ s, ∀ j ∈ t, 0 ≤ P i j ∧ 0 ≤ Q i j) →
    (∀ i ∈ s, ∑ j ∈ t, P i j * x j = ∑ j ∈ t, Q i j * y j) →
    (∀ i ∈ s, 0 ≤ u i ∧ ∑ j ∈ t, Q i j = u i * z i) →
    (∑ i ∈ s, |(∑ j ∈ t, P i j) - u i|) ≤
      (∑ j ∈ t, (∑ i ∈ s, P i j) * |x j - 1|) +
      (∑ j ∈ t, (∑ i ∈ s, Q i j) * |y j - 1|) +
      ∑ i ∈ s, u i * |z i - 1|

/-- Direct factor counts or a common four-colour refinement.
The rows are unions. Columns index the colour to be split, with
unused indices padded by zero. The two merges can use different
column laws. All estimates are relative to their own reference laws. -/
def H3 : Prop :=
  ∀ k l : ℕ → ℕ,
    (∀ᶠ n : ℕ in atTop, k n + l n ≤ n - 1 ∧ Even (n * k n) ∧ Even (n * l n)) →
    Tendsto (fun n => k n + l n) atTop atTop →
    ∀ e : ℝ, 0 < e → ∀ᶠ n : ℕ in atTop,
    let s := regularGraphs n (k n + l n)
    let u : ℝ := 1 / s.card
    ∃ (m : ℕ) (P Q : SimpleGraph (Fin n) → Fin m → ℝ)
      (x y w L : Fin m → ℝ) (z : SimpleGraph (Fin n) → ℝ),
      (∀ i ∈ s, ∀ j, 0 ≤ P i j ∧ 0 ≤ Q i j) ∧
      (∀ i ∈ s, ∑ j, P i j = mass n (k n) (l n) i) ∧
      (∀ i ∈ s, ∑ j, P i j * x j = ∑ j, Q i j * y j) ∧
      (∀ i ∈ s, ∑ j, Q i j = u * z i) ∧
      (∀ j, 0 ≤ w j ∧ ∑ i ∈ s, Q i j = w j * L j) ∧
      (∑ j, ∑ i ∈ s, P i j) ≤ 1 ∧
      (∑ j, (∑ i ∈ s, P i j) * (x j - 1)^2) ≤ e^2 ∧
      (∑ j, w j * L j ^ 2) ≤ 4 ∧
      (∑ j, w j * (y j - 1)^2) ≤ e^2 ∧
      (∑ i ∈ s, u * (z i - 1)^2) ≤ e^2

theorem main : H1 → H2 → H3 → type_of% @OMA.S_arxiv_2309_00190.main := by
  classical
  intro cs compare counts k l valid grow
  rw [Metric.tendsto_nhds]
  intro ε pos
  let e := ε/4
  have ep : 0 < e := by unfold e; positivity
  filter_upwards [counts k l valid grow e ep] with n hn
  let s := regularGraphs n (k n + l n)
  let u : ℝ := 1 / s.card
  have up : 0 ≤ u := by unfold u; positivity
  obtain ⟨m,P,Q,x,y,w,L,z,nn,row,balance,qr,col,one,xb,Lb,yb,zb⟩ := hn
  have h := compare _ _ s univ P Q x y (fun _ => u) z
    (fun i hi j _ => nn i hi j) balance (fun i hi => ⟨up,qr i hi⟩)
  have first := cs _ univ (fun j => ∑ i ∈ s, P i j) (fun _ => 1) x e ep
    (fun j _ => sum_nonneg fun i hi => (nn i hi j).1) (by simpa [s] using one.trans (by norm_num : (1:ℝ) ≤ 4)) xb
  have second := cs _ univ w L y e ep (fun j _ => (col j).1) Lb yb
  have us : (∑ _i ∈ s, u) ≤ 4 := by
    simp only [sum_const,nsmul_eq_mul,u,one_div]
    rcases eq_or_ne (s.card : ℝ) 0 with hz|hz
    · simp [hz]
    · rw [mul_inv_cancel₀ hz]; norm_num
  have third := cs _ s (fun _ => u) (fun _ => 1) z e ep
    (fun _ _ => up) (by simpa using us) zb
  simp only [mul_one] at first third
  have colEq (j : Fin m) : ∑ i ∈ s, Q i j = w j * L j := (col j).2
  simp only [colEq] at h
  have total : (∑ i ∈ s, |mass n (k n) (l n) i - u|) ≤ 2*e + 2*e + 2*e := by
    refine le_trans (le_of_eq ?_) (h.trans (add_le_add (add_le_add first second) third))
    exact sum_congr rfl fun i hi => by rw [row i hi]
  change dist ((1/2 : ℝ) * (∑ i ∈ s, |mass n (k n) (l n) i - u|)) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity)]
  unfold e at total
  linarith

end OMA.R_arxiv_2309_00190_R2

import OMAStatements.S_arxiv_2312_15956
import Mathlib

namespace OMA.R_arxiv_2312_15956_R3
open Finset Filter
open scoped Topology

private def hasRainbowCopy {v m k n : ℕ} (left right : Fin m → Fin v)
    (G : Fin k → SimpleGraph (Fin n)) : Prop :=
  ∃ (place : Fin v ↪ Fin n) (color : Fin m ↪ Fin k),
    ∀ e, (G (color e)).Adj (place (left e)) (place (right e))

private noncomputable def rainbowExtremal {v m : ℕ} (left right : Fin m → Fin v)
    (k n : ℕ) : ℕ :=
  sSup {d : ℕ | ∃ G : Fin k → SimpleGraph (Fin n),
    ¬ hasRainbowCopy left right G ∧ ∀ i, d ≤ (G i).edgeSet.ncard}

/-- Differentiate a finite rational quadratic form in a real field direction. -/
def H1 : Prop :=
  ∀ (D : ℝ →+ ℝ), (∀ r : ℚ, D r = 0) →
    (∀ x y : ℝ, D (x*y) = x*D y + D x*y) →
    ∀ (n : ℕ) (B : Fin n → Fin n → ℚ) (x : Fin n → ℝ),
    (∀ i j, B i j = B j i) →
    D (∑ i, ∑ j, (B i j : ℝ) * x i * x j) =
      2 * ∑ i, D (x i) * ∑ j, (B i j : ℝ) * x j

/-- An affine combination of the row potentials is constant, so a
common variation vanishes on every zero-mass tangent vector. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (P : Fin m → Fin n → ℝ) (c : Fin m → ℝ) (v : Fin n → ℝ) (d t : ℝ),
    ∑ i, v i = 0 → ∑ j, c j = 1 → (∀ i, ∑ j, c j * P j i = d) →
    (∀ j, 2 * ∑ i, v i * P j i = t) → t = 0

/-- A transcendental real can be varied to first order over the rationals. -/
def H3 : Prop :=
  ∀ d : ℝ, Transcendental ℚ d → ∃ D : ℝ →+ ℝ, (∀ r : ℚ, D r = 0) ∧
    (∀ x y : ℝ, D (x*y) = x*D y + D x*y) ∧ D d = 1

/-- Finite stationary data. Signed rational combinations of tight colors
are allowed, so individual colors need not be constant on the blocks. -/
def H4 : Prop :=
  ∀ {v m : ℕ} (left right : Fin m → Fin v), 0 < m →
    (∀ e, left e ≠ right e) → ∀ k : ℕ, 0 < k →
    ∃ (d : ℝ) (n s : ℕ) (B : Fin s → Fin n → Fin n → ℚ) (x : Fin n → ℝ) (c : Fin s → ℝ),
      Tendsto (fun N : ℕ => (rainbowExtremal left right k N : ℝ) / N.choose 2) atTop (𝓝 d) ∧
      (∀ j i l, B j i l = B j l i) ∧ ∑ i, x i = 1 ∧ ∑ j, c j = 1 ∧
      (∀ j, ∑ i, ∑ l, (B j i l : ℝ) * x i * x l = d) ∧
      (∀ i, ∑ j, c j * (∑ l, (B j i l : ℝ) * x l) = d)

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2312_15956.main := by
  intro diff cancel vary data v m left right hm hne k hk
  obtain ⟨d,n,s,B,x,c,conv,sym,sx,sc,eq,row⟩ := data left right hm hne k hk
  refine ⟨d,?_,conv⟩
  by_contra ht
  obtain ⟨D,rat,mul,one⟩ := vary d ht
  have zero : D 1 = 0 := by simpa using rat 1
  have mass : ∑ i, D (x i) = 0 := by rw [← map_sum,sx,zero]
  have z := cancel n s (fun j i => ∑ l, (B j i l : ℝ) * x l) c (fun i => D (x i)) d
    (D d) mass sc row (fun j => (diff D rat mul n (B j) x (sym j)).symm.trans (congrArg D (eq j)))
  exact one_ne_zero (one.symm.trans z)

end OMA.R_arxiv_2312_15956_R3

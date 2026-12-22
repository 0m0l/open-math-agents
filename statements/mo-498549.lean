import Mathlib
/-! # Integral polytopes of given genus
https://mathoverflow.net/questions/498549

Using the quoted bounding-box theorem, count column endpoint descriptions instead of arbitrary subsets.
-/
namespace OMA.S_mo_498549
abbrev Pt (d : ℕ) := Fin d → ℝ
abbrev Lat (d : ℕ) := Fin d → ℤ
def incl {d : ℕ} (z : Lat d) : Pt d := fun i => z i
def Eligible (d k : ℕ) (P : Set (Pt d)) : Prop :=
  (∃ s : Finset (Lat d), P = convexHull ℝ (incl '' (s : Set (Lat d)))) ∧
  {z : Lat d | incl z ∈ interior P}.ncard = k
def EquivP {d : ℕ} (P Q : Set (Pt d)) : Prop :=
  ∃ A : Matrix.GeneralLinearGroup (Fin d) ℤ, ∃ b : Lat d,
    Q = (fun x i => (∑ j, ((A.val i j : ℤ) : ℝ) * x j) + b i) '' P
def side (d k : ℕ) := d * d.factorial * k * (7*(k+1))^(d*2^(d+1))
def boxPt {m B : ℕ} (u : Fin m → Fin (B+1)) (v : Fin (B+1)) : Pt (m+1) :=
  Fin.cons (v.val : ℝ) (fun i => ((u i).val : ℝ))
theorem main : ∀ (m k : ℕ), 1 ≤ k → let B := side (m+1) k
  (∀ P, Eligible (m+1) k P → ∃ s : Finset ((Fin m → Fin (B+1)) × Fin (B+1)),
    EquivP P (convexHull ℝ ((fun p : (Fin m → Fin (B+1)) × Fin (B+1) => boxPt p.1 p.2) '' (s : Set _)))) →
  ∃ reps : Finset (Set (Pt (m+1))), reps.card ≤ (1+(B+1)^2)^((B+1)^m) ∧
    ∀ P, Eligible (m+1) k P → ∃ Q ∈ reps, EquivP P Q := by sorry
end OMA.S_mo_498549

import Mathlib

/-!
# Root numbers and analytic ranks of four quadratic twists

The three universal assertions in MathOverflow 476863 admit the same
counterexample if all four genuine Hasse–Weil L-functions have order zero
and positive sign. A sign is specified by the completed functional equation
on the open real interval (0,2), away from the poles of the Gamma factor.

Source: https://mathoverflow.net/questions/476863
Formalization: @manolosake
-/

namespace OMA.S_mo_476863

def factors (a b : ℤ) : Fin 4 → ℤ := ![1,a,b,a*b]

def curve (k d : ℤ) : WeierstrassCurve ℚ := ⟨0,0,0,((k*d^2:ℤ):ℚ),0⟩

noncomputable def completed (N : ℕ) (L : ℂ → ℂ) (s : ℂ) : ℂ :=
  (((Real.sqrt N / (2*Real.pi) : ℝ) : ℂ)^s) * Complex.Gamma s * L s

def signLaw (N : ℕ) (L : ℂ → ℂ) (eps : ℂ) : Prop :=
  ∀ t : ℝ, 0 < t → t < 2 → completed N L (t:ℂ) = eps * completed N L (2-(t:ℂ))

/-- Analytic continuation of the actual Hasse–Weil series on its half-plane of convergence. -/
def hasAnalyticL (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  (∀ z, AnalyticAt ℂ L z) ∧ ∀ s : ℂ, 3 / 2 < s.re → L s = E.LSeries s

def rankZeroPlus (E : WeierstrassCurve ℚ) : Prop :=
  ∃ (N : ℕ) (L : ℂ → ℂ), 0 < N ∧ hasAnalyticL E L ∧
    meromorphicOrderAt L 1 = 0 ∧ signLaw N L 1 ∧
    ∀ eps : ℂ, signLaw N L eps → eps = 1

/- These finite coordinates support the modular-symbol reduction. They
are rational Manin-symbol coordinates on the plus space at level 256.
Each entry below is integral in the indicated basis. -/

def intMatrix {m n : ℕ} (rows : Array (Array ℤ)) : Matrix (Fin m) (Fin n) ℤ :=
  fun i j => (rows.getD i.val #[]).getD j.val 0

/-- Independent rows of U₂, T₃, T₅−4I followed by the first coordinate.
Use PARI msinit(256,2,1), and matindexrank on the vertical concatenation.
The one-based rows are 1,2,3,4,5,6,7,11,12,14,15,16,17,18,19,23,24,31,
35,36,37,38,39,40,41,42,43,48,57,65,69,71,72. -/
def heckeRows : Matrix (Fin 34) (Fin 34) ℤ :=
  intMatrix #[
  #[2, 2, 0, 2, 0, 2, 2, 2, 2, 2, 0, -1, 0, -2, 2, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0],
  #[0, 0, 1, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0],
  #[0, 0, -1, 0, -1, -1, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 0, 0, -1, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, -2, -2, 0, -2, 2, -2, 0, 0, 0, 1, 0, 0, 2, 2, 0, 2, 2, 2, 2, 0, 0, 0, 0, -2, 0, 0, -2, -2, 0, -2, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -2, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
  #[0, 0, 1, 1, -1, 1, -2, 1, -1, 0, 0, 0, 0, 1, -1, -2, 0, -2, -1, -1, 0, 1, 0, 0, 1, 2, 0, -1, 1, 1, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, -1, 0, 1, 0, -1, 1, 1, 0, 0, 0, 0],
  #[0, -1, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  #[4, 2, 2, 4, 0, 4, 0, 4, 2, 4, 0, -2, 0, -2, 2, 0, 0, 0, -2, 2, 0, 2, 0, 0, 2, 2, 0, 2, 2, 2, 0, 0, 0, 0],
  #[0, 1, 1, 2, 0, 2, 1, 2, 1, 1, 0, -2, 0, -2, 1, 1, 0, 0, -2, 1, 0, 1, 0, 1, -1, 1, 0, 2, 0, 0, 0, 2, 0, 0],
  #[0, 1, 2, 2, 1, 2, 1, 2, 1, 0, 0, -1, 0, -1, 0, 1, 0, 0, 0, -1, -2, -1, 0, 0, -1, 1, 0, 1, 1, 0, 0, 1, 0, 0],
  #[0, 0, 0, 0, 0, -1, 1, 0, 0, 0, 0, 1, 0, 3, -2, -1, 0, -1, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1, -1, -1, 0, 0, 0, 0],
  #[0, -1, 0, -2, 1, -2, -1, -2, -1, -1, 0, 1, 0, 1, -1, -2, 0, -1, 1, 0, 1, 0, 0, -1, 0, -1, 0, -1, 0, 0, 0, -1, 0, 0],
  #[0, -1, 0, -2, 1, -1, -1, -2, -1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, -1, 1, -1, 0, 0, 0, 0, 0, -2, 0, 0],
  #[0, 0, 1, 1, 1, 0, 0, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -2, -2, -2, 0, -1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  #[0, 1, -1, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, -2, 1, 1, 0, 2, 1, 1, 0, 0, 0, -1, -1, -1, 0, -2, 1, 0, 0, 0, 0, 0],
  #[0, 1, -1, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, -1, 1, 0, 0, 1, 0, 0, 0, -1, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, 0, 0],
  #[0, 1, -1, 1, -1, 0, 1, -3, -1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, -1, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 3, -1, 0, 1],
  #[0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, -1, 0, -1, 0, 0, 0, 0, -1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 3, 0],
  #[2, 4, 2, 6, -2, 6, 2, 6, 2, 4, 0, -2, 0, -4, 4, 4, 0, 2, -2, 2, 0, 2, 0, 2, 2, 4, 0, 4, 0, 2, 0, 0, 0, 0],
  #[0, 3, -3, 4, 2, 3, 3, 4, 3, 3, 0, -2, 0, -3, 1, 1, 0, 0, 0, 0, -3, 0, 0, -2, -1, -1, 0, 3, 1, 0, 0, 2, 0, 0],
  #[0, -1, 2, -4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -2, -1, 0, -2, -1, -1, 0, 0, 0, 3, 1, 1, 0, 2, -1, -1, 0, 0, 0, 0],
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]]

/-- Winding paths for D=1,5,13,65 in that same basis. Row D evaluates
the sum over a modulo D of the Kronecker character (D/a) times {∞,a/D}. -/
def paths : Matrix (Fin 4) (Fin 34) ℤ :=
  intMatrix #[
  #[1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  #[0, 0, -2, -2, -2, -2, -2, -2, -2, -4, 0, 2, 0, 4, -4, -4, 0, -2, 2, -2, 0, -2, 0, -2, -2, 0, 0, -4, 0, 2, 0, 0, 0, 0],
  #[0, -2, -2, -2, -2, -2, -4, -2, -2, -2, 0, 0, 0, 4, -4, -6, 0, -4, -2, -4, 0, 0, 0, -2, 0, 0, 0, -4, 2, 4, 0, 2, 0, 0],
  #[0, -2, -12, -16, -2, -16, 8, -16, -14, -14, 0, 12, 0, 6, -4, 6, 0, 8, 12, -2, 6, 0, 0, -2, -12, -14, 0, -6, -14, -10, 0, 6, 0, 0]]

def compatible (v : Fin 34 → ℤ) : Prop :=
  heckeRows.mulVec v = Pi.single (33 : Fin 34) (heckeRows.mulVec v 33)

theorem main :
    ∃ k a b : ℤ, Squarefree k ∧ Squarefree a ∧ Squarefree b ∧
      1 < k.natAbs ∧ 1 < a.natAbs ∧ 1 < b.natAbs ∧
      IsCoprime k a ∧ IsCoprime k b ∧ IsCoprime a b ∧
      ∀ i : Fin 4, rankZeroPlus (curve k (factors a b i)) := by
  sorry

end OMA.S_mo_476863

import Mathlib

noncomputable section

namespace OMA.S_g_weighted_data_selection_2_2_3

/-- A vector in the real plane, and a real matrix recorded by its columns. -/
abbrev Vec := ℝ × ℝ
abbrev Mat := Vec × Vec

structure DataSet (n : ℕ) where
  x : Fin n → Vec
  y : Fin n → Vec

def sqV (v : Vec) : ℝ := v.1 ^ 2 + v.2 ^ 2

def sqM (W : Mat) : ℝ := sqV W.1 + sqV W.2

def predict (W : Mat) (x : Vec) : Vec := x.1 • W.1 + x.2 • W.2

def loss {n : ℕ} (D : DataSet n) (W : Mat) : ℝ :=
  (∑ i, sqV (predict W (D.x i) - D.y i)) / (n : ℝ)

def lsLoss {n : ℕ} (D : DataSet n) : ℝ :=
  sInf (Set.range (loss D))

/-- Only entries of the weight function on S are used. -/
def admissible {n : ℕ} (S : Finset (Fin n)) (w : Fin n → ℝ) : Prop :=
  S.card ≤ 3 ∧ (∀ i ∈ S, 0 ≤ w i) ∧ ∑ i ∈ S, w i = 1

def trainLoss {n : ℕ} (D : DataSet n) (S : Finset (Fin n)) (w : Fin n → ℝ)
    (W : Mat) : ℝ :=
  ∑ i ∈ S, w i * sqV (predict W (D.x i) - D.y i)

/-- W minimizes the weighted loss and has least squared Frobenius norm
among all minimizers, including when the selected design is singular. -/
def minNormLS {n : ℕ} (D : DataSet n) (S : Finset (Fin n)) (w : Fin n → ℝ)
    (W : Mat) : Prop :=
  (∀ V : Mat, trainLoss D S w W ≤ trainLoss D S w V) ∧
  ∀ V : Mat, (∀ U : Mat, trainLoss D S w V ≤ trainLoss D S w U) → sqM W ≤ sqM V

/-- The upper bound in the infimum sense, and a sharp dataset. The upper
bound also gives infimum zero when the optimal full loss is zero. -/
theorem main :
    (∀ n : ℕ, 0 < n → ∀ D : DataSet n, ∀ ε : ℝ, 0 < ε →
      ∃ (S : Finset (Fin n)) (w : Fin n → ℝ) (W : Mat),
        admissible S w ∧ minNormLS D S w W ∧ loss D W ≤ (13 / 8) * lsLoss D + ε) ∧
    (∃ n : ℕ, 0 < n ∧ ∃ D : DataSet n, 0 < lsLoss D ∧
      ∀ (S : Finset (Fin n)) (w : Fin n → ℝ) (W : Mat),
        admissible S w → minNormLS D S w W → (13 / 8) * lsLoss D ≤ loss D W) := by sorry

end OMA.S_g_weighted_data_selection_2_2_3


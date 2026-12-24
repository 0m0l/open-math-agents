import Mathlib

namespace OMA.S_arxiv_2602_09928
noncomputable section

abbrev V (n : ℕ) := EuclideanSpace ℝ (Fin n)
abbrev Phase (n m : ℕ) := V n × V m

variable {n m : ℕ}

def barrier (f : Phase n m → V n) (h : V n → ℝ) (β : ℝ) :
    ℕ → Phase n m → ℝ
  | 0, z => h z.1
  | i+1, z => fderiv ℝ (barrier f h β i) z (f z, 0) + β * barrier f h β i z

def layer (b : V m → ℝ) (H : ℕ → Phase n m → ℝ) (i : ℕ) : Set (Phase n m) :=
  {z | 0 ≤ b z.2 ∧ 0 ≤ H i z}

def safe (b : V m → ℝ) (H : ℕ → Phase n m → ℝ) (r : ℕ) : Set (Phase n m) :=
  {z | ∀ i ≤ r, z ∈ layer b H i}

def feasible (f : Phase n m → V n) (b : V m → ℝ) (H : ℕ → Phase n m → ℝ)
    (r : ℕ) (α γ : ℝ) (z : Phase n m) (q : V m) : Prop :=
  0 ≤ fderiv ℝ (fun y : Phase n m => b y.2) z (f z, q) + α * b z.2 ∧
  0 ≤ fderiv ℝ (H r) z (f z, q) + γ * H r z

def cost (Φ : V n → ℝ) (w : V m → V n) (ε : ℝ) (z : Phase n m) (q : V m) : ℝ :=
  ‖q‖ ^ 2 / 2 + ε * fderiv ℝ Φ z.1 (fderiv ℝ w z.2 q)

def trajectory (f : Phase n m → V n) (Q : Phase n m → V m → Prop)
    (J : Phase n m → V m → ℝ) (z : ℝ → Phase n m) : Prop :=
  ∀ t ∈ Set.Ici (0 : ℝ), ∃ q, HasDerivWithinAt z (f (z t), q) (Set.Ici 0) t ∧
    Q (z t) q ∧ ∀ p, Q (z t) p → J (z t) q ≤ J (z t) p

theorem main :
    ∀ (n m r : ℕ), 0 < n → 0 < m → 0 < r →
    ∀ (f : Phase n m → V n) (h Φ : V n → ℝ) (b : V m → ℝ) (w : V m → V n)
      (β α γ ε : ℝ), 0 < β → 0 < α → 0 < γ → 0 < ε →
    let H := barrier f h β
    let Q := feasible f b H r α γ
    let sol := trajectory f Q (cost Φ w ε)
    ContDiff ℝ (r + 1 : ℕ) f → ContDiff ℝ (r + 2 : ℕ) h →
    ContDiff ℝ 2 b → ContDiff ℝ 2 Φ → ContDiff ℝ 2 w →
    (layer b H r).Nonempty →
    (∀ z ∈ layer b H r, H r z = 0 → ∃ q, fderiv ℝ (H r) z (0, q) ≠ 0) →
    (∀ z ∈ layer b H r, ∀ i < r, ∀ q, fderiv ℝ (H i) z (0, q) = 0) →
    (∀ z ∈ layer b H 0, b z.2 = 0 → fderiv ℝ b z.2 ≠ 0) →
    (∀ z ∈ safe b H r, ∃ q, Q z q) →
    (∀ a ∈ safe b H r, ∃ z, z 0 = a ∧ sol z ∧
      ∀ y, y 0 = a → sol y → Set.EqOn y z (Set.Ici 0)) →
    ∀ z, sol z → z 0 ∈ safe b H r → ∀ t ∈ Set.Ici (0 : ℝ), z t ∈ safe b H r := by
  sorry

end
end OMA.S_arxiv_2602_09928

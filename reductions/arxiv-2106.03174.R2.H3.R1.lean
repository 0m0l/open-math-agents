import OMAReductions.R_arxiv_2106_03174_R2
import Mathlib

/-!
For the resolvent bound use signed triple paths at a finite set of centers.
After normalization the first moment at each center is a quadratic form
in the adjugate of a three-point Gram matrix. Alternating the signs of
two legs supplies a summable majorant for the second moments. Only the
span of the constant function and the marked path statistics is needed.
-/

namespace OMA.R_arxiv_2106_03174_R2_H3_R1
open OMA.S_arxiv_2106_03174 Filter Finset
open scoped RealInnerProductSpace

/-- Lower bound on the cofactor form obtained by alternating the marks. -/
def H1 : Prop := ∀ (M : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ),
    ((∀ i, 0 ≤ v i) ∧ (∀ i, M i i = 1) ∧
    (∀ i j, i ≠ j → M i j ∈ Set.Icc (0:ℝ) (1/5))) →
    (v 0)^2 / 2 ≤ ∑ i, ∑ j, v i * v j * M.adjugate i j

/-- Sum the correlations with separate row and column estimates. -/
def H2 : Prop := ∀ (n k : ℕ) (D : ℝ) (Z : Fin n → EuclideanSpace ℝ (Fin k))
    (a : Fin n → ℝ) (B : Fin n → Fin n → ℝ), 0 ≤ D →
    ((∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 1 ∧
    (∀ i, (∑ j, B i j) ≤ D / 2) ∧ (∀ j, (∑ i, B i j) ≤ D / 2) ∧
    (∀ i j, ⟪Z i, Z j⟫ ≤ (a i + a j) * B i j)) → ‖∑ i, Z i‖ ^ 2 ≤ D

/-- Local estimates for the three marked paths in the resolvent expansion.
The matrix M is normalized to diagonal one. The two norms for the constant
and the sum of the signed marks are normalized separately. -/
def H3 : Prop := ∀ (V : Type) (G : SimpleGraph V), G.Connected → (∀ v, (G.neighborSet v).Finite) →
    (∀ x y : V, ∃ φ : G ≃g G, φ x = y) →
    ∀ v : V, Summable (retProb G v) →
    specRad G v < 1 →
    ∃ (C : ℝ) (h b : ℝ → ℝ), 1 ≤ C ∧ AntitoneOn b (Set.Ioc 0 2) ∧
    (∀ x ∈ Set.Ioc (0:ℝ) 2, 0 < h x ∧ 1 ≤ b x ∧
       (x ≤ 1 → h x ≤ C * h (2*x)) ∧
       ∃ d e : ℝ, HasDerivAt (fun t => 1 / h t ^ 2) d x ∧ HasDerivAt b e x ∧
       e^4 * b x ^ 12 ≤ C * (x^4 * h x)^3 ∧
       ∃ (n k : ℕ) (u : EuclideanSpace ℝ (Fin k)) (Z : Fin n → EuclideanSpace ℝ (Fin k))
         (a : Fin n → ℝ) (B : Fin n → Fin n → ℝ)
         (M : Fin n → Matrix (Fin 3) (Fin 3) ℝ) (w : Fin n → Fin 3 → ℝ),
         x^7 * ‖u‖^2 ≤ C*d ∧ 2 ≤ (∑ r, (w r 0)^2) ∧
         (∀ r, (∀ i, 0 ≤ w r i) ∧ (∀ i, M r i i = 1) ∧
           (∀ i j, i ≠ j → M r i j ∈ Set.Icc (0:ℝ) (1/5))) ∧
         (∀ r, ⟪u, Z r⟫ = ∑ i, ∑ j, w r i * w r j * (M r).adjugate i j) ∧
         ((∀ i, 0 ≤ a i) ∧ (∑ i, a i) ≤ 1 ∧
    (∀ i, (∑ j, B i j) ≤ b x ^ 8 / 2) ∧ (∀ j, (∑ i, B i j) ≤ b x ^ 8 / 2) ∧
    (∀ i j, ⟪Z i, Z j⟫ ≤ (a i + a j) * B i j))) ∧
    (∀ᶠ n : ℕ in atTop, ∃ x ∈ Set.Ioc (0:ℝ) 1, (n:ℝ) * x^8 = 1 ∧
      |retProb G v n| * (n:ℝ)^2 ≤ |specRad G v|^n * (C * h x))

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2106_03174_R2.H3 := by
  intro first second graph V G hc hf ht v hs hr
  obtain ⟨C,h,b,hC,hb,hx,hn⟩ := graph V G hc hf ht v hs hr
  refine ⟨C,h,b,hC,hb,?_,hn⟩
  intro x hxi
  obtain ⟨hp,hq,hl,d,e,hd,he,hde,n,k,u,Z,a,B,M,w,hu,hw,hm,hz,hcov⟩ := hx x hxi
  refine ⟨hp,hq,hl,d,e,hd,he,?_,hde⟩
  have one : 1 ≤ ⟪u, ∑ i, Z i⟫ := by
    rw [inner_sum]
    simp_rw [hz]
    refine le_trans ?_ (sum_le_sum (s := univ) fun i _ => first _ _ (hm i))
    rw [← sum_div]
    linarith
  have two := second n k (b x ^ 8) Z a B (by positivity) hcov
  have ht' := real_inner_mul_inner_self_le u (∑ i, Z i)
  rw [real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq] at ht'
  have hu' : 1 ≤ ‖u‖^2 * b x ^ 8 :=
    le_trans (by nlinarith only [one] : (1:ℝ) ≤
      ⟪u, ∑ i, Z i⟫ * ⟪u, ∑ i, Z i⟫)
        (ht'.trans (mul_le_mul_of_nonneg_left two (by positivity)))
  have hx0 := hxi.1
  calc
    _ ≤ x^7 * (‖u‖^2 * b x ^ 8) := le_mul_of_one_le_right (by positivity) hu'
    _ = x^7 * ‖u‖^2 * b x ^ 8 := by ring
    _ ≤ C*d * b x ^ 8 := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = _ := by ring

end OMA.R_arxiv_2106_03174_R2_H3_R1

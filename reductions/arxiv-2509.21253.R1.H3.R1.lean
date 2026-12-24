import OMAReductions.R_arxiv_2509_21253_R1
import Mathlib
namespace OMA.R_arxiv_2509_21253_R1_H3_R1
open Finset

private abbrev Lattice (d : ℕ) := Fin d → ℤ
private noncomputable def euclideanNorm {d : ℕ} (x : Lattice d) : ℝ :=
  Real.sqrt (∑ i, (x i : ℝ) ^ 2)

/-- A gain in subadditivity controls the scale energy through the
drop of the squared-mass potential. -/
def H1 : Prop :=
  ∀ m w p s K : ℝ, 0 < p → p ≤ s → s ≤ K*p → 1 ≤ K →
    w*p^2 ≤ K*(s-p) → w*m^2 ≤ K^2*(m^2/p - m^2/s)

/-- Concentration on a few children forces a doubling of scale energy. -/
def H2 : Prop :=
  ∀ (b : ℕ) (u : Fin b → ℝ) (T : Finset (Fin b)) (m w q : ℝ),
    0 ≤ m → 0 ≤ w → m ≤ 2*∑ j ∈ T, u j → 8*(T.card:ℝ) ≤ q →
    w*m^2 ≤ (q*w*(∑ j, (u j)^2))/2

/-- Geometric decomposition into levels. Each parent has either
a separated pair with a capacity gain or a small collection of
children carrying at least half the mass. Here S records the sum
of child capacities and q is the scale ratio raised to d-4. -/
def H3 : Prop :=
  ∀ (d : ℕ), 6 < d → ∀ (F : Finset (Lattice d) → ℝ) (η κ : ℝ),
    0 < η → 0 < κ →
    ((∀ A B, A ⊆ B → F A ≤ F B) ∧
      (∀ B C, F (B ∪ C) ≤ F B + F C) ∧ (∀ x, F {x} = 1) ∧ F ∅ = 0 ∧
      (∀ (B C : Finset (Lattice d)) (x y : Lattice d), x ≠ y →
        (∀ u ∈ B, euclideanNorm (u-x) ≤ η * euclideanNorm (y-x)) →
        (∀ v ∈ C, euclideanNorm (v-y) ≤ η * euclideanNorm (y-x)) →
        κ * (1 + euclideanNorm (y-x)) ^ (4 - (d:ℝ)) * F B * F C ≤
          F B + F C - F (B ∪ C))) →
    ∃ K : ℝ, 1 ≤ K ∧ ∀ A : Finset (Lattice d), A.Nonempty →
    ∃ (m : Lattice d → ℝ) (N : ℕ) (E V : ℕ → ℝ),
      (∀ x ∈ A, 0 ≤ m x) ∧ (∑ x ∈ A, m x) = F A ∧
      0 ≤ E 0 ∧ V 0 = F A ∧ E N = 0 ∧ V N = 0 ∧
      (∀ i < N,
        (i+1 = N ∧ E i = V i ∧ 0 ≤ E i) ∨
        ∃ (l b : ℕ) (M P S : Fin l → ℝ) (u : Fin l → Fin b → ℝ) (w q : ℝ),
          0 ≤ w ∧ 0 ≤ q ∧
          E i = ∑ j, w * (M j)^2 ∧ E (i+1) = ∑ j, q*w*(∑ a, (u j a)^2) ∧
          V i = ∑ j, (M j)^2/P j ∧ V (i+1) = ∑ j, (M j)^2/S j ∧
          ∀ j, 0 ≤ M j ∧ 0 < P j ∧ P j ≤ S j ∧ S j ≤ K*P j ∧
            (w*(P j)^2 ≤ K*(S j-P j) ∨
              ∃ T : Finset (Fin b), M j ≤ 2*∑ a ∈ T, u j a ∧ 8*(T.card:ℝ) ≤ q)) ∧
      (∑ x ∈ A, ∑ y ∈ A, (1 + euclideanNorm (y - x)) ^ (4 - (d:ℝ)) * m x * m y)
        ≤ K^2 * ∑ i ∈ Finset.range N, E i


theorem main : H1 → H2 → H3 → OMA.R_arxiv_2509_21253_R1.H3 := by
  intro separated concentrated levels d hd F η κ hη hκ hf
  obtain ⟨K,hK,build⟩ := levels d hd F η κ hη hκ hf
  have K2 : 1 ≤ K^2 := one_le_pow₀ hK
  refine ⟨K^2,by linarith,?_⟩
  intro A hA
  obtain ⟨m,N,E,V,nn,tot,e0,v0,en,vn,step,energy⟩ := build A hA
  refine ⟨m,N,E,V,nn,tot,e0,v0,en,vn,?_,energy⟩
  intro i hi
  rcases step i hi with ⟨hl,he,hp⟩ | ⟨l,b,M,P,S,u,w,q,hw,hq,ei,ej,vi,vj,row⟩
  · rw [hl,vn,en,← he,sub_zero,zero_div,add_zero]
    exact le_mul_of_one_le_left hp K2
  rw [ei,ej,vi,vj,← sum_sub_distrib,mul_sum,sum_div,← sum_add_distrib]
  refine sum_le_sum fun j _ => ?_
  obtain ⟨hm,hp,hs,hb,loss | heavy⟩ := row j
  · exact (separated _ _ _ _ _ hp hs hb hK loss).trans (le_add_of_nonneg_right (by positivity))
  · obtain ⟨T,ht,hc⟩ := heavy
    refine (concentrated b (u j) T _ _ _ hm hw ht hc).trans (le_add_of_nonneg_left ?_)
    exact mul_nonneg (sq_nonneg _) (sub_nonneg.mpr (div_le_div_of_nonneg_left (sq_nonneg _) hp hs))

end OMA.R_arxiv_2509_21253_R1_H3_R1

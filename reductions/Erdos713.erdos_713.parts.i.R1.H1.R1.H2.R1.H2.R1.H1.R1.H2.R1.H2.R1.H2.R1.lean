import OMAReductions.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset SimpleGraph Filter
open scoped Classical

namespace OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n), (cycleGraph 6).Free G →
    (G.edgeFinset.card:ℝ) ≤ (14739/25000:ℝ)*(n:ℝ)^(4/3:ℝ)

def H2 : Prop :=
  let C := 3 * (Real.sqrt 5 - 2) / (Real.sqrt 5 - 1) ^ (4/3 : ℝ)
  let cost := fun n : ℕ => (n : ℝ) ^ (4/3 : ℝ)
  let weight := fun n : ℕ => 1 + Real.log ((n : ℝ) + 1)
  ∀ a : ℝ, C < a → a ≤ 14739/25000 → ∃ b : ℝ, 0 < b ∧ 2*(1-(1/2:ℝ)^(1/3:ℝ))*b < 2*a-1 ∧
    ∃ t z : ℝ, 0<t ∧ 1+2*t^3+t*(61141/100000)*z < 6*a*t^2 ∧
    ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n),
    (cycleGraph 6).Free G → G.edgeFinset.card = extremalNumber n (cycleGraph 6) →
    (∀ S : Finset (Fin n),
      (((G.induce (S : Set (Fin n))).edgeFinset.card : ℝ) / cost S.card) * weight S.card ≤
        ((G.edgeFinset.card : ℝ) / cost n) * weight n) →
    (∀ h : Fin n → ℕ,
      let c := fun v z => (G.neighborFinset v ∩ G.neighborFinset z).card
      let Z := fun v => Finset.univ.filter (fun z => z ≠ v ∧ h v < c v z)
      b*cost n < (∑ v, (h v:ℝ)) +
        ∑ v, (∑ z ∈ Z v, (c v z:ℝ)*((c v z-h v:ℕ):ℝ))/(G.degree v:ℝ)) →
    2*b^2*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    z*(n:ℝ)^(5/3:ℝ) < G.labelledCopyCount (cycleGraph 4) →
    (G.edgeFinset.card : ℝ) ≤ a * cost n

theorem main : H1 → H2 → OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by

  intro fin local_upper a ha _
  by_cases small : a≤14739/25000
  · exact local_upper a ha small
  have big := lt_of_not_ge small
  refine ⟨1/100,by norm_num,?_,1,0,by norm_num,?_,?_⟩
  · have pos : 0≤(1/2:ℝ)^(1/3:ℝ) := Real.rpow_nonneg (by norm_num) _
    linarith only [big,pos]
  · linarith only [big]
  filter_upwards [fin] with n h
  intro G hf _ _ _ _ _
  exact (h G hf).trans (mul_le_mul_of_nonneg_right big.le (Real.rpow_nonneg (Nat.cast_nonneg _) _))

end OMA.R_Erdos713_erdos_713_parts_i_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1

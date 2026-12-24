import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1

/- Rectangles in Friedland's critical range, arXiv 0805.3777, Conjecture 5.1.
Write g for the positive gap between the two long sides. When a and g
satisfy g ≤ a−2 and g+3 ≠ a, increasing both long sides by two
costs at most a further points. Only the two initial widths and changes
in the rank increment require new witnesses. These form a finite list
for each pair a,g. This includes the zero-correction edge g=a−2. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

/-- Uniform propagation from a bounded list at a fixed gap. -/
def H1 : Prop :=
  ∀ a g : ℕ, 4 ≤ a → 0 < g → g ≤ a-2 → g+3 ≠ a →
    let R (n : ℕ) := a*n*(n+g) ⌈/⌉ (a+n+(n+g)-2)
    let N:=(a*((a-2)^2-g^2)-(g+(a-2))) ⌈/⌉ 2
    let bound:=max a N+1
    (∀ d : ℕ, a ≤ d → d ≤ bound → (d < a+2 ∨ R d ≠ R (d-2)+a) →
      ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ,
    ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ u : Fin (R d) → Fin a → ℂ,
      ∃ v : Fin (R d) → Fin d → ℂ, ∃ w : Fin (R d) → Fin (d+g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) →
    ∀ b : ℕ, a ≤ b →
    ∃ x : Fin (R b) → Fin a → ℂ, ∃ y : Fin (R b) → Fin b → ℂ,
    ∃ z : Fin (R b) → Fin (b+g) → ℂ,
      ∀ T : Fin a → Fin b → Fin (b+g) → ℂ, ∃ u : Fin (R b) → Fin a → ℂ,
      ∃ v : Fin (R b) → Fin b → ℂ, ∃ w : Fin (R b) → Fin (b+g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The starting configurations at positive even gaps. -/
def H2 : Prop :=
  ∀ a g d : ℕ, 4 ≤ a → a ≤ 12 → Even a → 2 ≤ g → Even g → g ≤ a-2 → a ≤ d →
    let R (n : ℕ) := a*n*(n+g) ⌈/⌉ (a+n+(n+g)-2)
    (d < a+2 ∨ R d ≠ R (d-2)+a) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ,
    ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ u : Fin (R d) → Fin a → ℂ,
      ∃ v : Fin (R d) → Fin d → ℂ, ∃ w : Fin (R d) → Fin (d+g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- The starting configurations at odd gaps. -/
def H3 : Prop :=
  ∀ a g d : ℕ, 5 ≤ a → a ≤ 11 → Odd a → Odd g → g ≤ a-2 → a ≤ d →
    let R (n : ℕ) := a*n*(n+g) ⌈/⌉ (a+n+(n+g)-2)
    (d < a+2 ∨ R d ≠ R (d-2)+a) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ,
    ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ u : Fin (R d) → Fin a → ℂ,
      ∃ v : Fin (R d) → Fin d → ℂ, ∃ w : Fin (R d) → Fin (d+g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

/-- Inside the propagation window, only the finite starts remain at each
fixed first dimension and gap outside the two certified lists. -/
def H4 : Prop :=
  ∀ a g d : ℕ, 4 ≤ a → a ≤ d → 0 < g → d+g < (a-1)*(d-1) →
    (a,d+g) ≠ (4,d+1) → (a,d+g) ≠ (5,d+1) →
    (∀ k : ℕ, (a,d,d+g) ≠ (4,2*k,2*k+2)) →
    (∀ k : ℕ, (a,d,d+g) ≠ (6,2*k,2*k+4)) →
    let R (n : ℕ) := a*n*(n+g) ⌈/⌉ (a+n+(n+g)-2)
    let N:=(a*((a-2)^2-g^2)-(g+(a-2))) ⌈/⌉ 2
    let bound:=max a N+1
    (g ≤ a-2 → g+3 ≠ a → (13 ≤ a ∨ a%2 ≠ g%2) ∧ d ≤ bound ∧ (d < a+2 ∨ R d ≠ R (d-2)+a)) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ,
    ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ u : Fin (R d) → Fin a → ℂ,
      ∃ v : Fin (R d) → Fin d → ℂ, ∃ w : Fin (R d) → Fin (d+g) → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1.H2 := by
  intro grow evenSeeds oddSeeds rest a b c ha ab bc crit e4 e5 t4 t6
  obtain ⟨g,pos,rfl⟩ : ∃ g : ℕ, 0 < g ∧ c=b+g := ⟨c-b,by omega,by omega⟩
  apply CriticalReduction.bounded_of_witness
  by_cases good : g ≤ a-2 ∧ g+3 ≠ a
  · obtain ⟨le,off⟩ := good
    refine grow a g ha pos le off ?_ b ab
    intro d ad bounded initial
    by_cases small : a ≤ 12 ∧ a%2=g%2
    · by_cases even : a%2=0
      · exact evenSeeds a g d ha small.1 (Nat.even_iff.mpr even) (by omega)
          (Nat.even_iff.mpr (by omega)) le ad initial
      · exact oddSeeds a g d (by omega) (by omega) (Nat.odd_iff.mpr (by omega))
          (Nat.odd_iff.mpr (by omega)) le ad initial
    have room := Nat.mul_le_mul_right (d-1) (show 3 ≤ a-1 by omega)
    exact rest a g d ha ad pos (by omega)
      (by simp only [Ne,Prod.mk.injEq];omega) (by simp only [Ne,Prod.mk.injEq];omega)
      (fun _ => by simp only [Ne,Prod.mk.injEq];omega)
      (fun _ => by simp only [Ne,Prod.mk.injEq];omega)
      (fun _ _ => ⟨by omega,bounded,initial⟩)
  · exact rest a g b ha ab pos crit e4 e5 t4 t6 (fun le off => (good ⟨le,off⟩).elim)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R1_H2_R1

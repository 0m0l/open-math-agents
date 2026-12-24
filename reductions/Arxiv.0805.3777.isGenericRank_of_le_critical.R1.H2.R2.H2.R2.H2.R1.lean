import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2

/- Width-two propagation for all gaps from one to a−2.
The former exception c=b+a−3 is handled by a sparse interpolation
on the long strip. At that gap a step across the diagonal also lets
the two smallest widths use an earlier first dimension. Only genuine
drops that are not integral panels remain above the explicit tables.
Friedland, arXiv 0805.3777, Conjecture 5.1. The bounded-coordinate
conversion comes from reduction R1. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1

/-- For the terminal gap use the smaller of the two short dimensions
as the induction parameter. Elsewhere the first dimension stays fixed. -/
def H1 : Prop :=
  ∀ a b g : ℕ, 4 ≤ a → a ≤ b → 0 < g → g ≤ a-2 →
    (∀ u d : ℕ, 4 ≤ u → u ≤ a → u ≤ d →
      (g+3≠a → u=a ∧ d%2=b%2) →
      let k := if g+3=a then u-3 else g
      let R (i : ℕ) := u*i*(i+k) ⌈/⌉ (u+i+(i+k)-2)
      let t := if u%2=1 then 1 else if u%4=2 then 2 else 4
      let N := if k+3=u then ((u-t)*(2*u-5)) ⌈/⌉ (2*t)
        else (u*((u-2)^2-k^2)-(k+(u-2))) ⌈/⌉ 2
      d ≤ max u N+1 → (d<u+2 ∨ R d ≠ R (d-2)+u) →
      (k+3=u → 6 ≤ u → R d ≠ R (d-2)+u ∧ ¬ (d+k) ∣ R d) →
      ∃ x : Fin (R d) → Fin u → ℂ, ∃ y : Fin (R d) → Fin d → ℂ, ∃ z : Fin (R d) → Fin (d+k) → ℂ,
      ∀ T : Fin u → Fin d → Fin (d+k) → ℂ, ∃ U : Fin (R d) → Fin u → ℂ,
      ∃ V : Fin (R d) → Fin d → ℂ, ∃ W : Fin (R d) → Fin (d+k) → ℂ, ∀ i j l,
        T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))) →
    let r := a*b*(b+g) ⌈/⌉ (a+b+(b+g)-2)
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin (b+g) → ℂ,
      ∀ T : Fin a → Fin b → Fin (b+g) → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin (b+g) → ℂ, ∀ i j l,
        T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))

/-- First list of starts. -/
def H2 : Prop :=
  ∀ a d : ℕ, 4 ≤ a → a ≤ 16 → a ≤ d →
    let g := a-3
    let R (i : ℕ) := a*i*(i+g) ⌈/⌉ (a+i+(i+g)-2)
    (d<a+2 ∨ R d ≠ R (d-2)+a) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ, ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ U : Fin (R d) → Fin a → ℂ,
      ∃ V : Fin (R d) → Fin d → ℂ, ∃ W : Fin (R d) → Fin (d+g) → ℂ, ∀ i j l,
        T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))

/-- Further starts verified by augmented tangent induction. -/
def H3 : Prop :=
  ∀ a d : ℕ, 17 ≤ a → a ≤ 22 → a ≤ d →
    let g := a-3
    let R (i : ℕ) := a*i*(i+g) ⌈/⌉ (a+i+(i+g)-2)
    (d<a+2 ∨ R d ≠ R (d-2)+a) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ, ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ U : Fin (R d) → Fin a → ℂ,
      ∃ V : Fin (R d) → Fin d → ℂ, ∃ W : Fin (R d) → Fin (d+g) → ℂ, ∀ i j l,
        T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))

/-- The remaining widths. All tests inside the growth window are
bounded independently of the two growing axes for fixed a and g. -/
def H4 : Prop :=
  ∀ a d g : ℕ, 3 ≤ a → a ≤ d → 0 < g → d+g < (a-1)*(d-1) →
    (a,d+g) ≠ (4,d+1) → (∀ k : ℕ, (a,d,d+g) ≠ (4,2*k,2*k+2)) →
    (∀ k : ℕ, (a,d,d+g) ≠ (3,2*k,2*k+1)) →
    let R (i : ℕ) := a*i*(i+g) ⌈/⌉ (a+i+(i+g)-2)
    let t := if a%2=1 then 1 else if a%4=2 then 2 else 4
    let N := if g+3=a then ((a-t)*(2*a-5)) ⌈/⌉ (2*t)
      else (a*((a-2)^2-g^2)-(g+(a-2))) ⌈/⌉ 2
    (4 ≤ a → g ≤ a-2 → d ≤ max a N+1 ∧ (d<a+2 ∨ R d ≠ R (d-2)+a) ∧
      (g+3=a → 22<a ∧ R d ≠ R (d-2)+a ∧ ¬ (d+g) ∣ R d)) →
    ∃ x : Fin (R d) → Fin a → ℂ, ∃ y : Fin (R d) → Fin d → ℂ, ∃ z : Fin (R d) → Fin (d+g) → ℂ,
      ∀ T : Fin a → Fin d → Fin (d+g) → ℂ, ∃ U : Fin (R d) → Fin a → ℂ,
      ∃ V : Fin (R d) → Fin d → ℂ, ∃ W : Fin (R d) → Fin (d+g) → ℂ, ∀ i j l,
        T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2.H2 := by
  intro grow one two rest a b c ha ab bc crit four e4 e3
  obtain ⟨g,pos,rfl⟩ : ∃ g : ℕ, 0 < g ∧ c=b+g := ⟨c-b,by omega,by omega⟩
  apply CriticalReduction.bounded_of_witness
  by_cases inside : 4 ≤ a ∧ g ≤ a-2
  · apply grow a b g inside.1 ab pos inside.2
    intro u d hu ua ud simple k R t N bound first drop
    have shape : 0 < k ∧ k ≤ u-2 := by
      dsimp only [k]
      split
      · omega
      · rename_i ne
        have h := simple ne
        omega
    have room := Nat.mul_le_mul_right (d-1) (show 3 ≤ u-1 by omega)
    have strict : d+k < (u-1)*(d-1) := by omega
    by_cases terminal : g+3=a
    · have eq : k=u-3 := if_pos terminal
      let result (j : ℕ) : Prop :=
        let r := u*d*(d+j) ⌈/⌉ (u+d+(d+j)-2)
        ∃ x : Fin r → Fin u → ℂ, ∃ y : Fin r → Fin d → ℂ, ∃ z : Fin r → Fin (d+j) → ℂ,
          ∀ T : Fin u → Fin d → Fin (d+j) → ℂ, ∃ U : Fin r → Fin u → ℂ,
          ∃ V : Fin r → Fin d → ℂ, ∃ W : Fin r → Fin (d+j) → ℂ, ∀ i j l,
            T i j l = ∑ t, (U t i*(y t j*z t l)+x t i*(V t j*z t l)+x t i*(y t j*W t l))
      by_cases small : u ≤ 16
      · have hit := one u d hu small ud
        simp only [R,k,if_pos terminal] at first
        exact (congrArg result eq).mpr (hit first)
      by_cases second : u ≤ 22
      · have hit := two u d (by omega) second ud
        simp only [R,k,if_pos terminal] at first
        exact (congrArg result eq).mpr (hit first)
      exact rest u d k (by omega) ud shape.1 strict
        (by simp only [Ne,Prod.mk.injEq];omega)
        (fun _ => by simp only [Ne,Prod.mk.injEq];omega)
        (fun _ => by simp only [Ne,Prod.mk.injEq];omega)
        (fun _ _ => ⟨bound,first,fun h => ⟨by omega,drop h (by omega)⟩⟩)
    · obtain ⟨rfl,parity⟩ := simple terminal
      have same : k=g := if_neg terminal
      apply rest u d k (by omega) ud shape.1 strict
      · simp only [Ne,Prod.mk.injEq] at four ⊢
        omega
      · intro v h
        apply e4 (b/2)
        simp only [Prod.mk.injEq] at h ⊢
        omega
      · intro v
        simp only [Ne,Prod.mk.injEq]
        omega
      · exact fun _ _ => ⟨bound,first,fun ne => (terminal (same ▸ ne)).elim⟩
  · exact rest a b g ha ab pos crit four e4 e3 (fun h k => (inside ⟨h,k⟩).elim)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R2_H2_R1

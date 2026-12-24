import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/- Friedland, Conjecture 5.1. At gap a−3, rank deficit 29 gives
an odd first side and odd width. For first sides from 67 onwards,
the shifted lower bound 3219 leaves twenty-three nonintegral starts.
The other endpoints retain the original pencil exclusions. -/

namespace Level29Endpoint

/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, a≤b → r=a*b*N ⌈/⌉ (a+b+N-2) → P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    ¬ P a b N r →
    Arxiv.«0805.3777».IsGenericRank [a,b,N] r) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  classical
  intro a b r ha ab pos top d N low prev pencil mixed off miss
  by_cases hit : P a b N r
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab top).1
    have price := (CriticalHigher.count_interval (by dsimp only [d]; omega : 0<d) pos proper).mpr
      ⟨prev,show N ≤ r*d/(a*b-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d]; omega]
      exact price.symm
    exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness
      (by omega) ab (by omega) count (rows a b N r ab count hit)
  exact rest a b r ha ab pos top low prev off miss hit

end Level29Endpoint
namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R3

/-- Tangent coverage at deficit 29 above the cutoff. -/
def H1 : Prop :=
  ∀ a b : ℕ, 67≤a → a≤b →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=29 →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining endpoints. -/
def H2 : Prop :=
  ∀ a b r : ℕ, 6 ≤ a → a ≤ b → 0 < r → r+1 < (a-1)*(b-1) →
    let d := a+b-2
    let N := r*d/(a*b-r)
    b+2 ≤ N → (r-1)*d/(a*b-(r-1)) < N →
    let pencil (u v w : ℕ) := ∃ h m, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    let mixed (u v w : ℕ) := ∃ h m s, w=2*h+1 ∧ h*m+s ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2) ∧
      s ≤ u ∧ s ≤ v ∧ s ≤ r ∧ (u-s)*(v-s) ≤ r-s
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(mixed a b N ∨ mixed b N a ∨ mixed a N b) →
    ¬ (67≤a ∧ N=b+(a-3) ∧ a*b-2*r=29) →
    Arxiv.«0805.3777».IsGenericRank [a,b,N] r

theorem main : H1 → H2 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro rows rest
  refine Level29Endpoint.split_at (fun a b N r => 67≤a ∧ N=b+(a-3) ∧ a*b-2*r=29) ?_ rest
  rintro a b N r ab price ⟨above,rfl,level⟩
  subst r
  exact rows a b above ab level

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R3

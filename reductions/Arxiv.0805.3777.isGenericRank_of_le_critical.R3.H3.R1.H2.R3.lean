import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1

/- Friedland, Conjecture 5.1. In the exceptional gap, shifted short
side 11 has two families of starts with surplus one. At d≥33 a
uniform interpolation proof applies. Below this bound it suffices
to check the displayed finite initial data. Step sizes are two.
The reduction keeps all other endpoints of the parent. -/

namespace GapGeneric

/-- Isolate any specified family of endpoints from the remaining cases. -/
theorem split_at (P : ℕ → ℕ → ℕ → ℕ → Prop)
    (rows : ∀ a b N r : ℕ, P a b N r →
    ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ, ∃ z : Fin r → Fin N → ℂ,
    ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
      T i j k=∑ t,(u t i*(y t j*z t k)+x t i*(v t j*z t k)+x t i*(y t j*w t k)))
    (rest : ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a - 1) * (b - 1) →
    let N := min ((a - 1) * (b - 1)) (r * (a + b - 2) / (a * b - r))
    b ≤ N → a * b * N ⌈/⌉ (a + b + N - 2) = r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2 * k ∧ k * m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2)
    let oddPencil (u v w : ℕ) := ∃ k m m₁ : ℕ, w = 2 * k + 1 ∧ k * m + m₁ ≤ r ∧
      2 ≤ m ∧ m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2) ∧
      m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r
    let triadFour (v w : ℕ) := a = 4 ∧ ∃ k : ℕ, w = 3 * k ∧ 4 * k ≤ r ∧
      3 * (4 * v - r) ≤ 4 * (v + 2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(oddPencil a b N ∨ oddPencil b N a ∨ oddPencil a N b) →
    ¬(triadFour b N ∨ triadFour N b) →
    ¬ P a b N r →
    Arxiv.«0805.3777».IsGenericRank [a, b, N] r) :
    OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H2 := by
  classical
  intro a b r ha ab pos top N bN count pencil oddPencil triad off miss none
  by_cases hit : P a b N r
  · exact CriticalLastSlice.TwoPlanes.generic_rank_of_witness
      (by omega) ab bN count.symm (rows a b N r hit)
  exact rest a b r ha ab pos top bN count off miss none hit

end GapGeneric

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3

/-- The complete width progression, given only seeds below the panel threshold. -/
def H1 : Prop :=
  ∀ d y : ℕ, 28≤d → 11*y+5*d=4*d*d+2 →
    let a:=2*d+11
    (33>d →
      let b:=2*d+y
      let c:=b+(a-3)
      let r:=c*d+1
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
    ∀ b : ℕ, a≤b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=d →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The initial width at deficit 32. -/
def H2 : Prop :=
  ∃ X : Fin 15809 → Fin 75 → ℂ, ∃ Y : Fin 15809 → Fin 422 → ℂ, ∃ Z : Fin 15809 → Fin 494 → ℂ,
      ∀ T : Fin 75 → Fin 422 → Fin 494 → ℂ, ∃ U : Fin 15809 → Fin 75 → ℂ,
      ∃ V : Fin 15809 → Fin 422 → ℂ, ∃ W : Fin 15809 → Fin 494 → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Every complementary endpoint, with the original exclusions. -/
def H3 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0 < r → r < (a - 1) * (b - 1) →
    let N := min ((a - 1) * (b - 1)) (r * (a + b - 2) / (a * b - r))
    b ≤ N → a * b * N ⌈/⌉ (a + b + N - 2) = r →
    let pencil (u v w : ℕ) := ∃ k m : ℕ, w = 2 * k ∧ k * m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2)
    let oddPencil (u v w : ℕ) := ∃ k m m₁ : ℕ, w = 2 * k + 1 ∧ k * m + m₁ ≤ r ∧
      2 ≤ m ∧ m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2 * (u * v - r) ≤ m * (u + v - 2) ∧
      m₁ ≤ u ∧ m₁ ≤ v ∧ (u - m₁) * (v - m₁) + m₁ ≤ r
    let triadFour (v w : ℕ) := a = 4 ∧ ∃ k : ℕ, w = 3 * k ∧ 4 * k ≤ r ∧
      3 * (4 * v - r) ≤ 4 * (v + 2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    ¬(oddPencil a b N ∨ oddPencil b N a ∨ oddPencil a N b) →
    ¬(triadFour b N ∨ triadFour N b) →
    ¬ (∃ d y : ℕ, 28≤d ∧ 11*y+5*d=4*d*d+2 ∧ a=2*d+11 ∧ a≤b ∧ N=b+(a-3) ∧ r=a*b*N ⌈/⌉ (a+b+N-2) ∧ a*b-2*r=d) →
    Arxiv.«0805.3777».IsGenericRank [a, b, N] r

set_option maxHeartbeats 3500000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1.H2 := by
  intro law q0 rest
  refine GapGeneric.split_at (fun a b N r => ∃ d y : ℕ, 28≤d ∧ 11*y+5*d=4*d*d+2 ∧ a=2*d+11 ∧ a≤b ∧ N=b+(a-3) ∧ r=a*b*N ⌈/⌉ (a+b+N-2) ∧ a*b-2*r=d) ?_ rest
  rintro a b N r ⟨d,y,hd,area,rfl,ab,rfl,rfl,level⟩
  refine law d y hd area ?_ b ab level
  intro small
  have choices : (d=32 ∧ y=358) := by
    interval_cases d <;> norm_num at area ⊢ <;> omega
  rcases choices with ⟨rfl,rfl⟩
  · exact q0

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R3_H3_R1_H2_R3

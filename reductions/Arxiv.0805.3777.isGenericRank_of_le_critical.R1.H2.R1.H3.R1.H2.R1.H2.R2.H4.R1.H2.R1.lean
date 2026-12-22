import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1

/- Friedland, Conjecture 5.1. At N=b+a−3 the rank deficit ab−2r
is invariant under sharp growth by two. At deficit eighteen the
shifted dimensions x=a−36 and y=b−36 obey xy=1206+2e at a new
start, with 0<e<x≤y. There are 46 such starts. Four infinite
families and 2568 ordered pairs with first dimension above forty
are covered by the entire level. The last hypothesis retains all
other endpoints from the original problem. -/

open Arxiv.«0805.3777»

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R1

/-- The shifted census and propagation criterion at this level. -/
def H1 : Prop :=
  (∀ a b c r : ℕ, (a,b,c,r) ∈ ([
  (38,640,675,12151),
  (40,338,375,6751),
  (40,339,376,6771),
  (41,278,316,5690),
  (42,238,277,4989),
  (43,210,250,4506),
  (44,187,228,4105),
  (44,188,229,4127)] ++ [
  (46,157,200,3602),
  (46,158,201,3625),
  (47,146,190,3422),
  (48,137,182,3279),
  (48,138,183,3303),
  (49,130,176,3176),
  (50,123,170,3066),
  (50,124,171,3091),
  (51,118,166,3000),
  (52,112,161,2903),
  (52,113,162,2929),
  (53,108,158,2853),
  (54,104,155,2799),
  (55,100,152,2741),
  (56,97,150,2707),
  (56,98,151,2735),
  (57,94,148,2670),
  (58,91,146,2630),
  (58,92,147,2659),
  (59,90,146,2646),
  (60,87,144,2601),
  (60,88,145,2631),
  (61,86,144,2614),
  (62,83,142,2564),
  (62,84,143,2595),
  (63,82,142,2574),
  (64,80,141,2551),
  (64,81,142,2583),
  (65,78,140,2526),
  (66,77,140,2532),
  (66,78,141,2565),
  (67,76,140,2537),
  (68,74,139,2507),
  (68,75,140,2541),
  (69,74,140,2544),
  (70,72,139,2511),
  (70,73,140,2546),
  (71,72,140,2547)]) →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
    ∀ a b : ℕ, 4 ≤ a → a ≤ b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=18 → IsGenericRank [a,b,c] r

/-- The starting rectangles through first dimension 44. This
group includes all three minimal starts with surplus one. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (38,640,675,12151),
  (40,338,375,6751),
  (40,339,376,6771),
  (41,278,316,5690),
  (42,238,277,4989),
  (43,210,250,4506),
  (44,187,228,4105),
  (44,188,229,4127)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining starts, with first dimension 46 through 71. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (46,157,200,3602),
  (46,158,201,3625),
  (47,146,190,3422),
  (48,137,182,3279),
  (48,138,183,3303),
  (49,130,176,3176),
  (50,123,170,3066),
  (50,124,171,3091),
  (51,118,166,3000),
  (52,112,161,2903),
  (52,113,162,2929),
  (53,108,158,2853),
  (54,104,155,2799),
  (55,100,152,2741),
  (56,97,150,2707),
  (56,98,151,2735),
  (57,94,148,2670),
  (58,91,146,2630),
  (58,92,147,2659),
  (59,90,146,2646),
  (60,87,144,2601),
  (60,88,145,2631),
  (61,86,144,2614),
  (62,83,142,2564),
  (62,84,143,2595),
  (63,82,142,2574),
  (64,80,141,2551),
  (64,81,142,2583),
  (65,78,140,2526),
  (66,77,140,2532),
  (66,78,141,2565),
  (67,76,140,2537),
  (68,74,139,2507),
  (68,75,140,2541),
  (69,74,140,2544),
  (70,72,139,2511),
  (70,73,140,2546),
  (71,72,140,2547)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Retain the original pencil exclusions outside the solved level. -/
def H4 : Prop :=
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
    (N = b+(a-3) → a*b-2*r ≠ 18) → IsGenericRank [a,b,N] r

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1.H2 := by
  intro extend first second rest a b r ha ab rp level d N start present pencil mixed off miss
  by_cases active : N=b+(a-3) ∧ a*b-2*r=18
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab level).1
    have price := (CriticalHigher.count_interval (by dsimp [d];omega : 0<d) rp proper).mpr
      ⟨present,show N ≤ r*d/(a*b-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d];omega]
      exact price.symm
    have which := active.2
    rw [active.1] at count ⊢
    rw [count] at which ⊢
    refine extend ?_ a b (by omega) ab which
    intro u v w s mem
    rw [List.mem_append] at mem
    exact mem.elim (first u v w s) (second u v w s)
  exact rest a b r ha ab rp level start present off miss (fun eq ht => active ⟨eq,ht⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R1_H2_R1

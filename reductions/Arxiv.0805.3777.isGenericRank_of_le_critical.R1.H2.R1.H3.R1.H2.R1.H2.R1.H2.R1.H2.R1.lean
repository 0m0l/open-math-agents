import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1

/- Friedland, Conjecture 5.1. At N=b+a−3, sharp two-step growth
preserves the deficit ab−2r. For each fixed deficit at least three
the only starts requiring interpolation lie at two neighboring widths
per shifted first dimension. At deficit seventeen there are eleven
nonintegral starts in all. The ten larger ones include the one-unit
surplus at 63 by 71 by 131. The separate smaller witness lies at
39 by 249 by 285. All other unsolved endpoints remain in H4. -/

open Arxiv.«0805.3777»

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

/-- A uniform finite test for an entire deficit level. -/
def H1 : Prop :=
  ∀ d : ℕ, 3 ≤ d →
    (∀ x y e : ℕ, 2 ≤ x → x ≤ 2*d → x ≤ y →
      let q := (4*d*d-5*d)/x
      (y=q+1 ∨ y=q+2) → 0<e → e<x → x*y+5*d=4*d*d+2*e →
      let u:=2*d+x
      let v:=2*d+y
      let w:=v+(u-3)
      let s:=w*d+e
      ∃ X : Fin s → Fin u → ℂ, ∃ Y : Fin s → Fin v → ℂ, ∃ Z : Fin s → Fin w → ℂ,
      ∀ T : Fin u → Fin v → Fin w → ℂ, ∃ U : Fin s → Fin u → ℂ,
      ∃ V : Fin s → Fin v → ℂ, ∃ W : Fin s → Fin w → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
    ∀ a b : ℕ, 4 ≤ a → a ≤ b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=d →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Nonintegral starts above first dimension forty. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (45,133,175,2984),
  (47,117,161,2741),
  (49,107,153,2613),
  (53,91,141,2403),
  (57,81,135,2300),
  (59,77,133,2263),
  (61,75,133,2279),
  (63,71,131,2228),
  (65,69,131,2234),
  (67,67,131,2236)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The one additional start needed below first dimension forty-one. -/
def H3 : Prop :=
  ∃ X : Fin 4847 → Fin 39 → ℂ, ∃ Y : Fin 4847 → Fin 249 → ℂ, ∃ Z : Fin 4847 → Fin 285 → ℂ,
      ∀ T : Fin 39 → Fin 249 → Fin 285 → ℂ, ∃ U : Fin 4847 → Fin 39 → ℂ,
      ∃ V : Fin 4847 → Fin 249 → ℂ, ∃ W : Fin 4847 → Fin 285 → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The original rank problem at the remaining endpoints. -/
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
    (N = b+(a-3) → a*b-2*r ≠ 17) → IsGenericRank [a,b,N] r

set_option maxRecDepth 12000 in
set_option maxHeartbeats 6000000 in
private theorem census : ∀ i : Fin 35, ∀ j : Fin 2,
    let x:=i.val
    let y:=1071/x+1+j.val
    let e:=(x*y-1071)/2
    2≤x → x≤y → 0<e → e<x → x*y+85=1156+2*e →
    let u:=34+x
    let v:=34+y
    let w:=v+(u-3)
    let s:=w*17+e
    (u,v,w,s)=(39,249,285,4847) ∨ (u,v,w,s) ∈ [
  (45,133,175,2984),
  (47,117,161,2741),
  (49,107,153,2613),
  (53,91,141,2403),
  (57,81,135,2300),
  (59,77,133,2263),
  (61,75,133,2279),
  (63,71,131,2228),
  (65,69,131,2234),
  (67,67,131,2236)] := by
  decide +kernel

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
  intro extend larger single rest a b r ha ab rp level d N start present pencil mixed off miss
  by_cases active : N=b+(a-3) ∧ a*b-2*r=17
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab level).1
    have price := (CriticalHigher.count_interval (by dsimp [d];omega : 0<d) rp proper).mpr
      ⟨present,show N ≤ r*d/(a*b-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d];omega]
      exact price.symm
    apply CriticalLastSlice.TwoPlanes.generic_rank_of_witness (by omega) ab (by omega) count
    have which := active.2
    rw [active.1] at count ⊢
    rw [count] at which ⊢
    refine extend 17 (by decide) ?_ a b (by omega) ab which
    intro x y e left upper order q width pos small product u v w s
    obtain ⟨j,eq⟩ : ∃ j : Fin 2, y=1071/x+1+j.val := by
      change y=1071/x+1 ∨ y=1071/x+2 at width
      rcases width with h|h
      · exact ⟨⟨0,by decide⟩,h⟩
      · exact ⟨⟨1,by decide⟩,h⟩
    have cost : (x*y-1071)/2=e := by omega
    have hit := census ⟨x,by omega⟩ j
    dsimp only at hit
    rw [←eq,cost] at hit
    rcases hit left order pos small product with first|many
    · change (u,v,w,s)=(39,249,285,4847) at first
      simp only [Prod.mk.injEq] at first
      rw [first.1,first.2.1,first.2.2.1,first.2.2.2]
      exact single
    exact larger u v w s many
  exact rest a b r ha ab rp level start present off miss (fun eq ht => active ⟨eq,ht⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1

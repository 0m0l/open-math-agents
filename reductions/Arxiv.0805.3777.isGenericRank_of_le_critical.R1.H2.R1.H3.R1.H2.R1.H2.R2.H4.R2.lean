import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2

/- Friedland, Conjecture 5.1. At N=b+a−3 the deficit ab−2r stays
constant under sharp two-step growth. For an odd deficit d≥3 set
v=4d²−5d. Each odd nondivisor x with 3≤x<2d determines exactly one
shifted width, the first odd integer strictly above v/x. At d=19
there are seventeen starts. The last hypothesis preserves every
other endpoint and the original pencil exclusions. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R2

/-- A finite test in one variable, valid for every odd deficit from three. -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → d%2=1 →
    ((∀ x : ℕ, 3≤x → x<2*d → x%2=1 → ¬ x ∣ (4*d*d-5*d) →
      let v:=4*d*d-5*d
      let q:=v/x
      let y:=q+1+q%2
      let a:=2*d+x
      let b:=2*d+y
      let c:=b+(a-3)
      let r:=c*d+(x*y-v)/2
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) ↔
    ∀ a b : ℕ, 4≤a → a≤b →
      let c:=b+(a-3)
      let r:=a*b*c ⌈/⌉ (a+b+c-2)
      a*b-2*r=d →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k)))

/-- Full tangent witnesses for all the shifted starts at deficit nineteen. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (41,489,527,10015),
  (43,309,349,6634),
  (45,231,273,5188),
  (47,189,233,4432),
  (49,161,207,3935),
  (51,143,191,3637),
  (53,129,179,3409),
  (55,119,171,3263),
  (59,103,159,3029),
  (61,97,155,2949),
  (63,93,153,2920),
  (65,89,151,2883),
  (67,85,149,2838),
  (69,83,149,2854),
  (71,79,147,2795),
  (73,77,147,2801),
  (75,75,147,2803)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- Retain the other endpoints with their original hypotheses. -/
def H3 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0<r → r+1<(a-1)*(b-1) →
    let A := a*b
    let d := a+b-2
    let N := r*d/(A-r)
    b+2 ≤ N → (r-1)*d/(A-(r-1))<N →
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    (N=b+(a-3) → a*b-2*r ≠ 19) →
    let D := 2*(a*b*N)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin N → Fin D,
      ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem census : ∀ i : Fin 38,
    let x:=i.val
    3≤x → x%2=1 → ¬ x ∣ 1349 →
    let q:=1349/x
    let y:=q+1+q%2
    let a:=38+x
    let b:=38+y
    let c:=b+(a-3)
    let r:=c*19+(x*y-1349)/2
    (a,b,c,r) ∈ [
  (41,489,527,10015),
  (43,309,349,6634),
  (45,231,273,5188),
  (47,189,233,4432),
  (49,161,207,3935),
  (51,143,191,3637),
  (53,129,179,3409),
  (55,119,171,3263),
  (59,103,159,3029),
  (61,97,155,2949),
  (63,93,153,2920),
  (65,89,151,2883),
  (67,85,149,2838),
  (69,83,149,2854),
  (71,79,147,2795),
  (73,77,147,2801),
  (75,75,147,2803)] := by decide +kernel

theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2.H4 := by
  intro transfer seeds rest a b r ha ab rp level A d N start present pencil off D
  by_cases active : N=b+(a-3) ∧ a*b-2*r=19
  · have proper := (CriticalHigher.available_normals (by omega : 3≤a) ab level).1
    have price := (CriticalHigher.count_interval (by dsimp only [d];omega : 0<d) rp proper).mpr
      ⟨present,show N ≤ r*d/(A-r) from le_rfl⟩
    have count : r=a*b*N ⌈/⌉ (a+b+N-2) := by
      rw [show a+b+N-2=d+N by dsimp only [d];omega]
      exact price.symm
    apply CriticalReduction.bounded_of_witness
    have which := active.2
    rw [active.1] at count ⊢
    rw [count] at which ⊢
    refine (transfer 19 (by decide) (by decide)).mp ?_ a b ha ab which
    intro x lo hi odd rem
    exact seeds _ _ _ _ (census ⟨x,by omega⟩ lo odd rem)
  exact rest a b r ha ab rp level start present off (fun eq ht => active ⟨eq,ht⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R2_H4_R2

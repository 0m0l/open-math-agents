import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1

/- Friedland, Conjecture 5.1. At N=b+a−3, sharp two-step growth
preserves the deficit ab−2r. For even d≥4, shift both short sides by
2d and put v=4d²−5d. Every even shifted index contributes the first
successor of the quotient. Every nondivisor contributes one further
width. At deficit twenty these two rules yield 46 starts in total.
H4 retains all the other endpoint tests and the pencil exclusions. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2

set_option synthInstance.maxHeartbeats 1000000 in
set_option synthInstance.maxSize 4096 in
set_option maxRecDepth 16000 in
set_option maxHeartbeats 8000000 in
private theorem census : ∀ i : Fin 40, ∀ j : Fin 2,
    let x:=i.val
    let q:=1500/x
    let y:=q+1+j.val
    2≤x → ((x%2=0 ∧ y=q+1) ∨ (¬ x ∣ 1500 ∧ y=q+1+(if x%2=0 then 1 else (q+1)%2))) →
    let a:=40+x
    let b:=40+y
    let c:=b+(a-3)
    let r:=c*20+(x*y-1500)/2
    (a,b,c,r) ∈ [
  (42,791,830,16601),
  (44,416,457,9142),
  (46,291,334,6683),
  (47,256,300,6006),
  (48,228,273,5462),
  (48,229,274,5486),
  (49,208,254,5086),
  (50,191,238,4765),
  (51,178,226,4529),
  (52,166,215,4306),
  (53,156,206,4124),
  (54,148,199,3986),
  (54,149,200,4013),
  (56,134,187,3742),
  (56,135,188,3770)] ∨ (a,b,c,r) ∈ [
  (57,130,184,3695),
  (58,124,179,3586),
  (58,125,180,3615),
  (59,120,176,3530),
  (60,116,173,3470),
  (61,112,170,3406),
  (62,109,168,3369),
  (62,110,169,3400),
  (63,106,166,3329),
  (64,103,164,3286),
  (64,104,165,3318),
  (66,98,161,3224),
  (66,99,162,3257),
  (67,96,160,3206),
  (68,94,159,3186),
  (68,95,160,3220),
  (69,92,158,3164),
  (70,91,158,3175),
  (71,90,158,3185),
  (72,87,156,3122),
  (72,88,157,3158),
  (73,86,156,3129),
  (74,85,156,3135),
  (74,86,157,3172),
  (75,84,156,3140),
  (76,82,155,3106),
  (76,83,156,3144),
  (77,82,156,3147),
  (78,80,155,3110),
  (78,81,156,3149),
  (79,80,156,3150)] := by decide +kernel

/-- The even-deficit law is equivalent to checking the indicated widths. -/
def H1 : Prop :=
  ∀ d : ℕ, 4≤d → d%2=0 →
    ((∀ x y : ℕ, 2≤x → x<2*d →
      let v:=4*d*d-5*d
      let q:=v/x
      ((x%2=0 ∧ y=q+1) ∨ (¬ x ∣ v ∧ y=q+1+(if x%2=0 then 1 else (q+1)%2))) →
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

/-- Fifteen starts through first dimension 56, including the
unit-surplus case at 42 by 791 by 830. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (42,791,830,16601),
  (44,416,457,9142),
  (46,291,334,6683),
  (47,256,300,6006),
  (48,228,273,5462),
  (48,229,274,5486),
  (49,208,254,5086),
  (50,191,238,4765),
  (51,178,226,4529),
  (52,166,215,4306),
  (53,156,206,4124),
  (54,148,199,3986),
  (54,149,200,4013),
  (56,134,187,3742),
  (56,135,188,3770)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other 31 starts. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (57,130,184,3695),
  (58,124,179,3586),
  (58,125,180,3615),
  (59,120,176,3530),
  (60,116,173,3470),
  (61,112,170,3406),
  (62,109,168,3369),
  (62,110,169,3400),
  (63,106,166,3329),
  (64,103,164,3286),
  (64,104,165,3318),
  (66,98,161,3224),
  (66,99,162,3257),
  (67,96,160,3206),
  (68,94,159,3186),
  (68,95,160,3220),
  (69,92,158,3164),
  (70,91,158,3175),
  (71,90,158,3185),
  (72,87,156,3122),
  (72,88,157,3158),
  (73,86,156,3129),
  (74,85,156,3135),
  (74,86,157,3172),
  (75,84,156,3140),
  (76,82,155,3106),
  (76,83,156,3144),
  (77,82,156,3147),
  (78,80,155,3110),
  (78,81,156,3149),
  (79,80,156,3150)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining endpoints. -/
def H4 : Prop :=
  ∀ a b r : ℕ, 4 ≤ a → a ≤ b → 0<r → r+1<(a-1)*(b-1) →
    let A := a*b
    let d := a+b-2
    let N := r*d/(A-r)
    b+2 ≤ N → (r-1)*d/(A-(r-1))<N →
    let pencil (u v w : ℕ) := ∃ h m : ℕ, w=2*h ∧ h*m ≤ r ∧ 2 ≤ m ∧
      m ≤ u ∧ m ≤ v ∧ m ≤ r ∧ 2*(u*v-r) ≤ m*(u+v-2)
    ¬(pencil a b N ∨ pencil b N a ∨ pencil a N b) →
    (N=b+(a-3) → a*b-2*r ≠ 20) →
    let D := 2*(a*b*N)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin N → Fin D,
      ∀ T : Fin a → Fin b → Fin N → ℂ, ∃ u : Fin r → Fin a → ℂ,
      ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin N → ℂ, ∀ i j k,
        T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
          ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro transfer one two rest a b r ha ab rp level A d N start present pencil off D
  by_cases active : N=b+(a-3) ∧ a*b-2*r=20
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
    refine (transfer 20 (by decide) (by decide)).mp ?_ a b ha ab which
    intro x y lo hi v q kind
    obtain ⟨j,eq⟩ : ∃ j : Fin 2, y=q+1+j.val := by
      rcases kind with ⟨_,first⟩|⟨_,other⟩
      · exact ⟨⟨0,by decide⟩,first⟩
      · refine ⟨⟨if x%2=0 then 1 else (q+1)%2,?_⟩,other⟩
        split <;> omega
    have hit := census ⟨x,by omega⟩ j
    change y=1500/x+1+j.val at eq
    dsimp only at hit
    rw [←eq] at hit
    exact (hit lo kind).elim (one _ _ _ _) (two _ _ _ _)
  exact rest a b r ha ab rp level start present off (fun eq ht => active ⟨eq,ht⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R2

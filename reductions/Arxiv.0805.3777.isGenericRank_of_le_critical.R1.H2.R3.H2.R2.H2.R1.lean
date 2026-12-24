import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2

/- Friedland, Conjecture 5.1. At c=b+a−3 write d=ab−2r.
For odd d≥3 the divisor pairs of 4d²−5d straddle 2d. Consequently
an admissible list with d minus half the divisor count entries must
be exhaustive. At d=21 there are eight divisors of 1659. The
seventeen remaining indices have full tangent witnesses. H3 keeps
every other input and all three-slice exclusions. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R1

set_option maxRecDepth 24000 in
set_option maxHeartbeats 5000000 in
private theorem size : 2*({5,9,11,13,15,17,19,23,25,27,29,31,33,35,37,39,41} : Finset ℕ).card +
    (Nat.divisors 1659).card = 2*21 := by decide +kernel

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem census : ∀ x ∈ ({5,9,11,13,15,17,19,23,25,27,29,31,33,35,37,39,41} : Finset ℕ),
    3≤x ∧ x<42 ∧ x%2=1 ∧ (¬x∣1659) ∧
    let q:=1659/x
    let y:=q+1+q%2
    let a:=42+x
    let b:=42+y
    let c:=b+(a-3)
    let r:=c*21+(x*y-1659)/2
    (a,b,c,r) ∈ [
  (47,375,419,8802),
  (51,227,275,5778),
  (53,193,243,5104),
  (55,171,223,4692),
  (57,153,207,4350),
  (59,141,197,4149),
  (61,131,189,3985),
  (65,115,177,3727),
  (67,109,173,3641),
  (69,105,171,3612),
  (71,101,169,3575),
  (73,97,167,3530),
  (75,93,165,3477),
  (77,91,165,3493),
  (79,87,163,3426),
  (81,85,163,3432),
  (83,83,163,3434)] := by decide +kernel

/-- A cardinality certificate for an arbitrary proposed index set. -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → d%2=1 → ∀ L : Finset ℕ,
    (∀ x ∈ L, 3≤x ∧ x<2*d ∧ x%2=1 ∧ ¬ x ∣ (4*d*d-5*d)) →
    2*L.card+(Nat.divisors (4*d*d-5*d)).card=2*d →
    ((∀ x ∈ L,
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

/-- Tangent spanning at each nonintegral start on level 21. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (47,375,419,8802),
  (51,227,275,5778),
  (53,193,243,5104),
  (55,171,223,4692),
  (57,153,207,4350),
  (59,141,197,4149),
  (61,131,189,3985),
  (65,115,177,3727),
  (67,109,173,3641),
  (69,105,171,3612),
  (71,101,169,3575),
  (73,97,167,3530),
  (75,93,165,3477),
  (77,91,165,3493),
  (79,87,163,3426),
  (81,85,163,3432),
  (83,83,163,3434)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The original finite-grid statement away from the completed level. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    ¬(a = 5 ∧ c = b + 1) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k + 1, 2 * k + 3)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    (c=b+(a-3) → a*b-2*r ≠ 21) →
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2.H2 := by
  intro transfer seeds rest a b c ha ab bc strict square five evenCase oddCase r D
  by_cases active : c=b+(a-3) ∧ a*b-2*r=21
  · have first : 4≤a := by
      by_contra! tiny
      have high := square (by omega)
      omega
    apply CriticalReduction.bounded_of_witness
    obtain ⟨eq,level⟩ := active
    subst c
    have entries : ∀ x ∈ ({5,9,11,13,15,17,19,23,25,27,29,31,33,35,37,39,41} : Finset ℕ),
        3≤x ∧ x<42 ∧ x%2=1 ∧ ¬ x ∣ 1659 := by
      intro x hx
      obtain ⟨lo,hi,odd,nd,_⟩ := census x hx
      exact ⟨lo,hi,odd,nd⟩
    refine (transfer 21 (by decide) (by decide) _ entries size).mp ?_ a b first ab level
    intro x hx
    exact seeds _ _ _ _ (census x hx).2.2.2.2
  exact rest a b c ha ab bc strict square five evenCase oddCase (fun eq level => active ⟨eq,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R1

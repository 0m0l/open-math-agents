import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1

/- Friedland, Conjecture 5.1. At fixed deficit d≥3 a lower product
bound at a smaller pair and an upper product bound at the target
suffice for sharp growth throughout the rectangle of matching parities.
At d=25 and first side at least 59, clamp the first side at 99 and
use the least eligible odd width. Integral panels cover two of the
twenty-one possible lower corners. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1_H2_R2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
private theorem census : ∀ i : Fin 100,
    let u:=i.val
    59≤u → u%2=1 →
    let q:=2375 ⌈/⌉ (u-50)
    let w:=50+(q+(q+1)%2)
    let z:=w+(u-3)
    let n:=(u*w-25)/2
    u≤w ∧ w%2=1 ∧ 2375≤(u-50)*(w-50) ∧ (¬ z ∣ n → (u,w,z,n) ∈ [
  (59,315,371,9280),
  (61,267,325,8131),
  (63,233,293,7327),
  (65,209,271,6780),
  (67,191,255,6386),
  (71,165,233,5845),
  (73,155,225,5645),
  (77,139,213,5339),
  (79,133,209,5241),
  (81,127,205,5131),
  (83,123,203,5092),
  (85,119,201,5045),
  (87,115,199,4990),
  (89,111,197,4927),
  (91,109,197,4947),
  (93,107,197,4963),
  (95,103,195,4880),
  (97,101,195,4886),
  (99,99,195,4888)]) := by
  decide +kernel

/-- A lower product bound at any compatible source suffices. -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → ∀ a b : ℕ, 4≤a → a≤b →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=d →
    (a*b%2=d%2 ∧ d*(4*d-5)≤(a-2*d)*(b-2*d)) ∧
    ∀ u w : ℕ, 4≤u → u≤w → u≤a → w≤b → u%2=a%2 → w%2=b%2 →
      d*(4*d-5)≤(u-2*d)*(w-2*d) →
      (let a:=u
       let b:=w
       let c:=b+(a-3)
       let r:=(a*b-d)/2
       ¬ c ∣ r →
       ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The nineteen outstanding nonintegral starts. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (59,315,371,9280),
  (61,267,325,8131),
  (63,233,293,7327),
  (65,209,271,6780),
  (67,191,255,6386),
  (71,165,233,5845),
  (73,155,225,5645),
  (77,139,213,5339),
  (79,133,209,5241),
  (81,127,205,5131),
  (83,123,203,5092),
  (85,119,201,5045),
  (87,115,199,4990),
  (89,111,197,4927),
  (91,109,197,4947),
  (93,107,197,4963),
  (95,103,195,4880),
  (97,101,195,4886),
  (99,99,195,4888)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other strict-interior inputs with the original exclusions. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    ¬(a = 3 ∧ c = b + 1) →
    ¬(a = 4 ∧ c = b + 1) →
    (∀ h k : ℕ, 2 ≤ h → h ≤ k → (a, b, c) ≠ (2 * h, 2 * k, 2 * k + 2 * h - 2)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    (59≤a → c=b+(a-3) → a*b-2*r≠25) →
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1.H2 := by
  intro transfer seeds rest a b c ha ab bc strict sq three four evenPair r D
  by_cases hit : 59≤a ∧ c=b+(a-3) ∧ a*b-2*r=25
  · obtain ⟨large,rfl,level⟩ := hit
    apply CriticalReduction.bounded_of_witness
    obtain ⟨⟨par,area⟩,lift⟩ := transfer 25 (by decide) a b (by omega) ab level
    change 2375≤(a-50)*(b-50) at area
    have oa : a%2=1 := by
      by_contra! bad
      rw [Nat.mul_mod,show a%2=0 by omega] at par
      norm_num at par
    have ob : b%2=1 := by rw [Nat.mul_mod,oa] at par;omega
    let u:=min a 99
    let q:=2375 ⌈/⌉ (u-50)
    let w:=50+(q+(q+1)%2)
    have first : 59≤u ∧ u≤a ∧ u<100 ∧ u%2=1 := by dsimp [u];omega
    obtain ⟨uw,pw,lower,tree⟩ := census ⟨u,first.2.2.1⟩ first.1 first.2.2.2
    have wb : w≤b := by
      by_cases small : a≤99
      · have step : q≤b-50 := by
          apply (ceilDiv_le_iff_le_mul (by omega : 0<u-50)).mpr
          rw [show u=a from min_eq_left small]
          exact area
        dsimp only [w]
        omega
      have eq : w=99 := by
        dsimp only [w,q]
        rw [show u=99 by dsimp [u];omega]
        decide
      omega
    refine lift u w (by omega) uw first.2.1 wb (first.2.2.2.trans oa.symm) (pw.trans ob.symm) lower ?_
    intro a' b' c' r' nd
    exact seeds _ _ _ _ (tree nd)
  exact rest a b c ha ab bc strict sq three four evenPair (fun h eq d => hit ⟨h,eq,d⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R1_H2_R2

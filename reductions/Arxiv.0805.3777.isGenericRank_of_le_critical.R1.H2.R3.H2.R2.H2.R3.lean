import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2

/- Friedland, Conjecture 5.1. For c=b+a−3 and deficit d=ab−2r,
the parity-preserving projection respects any cutoff through 4d−2.
At d=26 and cutoff 60 the lower product is 2574. The 58 starts
include six with just one surplus equation. The complementary
inputs retain all exceptions of the original problem. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R3

set_option maxRecDepth 28000 in
set_option maxHeartbeats 18000000 in
private theorem census : ∀ i : Fin 52, ∀ p : Fin 2,
    let x:=i.val
    let t:=p.val
    60≤52+x → x*t%2=0 →
    let q:=2574 ⌈/⌉ x
    let y:=q+(q+t)%2
    let e:=(x*y-2574)/2
    0<e →
    let a:=52+x
    let b:=52+y
    let c:=b+(a-3)
    let r:=c*26+e
    (a,b,c,r) ∈ [
  (60,374,431,11207),
  (60,375,432,11237),
  (62,310,369,9597),
  (62,311,370,9628),
  (64,267,328,8531),
  (64,268,329,8563),
  (66,236,299,7775),
  (66,237,300,7808),
  (67,224,288,7491),
  (68,213,278,7229),
  (68,214,279,7263),
  (69,204,270,7025),
  (70,196,263,6847),
  (71,188,256,6661),
  (72,181,250,6503),
  (72,182,251,6539),
  (73,176,246,6411),
  (74,170,241,6277),
  (75,164,236,6137),
  (76,160,233,6067),
  (76,161,234,6105)] ∨ (a,b,c,r) ∈ [
  (77,156,230,5993),
  (78,152,227,5915),
  (79,148,224,5833),
  (80,144,221,5747),
  (80,145,222,5787),
  (81,142,220,5738),
  (82,138,217,5645),
  (82,139,218,5686),
  (83,136,216,5631),
  (84,133,214,5573),
  (84,134,215,5615),
  (86,128,211,5491),
  (86,129,212,5534),
  (87,126,210,5468),
  (88,124,209,5443),
  (88,125,210,5487),
  (89,122,208,5416),
  (90,120,207,5387),
  (90,121,208,5432),
  (92,117,206,5369),
  (92,118,207,5415),
  (93,116,206,5381),
  (94,114,205,5345),
  (94,115,206,5392),
  (95,112,204,5307),
  (96,111,204,5315),
  (96,112,205,5363),
  (97,110,204,5322),
  (98,108,203,5279),
  (98,109,204,5328),
  (99,108,204,5333),
  (100,106,203,5287),
  (100,107,204,5337),
  (101,106,204,5340),
  (102,104,203,5291),
  (102,105,204,5342),
  (103,104,204,5343)] := by decide +kernel

/-- A complete finite test above any allowed first-side cutoff. -/
def H1 : Prop :=
  ∀ d l : ℕ, 3≤d → 4≤l → l≤4*d-2 →
    ((∀ x t : ℕ, 1≤x → x<2*d → l≤2*d+x → t<2 → x*t%2=d%2 →
       let v:=d*(4*d-5)
       let q:=v ⌈/⌉ x
       let y:=q+(q+t)%2
       let e:=(x*y-v)/2
       let a:=2*d+x
       let b:=2*d+y
       let c:=b+(a-3)
       let r:=c*d+e
       0<e →
       ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) ↔
     ∀ a b : ℕ, l≤a → a≤b →
       let c:=b+(a-3)
       let r:=a*b*c ⌈/⌉ (a+b+c-2)
       a*b-2*r=d →
       ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k)))

/-- The first 21 starting rectangles. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (60,374,431,11207),
  (60,375,432,11237),
  (62,310,369,9597),
  (62,311,370,9628),
  (64,267,328,8531),
  (64,268,329,8563),
  (66,236,299,7775),
  (66,237,300,7808),
  (67,224,288,7491),
  (68,213,278,7229),
  (68,214,279,7263),
  (69,204,270,7025),
  (70,196,263,6847),
  (71,188,256,6661),
  (72,181,250,6503),
  (72,182,251,6539),
  (73,176,246,6411),
  (74,170,241,6277),
  (75,164,236,6137),
  (76,160,233,6067),
  (76,161,234,6105)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining 37 starting rectangles. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (77,156,230,5993),
  (78,152,227,5915),
  (79,148,224,5833),
  (80,144,221,5747),
  (80,145,222,5787),
  (81,142,220,5738),
  (82,138,217,5645),
  (82,139,218,5686),
  (83,136,216,5631),
  (84,133,214,5573),
  (84,134,215,5615),
  (86,128,211,5491),
  (86,129,212,5534),
  (87,126,210,5468),
  (88,124,209,5443),
  (88,125,210,5487),
  (89,122,208,5416),
  (90,120,207,5387),
  (90,121,208,5432),
  (92,117,206,5369),
  (92,118,207,5415),
  (93,116,206,5381),
  (94,114,205,5345),
  (94,115,206,5392),
  (95,112,204,5307),
  (96,111,204,5315),
  (96,112,205,5363),
  (97,110,204,5322),
  (98,108,203,5279),
  (98,109,204,5328),
  (99,108,204,5333),
  (100,106,203,5287),
  (100,107,204,5337),
  (101,106,204,5340),
  (102,104,203,5291),
  (102,105,204,5342),
  (103,104,204,5343)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other strict-interior inputs. -/
def H4 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b ≤ c → c < (a - 1) * (b - 1) →
    (b = c → 6 ≤ a) →
    ¬(a = 5 ∧ c = b + 1) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k, 2 * k + 1)) →
    (∀ k : ℕ, 2 ≤ k → (a, b, c) ≠ (3, 2 * k + 1, 2 * k + 3)) →
    let r := a * b * c ⌈/⌉ (a + b + c - 2)
    (60≤a → c=b+(a-3) → a*b-2*r≠26) →
    let D := 2 * (a * b * c) + 1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i * (((y t j).val : ℂ) * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (v t j * ((z t k).val : ℂ)) +
            ((x t i).val : ℂ) * (((y t j).val : ℂ) * w t k))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2.H2 := by
  intro transfer left right rest a b c ha ab bc strict sq five even odd r D
  by_cases hit : 60≤a ∧ c=b+(a-3) ∧ a*b-2*r=26
  · obtain ⟨large,rfl,level⟩ := hit
    apply CriticalReduction.bounded_of_witness
    refine (transfer 26 60 (by decide) (by decide) (by decide)).mp ?_ a b large ab level
    intro x t _ hi big ht par v q y e u w z m pos
    exact (census ⟨x,hi⟩ ⟨t,ht⟩ big par pos).elim (left u w z m) (right u w z m)
  exact rest a b c ha ab bc strict sq five even odd (fun large gap level => hit ⟨large,gap,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R3_H2_R2_H2_R3

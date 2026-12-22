import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1

/- Friedland, Conjecture 5.1. At even deficit d=ab−2r and gap a−3,
the lower product criterion gives at most two candidate widths at
each shifted first side. The bounded parity test includes all widths
above a chosen first-side cutoff. At d=28 and cutoff 64 there are
seventy nonintegral starts. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R3

set_option maxRecDepth 28000 in
set_option maxHeartbeats 18000000 in
private theorem census : ∀ i : Fin 56, ∀ p : Fin 2,
    let x:=i.val
    let t:=p.val
    64≤56+x → x*t%2=0 →
    let q:=2996 ⌈/⌉ x
    let y:=q+(q+t)%2
    let e:=(x*y-2996)/2
    0<e →
    let a:=56+x
    let b:=56+y
    let c:=b+(a-3)
    let r:=c*28+e
    (a,b,c,r) ∈ [
  (64,431,492,13778),
  (64,432,493,13810),
  (65,390,452,12661),
  (66,356,419,11734),
  (66,357,420,11767),
  (67,330,394,11041),
  (68,306,371,10390),
  (68,307,372,10424),
  (69,288,354,9922),
  (70,271,338,9471),
  (71,256,324,9074),
  (72,244,313,8770),
  (72,245,314,8806),
  (73,234,304,8527),
  (74,223,294,8237),
  (74,224,295,8274),
  (75,214,286,8011),
  (76,206,279,7814),
  (76,207,280,7852),
  (77,200,274,7686),
  (78,193,268,7513),
  (78,194,269,7552),
  (79,188,264,7412),
  (80,181,258,7226),
  (80,182,259,7266),
  (81,176,254,7114),
  (82,172,251,7038),
  (82,173,252,7079),
  (83,168,248,6958),
  (84,164,245,6874),
  (85,160,242,6786)] ∨ (a,b,c,r) ∈ [
  (86,156,239,6694),
  (86,157,240,6737),
  (87,154,238,6685),
  (88,150,235,6586),
  (88,151,236,6630),
  (89,148,234,6572),
  (90,145,232,6511),
  (90,146,233,6556),
  (91,142,230,6447),
  (92,140,229,6426),
  (92,141,230,6472),
  (93,138,228,6403),
  (94,135,226,6331),
  (94,136,227,6378),
  (95,134,226,6351),
  (96,131,224,6274),
  (96,132,225,6322),
  (97,130,224,6291),
  (98,128,223,6258),
  (98,129,224,6307),
  (99,126,222,6223),
  (100,125,222,6236),
  (100,126,223,6286),
  (101,124,222,6248),
  (102,122,221,6208),
  (102,123,222,6259),
  (103,120,220,6166),
  (104,119,220,6174),
  (104,120,221,6226),
  (105,118,220,6181),
  (106,116,219,6134),
  (106,117,220,6187),
  (107,116,220,6192),
  (108,114,219,6142),
  (108,115,220,6196),
  (109,114,220,6199),
  (110,112,219,6146),
  (110,113,220,6201),
  (111,112,220,6202)] := by decide +kernel

/-- The parity test above a cutoff at any even deficit from four onwards. -/
def H1 : Prop :=
  ∀ d l : ℕ, 4≤d → d%2=0 → 4≤l → l≤4*d-2 →
    ((∀ x t : ℕ, 1≤x → x<2*d → l≤2*d+x → t<2 → x*t%2=0 →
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

/-- The first 31 starting rectangles. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (64,431,492,13778),
  (64,432,493,13810),
  (65,390,452,12661),
  (66,356,419,11734),
  (66,357,420,11767),
  (67,330,394,11041),
  (68,306,371,10390),
  (68,307,372,10424),
  (69,288,354,9922),
  (70,271,338,9471),
  (71,256,324,9074),
  (72,244,313,8770),
  (72,245,314,8806),
  (73,234,304,8527),
  (74,223,294,8237),
  (74,224,295,8274),
  (75,214,286,8011),
  (76,206,279,7814),
  (76,207,280,7852),
  (77,200,274,7686),
  (78,193,268,7513),
  (78,194,269,7552),
  (79,188,264,7412),
  (80,181,258,7226),
  (80,182,259,7266),
  (81,176,254,7114),
  (82,172,251,7038),
  (82,173,252,7079),
  (83,168,248,6958),
  (84,164,245,6874),
  (85,160,242,6786)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining 39 starting rectangles. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (86,156,239,6694),
  (86,157,240,6737),
  (87,154,238,6685),
  (88,150,235,6586),
  (88,151,236,6630),
  (89,148,234,6572),
  (90,145,232,6511),
  (90,146,233,6556),
  (91,142,230,6447),
  (92,140,229,6426),
  (92,141,230,6472),
  (93,138,228,6403),
  (94,135,226,6331),
  (94,136,227,6378),
  (95,134,226,6351),
  (96,131,224,6274),
  (96,132,225,6322),
  (97,130,224,6291),
  (98,128,223,6258),
  (98,129,224,6307),
  (99,126,222,6223),
  (100,125,222,6236),
  (100,126,223,6286),
  (101,124,222,6248),
  (102,122,221,6208),
  (102,123,222,6259),
  (103,120,220,6166),
  (104,119,220,6174),
  (104,120,221,6226),
  (105,118,220,6181),
  (106,116,219,6134),
  (106,117,220,6187),
  (107,116,220,6192),
  (108,114,219,6142),
  (108,115,220,6196),
  (109,114,220,6199),
  (110,112,219,6146),
  (110,113,220,6201),
  (111,112,220,6202)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The other strict-interior inputs. -/
def H4 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (64≤a → c=b+(a-3) → a*b-2*r≠28) →
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1.H3 := by
  intro transfer left right rest a b c ha ab bc strict r D
  by_cases hit : 64≤a ∧ c=b+(a-3) ∧ a*b-2*r=28
  · obtain ⟨large,rfl,level⟩ := hit
    apply CriticalReduction.bounded_of_witness
    refine (transfer 28 64 (by decide) (by decide) (by decide) (by decide)).mp ?_ a b large ab level
    intro x t _ hi big ht par v q y e u w z m pos
    exact (census ⟨x,hi⟩ ⟨t,ht⟩ big par pos).elim (left u w z m) (right u w z m)
  exact rest a b c ha ab bc strict (fun large gap level => hit ⟨large,gap,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R3

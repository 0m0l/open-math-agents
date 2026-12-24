import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2

/- Friedland, Conjecture 5.1. For c=b+a−3 and deficit d=ab−2r,
the parity projection reduces the bounded integer grid to a finite
collection of complex witnesses. Every projected start fits below
the grid cutoff, even if its row has no upper bound on width.
At deficit 30 the lower product is 3450. From first side 69
there are 69 starting pairs with positive surplus. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R2

set_option maxRecDepth 28000 in
set_option maxHeartbeats 18000000 in
private theorem census : ∀ i : Fin 60, ∀ p : Fin 2,
    let x:=i.val
    let t:=p.val
    69≤60+x → x*t%2=0 →
    let q:=3450 ⌈/⌉ x
    let y:=q+(q+t)%2
    let e:=(x*y-3450)/2
    0<e →
    let a:=60+x
    let b:=60+y
    let c:=b+(a-3)
    let r:=c*30+e
    (a,b,c,r) ∈ [
  (69,444,510,15303),
  (70,406,473,14195),
  (71,374,442,13262),
  (72,348,417,12513),
  (72,349,418,12549),
  (73,326,396,11884),
  (74,307,378,11344),
  (74,308,379,11381),
  (76,276,349,10473),
  (76,277,350,10511),
  (77,264,338,10149),
  (78,252,327,9813),
  (78,253,328,9852),
  (79,242,318,9544),
  (80,233,310,9305),
  (80,234,311,9345),
  (81,226,304,9138),
  (82,217,296,8882),
  (82,218,297,8923),
  (84,204,285,8553),
  (84,205,286,8595),
  (86,193,276,8284),
  (86,194,277,8327),
  (87,188,272,8163),
  (88,184,269,8081),
  (88,185,270,8125),
  (89,180,266,7995),
  (90,176,263,7905),
  (91,172,260,7811),
  (92,168,257,7713),
  (92,169,258,7759)] ∨ (a,b,c,r) ∈ [
  (93,166,256,7704),
  (94,162,253,7599),
  (94,163,254,7646),
  (95,160,252,7585),
  (96,156,249,7473),
  (96,157,250,7521),
  (97,154,248,7454),
  (98,151,246,7384),
  (98,152,247,7433),
  (99,150,246,7410),
  (100,147,244,7335),
  (100,148,245,7385),
  (101,146,244,7358),
  (102,143,242,7278),
  (102,144,243,7329),
  (103,142,242,7298),
  (104,139,240,7213),
  (104,140,241,7265),
  (105,138,240,7230),
  (106,136,239,7193),
  (107,134,238,7154),
  (108,132,237,7113),
  (108,133,238,7167),
  (109,132,238,7179),
  (110,130,237,7135),
  (111,128,236,7089),
  (112,127,236,7097),
  (112,128,237,7153),
  (113,126,236,7104),
  (114,124,235,7053),
  (114,125,236,7110),
  (115,124,236,7115),
  (116,122,235,7061),
  (116,123,236,7119),
  (117,122,236,7122),
  (118,120,235,7065),
  (118,121,236,7124),
  (119,120,236,7125)] := by decide +kernel

/-- Finite-grid equivalence at any cutoff in the parity projection range. -/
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
       let s:=a-3
       let N:=a+s+3+(a-2)+a*(a-2)^2+a*s^2
       b≤N+1 →
       let c:=b+s
       let r:=a*b*c ⌈/⌉ (a+b+c-2)
       a*b-2*r=d →
       let D := 2*a*b*c+1
       let val (z : Fin D) : ℂ := z.val
       ∃ X : Fin r → Fin a → Fin D, ∃ Y : Fin r → Fin b → Fin D, ∃ Z : Fin r → Fin c → Fin D,
       ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
       ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
         T i j k = ∑ t, (U t i*(val (Y t j)*val (Z t k)) + val (X t i)*(V t j*val (Z t k)) +
           val (X t i)*(val (Y t j)*W t k)))

/-- The first 31 starting rectangles. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (69,444,510,15303),
  (70,406,473,14195),
  (71,374,442,13262),
  (72,348,417,12513),
  (72,349,418,12549),
  (73,326,396,11884),
  (74,307,378,11344),
  (74,308,379,11381),
  (76,276,349,10473),
  (76,277,350,10511),
  (77,264,338,10149),
  (78,252,327,9813),
  (78,253,328,9852),
  (79,242,318,9544),
  (80,233,310,9305),
  (80,234,311,9345),
  (81,226,304,9138),
  (82,217,296,8882),
  (82,218,297,8923),
  (84,204,285,8553),
  (84,205,286,8595),
  (86,193,276,8284),
  (86,194,277,8327),
  (87,188,272,8163),
  (88,184,269,8081),
  (88,185,270,8125),
  (89,180,266,7995),
  (90,176,263,7905),
  (91,172,260,7811),
  (92,168,257,7713),
  (92,169,258,7759)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The remaining 38 starting rectangles. -/
def H3 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (93,166,256,7704),
  (94,162,253,7599),
  (94,163,254,7646),
  (95,160,252,7585),
  (96,156,249,7473),
  (96,157,250,7521),
  (97,154,248,7454),
  (98,151,246,7384),
  (98,152,247,7433),
  (99,150,246,7410),
  (100,147,244,7335),
  (100,148,245,7385),
  (101,146,244,7358),
  (102,143,242,7278),
  (102,144,243,7329),
  (103,142,242,7298),
  (104,139,240,7213),
  (104,140,241,7265),
  (105,138,240,7230),
  (106,136,239,7193),
  (107,134,238,7154),
  (108,132,237,7113),
  (108,133,238,7167),
  (109,132,238,7179),
  (110,130,237,7135),
  (111,128,236,7089),
  (112,127,236,7097),
  (112,128,237,7153),
  (113,126,236,7104),
  (114,124,235,7053),
  (114,125,236,7110),
  (115,124,236,7115),
  (116,122,235,7061),
  (116,123,236,7119),
  (117,122,236,7122),
  (118,120,235,7065),
  (118,121,236,7124),
  (119,120,236,7125)] →
     ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All other admissible inputs to the bounded grid. -/
def H4 : Prop :=
  ∀ a s m : ℕ, 3 ≤ a → (a,s) ≠ (5,1) → a ≤ m →
    let N := a+s+3+(a-2)+a*(a-2)^2+a*s^2
    m ≤ N+1 → m+s ≤ (a-1)*(m-1) → (∀ p : ℕ, (a,m,m+s) ≠ (3,2*p+1,2*p+1)) →
    let r := a*m*(m+s) ⌈/⌉ (a+m+(m+s)-2)
    (69≤a → s=a-3 → a*m-2*r≠30) →
    let D := 2*a*m*(m+s)+1
    let val (u : Fin D) : ℂ := u.val
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin m → Fin D, ∃ z : Fin r → Fin (m+s) → Fin D,
      ∀ T : Fin a → Fin m → Fin (m+s) → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin m → ℂ, ∃ w : Fin r → Fin (m+s) → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(val (y t j)*val (z t k)) + val (x t i)*(v t j*val (z t k)) +
            val (x t i)*(val (y t j)*w t k))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → H4 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2.H2 := by
  intro transfer left right rest a s m ha exc am N width crit odd r
  by_cases hit : 69≤a ∧ s=a-3 ∧ a*m-2*r=30
  · obtain ⟨large,rfl,level⟩ := hit
    refine (transfer 30 69 (by decide) (by decide) (by decide)).mp ?_ a m large am width level
    intro x t _ hi big ht par v q y e u w z n pos
    exact (census ⟨x,hi⟩ ⟨t,ht⟩ big par pos).elim (left u w z n) (right u w z n)
  exact rest a s m ha exc am width crit odd (fun large gap level => hit ⟨large,gap,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R2_H2_R2

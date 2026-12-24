import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1

/- Friedland, Conjecture 5.1. For the gap c=b+a−3 and any deficit
d=ab−2r≥3, project a−2d to the largest admissible index of the same
parity below 2d. Take the least shifted width of the second parity
whose product reaches d(4d−5). This one rectangle supplies the target
by sharp growth. At deficit 24 and a≥54 there are 51 nonintegral
starts. The smaller rows and the other formats are retained in H3. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R2

set_option maxRecDepth 24000 in
set_option maxHeartbeats 12000000 in
private theorem census : ∀ i : Fin 48, ∀ p : Fin 2,
    let x:=i.val
    let t:=p.val
    let q:=2184 ⌈/⌉ x
    let y:=q+(q+t)%2
    let e:=(x*y-2184)/2
    6≤x → x*t%2=0 → 0<e →
    let u:=48+x
    let w:=48+y
    let z:=w+(u-3)
    (u,w,z,z*24+e) ∈ [
  (54,413,464,11139),
  (56,322,375,9004),
  (57,292,346,8310),
  (58,267,322,7731),
  (58,268,323,7760),
  (59,248,304,7304),
  (60,231,288,6918),
  (62,205,264,6343),
  (63,194,254,6099),
  (64,185,246,5908),
  (64,186,247,5940),
  (65,178,240,5773),
  (66,170,233,5598),
  (66,171,234,5631),
  (67,164,228,5482),
  (68,158,223,5360),
  (68,159,224,5394),
  (70,148,215,5168),
  (70,149,216,5203),
  (71,144,212,5100),
  (72,140,209,5028),
  (73,136,206,4952),
  (74,133,204,4909),
  (75,130,202,4863),
  (76,127,200,4814),
  (77,124,198,4762),
  (78,121,196,4707),
  (78,122,197,4746),
  (79,120,196,4728),
  (80,117,194,4668),
  (80,118,195,4708),
  (81,116,194,4686),
  (82,113,192,4621),
  (82,114,193,4662),
  (83,112,192,4636),
  (84,109,190,4566),
  (84,110,191,4608),
  (85,108,190,4578),
  (86,106,189,4546),
  (86,107,190,4589),
  (88,103,188,4520),
  (88,104,189,4564),
  (89,102,188,4527),
  (90,101,188,4533),
  (91,100,188,4538),
  (92,98,187,4496),
  (92,99,188,4542),
  (93,98,188,4545),
  (94,96,187,4500),
  (94,97,188,4547),
  (95,96,188,4548)] := by decide +kernel

/-- One explicit starting point at any deficit, respecting both short-side parities. -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → ∀ a b : ℕ, 4≤a → a≤b →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=d →
    (let x:=min (a-2*d) (2*d-2+a%2)
     let t:=b%2
     let v:=d*(4*d-5)
     let q:=v ⌈/⌉ x
     let y:=q+(q+t)%2
     let e:=(x*y-v)/2
     let a:=2*d+x
     let b:=2*d+y
     let c:=b+(a-3)
     let r:=c*d+e
     1≤x → x<2*d → x*t%2=d%2 → 0<e →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All nonintegral starts for the indicated part of deficit 24. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (54,413,464,11139),
  (56,322,375,9004),
  (57,292,346,8310),
  (58,267,322,7731),
  (58,268,323,7760),
  (59,248,304,7304),
  (60,231,288,6918),
  (62,205,264,6343),
  (63,194,254,6099),
  (64,185,246,5908),
  (64,186,247,5940),
  (65,178,240,5773),
  (66,170,233,5598),
  (66,171,234,5631),
  (67,164,228,5482),
  (68,158,223,5360),
  (68,159,224,5394),
  (70,148,215,5168),
  (70,149,216,5203),
  (71,144,212,5100),
  (72,140,209,5028),
  (73,136,206,4952),
  (74,133,204,4909),
  (75,130,202,4863),
  (76,127,200,4814),
  (77,124,198,4762),
  (78,121,196,4707),
  (78,122,197,4746),
  (79,120,196,4728),
  (80,117,194,4668),
  (80,118,195,4708),
  (81,116,194,4686),
  (82,113,192,4621),
  (82,114,193,4662),
  (83,112,192,4636),
  (84,109,190,4566),
  (84,110,191,4608),
  (85,108,190,4578),
  (86,106,189,4546),
  (86,107,190,4589),
  (88,103,188,4520),
  (88,104,189,4564),
  (89,102,188,4527),
  (90,101,188,4533),
  (91,100,188,4538),
  (92,98,187,4496),
  (92,99,188,4542),
  (93,98,188,4545),
  (94,96,187,4500),
  (94,97,188,4547),
  (95,96,188,4548)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- All remaining strict-rectangle inputs. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (54≤a → c=b+(a-3) → a*b-2*r≠24) →
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ,
        ∃ v : Fin r → Fin b → ℂ, ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

set_option maxRecDepth 24000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1.H3 := by
  intro transfer seeds rest a b c ha ab bc strict r D
  by_cases active : 54≤a ∧ c=b+(a-3) ∧ a*b-2*r=24
  · obtain ⟨large,rfl,level⟩ := active
    apply CriticalReduction.bounded_of_witness
    refine transfer 24 (by decide) a b (by omega) ab level ?_
    intro x t v q y e u w z m _ high parity pos
    have lo : 6≤x := by dsimp only [x];omega
    exact seeds u w z m (census ⟨x,high⟩ ⟨t,Nat.mod_lt _ (by decide)⟩ lo parity pos)
  exact rest a b c ha ab bc strict (fun large eq level => active ⟨large,eq,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R2

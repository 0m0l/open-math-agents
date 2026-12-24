import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1

/- Friedland, Conjecture 5.1. For odd d=ab−2r in the gap c=b+a−3,
project a−2d onto the odd indices through 2d−1. Each target needs
at most one witness, at the least odd shifted width whose product
reaches d(4d−5). Divisors use integral panels. At d=23 the divisors
1, 3, 23, 29 leave nineteen nonintegral sources. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R2

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
private theorem census : ∀ i : Fin 46,
    let x:=i.val
    3≤x → x%2=1 → ¬ x ∣ 2001 →
    let q:=2001/x
    let y:=q+1+q%2
    let u:=46+x
    let w:=46+y
    let z:=w+(u-3)
    (u,w,z,z*23+(x*y-2001)/2) ∈ [
  (51,447,495,11387),
  (53,333,383,8813),
  (55,269,321,7386),
  (57,229,283,6515),
  (59,201,257,5918),
  (61,181,239,5509),
  (63,165,225,5186),
  (65,153,215,4961),
  (67,143,207,4779),
  (71,127,195,4497),
  (73,121,191,4405),
  (77,111,185,4262),
  (79,107,183,4215),
  (81,105,183,4241),
  (83,101,181,4180),
  (85,99,181,4196),
  (87,95,179,4121),
  (89,93,179,4127),
  (91,91,179,4129)] := by decide +kernel

/-- A single explicitly determined predecessor at every odd level. -/
def H1 : Prop :=
  ∀ d : ℕ, 3≤d → d%2=1 → ∀ a b : ℕ, 4≤a → a≤b →
    let c:=b+(a-3)
    let r:=a*b*c ⌈/⌉ (a+b+c-2)
    a*b-2*r=d →
    (let x:=min (a-2*d) (2*d-1)
     let v:=d*(4*d-5)
     let q:=v/x
     let y:=q+1+q%2
     let a:=2*d+x
     let b:=2*d+y
     let c:=b+(a-3)
     let r:=c*d+(x*y-v)/2
     3≤x → x<2*d → x%2=1 → ¬ x ∣ v →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))) →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The nineteen starting witnesses at deficit 23. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (51,447,495,11387),
  (53,333,383,8813),
  (55,269,321,7386),
  (57,229,283,6515),
  (59,201,257,5918),
  (61,181,239,5509),
  (63,165,225,5186),
  (65,153,215,4961),
  (67,143,207,4779),
  (71,127,195,4497),
  (73,121,191,4405),
  (77,111,185,4262),
  (79,107,183,4215),
  (81,105,183,4241),
  (83,101,181,4180),
  (85,99,181,4196),
  (87,95,179,4121),
  (89,93,179,4127),
  (91,91,179,4129)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The complementary strict-interior inputs. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 4 ≤ a → a ≤ b → b < c → c < (a-1)*(b-1) →
    let r := a*b*c ⌈/⌉ (a+b+c-2)
    (c=b+(a-3) → a*b-2*r ≠ 23) →
    let D := 2*(a*b*c)+1
    ∃ x : Fin r → Fin a → Fin D, ∃ y : Fin r → Fin b → Fin D, ∃ z : Fin r → Fin c → Fin D,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
        ∃ w : Fin r → Fin c → ℂ, ∀ i j k,
          T i j k = ∑ t, (u t i*(((y t j).val : ℂ)*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(v t j*((z t k).val : ℂ)) +
            ((x t i).val : ℂ)*(((y t j).val : ℂ)*w t k))

set_option maxRecDepth 12000 in
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1.H3 := by
  intro transfer seeds rest a b c ha ab bc strict r D
  by_cases active : c=b+(a-3) ∧ a*b-2*r=23
  · obtain ⟨rfl,level⟩ := active
    apply CriticalReduction.bounded_of_witness
    refine transfer 23 (by decide) (by decide) a b ha ab level ?_
    intro x v q y u w z m low high odd nd
    exact seeds u w z m (census ⟨x,high⟩ low odd nd)
  exact rest a b c ha ab bc strict (fun eq level => active ⟨eq,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R2_H2_R1_H3_R2

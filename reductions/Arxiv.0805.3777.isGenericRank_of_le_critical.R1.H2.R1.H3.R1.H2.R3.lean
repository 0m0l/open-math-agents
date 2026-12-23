import OMAReductions.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1

/- Friedland, Conjecture 5.1. The final slice is indexed by c+1.
For c+1=b+a−3 and deficit 27, the translated lower product is
2781. Above the cutoff 62, the odd projection leaves twenty-one
nonintegral starts. Full tangent rank on the complete tensor
implies that its last slice contributes exactly ab directions. -/

namespace OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R3

/-- Full tangent span suffices for the rank gain in the last slice. -/
private theorem increment_of_span {a b c r : ℕ}
    (spans : ∃ x : Fin r → Fin a → ℂ, ∃ y : Fin r → Fin b → ℂ,
      ∃ z : Fin r → Fin (c+1) → ℂ, ∀ T : Fin a → Fin b → Fin (c+1) → ℂ,
      ∃ u : Fin r → Fin a → ℂ, ∃ v : Fin r → Fin b → ℂ,
      ∃ w : Fin r → Fin (c+1) → ℂ, ∀ i j k, T i j k =
        ∑ t, (u t i*(y t j*z t k) + x t i*(v t j*z t k) + x t i*(y t j*w t k))) :
    let V := Fin r × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let R := MvPolynomial V ℂ
    let coord : V → R := MvPolynomial.X
    let P : Matrix ((Fin a × Fin b) × Fin (c+1)) V R := fun row col =>
      col.2.elim (fun i => if i=row.1.1 then coord (col.1,.inr (.inl row.1.2))*coord (col.1,.inr (.inr row.2)) else 0)
        (Sum.elim (fun j => if j=row.1.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inr row.2)) else 0)
          (fun k => if k=row.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inl row.1.2)) else 0))
    let G := P.map (algebraMap R (FractionRing R))
    let old := G.submatrix (fun q : (Fin a × Fin b) × Fin c => (q.1,q.2.castSucc)) id
    G.rank = old.rank + a*b := by
  classical
  intro V R coord P G old
  have hs : Function.Surjective G.mulVec :=
    (CriticalTensor.Unrestricted.generic_surjective_iff P).mpr
      ((CriticalJacobian.restricted_tangent_iff id P (fun _ _ _ _ _ => rfl)).mp spans)
  simpa only [Fintype.card_prod,Fintype.card_fin] using
    ((UnrestrictedSlice.surjective_iff_increment G).mp hs).2

set_option maxRecDepth 18000 in
set_option maxHeartbeats 8000000 in
private theorem census : ∀ i : Fin 54,
    let x:=i.val
    62≤54+x → x%2=1 →
    let q:=2781 ⌈/⌉ x
    let y:=q+(q+1)%2
    let e:=(x*y-2781)/2
    0<e →
    let a:=54+x
    let b:=54+y
    let c:=b+(a-3)
    let r:=c*27+e
    (a,b,c,r) ∈ [
  (65,307,369,9964),
  (67,269,333,8998),
  (69,241,307,8301),
  (71,219,287,7761),
  (73,201,271,7323),
  (75,187,259,6999),
  (77,175,249,6724),
  (79,167,243,6583),
  (83,151,231,6253),
  (85,145,227,6149),
  (87,139,223,6033),
  (89,135,221,5994),
  (91,131,219,5947),
  (93,127,217,5892),
  (95,123,215,5829),
  (97,119,213,5758),
  (99,117,213,5778),
  (101,115,213,5794),
  (103,111,211,5703),
  (105,109,211,5709),
  (107,107,211,5711)] := by decide +kernel

/-- A one-dimensional test for every odd deficit and first-side cutoff. -/
def H1 : Prop :=
  ∀ d l : ℕ, 3≤d → d%2=1 → 4≤l → l≤4*d-2 →
    ((∀ x : ℕ, 1≤x → x<2*d → l≤2*d+x → x%2=1 →
       let v:=d*(4*d-5)
       let q:=v ⌈/⌉ x
       let y:=q+(q+1)%2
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

/-- The twenty-one remaining starting witnesses. -/
def H2 : Prop :=
  ∀ a b c r : ℕ, (a,b,c,r) ∈ [
  (65,307,369,9964),
  (67,269,333,8998),
  (69,241,307,8301),
  (71,219,287,7761),
  (73,201,271,7323),
  (75,187,259,6999),
  (77,175,249,6724),
  (79,167,243,6583),
  (83,151,231,6253),
  (85,145,227,6149),
  (87,139,223,6033),
  (89,135,221,5994),
  (91,131,219,5947),
  (93,127,217,5892),
  (95,123,215,5829),
  (97,119,213,5758),
  (99,117,213,5778),
  (101,115,213,5794),
  (103,111,211,5703),
  (105,109,211,5709),
  (107,107,211,5711)] →
      ∃ X : Fin r → Fin a → ℂ, ∃ Y : Fin r → Fin b → ℂ, ∃ Z : Fin r → Fin c → ℂ,
      ∀ T : Fin a → Fin b → Fin c → ℂ, ∃ U : Fin r → Fin a → ℂ,
      ∃ V : Fin r → Fin b → ℂ, ∃ W : Fin r → Fin c → ℂ, ∀ i j k,
        T i j k = ∑ t, (U t i*(Y t j*Z t k)+X t i*(V t j*Z t k)+X t i*(Y t j*W t k))

/-- The rank increment for all other admissible rectangles. -/
def H3 : Prop :=
  ∀ a b c : ℕ, 3 ≤ a → a ≤ b → b < c → c+1 < (a-1)*(b-1) →
    let r' := (a*b*(c+1) ⌈/⌉ (a+b+(c+1)-2))
    (62≤a → c+1=b+(a-3) → a*b-2*r'≠27) →
    let V := Fin r' × (Fin a ⊕ (Fin b ⊕ Fin (c+1)))
    let R := MvPolynomial V ℂ
    let coord : V → R := MvPolynomial.X
    let P : Matrix ((Fin a × Fin b) × Fin (c+1)) V R := fun row col =>
      col.2.elim (fun i => if i=row.1.1 then coord (col.1,.inr (.inl row.1.2))*coord (col.1,.inr (.inr row.2)) else 0)
        (Sum.elim (fun j => if j=row.1.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inr row.2)) else 0)
          (fun k => if k=row.2 then coord (col.1,.inl row.1.1)*coord (col.1,.inr (.inl row.1.2)) else 0))
    let G := P.map (algebraMap R (FractionRing R))
    let old := G.submatrix (fun q : (Fin a × Fin b) × Fin c => (q.1,q.2.castSucc)) id
    G.rank = old.rank + a*b

set_option maxRecDepth 18000 in
set_option maxHeartbeats 6000000 in
theorem main : H1 → H2 → H3 → OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1.H2 := by
  intro transfer seeds rest a b c ha ab bc strict r
  by_cases hit : 62≤a ∧ c+1=b+(a-3) ∧ a*b-2*r=27
  · obtain ⟨large,gap,level⟩ := hit
    have rows := (transfer 27 62 (by decide) (by decide) (by decide) (by decide)).mp
    have all := rows (by
      intro x _ hi big par v q y e u w z m pos
      exact seeds u w z m (census ⟨x,hi⟩ big par pos)) a b large ab
    dsimp only at all
    rw [←gap] at all
    exact increment_of_span (c:=c) (all level)
  exact rest a b c ha ab bc strict (fun large gap level => hit ⟨large,gap,level⟩)

end OMA.R_Arxiv_0805_3777_isGenericRank_of_le_critical_R1_H2_R1_H3_R1_H2_R3

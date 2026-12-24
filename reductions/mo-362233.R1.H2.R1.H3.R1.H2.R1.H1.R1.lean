import OMAReductions.R_mo_362233_R1_H2_R1_H3_R1_H2_R1
namespace OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1
open OMA.S_mo_362233 Set Function Metric Module
open scoped Manifold ContDiff Topology

def H1 : Prop :=
 ∀ a : ℕ,
 let d:=4*a+4
 let D:=E (4*d+4)
 let G := {p : D →L[ℝ] D // p ∘L p=p}
 ∀ (k n j:ℕ) (l:List ℕ), j+l.sum=a+1 → (k=0∧n=0∧j=0 ∨ 0<k∧k≤n∧n+1<j) →
 let c:=n+2
 let r:=if j=0 then 1 else 2*j-(n+1)
 let S:=fun i ↦ EuclideanSpace ℝ (Fin (i+1))
 let B:Set (S k × S (2*c-k)) :=if k=0 then {(0,0)} else (sphere (0:S k) 1 ×ˢ sphere (0:S (2*c-k)) 1)
 let V:=fun i ↦ EuclideanSpace ℂ (Fin (i+1))
 let L := fun i ↦ V i →L[ℂ] V i
 let R:=fun i ↦ {p:L i // ∃ v:V i,v≠0 ∧ (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v=p}
 ∀ (m:ℕ)(P:S k × S (2*c-k) → L m), ContDiff ℝ ∞ P →
 (∀ b∈B,P b ∘L P b=P b ∧ finrank ℂ (P b).range=r) →
 let h:=fun i ↦ 2*l.get i
 let X:={z:↥B × R m // P z.1 ∘L z.2.val=z.2.val} × (∀ i,R (h i))
 let H:= L m × (∀ i,L (h i))
 let I:=𝓘(ℝ,E d)
 let J:=𝓘(ℝ,ℝ).prod I
 ∃ (_:T2Space X)(_:CompactSpace X)(_:ConnectedSpace X)(_:ChartedSpace (E d) X)
 (_:IsManifold I ∞ X), PositiveAtlas d X ∧
 (k=0 ∨ FiberedPart (d:=4*a+3) k (fun _ ↦ 0) (univ : Set X)) ∧
 ∃ (p:ℝ × X → D)(g:C(X,G)),ContMDiff J 𝓘(ℝ,D) ∞ p ∧
 (∀ x, let f := mfderiv J 𝓘(ℝ,D) p (0,x)
       Injective f ∧ range (g x).1 = range f) ∧
 (∀ z,finrank ℝ (g z).1.range=d+1) ∧
 (∃ (u v:ℕ)(T:C(X,(D × E u) →L[ℝ] (H × E v))),∀ z,
 BijOn (T z) (range (g z).1 ×ˢ univ)
 ({w:H| P z.1.val.1 ∘L w.1 ∘L z.1.val.2.val=w.1 ∧ ∀ i,w.2 i ∘L (z.2 i).val=w.2 i} ×ˢ univ))

def H2 : Prop :=
 ∀ a : ℕ,
 let d:=4*a+4
 let D:=E (4*d+4)
 let G := {p : D →L[ℝ] D // p ∘L p=p}
 ∃ Cn:List ℕ → Cochain G d, (∀ w,Cocycle (Cn w)) ∧
 ∀ (k n j:ℕ) (l:List ℕ), j+l.sum=a+1 → (k=0∧n=0∧j=0 ∨ 0<k∧k≤n∧n+1<j) →
 let c:=n+2
 let r:=if j=0 then 1 else 2*j-(n+1)
 let S:=fun i ↦ EuclideanSpace ℝ (Fin (i+1))
 let B:Set (S k × S (2*c-k)) :=if k=0 then {(0,0)} else (sphere (0:S k) 1 ×ˢ sphere (0:S (2*c-k)) 1)
 let V:=fun i ↦ EuclideanSpace ℂ (Fin (i+1))
 let L := fun i ↦ V i →L[ℂ] V i
 let R:=fun i ↦ {p:L i // ∃ v:V i,v≠0 ∧ (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v=p}
 ∀ (m:ℕ)(P:S k × S (2*c-k) → L m), Continuous P →
 (∀ b∈B,P b ∘L P b=P b ∧ finrank ℂ (P b).range=r) →
 let Y:={z:↥B × R m // P z.1 ∘L z.2.val=z.2.val}
 let U:={x:S (2*c)//x≠0}
 (j≠0→(∃ (f:C(↥B,U))(Q:C(U,L m)),(∀ b:↥B,P b.val=Q (f b))∧
 (∀ x,Q x ∘L Q x=Q x ∧ finrank ℂ (Q x).range=r)) ∧
 (∃ z:Cochain (R m) (4*(j-1)+4),Cocycle z ∧ ¬∃ b:Cochain Y (4*(j-1)+3),∀ t:Simplex Y (4*(j-1)+4),
 Continuous t→z (fun i↦(t i).val.2)=delta b t)) →
 let h:=fun i ↦ 2*l.get i
 let X:=Y × (∀ i,R (h i))
 let H:= L m × (∀ i,L (h i))
 ∀ g:C(X,G), (∃ (u v:ℕ)(T:C(X,(D × E u) →L[ℝ] (H × E v))),∀ z,
 BijOn (T z) (range (g z).1 ×ˢ univ)
 ({w:H| P z.1.val.1 ∘L w.1 ∘L z.1.val.2.val=w.1 ∧ ∀ i,w.2 i ∘L (z.2 i).val=w.2 i} ×ˢ univ)) →
 (∀ z,finrank ℝ (g z).1.range=d+1) →
 ∃ (A:Type)(_:CommRing A)(_:Algebra ℝ A)(_:Algebra ℚ A)(F:Cochain G d →ₗ[ℝ] A)(x s:A)(v:List (ℕ×A)),
 let f:=fun i : ℕ ↦ (if j=0 then 0 else (r:ℚ) • x^(2*i)+((-1:ℚ)^c*(2*i).choose c) • (s*x^(2*i-c)))+(v.map fun p ↦ (2*p.1+1) • p.2^(2*i)).sum
 v.map Prod.fst=l ∧ (∀ p∈v,p.2^(2*p.1+1)=0)∧(j≠0→s*s=0∧x^r=(c:ℚ)⁻¹ • (s*x^(r-c)))∧
 (if j=0 then 1 else s*x^(r-1))*(v.map fun p↦p.2^(2*p.1)).prod≠0 ∧
 (∀ b₀:Cochain G d,(∃ b:Cochain X (4*a+3),∀ t,Continuous t→b₀ (g∘t)=delta b t)→F b₀=0) ∧
 ∀ w:List ℕ,(∀ i∈w,0 < i)→w.sum=a+1→F (Cn w)=(w.map f).prod

def H3 : Prop :=
 ∀ k n j:ℕ,k=0∧n=0∧j=0 ∨ 0<k∧k≤n∧n+1<j →
 let c:=n+2
 let r:=if j=0 then 1 else 2*j-(n+1)
 let S:=fun i ↦ EuclideanSpace ℝ (Fin (i+1))
 let B:Set (S k × S (2*c-k)) :=if k=0 then {(0,0)} else (sphere (0:S k) 1 ×ˢ sphere (0:S (2*c-k)) 1)
 let V:=fun i ↦ EuclideanSpace ℂ (Fin (i+1))
 let L := fun i ↦ V i →L[ℂ] V i
 let R:=fun i ↦ {p:L i // ∃ v:V i,v≠0 ∧ (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v=p}
 ∃ (m:ℕ)(P:S k × S (2*c-k) → L m), ContDiff ℝ ∞ P ∧
 (∀ b∈B,P b ∘L P b=P b ∧ finrank ℂ (P b).range=r) ∧
 let Y:={z:↥B × R m // P z.1 ∘L z.2.val=z.2.val}
 let U:={x:S (2*c)//x≠0}
 (j≠0→(∃ (f:C(↥B,U))(Q:C(U,L m)),(∀ b:↥B,P b.val=Q (f b))∧
 (∀ x,Q x ∘L Q x=Q x ∧ finrank ℂ (Q x).range=r)) ∧
 (∃ z:Cochain (R m) (4*(j-1)+4),Cocycle z ∧ ¬∃ b:Cochain Y (4*(j-1)+3),∀ t:Simplex Y (4*(j-1)+4),
 Continuous t→z (fun i↦(t i).val.2)=delta b t))

def H4 : Prop :=
 ∀ a : ℕ,
 let k:=0
 let n:=0
 let j:=0
 let l:=List.replicate (a+1) 1
 let c:=n+2
 let r:=if j=0 then 1 else 2*j-(n+1)
 let S:=fun i ↦ EuclideanSpace ℝ (Fin (i+1))
 let B:Set (S k × S (2*c-k)) :=if k=0 then {(0,0)} else (sphere (0:S k) 1 ×ˢ sphere (0:S (2*c-k)) 1)
 let V:=fun i ↦ EuclideanSpace ℂ (Fin (i+1))
 let L := fun i ↦ V i →L[ℂ] V i
 let R:=fun i ↦ {p:L i // ∃ v:V i,v≠0 ∧ (inner ℂ v v)⁻¹ • (innerSL ℂ v).smulRight v=p}
 ∀ (m:ℕ)(P:S k × S (2*c-k) → L m), ContDiff ℝ ∞ P →
 (∀ b∈B,P b ∘L P b=P b ∧ finrank ℂ (P b).range=r) →
 let h:=fun i ↦ 2*l.get i
 let X:={z:↥B × R m // P z.1 ∘L z.2.val=z.2.val} × (∀ i,R (h i))
 ¬SignatureZero X a

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro man co bot sig a
  obtain ⟨C,hC,h⟩ := co a
  refine ⟨C,hC,?_⟩
  intro k n j l hl he hi
  obtain ⟨m,P,hp,hr,hb⟩ := bot k n j hi
  obtain ⟨sep,cmp,con,atl,mfd,pos,fib,p,g,hp',hg,hd,ht⟩ := man a k n j l he hi m P hp hr
  obtain ⟨A,ring,ar,aq,F,x,s,v,hv,hz,hs,hn,h0,hf⟩ :=
    h k n j l he hi m P hp.continuous hr hb g ht hd
  refine ⟨_,inferInstance,sep,cmp,con,atl,mfd,pos,fib,?_,A,ring,ar,aq,F,x,s,v,hv,hz,?_,?_,
    fun c hc ↦ h0 c (hc p hp' g hg),?_⟩
  · intro hj hl'
    subst j
    subst hl'
    obtain ⟨rfl,rfl,_⟩ := hi.resolve_right (by omega)
    exact sig a m P hp hr
  · intro hj
    simpa only [if_neg hj] using hs hj
  · split_ifs at hn ⊢ <;> assumption
  intro w hw hw'
  have e := hf w hw hw'
  by_cases hj : j=0
  · simpa only [if_pos hj] using e
  · simpa only [if_neg hj] using e

end OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1_H1_R1

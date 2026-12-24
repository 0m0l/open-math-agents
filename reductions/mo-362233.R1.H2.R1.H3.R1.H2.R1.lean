import OMAReductions.R_mo_362233_R1_H2_R1_H3_R1
namespace OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1
open OMA.S_mo_362233 Set Function PowerSeries
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ a : ℕ,
  let t := 4*a+3
  let d := t+1
  let D := E (4*d+4)
  let G := {p : D →L[ℝ] D // p ∘L p = p}
  let I := 𝓘(ℝ,E d)
  let J := 𝓘(ℝ,ℝ).prod I
  let P := fun (X : Type) [TopologicalSpace X] [ChartedSpace (E d) X] (c : Cochain G d) ↦
    ∀ j : ℝ × X → D, ContMDiff J 𝓘(ℝ,D) ∞ j → ∀ g : C(X,G),
      (∀ x, let f := mfderiv J 𝓘(ℝ,D) j (0,x)
            Injective f ∧ range (g x).1 = range f) →
      ∃ b : Cochain X t, ∀ s, Continuous s → c (g ∘ s) = delta b s
  ∃ C : List ℕ → Cochain G d, (∀ w, Cocycle (C w)) ∧
  ∀ (k n j : ℕ) (l : List ℕ), (∀ i ∈ l, 0 < i) → j+l.sum = a+1 →
  (k=0 ∧ n=0 ∧ j=0 ∨ 0<k ∧ k≤n ∧ n+1<j) →
  ∃ (Z : Type) (_:TopologicalSpace Z) (_:T2Space Z) (_:CompactSpace Z)
    (_:ConnectedSpace Z) (_:ChartedSpace (E d) Z) (_:IsManifold I ∞ Z),
    PositiveAtlas d Z ∧ (k=0 ∨ FiberedPart (d:=t) k (fun _ ↦ 0) (univ : Set Z)) ∧
    (j=0 → l=List.replicate (a+1) 1 → ¬ SignatureZero Z a) ∧
    ∃ (A : Type) (_:CommRing A) (_:Algebra ℝ A) (_:Algebra ℚ A) (F : Cochain G d →ₗ[ℝ] A)
      (x s : A) (v : List (ℕ × A)),
    let r := 2*j-(n+1)
    let c := n+2
    let f := fun i : ℕ ↦ (if j=0 then 0 else (r:ℚ) • x^(2*i) +
      ((-1:ℚ)^c * (2*i).choose c) • (s*x^(2*i-c))) +
      (v.map fun p ↦ (2*p.1+1) • p.2^(2*i)).sum
    v.map Prod.fst = l ∧ (∀ p ∈ v, p.2^(2*p.1+1) = 0) ∧
    (j≠0 → s*s=0 ∧ x^r = (c:ℚ)⁻¹ • (s*x^(r-c))) ∧
    (if j=0 then 1 else s*x^(r-1)) * (v.map fun p ↦ p.2^(2*p.1)).prod ≠ 0 ∧
    (∀ c, P Z c → F c=0) ∧
    ∀ w : List ℕ, (∀ i ∈ w, 0 < i) → w.sum=a+1 → F (C w) = (w.map f).prod

def H2 : Prop :=
  ∀ a : ℕ,
  let R := MvPolynomial ℕ ℚ
  let W := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ ↦ i+1) (a+1)
  let B := MvPolynomial.weightedHomogeneousComponent (R:=ℚ) (fun i : ℕ ↦ i+1) (a+1)
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  ∃ (N : Type) (_:Finite N) (k : N → ℕ) (b : N → Prop) (p : N → R)
    (L : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] (List ℕ →₀ ℝ)),
    (∀ i, p i ∈ W) ∧ (∃ i, b i ∧ p i = B (MvPolynomial.X 0^(a+1))) ∧
    (∀ l : R →ₗ[ℚ] ℝ, (∀ i, l (p i)=0) → ∀ x ∈ W, l x=0) ∧
    (∀ h : ℕ, 0<h → ∀ l : R →ₗ[ℚ] ℝ, (∀ i, k i=h → l (p i)=0) →
      ∀ x ∈ Ideal.span {x | ∃ n j, h ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}, l (B x)=0) ∧
    ∀ i, ∃ (n j : ℕ) (l : List ℕ), (∀ z ∈ l, 0 < z) ∧ j+l.sum = a+1 ∧
    (k i=0 ∧ n=0 ∧ j=0 ∨ 0<k i ∧ k i≤n ∧ n+1<j) ∧
    (b i → j=0 ∧ l=List.replicate (a+1) 1) ∧
    ∀ (A : Type) [CommRing A] [Algebra ℝ A] [Algebra ℚ A] (x s : A) (v : List (ℕ × A)),
    let r := 2*j-(n+1)
    let c := n+2
    let f := fun i : ℕ ↦ (if j=0 then 0 else (r:ℚ) • x^(2*i) +
      ((-1:ℚ)^c * (2*i).choose c) • (s*x^(2*i-c))) +
      (v.map fun p ↦ (2*p.1+1) • p.2^(2*i)).sum
    v.map Prod.fst = l → (∀ p ∈ v, p.2^(2*p.1+1) = 0) →
    (j≠0 → s*s=0 ∧ x^r = (c:ℚ)⁻¹ • (s*x^(r-c))) →
    (if j=0 then 1 else s*x^(r-1)) * (v.map fun p ↦ p.2^(2*p.1)).prod ≠ 0 →
    ∀ u, (∀ w ∈ (L u).support, (∀ z ∈ w, 0<z) ∧ w.sum=a+1) ∧
    (Finsupp.linearCombination ℝ (fun w : List ℕ ↦ (w.map f).prod) (L u) = 0 → u (p i) = 0)

def H3 : Prop :=
  ∀ a : ℕ,
  let t := 4*a+3
  let d := t+1
  let D := E (4*d+4)
  let G := {p : D →L[ℝ] D // p ∘L p = p}
  let I := 𝓘(ℝ,E d)
  let J := 𝓘(ℝ,ℝ).prod I
  let P := fun (X : Type) [TopologicalSpace X] [ChartedSpace (E d) X] (c : Cochain G d) ↦
    ∀ j : ℝ × X → D, ContMDiff J 𝓘(ℝ,D) ∞ j → ∀ g : C(X,G),
      (∀ x, let f := mfderiv J 𝓘(ℝ,D) j (0,x)
            Injective f ∧ range (g x).1 = range f) →
      ∃ b : Cochain X t, ∀ s, Continuous s → c (g ∘ s) = delta b s
  let R := MvPolynomial ℕ ℚ
  let W := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ ↦ i+1) (a+1)
  let B := MvPolynomial.weightedHomogeneousComponent (R:=ℚ) (fun i : ℕ ↦ i+1) (a+1)
  ∀ (N : Type) [Finite N] (k : N → ℕ) (b : N → Prop) (p : N → R),
    (∀ i, p i ∈ W) →
    let U := fun (C : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] Cochain G d) ↦
      ∀ i, ∃ (Z : Type) (_:TopologicalSpace Z) (_:T2Space Z) (_:CompactSpace Z)
        (_:ConnectedSpace Z) (_:ChartedSpace (E d) Z) (_:IsManifold I ∞ Z),
        PositiveAtlas d Z ∧ (k i=0 ∨ FiberedPart (d:=t) (k i) (fun _ ↦ 0) (univ : Set Z)) ∧
        (b i → ¬ SignatureZero Z a) ∧ (∀ l, P Z (C l) → l (p i) = 0)
    ∀ (C : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] Cochain G d), (∀ l, Cocycle (C l)) → U C →
    ∃ (D : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] Cochain G d),
      (∀ l, Cocycle (D l)) ∧
      (∀ l : R →ₗ[ℚ] ℚ, ∀ s, ∃ r : ℚ, D ((Algebra.linearMap ℚ ℝ).comp l) s = r) ∧
      (∀ l, D l = D (l.comp B)) ∧ U D

theorem main : H1 → H2 → H3 → OMA.R_mo_362233_R1_H2_R1_H3_R1.H2 := by
  intro geo alg rat a
  obtain ⟨C,hC,hZ⟩ := geo a
  obtain ⟨N,fi,k,b,p,L,hp,⟨y,by',hy⟩,hi,hI,hA⟩ := alg a
  let B := (Finsupp.linearCombination ℝ C).comp L
  have hc l : Cocycle (B l) := by
    change Cocycle (Finsupp.linearCombination ℝ C (L l))
    induction L l using Finsupp.induction_linear with
    | zero => simp [Cocycle,delta]
    | add x y hx hy =>
      rw [map_add]
      intro s h
      rw [show ∀ a b, delta (a+b) s = delta a s + delta b s by
        intro a b; simp [delta,mul_add,Finset.sum_add_distrib],hx s h,hy s h,zero_add]
    | single w q =>
      rw [Finsupp.linearCombination_single]
      intro s h
      rw [show delta (q • C w) s = q * delta (C w) s by
        simp only [delta,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
        apply Finset.sum_congr rfl
        intros; ring,hC _ s h,mul_zero]
  have H := rat a N k b p hp B hc
  refine (H ?_).elim ?_
  · intro i
    obtain ⟨n,j,l,hl,hs,hk,hb,ha⟩ := hA i
    obtain ⟨Z,tp,h2,cp,cn,ch,mf,hz,hf,hσ,A,ar,aa,aq,F,x,s,v,e,g,w,hv,he,hc'⟩ :=
      hZ _ _ _ _ hl hs hk
    refine ⟨Z,tp,h2,cp,cn,ch,mf,hz,hf,fun h ↦ hσ (hb h).1 (hb h).2,?_⟩
    intro u hu
    obtain ⟨hl',hu'⟩ := ha A x s v e g w hv u
    apply hu'
    refine Eq.trans ?_ (he _ hu)
    simp only [B,LinearMap.comp_apply,Finsupp.linearCombination_apply,Finsupp.sum,map_sum,map_smul]
    exact Finset.sum_congr rfl fun w hw ↦ congrArg ((L u w) • ·)
      (hc' w (hl' w hw).1 (hl' w hw).2).symm
  intro D h
  obtain ⟨hc',hr,hb,hd⟩ := h
  obtain ⟨Y,tp,h2,cp,cn,ch,mf,hz,hf,hσ,hY⟩ := hd y
  refine ⟨D,hc',hr,hb,?_,Y,tp,h2,cp,cn,ch,mf,hz,hσ by',?_,?_⟩
  · intro l ht
    apply hi
    intro i
    obtain ⟨Z,_,_,_,_,_,_,hZ,_,_,hh⟩ := hd i
    exact hh _ (ht Z hZ (.inl rfl))
  · intro l hl
    rw [← hy]
    exact hY _ hl
  intro r hr' l ht
  apply hI r hr'
  intro i he
  obtain ⟨Z,_,_,_,_,_,_,hZ,hf,_,hh⟩ := hd i
  rw [he] at hf
  exact hh _ (ht Z hZ hf)
end OMA.R_mo_362233_R1_H2_R1_H3_R1_H2_R1

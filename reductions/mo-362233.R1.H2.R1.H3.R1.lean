import OMAReductions.R_mo_362233_R1_H2_R1
namespace OMA.R_mo_362233_R1_H2_R1_H3_R1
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
  let R := MvPolynomial ℕ ℚ
  let W := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun i : ℕ ↦ i+1) (a+1)
  let B := MvPolynomial.weightedHomogeneousComponent (R:=ℚ) (fun i : ℕ ↦ i+1) (a+1)
  let T := fun (k : ℕ) c ↦ ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [ConnectedSpace Z] [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
    (k = 0 ∨ FiberedPart (d:=t) k (fun _ ↦ 0) (univ : Set Z)) → P Z c
  ∀ (C : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] Cochain G d),
  (∀ l, Cocycle (C l)) →
  (∀ l : R →ₗ[ℚ] ℚ, ∀ s, ∃ r : ℚ, C ((Algebra.linearMap ℚ ℝ).comp l) s = r) →
  (∀ l, C l = C (l.comp B)) →
  (∀ l, T 0 (C l) → ∀ p ∈ W, l p = 0) →
  ∃ L : Cochain G d → R →ₗ[ℚ] ℝ,
  (∀ c, Cocycle c → L c = (L c).comp B) ∧
  ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
    [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
    ∃ p ∈ W, ∀ c, Cocycle c → (P Z c ↔ P Z (C (L c))) ∧ (P Z c ↔ L c p = 0)

def H2 : Prop :=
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
  let T := fun (k : ℕ) c ↦ ∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z]
    [ConnectedSpace Z] [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
    (k = 0 ∨ FiberedPart (d:=t) k (fun _ ↦ 0) (univ : Set Z)) → P Z c
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  ∃ (C : (R →ₗ[ℚ] ℝ) →ₗ[ℝ] Cochain G d),
  (∀ l, Cocycle (C l)) ∧
  (∀ l : R →ₗ[ℚ] ℚ, ∀ s, ∃ r : ℚ, C ((Algebra.linearMap ℚ ℝ).comp l) s = r) ∧
  (∀ l, C l = C (l.comp B)) ∧
  (∀ l, T 0 (C l) → ∀ p ∈ W, l p = 0) ∧
  ∃ (Y : Type) (_:TopologicalSpace Y) (_:T2Space Y) (_:CompactSpace Y)
    (_:ConnectedSpace Y) (_:ChartedSpace (E d) Y) (_:IsManifold I ∞ Y),
    PositiveAtlas d Y ∧ ¬ SignatureZero Y a ∧
    (∀ l, P Y (C l) → l (B (MvPolynomial.X 0^(a+1))) = 0) ∧
    ∀ k : ℕ, 0 < k → ∀ l, T k (C l) →
      ∀ x ∈ Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}, l (B x) = 0

theorem main : H1 → H2 → OMA.R_mo_362233_R1_H2_R1.H3 := by
  intro h₁ h₂ a
  obtain ⟨C,hC,hQ,hB,hi,Y,t,s,cp,cn,ch,mf,hY,hσ,hy,hf⟩ := h₂ a
  obtain ⟨L,hL,hZ⟩ := h₁ a C hC hQ hB hi
  refine ⟨Y,t,s,cp,cn,ch,mf,hY,hσ,L,?_,?_,?_⟩
  · intro c hc hp
    obtain ⟨_,_,hz⟩ := hZ Y hY
    rw [hL c hc]
    exact hy _ ((hz c hc).1.mp hp)
  · intro X _ _ _ _ _ _ hx
    obtain ⟨p,hw,hz⟩ := hZ X hx
    exact ⟨p,hw,fun c hc ↦ (hz c hc).2⟩
  intro k hk c hc ht x hx
  rw [hL c hc]
  refine hf k hk (L c) ?_ x hx
  intro X _ _ _ _ _ _ hX h
  obtain ⟨_,_,hz⟩ := hZ X hX
  exact (hz c hc).1.mp (ht X hX (h.resolve_left hk.ne'))

end OMA.R_mo_362233_R1_H2_R1_H3_R1
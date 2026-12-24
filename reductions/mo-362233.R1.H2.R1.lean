import OMAReductions.R_mo_362233_R1

namespace OMA.R_mo_362233_R1_H2_R1

open OMA.S_mo_362233 Set Function PowerSeries
open scoped Manifold ContDiff

def H1 : Prop :=
  ∀ k : ℕ,
  let R := MvPolynomial ℕ ℚ
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  let A : Ideal R := Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}
  ∃ m₀ : ℕ, ∀ m, m₀ ≤ m → ∀ p : R,
    MvPolynomial.IsWeightedHomogeneous (fun i : ℕ ↦ i+1) p m →
    p - MvPolynomial.aeval (R := ℚ) (fun i : ℕ ↦ if i = 0 then (1 : ℚ) else 0) p •
      MvPolynomial.X 0 ^ m ∈ A

def H2 : Prop :=
  ∀ t k : ℕ, 0 < k →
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
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    [ChartedSpace (E d) X] [ChartedSpace (E d) Y] [IsManifold I ∞ X] [IsManifold I ∞ Y],
    PositiveAtlas d X → PositiveAtlas d Y →
    (∀ c, Cocycle c → P Y c →
      (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
        [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
        FiberedPart (d:=t) k (fun _ ↦ 0) (univ : Set Z) → P Z c) → P X c) →
    RationallyFibers X d k ∨
    ∃ (_: ChartedSpace (E d) Y) (_: IsManifold I ∞ Y), PositiveAtlas d Y ∧
    ∃ (W : Type) (_: TopologicalSpace W) (_: T2Space W) (_: CompactSpace W)
    (_: ChartedSpace (E (d+1)) W) (_: IsManifold 𝓘(ℝ,E (d+1)) ∞ W),
    PositiveAtlas (d+1) W ∧ ∃ h : W → ℝ,
    ContMDiff 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) ∞ h ∧
    (∀ y, h y = 0 → Surjective (mfderiv 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) h y)) ∧
    ∃ (r s : ℕ) (e : Fin (r+1) → ℝ × X → W) (f : Fin (s+1) → ℝ × Y → W),
    (∀ i, PositiveCollar (d:=d) h (e i)) ∧ (∀ i, PositiveCollar (d:=d) h (f i)) ∧
    let g := Sum.elim (fun z : Fin (r+1) × X ↦ e z.1 (0,z.2))
      (fun z : Fin (s+1) × Y ↦ f z.1 (0,z.2))
    Injective g ∧ ∃ U, IsOpen U ∧ (∀ y, h y = 0 → (y ∈ U ↔ y ∉ range g)) ∧ FiberedPart (d:=d) k h U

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
  let S : R⟦X⟧ := PowerSeries.mk fun j ↦ Nat.casesOn j 1 MvPolynomial.X
  let q := Nat.rec (motive := fun _ ↦ R⟦X⟧) S fun n u ↦
    S * PowerSeries.mk fun j ↦ (2*(j : R) - ↑(n+1)) * coeff j u
  ∃ (Y : Type) (_: TopologicalSpace Y) (_: T2Space Y) (_: CompactSpace Y)
    (_: ConnectedSpace Y) (_: ChartedSpace (E d) Y) (_: IsManifold I ∞ Y),
    PositiveAtlas d Y ∧ ¬ SignatureZero Y a ∧
    ∃ L : Cochain G d → R →ₗ[ℚ] ℝ,
      (∀ c, Cocycle c → P Y c → L c (MvPolynomial.X 0 ^ (a+1)) = 0) ∧
      (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
        [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
        ∃ p : R, MvPolynomial.IsWeightedHomogeneous (fun i : ℕ ↦ i+1) p (a+1) ∧
          ∀ c, Cocycle c → (P Z c ↔ L c p = 0)) ∧
      ∀ k : ℕ, 0 < k → ∀ c, Cocycle c →
        (∀ (Z : Type) [TopologicalSpace Z] [T2Space Z] [CompactSpace Z] [ConnectedSpace Z]
        [ChartedSpace (E d) Z] [IsManifold I ∞ Z], PositiveAtlas d Z →
          FiberedPart (d:=t) k (fun _ ↦ 0) (univ : Set Z) → P Z c) →
        ∀ x ∈ Ideal.span {x | ∃ n j, k ≤ n ∧ n+1 < j ∧ x = coeff j (q n)}, L c x = 0

def H4 : Prop :=
  ∀ a k : ℕ, 0 < k →
  let d := 4*(a+1)
  let I := 𝓘(ℝ,E d)
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    [ChartedSpace (E d) X] [ChartedSpace (E d) Y] [IsManifold I ∞ X] [IsManifold I ∞ Y],
    PositiveAtlas d X → PositiveAtlas d Y →
    SignatureZero X a →
  (∃ (W : Type) (_: TopologicalSpace W) (_: T2Space W) (_: CompactSpace W)
    (_: ChartedSpace (E (d+1)) W) (_: IsManifold 𝓘(ℝ,E (d+1)) ∞ W),
    PositiveAtlas (d+1) W ∧ ∃ h : W → ℝ,
    ContMDiff 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) ∞ h ∧
    (∀ y, h y = 0 → Surjective (mfderiv 𝓘(ℝ,E (d+1)) 𝓘(ℝ,ℝ) h y)) ∧
    ∃ (r s : ℕ) (e : Fin (r+1) → ℝ × X → W) (f : Fin (s+1) → ℝ × Y → W),
    (∀ i, PositiveCollar (d:=d) h (e i)) ∧ (∀ i, PositiveCollar (d:=d) h (f i)) ∧
    let g := Sum.elim (fun z : Fin (r+1) × X ↦ e z.1 (0,z.2))
      (fun z : Fin (s+1) × Y ↦ f z.1 (0,z.2))
    Injective g ∧ ∃ U, IsOpen U ∧ (∀ y, h y = 0 → (y ∈ U ↔ y ∉ range g)) ∧ FiberedPart (d:=d) k h U) → SignatureZero Y a

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_362233_R1.H2 := by
  intro alg thom nums sg k hk
  obtain ⟨m₀, h⟩ := alg k
  refine ⟨m₀, ?_⟩
  intro a ha X _ _ _ _ _ _ hX hsig
  obtain ⟨Y, topY, sepY, cmpY, connY, atlasY, mfdY, hY, hy, L, hL, cls, ex⟩ := nums a
  obtain ⟨p, hp, ev⟩ := cls X hX
  have ht := thom (4*a+3) k hk X Y hX hY
  have hz := h (a+1) ha p hp
  have hu := ht (by
    intro c hc hcy hf
    refine (ev c hc).2 ?_
    have he := ex k hk c hc hf _ hz
    rwa [map_sub, map_smul, hL c hc hcy, smul_zero, sub_zero] at he)
  rcases hu with hf | ⟨atl, mfd, pos, hb⟩
  · exact hf
  · exact (hy (sg a k hk X Y hX pos hsig hb)).elim

end OMA.R_mo_362233_R1_H2_R1

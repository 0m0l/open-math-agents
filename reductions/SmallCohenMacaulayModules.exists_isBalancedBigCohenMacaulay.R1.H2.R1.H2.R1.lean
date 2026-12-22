import OMAReductions.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1
import Mathlib

-- Mixed-characteristic balanced big Cohen-Macaulay modules (Andre 2018): 4-stage reduction
-- Reference: google-deepmind/formal-papers (PaperLib.RingTheory.BigCohenMacaulay.MixedBcm)
-- Credit: @Oceanswave

/-!
# Mixed-Characteristic Balanced Big Cohen-Macaulay Modules (Andre 2018): 4-Stage Reduction

We decompose `OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1.H2`
into four independent stages using purely Mathlib types:

1. `H1`: Residue field perfection and mixed-characteristic Witt Cohen normalization:
   passage from `(B, m_B)` to a complete Noetherian local domain `R_1` with perfect residue
   field `k` of characteristic `p`, preserving maximal ideal and Krull dimension, together with
   a module-finite injective homomorphism `MvPowerSeries (Fin m) (WittVector p k) ->+* R_1`
   mapping `(p, X_0, ..., X_{m-1})` to a system of parameters of `R_1`.
2. `H2`: Andre's perfectoid conductor denominator clearing over `A = W(k)[[X_0, ..., X_{m-1}]]`:
   existence of a nonzero `g : A` and a `p`-completely faithfully flat `A`-algebra `B_0` on
   which `(p, X_0, ..., X_{m-1})` is weakly regular and `p * g` is regular, admitting for every
   `r >= 1` a `p^r`-th root `pi_r` of `u_pg * (p * g)` that clears all denominators of a ring
   homomorphism `R_1 ->+* Localization.Away (p * g)` extending `A -> B_0`.
3. `H3`: Hochster's modification-algebra non-collapse in mixed characteristic from `H2`'s
   conductor clearing data, yielding a `R_1`-algebra `C` on which `(p, x_0, ..., x_{m-1})` is
   regular.
4. `H4`: The Bartijn-Strooker theorem, producing a balanced big Cohen-Macaulay `R_1`-module
   from any `R_1`-algebra `C` on which a system of parameters `x` is regular.
-/

namespace OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1

open IsLocalRing Module

private lemma balancedBigCM_of_localHom
    (A B : Type) [CommRing A] [IsLocalRing A] [CommRing B] [IsLocalRing B]
    (φ : A →+* B) [IsLocalHom φ]
    (hdim : ringKrullDim B = ringKrullDim A)
    (hmax : (maximalIdeal A).map φ = maximalIdeal B)
    (W : Type) [AddCommGroup W] [Module B W]
    (hW : IsBalancedBigCohenMacaulay B W) :
    ∃ (W' : Type) (_ : AddCommGroup W') (_ : Module A W'), IsBalancedBigCohenMacaulay A W' := by
  let _ : Module A W := Module.compHom W φ
  have hsmul_eq : ∀ (a : A) (w : W), a • w = φ a • w := fun _ _ => rfl
  have hmap_max : ∀ a ∈ maximalIdeal A, φ a ∈ maximalIdeal B := by
    intro a ha
    rw [← hmax]
    exact Ideal.mem_map_of_mem φ ha
  have hsmul_top : maximalIdeal A • (⊤ : Submodule A W) ≠ ⊤ := by
    intro htop
    apply hW.smul_top_ne_top
    rw [eq_top_iff]
    intro w _
    have hw : w ∈ maximalIdeal A • (⊤ : Submodule A W) := by rw [htop]; trivial
    refine Submodule.smul_induction_on hw ?_ ?_
    · intro a ha x _
      exact Submodule.smul_mem_smul (hmap_max a ha) trivial
    · intro x y hx hy
      exact Submodule.add_mem _ hx hy
  have hreg : ∀ rs : List A, IsSystemOfParameters A rs → RingTheory.Sequence.IsRegular W rs := by
    intro rs hrs
    have hrs' : IsSystemOfParameters B (rs.map φ) := by
      refine ⟨?_, ?_⟩
      · simp [hrs.length_eq, hdim]
      · apply le_antisymm
        · have hle : Ideal.ofList (rs.map φ) ≤ maximalIdeal B := by
            rw [← Ideal.map_ofList, Ideal.map_le_iff_le_comap]
            intro a ha
            exact hmap_max a (hrs.radical_eq ▸ Ideal.le_radical ha)
          exact (Ideal.radical_mono hle).trans
            (IsLocalRing.maximalIdeal.isMaximal B).isPrime.radical.le
        · rw [← hmax, Ideal.map_le_iff_le_comap]
          intro a ha
          rw [← hrs.radical_eq, Ideal.mem_radical_iff] at ha
          obtain ⟨n, hn⟩ := ha
          rw [Ideal.mem_comap, Ideal.mem_radical_iff, ← Ideal.map_ofList]
          refine ⟨n, ?_⟩
          rw [← map_pow]
          exact Ideal.mem_map_of_mem φ hn
    have hreg' : RingTheory.Sequence.IsRegular W (rs.map φ) := hW.isRegular (rs.map φ) hrs'
    exact ((AddEquiv.refl W).isRegular_congr
      (List.forall₂_map_right_iff.mpr (List.forall₂_same.mpr fun a _ w => hsmul_eq a w))).mpr hreg'
  exact ⟨W, inferInstance, inferInstance, ⟨hsmul_top, hreg⟩⟩

/-- Residue field perfection and Witt Cohen normalization in mixed characteristic. -/
def H1 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B] [IsDomain B]
    [IsAdicComplete (maximalIdeal B) B] (p m : ℕ) [Fact p.Prime],
    1 ≤ m → CharZero B → CharP (ResidueField B) p →
    ringKrullDim B = ((m + 1 : ℕ) : WithBot ℕ∞) →
    ∃ (R₁ : Type) (_ : CommRing R₁) (_ : IsNoetherianRing R₁) (_ : IsLocalRing R₁)
      (_ : IsDomain R₁) (_ : IsAdicComplete (maximalIdeal R₁) R₁)
      (ψ : B →+* R₁) (_ : IsLocalHom ψ)
      (k : Type) (_ : Field k) (_ : CharP k p) (_ : PerfectRing k p)
      (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁),
      (maximalIdeal B).map ψ = maximalIdeal R₁ ∧
      ringKrullDim R₁ = ringKrullDim B ∧
      IsSystemOfParameters R₁ ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))) ∧
      Function.Injective φ ∧ RingHom.Finite φ

/-- Andre's perfectoid conductor denominator clearing over `W(k)[[X_0, ..., X_{m-1}]]`. -/
def H2 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁] [IsNoetherianRing R₁] [IsLocalRing R₁] [IsDomain R₁]
    [IsAdicComplete (maximalIdeal R₁) R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁),
    1 ≤ m → Function.Injective φ → RingHom.Finite φ →
    let A := MvPowerSeries (Fin m) (WittVector p k)
    ∃ (g : A) (B₀ : Type) (_ : CommRing B₀) (_ : Algebra A B₀),
      g ≠ 0 ∧
      (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
        (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀))) ∧
      RingTheory.Sequence.IsWeaklyRegular B₀
        (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B₀)) ∧
      IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) ∧
      ∀ r : ℕ, 1 ≤ r →
        let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
        ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
          π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
          (∀ a : A, ψ₀ (φ a) = algebraMap B₀ L₀ (algebraMap A B₀ a)) ∧
          (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)

/-- Mixed-characteristic modification non-collapse from conductor denominator clearing. -/
def H3 : Prop :=
  ∀ (p m : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [PerfectRing k p]
    (R₁ : Type) [CommRing R₁] [IsDomain R₁]
    (φ : MvPowerSeries (Fin m) (WittVector p k) →+* R₁)
    (g : MvPowerSeries (Fin m) (WittVector p k))
    (B₀ : Type) [CommRing B₀] [Algebra (MvPowerSeries (Fin m) (WittVector p k)) B₀],
    let A := MvPowerSeries (Fin m) (WittVector p k)
    g ≠ 0 →
    (∀ N : ℕ, Module.FaithfullyFlat (A ⧸ Ideal.span {(p : A) ^ N})
      (B₀ ⧸ (Ideal.span {(p : A) ^ N}).map (algebraMap A B₀))) →
    RingTheory.Sequence.IsWeaklyRegular B₀
      (((p : A) :: List.ofFn (MvPowerSeries.X : Fin m → A)).map (algebraMap A B₀)) →
    IsSMulRegular B₀ (algebraMap A B₀ ((p : A) * g)) →
    (∀ r : ℕ, 1 ≤ r →
      let L₀ := Localization.Away (algebraMap A B₀ ((p : A) * g))
      ∃ (π_r : B₀) (u_pg : B₀ˣ) (ψ₀ : R₁ →+* L₀),
        π_r ^ (p ^ r) = (u_pg : B₀) * algebraMap A B₀ ((p : A) * g) ∧
        (∀ a : A, ψ₀ (φ a) = algebraMap B₀ L₀ (algebraMap A B₀ a)) ∧
        (∀ y : R₁, ∃ b : B₀, algebraMap B₀ L₀ b = algebraMap B₀ L₀ π_r * ψ₀ y)) →
    ∃ (C : Type) (_ : CommRing C) (_ : Algebra R₁ C),
      RingTheory.Sequence.IsRegular C
        ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i)))

/-- Bartijn-Strooker theorem: if a system of parameters `x` of a Noetherian local ring `R`
is a regular sequence on an `R`-algebra `C`, then `R` admits a balanced big Cohen-Macaulay
module `W`. -/
def H4 : Prop :=
  ∀ (B : Type) [CommRing B] [IsNoetherianRing B] [IsLocalRing B]
    (C : Type) [CommRing C] [Algebra B C] (x : List B),
    IsSystemOfParameters B x →
    RingTheory.Sequence.IsRegular C x →
    ∃ (W : Type) (_ : AddCommGroup W) (_ : Module B W),
      IsBalancedBigCohenMacaulay B W

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 V B _ _ _ _ _ _ _ _ _ p m f hp hm _ _ hczB hcharResB hdimB _ _ _
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨R₁, _, _, _, _, _, ψ, _, k, _, _, _, φ, hmax, hdim, hsop, hφinj, hφfin⟩ :=
    h1 B p m hm hczB hcharResB hdimB
  obtain ⟨g, B₀, _, _, hg0, hff, hweak, hpg_reg, hclear⟩ :=
    h2 p m k R₁ φ hm hφinj hφfin
  obtain ⟨C, _, _, hreg⟩ :=
    h3 p m k R₁ φ g B₀ hg0 hff hweak hpg_reg hclear
  obtain ⟨W, _, _, hW⟩ :=
    h4 R₁ C ((p : R₁) :: List.ofFn (fun i : Fin m ↦ φ (MvPowerSeries.X i))) hsop hreg
  exact balancedBigCM_of_localHom B R₁ ψ hdim hmax W hW

end OMA.R_SmallCohenMacaulayModules_exists_isBalancedBigCohenMacaulay_R1_H2_R1_H2_R1

import OMAStatements.S_mo_496296

-- Credit: @bigdegenenergy

namespace OMA.R_mo_496296_R1

open MvPolynomial
open OMA.S_mo_496296 (adDeriv invariantsDeg decomposable IsFundamentalDegree)

/-- Classification of the fundamental degrees in the abelian case. -/
def H1 : Prop :=
  ∀ (L : Type) [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L],
    (∀ x y : L, ⁅x, y⁆ = 0) →
    ∀ d : ℕ, IsFundamentalDegree L d ↔ d = 1 ∧ Nontrivial L

/-- The remaining case: the ambient bracket is not identically zero. -/
def H2 : Prop :=
  ∀ (G : Type) [LieRing G] [LieAlgebra ℂ G] [FiniteDimensional ℂ G]
    [LieAlgebra.HasCentralRadical ℂ G] (K : LieSubalgebra ℂ G),
    (¬ ∀ x y : G, ⁅x, y⁆ = 0) →
    LieAlgebra.HasCentralRadical ℂ K →
    (∀ z ∈ LieAlgebra.center ℂ K, (LieAlgebra.ad ℂ G (z : G)).IsSemisimple) →
    ∀ d : ℕ, IsFundamentalDegree K d → ∃ e : ℕ, IsFundamentalDegree G e ∧ d ∣ e

lemma invariants_of_abelian (L : Type) [LieRing L] [LieAlgebra ℂ L]
    (h : ∀ x y : L, ⁅x, y⁆ = 0) (d : ℕ) :
    invariantsDeg L d = homogeneousSubmodule (Module.Free.ChooseBasisIndex ℂ L) ℂ d := by
  have hz (x y : L) : adDeriv L x y = 0 := by
    simp [adDeriv, h]
  simp [invariantsDeg, hz]

lemma decomposable_one (L : Type) [LieRing L] [LieAlgebra ℂ L] :
    decomposable L 1 = ⊥ := by
  apply le_antisymm _ bot_le
  unfold decomposable
  refine iSup_le fun a => iSup_le fun b => iSup_le fun hab => ?_
  omega

/-- In the abelian case, coordinate functions are invariant, and every
homogeneous polynomial of degree at least two is decomposable. -/
theorem abelian_case : H1 := by
  classical
  intro L _ _ _ h d
  let b := Module.Free.chooseBasis ℂ L
  constructor
  · intro hd
    obtain ⟨hdpos, hdind⟩ := hd
    have hd1 : d = 1 := by
      by_contra hne
      have hs : 1 + (d - 1) = d := by omega
      have hp : 0 < d - 1 := by omega
      apply hdind
      unfold decomposable
      refine le_trans ?_ (le_iSup_of_le 1 (le_iSup_of_le (d - 1)
        (le_iSup_of_le ⟨by omega, hp, hs⟩ le_rfl)))
      rw [invariants_of_abelian L h d, invariants_of_abelian L h 1,
        invariants_of_abelian L h (d - 1),
        ← homogeneousSubmodule_one_pow (σ := Module.Free.ChooseBasisIndex ℂ L) (R := ℂ) d,
        ← homogeneousSubmodule_one_pow (σ := Module.Free.ChooseBasisIndex ℂ L) (R := ℂ) (d - 1),
        ← pow_succ', show d - 1 + 1 = d by omega]
    subst d
    refine ⟨rfl, ?_⟩
    by_contra hn
    haveI : Subsingleton L := not_nontrivial_iff_subsingleton.mp hn
    haveI : IsEmpty (Module.Free.ChooseBasisIndex ℂ L) :=
      ⟨fun i => b.linearIndependent.ne_zero i (Subsingleton.elim _ _)⟩
    apply hdind
    rw [invariants_of_abelian L h, decomposable_one]
    intro p hp
    change p.IsHomogeneous 1 at hp
    rw [Submodule.mem_bot]
    by_contra hpne
    obtain ⟨s, hs⟩ := Finset.nonempty_iff_ne_empty.mpr (fun he => hpne (support_eq_empty.mp he))
    have h₀ := (isHomogeneous_of_isEmpty (σ := Module.Free.ChooseBasisIndex ℂ L)
      (R := ℂ) p).degree_eq_sum_deg_support hs
    have h₁ := hp.degree_eq_sum_deg_support hs
    omega
  · rintro ⟨rfl, hn⟩
    obtain ⟨x, hx⟩ := exists_ne (0 : L)
    have hi : Nonempty (Module.Free.ChooseBasisIndex ℂ L) := by
      by_contra hnone
      haveI := not_nonempty_iff.mp hnone
      apply hx
      apply b.repr.injective
      ext i
      exact isEmptyElim i
    obtain ⟨i⟩ := hi
    refine ⟨by omega, ?_⟩
    rw [invariants_of_abelian L h, decomposable_one]
    intro hle
    apply X_ne_zero (R := ℂ) i
    simpa only [Submodule.mem_bot] using hle (isHomogeneous_X ℂ i)

-- A subalgebra of an abelian algebra is abelian. If it has a fundamental
-- degree then it is nonzero, so the ambient algebra is nonzero as well.
theorem main : H1 → H2 → type_of% @OMA.S_mo_496296.main := by
  classical
  intro h1 h2 G _ _ _ _ K hk hs d hd
  by_cases hG : ∀ x y : G, ⁅x, y⁆ = 0
  · have hK (x y : K) : ⁅x, y⁆ = 0 := by
      apply Subtype.ext
      exact hG (x : G) (y : G)
    obtain ⟨rfl, hn⟩ := (h1 K hK d).mp hd
    have hnG : Nontrivial G :=
      Function.Injective.nontrivial (f := fun x : K => (x : G)) Subtype.val_injective
    exact ⟨1, (h1 G hG 1).mpr ⟨rfl, hnG⟩, dvd_rfl⟩
  · exact h2 G K hG hk hs d hd

end OMA.R_mo_496296_R1

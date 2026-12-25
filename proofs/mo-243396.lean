import OMAStatements.S_mo_243396
import Mathlib.Algebra.Algebra.ZMod
import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.DirectSum.Ring
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughProjectives
import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors
import Mathlib.Algebra.Ring.ULift
import Mathlib.CategoryTheory.Limits.Preserves.Basic
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Artinian.Ring
import Mathlib.RingTheory.Bialgebra.Hom
import Mathlib.RingTheory.Coalgebra.Convolution
import Mathlib.RingTheory.Finiteness.Basic
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.HopfAlgebra.Convolution
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.LocalRing.ResidueField.Defs
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Nilpotent.Lemmas
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.Tactic.FinCases

/-
Disproof of MathOverflow 243396 ("'Noether normalization' for finite group schemes",
posed by Drew Heard on 2016-06-30, https://mathoverflow.net/questions/243396).

Over the algebraically closed field `k = ULift.{u} (AlgebraicClosure (ZMod 3))` of prime
characteristic `p = 3`, we show that the constant finite group scheme `G` of the cyclic group
`Z/3Z` admits no morphism `φ : G → H` of finite group schemes over `k` for which `H^*(H, k)` is
a commutative regular ring and `H^*(G, k)` is finitely generated as an `H^*(H, k)`-module via
`φ^* : H^*(H, k) → H^*(G, k)`:
1. Every commutative regular ring is locally a regular local ring, hence locally an integral
   domain, and therefore reduced (`x * x = 0 → x = 0`).
2. Since `k` is algebraically closed and `H.coord` is finite-dimensional over `k`, the group
   `Γ = Hom_{k-alg}(H.coord, k)` of `k`-points is finite and primitive Artinian idempotents give
   a split Hopf-algebra retraction between `H` and its constant finite group scheme `H₀` of `Γ`,
   through which every morphism `G → H` from a constant finite group scheme factors; hence
   `H^*(H₀, k)` embeds into `H^*(H, k)` and is reduced.
3. Identifying `H^*(H₀, k)` multiplicatively with `Ext^*_{k[Γ]}(k, k)` and constructing an
   explicit `Γ`-equivariant chain homotopy between the Alexander-Whitney diagonal `Δ` and its
   Koszul-signed transpose `τ ∘ Δ` on the homogeneous bar resolution, every odd-degree class in
   `Ext^{2r+1}_{k[Γ]}(k, k)` squares to zero (as `2 ≠ 0` in `k`) and hence vanishes.
4. By transfer annihilation `|Γ| · H^n(Γ, Z) = 0`, finiteness of `H^n(Γ, Z)`, a universal
   coefficient / Bockstein pigeonhole induction from odd-degree vanishing in `H^*(Γ, F_3)`, and
   rank-nullity invariance of bar exactness under `F_3 ↪ k`, all positive-degree cohomology
   `Ext^{n+1}_{k[Γ]}(k, k)` vanishes; thus `φ^*(H^*(H, k))` is concentrated in degree `0`.
5. Any finite generating set of `H^*(G, k)` over a degree-`0` subring forces `H^{D+1}(G, k) = 0`
   above its maximum degree `D`, contradicting the 2-periodic free resolution of `k` over
   `k[Z/3Z]` in characteristic `3` which yields `Ext^{m+1}_{k[Z/3Z]}(k, k) ≠ 0` for all `m`.
-/

namespace MO243396Sec12

open CategoryTheory CategoryTheory.Abelian Coalgebra WithConv IsLocalRing
open scoped DirectSum TensorProduct

universe u

/-! ### Section 1: Every regular ring is reduced (regular local rings are integral domains) -/

section RegularReduced

/-- Every regular local ring is an integral domain (proved by strong induction on the Krull
dimension via prime avoidance, cotangent-space dimension, Krull's height theorem, and Nakayama's
lemma). -/
lemma isRegularLocalRing_isDomain_aux :
    ∀ (d : ℕ) (A : Type u) [CommRing A] [IsRegularLocalRing A],
      ringKrullDim A = (d : WithBot (WithTop ℕ)) → IsDomain A := by
  intro d
  induction d with
  | zero =>
    intro A _ hreg hdim
    have hspan : (maximalIdeal A).spanFinrank = 0 := by
      have h := hreg.spanFinrank_maximalIdeal
      rw [hdim] at h
      exact Nat.cast_injective (WithBot.coe_injective h)
    have hbot : maximalIdeal A = ⊥ := by
      have h0 : (maximalIdeal A).spanRank = 0 := by
        rw [Submodule.fg_iff_spanRank_eq_spanFinrank.mpr (IsNoetherian.noetherian _), hspan]; rfl
      exact Submodule.spanRank_eq_zero_iff_eq_bot.mp h0
    let _ : Field A := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr hbot).toField
    infer_instance
  | succ d ih =>
    intro A _ hreg hdim
    let m : Ideal A := maximalIdeal A
    have hspan : m.spanFinrank = d + 1 := by
      have h := hreg.spanFinrank_maximalIdeal
      rw [hdim] at h
      exact Nat.cast_injective (WithBot.coe_injective h)
    have hfin_min : (minimalPrimes A).Finite := minimalPrimes.finite_of_isNoetherianRing A
    let S : Set (Ideal A) := insert (m ^ 2) (minimalPrimes A)
    have hSfin : S.Finite := hfin_min.insert (m ^ 2)
    have hnot_sub : ¬ ((m : Set A) ⊆ ⋃ J ∈ S, (J : Set A)) := by
      intro hsub
      have hprime : ∀ J ∈ S, J ≠ m ^ 2 → J ≠ m ^ 2 → J.IsPrime := by
        intro J hJ hne _
        rcases Set.mem_insert_iff.mp hJ with rfl | hmin
        · exact (hne rfl).elim
        · exact hmin.1.1
      obtain ⟨J, hJS, hmJ⟩ :=
        (Ideal.subset_union_prime_finite hSfin (f := id) (m ^ 2) (m ^ 2) hprime).mp hsub
      rcases Set.mem_insert_iff.mp hJS with rfl | hmin
      · have hsmul : m ≤ m • m := by simpa only [id_eq, sq, Ideal.smul_eq_mul] using hmJ
        have hmbot : m = ⊥ :=
          Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m m (IsNoetherian.noetherian m) hsmul
            (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
        rw [hmbot, Submodule.spanFinrank_bot] at hspan
        omega
      · have hJm : J = m := le_antisymm (IsLocalRing.le_maximalIdeal hmin.1.1.ne_top) hmJ
        have hsub_ps : Subsingleton (PrimeSpectrum A) := ⟨fun P Q => by
          have hPm : ∀ R' : PrimeSpectrum A, R'.asIdeal = m := fun R' => by
            obtain ⟨q, hqmin, hqP⟩ := Ideal.exists_minimalPrimes_le (J := R'.asIdeal) bot_le
            have hle : R'.asIdeal ≤ m := IsLocalRing.le_maximalIdeal R'.isPrime.ne_top
            have hqle : q ≤ J := hJm ▸ hqP.trans hle
            have hqJ : q = J := le_antisymm hqle (hmin.2 hqmin.1 hqle)
            rw [hqJ, hJm] at hqP
            exact le_antisymm hle hqP
          exact PrimeSpectrum.ext ((hPm P).trans (hPm Q).symm)⟩
        have hdim0 : ringKrullDim A = 0 := by
          change Order.krullDim (PrimeSpectrum A) = 0
          exact Order.krullDim_eq_zero_of_unique
        rw [hdim0] at hdim
        have h0eq : (0 : ℕ) = d + 1 := Nat.cast_injective (WithBot.coe_injective hdim)
        omega
    obtain ⟨x, hxm, hxnot⟩ := Set.not_subset.mp hnot_sub
    have hxm2 : x ∉ m ^ 2 := fun h => hxnot (Set.mem_biUnion (Set.mem_insert _ _) h)
    have hxmin : ∀ p ∈ minimalPrimes A, x ∉ p := fun p hp h =>
      hxnot (Set.mem_biUnion (Set.mem_insert_of_mem _ hp) h)
    -- Extend [x] ≠ 0 to a basis of CotangentSpace A = m / m^2 of size d + 1
    have hcot_dim : Module.finrank (ResidueField A) (CotangentSpace A) = d + 1 := by
      rw [← IsLocalRing.spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hspan]
    let v₀ : CotangentSpace A := Ideal.toCotangent m ⟨x, hxm⟩
    have hv₀ : v₀ ≠ 0 := fun h0 =>
      hxm2 ((Ideal.toCotangent_eq_zero m ⟨x, hxm⟩).mp h0)
    classical
    have hliv₀ : LinearIndepOn (ResidueField A) id ({v₀} : Set (CotangentSpace A)) := by
      rw [linearIndepOn_iff]
      intro l hl hsum
      ext u
      by_cases hu : u = v₀
      · subst hu
        have hsupp : l.support ⊆ ({v₀} : Finset (CotangentSpace A)) :=
          fun z hz => Finset.mem_singleton.mpr (hl hz)
        have h1 : l v₀ • v₀ = 0 := by
          rw [Finsupp.linearCombination_apply, Finsupp.sum] at hsum
          have hs := Finset.sum_subset hsupp (f := fun z => l z • z)
            (fun _ _ h => by rw [Finsupp.notMem_support_iff.mp h, zero_smul])
          rw [Finset.sum_singleton] at hs
          exact hs.symm.trans hsum
        exact (smul_eq_zero.mp h1).resolve_right hv₀
      · exact Finsupp.notMem_support_iff.mp (fun h => hu (hl h))
    let B := Module.Basis.extend (s := ({v₀} : Set (CotangentSpace A))) hliv₀
    have hv₀B : v₀ ∈ ({v₀} : Set (CotangentSpace A)) := Set.mem_singleton v₀
    let Idx := LinearIndepOn.extend hliv₀ (Set.subset_univ ({v₀} : Set (CotangentSpace A)))
    have : Finite Idx := Module.Finite.finite_basis B
    let _ : Fintype Idx := Fintype.ofFinite Idx
    have hcardIdx : Fintype.card Idx = d + 1 := by
      rw [← Module.finrank_eq_card_basis B, hcot_dim]
    have hv₀Idx : v₀ ∈ Idx :=
      LinearIndepOn.subset_extend hliv₀ (Set.subset_univ _) hv₀B
    let i₀ : Idx := ⟨v₀, hv₀Idx⟩
    let liftElem : Idx → m := fun i =>
      if i = i₀ then ⟨x, hxm⟩
      else Classical.choose (Ideal.toCotangent_surjective m i.1)
    have hlift : ∀ i : Idx, Ideal.toCotangent m (liftElem i) = i.1 := by
      intro i; dsimp only [liftElem]; split_ifs with h
      · subst h; rfl
      · exact Classical.choose_spec (Ideal.toCotangent_surjective m i.1)
    have hgen_m : Ideal.span (Set.range (fun i : Idx => (liftElem i : A))) = m := by
      let N : Ideal A := Ideal.span (Set.range (fun i : Idx => (liftElem i : A)))
      have hNm : N ≤ m := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact (liftElem i).2)
      refine le_antisymm hNm ?_
      have hle : m ≤ N ⊔ m • m := by
        intro a ha
        let w : CotangentSpace A := Ideal.toCotangent m ⟨a, ha⟩
        have hw : w ∈ Submodule.span (ResidueField A) (Set.range B) := B.mem_span w
        let subK : Submodule (ResidueField A) (CotangentSpace A) :=
          { carrier := { u | ∃ z : m, (z : A) ∈ N ∧ Ideal.toCotangent m z = u }
            zero_mem' := ⟨0, N.zero_mem, map_zero _⟩
            add_mem' := fun {u₁ u₂} h₁ h₂ => by
              rcases h₁ with ⟨z₁, hz₁, e₁⟩; rcases h₂ with ⟨z₂, hz₂, e₂⟩
              exact ⟨z₁ + z₂, N.add_mem hz₁ hz₂, by rw [map_add, e₁, e₂]⟩
            smul_mem' := fun c {u} hu => by
              rcases hu with ⟨z, hz, ez⟩
              obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective c
              exact ⟨r • z, N.smul_mem r hz, by rw [← ez]; rfl⟩ }
        have hsubK : Submodule.span (ResidueField A) (Set.range B) ≤ subK := by
          rw [Submodule.span_le]
          rintro _ ⟨i, rfl⟩
          exact ⟨liftElem i, Ideal.subset_span ⟨i, rfl⟩,
            by rw [hlift i, Module.Basis.coe_extend]⟩
        rcases hsubK hw with ⟨⟨b, hbm⟩, hbN, hbw⟩
        have hdiff : Ideal.toCotangent m (⟨a, ha⟩ - ⟨b, hbm⟩) = 0 := by
          rw [map_sub, hbw, sub_self]
        have hab2 : a - b ∈ m ^ 2 := (Ideal.toCotangent_eq_zero m _).mp hdiff
        have hab_smul : a - b ∈ m • m := by simpa only [sq, Ideal.smul_eq_mul] using hab2
        have : a = b + (a - b) := by ring
        rw [this]
        exact Submodule.add_mem_sup hbN hab_smul
      exact Submodule.le_of_le_smul_of_le_jacobson_bot (IsNoetherian.noetherian m)
        (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm) hle
    -- Pass to the quotient Q = A ⧸ Ideal.span {x}
    let I : Ideal A := Ideal.span ({x} : Set A)
    have hIm : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxm)
    have hI_ne_top : I ≠ ⊤ := fun h => (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp (h ▸ hIm))
    let Q := A ⧸ I
    have : Nontrivial Q := Ideal.Quotient.nontrivial_iff.mpr hI_ne_top
    let mk : A →+* Q := Ideal.Quotient.mk I
    have hmk_surj : Function.Surjective mk := Ideal.Quotient.mk_surjective
    have : IsLocalRing Q := IsLocalRing.of_surjective' mk hmk_surj
    have hmQ : maximalIdeal Q = m.map mk := by
      symm
      apply eq_maximalIdeal
      exact Ideal.Quotient.maximal_of_isField _ (by
        have e : (Q ⧸ m.map mk) ≃+* (A ⧸ m) :=
          (DoubleQuot.quotQuotEquivQuotSup I m).trans
            (Ideal.quotEquivOfEq (sup_eq_right.mpr hIm))
        let _ : Field (A ⧸ m) := Ideal.Quotient.field m
        exact e.toMulEquiv.isField (Field.toIsField (A ⧸ m)))
    -- Maximal ideal of Q is generated by the d images of {liftElem i | i ≠ i₀}
    let rest : Finset Idx := Finset.univ.erase i₀
    have hcard_rest : rest.card = d := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcardIdx]
      omega
    have hmQ_span : maximalIdeal Q =
        Ideal.span ((rest : Set Idx).image (fun i => mk (liftElem i : A))) := by
      rw [hmQ]; conv_lhs => rw [← hgen_m]
      rw [Ideal.map_span]
      apply le_antisymm
      · rw [Ideal.span_le]
        rintro _ ⟨a, ⟨i, rfl⟩, rfl⟩
        by_cases hi : i = i₀
        · subst hi
          have hx0 : mk (liftElem i₀ : A) = 0 := by
            simp only [liftElem, ↓reduceIte]
            exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton x))
          rw [hx0]; exact Submodule.zero_mem _
        · apply Ideal.subset_span
          exact ⟨i, Finset.mem_coe.mpr (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ i⟩), rfl⟩
      · apply Ideal.span_mono
        rintro _ ⟨i, _, rfl⟩
        exact ⟨(liftElem i : A), ⟨i, rfl⟩, rfl⟩
    have hspanQ : (maximalIdeal Q).spanFinrank ≤ d := by
      rw [hmQ_span]
      have hfin_img : ((rest : Set Idx).image (fun i => mk (liftElem i : A))).Finite :=
        rest.finite_toSet.image _
      calc (Ideal.span ((rest : Set Idx).image (fun i => mk (liftElem i : A)))).spanFinrank
          ≤ ((rest : Set Idx).image (fun i => mk (liftElem i : A))).ncard :=
            Submodule.spanFinrank_span_le_ncard_of_finite hfin_img
        _ ≤ (rest : Set Idx).ncard := Set.ncard_image_le rest.finite_toSet
        _ = rest.card := Set.ncard_coe_finset rest
        _ = d := hcard_rest
    -- Lower bound d ≤ ringKrullDim Q via Ideal.height_le_height_add_spanFinrank_of_le
    have hIspan : I.spanFinrank ≤ 1 := by
      simpa only [Set.ncard_singleton] using
        Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton x)
    have hht : m.height ≤ (maximalIdeal Q).height + 1 := by
      rw [hmQ]
      calc m.height ≤ (m.map mk).height + I.spanFinrank :=
            Ideal.height_le_height_add_spanFinrank_of_le hIm
        _ ≤ (m.map mk).height + 1 := add_le_add_right (Nat.cast_le.mpr hIspan) _
    have hm_ht : m.height = (d + 1 : ℕ∞) := by
      have h1 := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
      change (m.height : WithBot ℕ∞) = ringKrullDim A at h1
      rw [hdim] at h1
      exact WithBot.coe_injective h1
    have hd_le_htQ : (d : ℕ∞) ≤ (maximalIdeal Q).height := by
      rw [hm_ht] at hht
      cases hq : (maximalIdeal Q).height with
      | top => exact le_top
      | coe k =>
        rw [hq] at hht
        exact_mod_cast (show d ≤ k by
          have : d + 1 ≤ k + 1 := by exact_mod_cast hht
          omega)
    have hd_le_dimQ : (d : WithBot (WithTop ℕ)) ≤ ringKrullDim Q := by
      rw [← IsLocalRing.maximalIdeal_height_eq_ringKrullDim]
      exact WithBot.coe_le_coe.mpr hd_le_htQ
    have hdimQ_le_d : ringKrullDim Q ≤ (d : WithBot (WithTop ℕ)) :=
      (ringKrullDim_le_spanFinrank_maximalIdeal Q).trans
        (WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspanQ))
    have hdimQ : ringKrullDim Q = (d : WithBot (WithTop ℕ)) :=
      le_antisymm hdimQ_le_d hd_le_dimQ
    have : IsRegularLocalRing Q := IsRegularLocalRing.of_spanFinrank_maximalIdeal_le Q
      (by rw [hdimQ]; exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hspanQ))
    have : IsDomain Q := ih Q hdimQ
    have hIprime : I.IsPrime := (Ideal.Quotient.isDomain_iff_prime I).mp inferInstance
    obtain ⟨p, hpmin, hpI⟩ := Ideal.exists_minimalPrimes_le (J := I) bot_le
    have hxp : x ∉ p := hxmin p hpmin
    have hpsmul : p ≤ m • p := by
      intro a hap
      have haI : a ∈ I := hpI hap
      rw [Ideal.mem_span_singleton] at haI
      obtain ⟨b, rfl⟩ := haI
      have hbp : b ∈ p := (hpmin.1.1.mem_or_mem hap).resolve_left hxp
      rw [Ideal.smul_eq_mul]
      exact Ideal.mul_mem_mul hxm hbp
    have hpbot : p = ⊥ :=
      Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m p (IsNoetherian.noetherian p) hpsmul
        (le_of_eq (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).symm)
    have hbot_prime : (⊥ : Ideal A).IsPrime := hpbot ▸ hpmin.1.1
    have : IsDomain (A ⧸ (⊥ : Ideal A)) :=
      (Ideal.Quotient.isDomain_iff_prime (⊥ : Ideal A)).mpr hbot_prime
    exact (RingEquiv.quotientBot A).symm.toMulEquiv.isDomain (A ⧸ (⊥ : Ideal A))

lemma isRegularLocalRing_isDomain (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    IsDomain A := by
  have hspan := (inferInstance : IsRegularLocalRing A).spanFinrank_maximalIdeal
  exact isRegularLocalRing_isDomain_aux (maximalIdeal A).spanFinrank A hspan.symm

/-- Every regular commutative ring is reduced. -/
lemma isRegularRing_isReduced (R : Type u) [CommRing R] [IsRegularRing R] {r : R}
    (hr : r * r = 0) : r = 0 := by
  by_contra hne
  let ann : Ideal R := Ideal.span ({r} : Set R) |> Submodule.annihilator
  have hann_ne : ann ≠ ⊤ := by
    intro htop
    have h1 : (1 : R) ∈ ann := htop ▸ Submodule.mem_top
    have : (1 : R) • r = 0 :=
      Submodule.mem_annihilator.mp h1 r (Ideal.subset_span (Set.mem_singleton r))
    exact hne (by simpa using this)
  obtain ⟨m, hmmax, hann_m⟩ := Ideal.exists_le_maximal ann hann_ne
  have : m.IsPrime := hmmax.isPrime
  have : IsRegularLocalRing (Localization.AtPrime m) :=
    IsRegularRing.isRegularLocalRing_localization m
  have : IsDomain (Localization.AtPrime m) :=
    isRegularLocalRing_isDomain (Localization.AtPrime m)
  have hloc_sq : (algebraMap R (Localization.AtPrime m) r) *
      (algebraMap R (Localization.AtPrime m) r) = 0 := by
    rw [← map_mul, hr, map_zero]
  have hloc0 : algebraMap R (Localization.AtPrime m) r = 0 :=
    mul_self_eq_zero.mp hloc_sq
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff m.primeCompl
    (Localization.AtPrime m) r).mp hloc0
  have hu_ann : (u : R) ∈ ann := by
    rw [Submodule.mem_annihilator]
    intro y hy
    rw [Ideal.mem_span_singleton] at hy
    obtain ⟨c, rfl⟩ := hy
    change (u : R) * (r * c) = 0
    rw [← mul_assoc, hu, zero_mul]
  exact u.2 (hann_m hu_ann)

end RegularReduced

end MO243396Sec12

namespace MO243396Sec2

open Coalgebra WithConv
open scoped TensorProduct

universe u

/-! ### Section 2: Constant finite group schemes and connected-étale retraction over `k = k̄` -/

/-- The coordinate `k`-Hopf algebra `Γ → k` of a finite constant group scheme `Γ`. -/
noncomputable def constComul (k : Type u) [Field k] (Γ : Type u) [Group Γ] [Fintype Γ]
    [DecidableEq Γ] : (Γ → k) →ₗ[k] (Γ → k) ⊗[k] (Γ → k) where
  toFun f := ∑ g : Γ, ∑ h : Γ, f (g * h) • (Pi.single g (1 : k) ⊗ₜ[k] Pi.single h (1 : k))
  map_add' f₁ f₂ := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

def constCounit (k : Type u) [Field k] (Γ : Type u) [Group Γ] : (Γ → k) →ₗ[k] k where
  toFun f := f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def constAntipode (k : Type u) [Field k] (Γ : Type u) [Group Γ] : (Γ → k) →ₗ[k] (Γ → k) where
  toFun f g := f g⁻¹
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Evaluation `(a, b) ↦ (eval g a) * (eval h b)` on `(Γ → k) ⊗[k] (Γ → k)` detects equality. -/
noncomputable def piPairEval (k : Type u) [Field k] (Γ : Type u) [Fintype Γ] (g h : Γ) :
    (Γ → k) ⊗[k] (Γ → k) →ₗ[k] k :=
  TensorProduct.lift
    { toFun := fun f₁ =>
        { toFun := fun f₂ => f₁ g * f₂ h
          map_add' := fun _ _ => mul_add _ _ _
          map_smul' := fun c x => by
            change f₁ g * (c * x h) = c * (f₁ g * x h); ring }
      map_add' := fun _ _ => by ext x; exact add_mul _ _ _
      map_smul' := fun c f₁ => by
        ext x; change (c * f₁ g) * x h = c * (f₁ g * x h); ring }

lemma pi_eq_sum_single (k : Type u) [Field k] {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    (f : Γ → k) : f = ∑ g : Γ, f g • Pi.single g (1 : k) := by
  funext x
  simp [Pi.single_apply]

lemma pi_tensor_ext {k : Type u} [Field k] {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {t₁ t₂ : (Γ → k) ⊗[k] (Γ → k)}
    (h : ∀ g₁ g₂ : Γ, piPairEval k Γ g₁ g₂ t₁ = piPairEval k Γ g₁ g₂ t₂) : t₁ = t₂ := by
  have hrep : ∀ t : (Γ → k) ⊗[k] (Γ → k),
      t = ∑ g₁ : Γ, ∑ g₂ : Γ,
        (piPairEval k Γ g₁ g₂ t) • (Pi.single g₁ (1 : k) ⊗ₜ[k] Pi.single g₂ (1 : k)) := by
    intro t
    refine TensorProduct.induction_on t ?_ ?_ ?_
    · simp
    · intro f₁ f₂
      conv_lhs => rw [pi_eq_sum_single k f₁, pi_eq_sum_single k f₂]
      simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
      exact Finset.sum_congr rfl (fun g₁ _ => Finset.sum_congr rfl (fun g₂ _ => by
        rw [← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]; rfl))
    · intro u v hu hv
      conv_lhs => rw [hu, hv]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun g₁ _ => ?_)
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun g₂ _ => ?_)
      rw [map_add, add_smul]
  rw [hrep t₁, hrep t₂]
  exact Finset.sum_congr rfl (fun g₁ _ => Finset.sum_congr rfl (fun g₂ _ => by rw [h g₁ g₂]))

lemma pi_tensor3_ext {k : Type u} [Field k] {Γ : Type u} [Fintype Γ] [DecidableEq Γ]
    {t₁ t₂ : (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k))}
    (h : ∀ g₁ g₂ g₃ : Γ,
      (TensorProduct.lift
        { toFun := fun f₁ => (f₁ g₁) • piPairEval k Γ g₂ g₃
          map_add' := fun _ _ => by apply LinearMap.ext; intro; simp [add_smul]
          map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp [mul_smul] } :
        (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k)) →ₗ[k] k) t₁ =
      (TensorProduct.lift
        { toFun := fun f₁ => (f₁ g₁) • piPairEval k Γ g₂ g₃
          map_add' := fun _ _ => by apply LinearMap.ext; intro; simp [add_smul]
          map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp [mul_smul] } :
        (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k)) →ₗ[k] k) t₂) : t₁ = t₂ := by
  let ev (g₁ g₂ g₃ : Γ) : (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k)) →ₗ[k] k :=
    TensorProduct.lift
      { toFun := fun f₁ => (f₁ g₁) • piPairEval k Γ g₂ g₃
        map_add' := fun _ _ => by apply LinearMap.ext; intro; simp [add_smul]
        map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp [mul_smul] }
  have hrep : ∀ t : (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k)),
      t = ∑ g₁ : Γ, ∑ g₂ : Γ, ∑ g₃ : Γ, (ev g₁ g₂ g₃ t) •
        (Pi.single g₁ (1 : k) ⊗ₜ[k] (Pi.single g₂ (1 : k) ⊗ₜ[k] Pi.single g₃ (1 : k))) := by
    intro t
    refine TensorProduct.induction_on t (by simp) (fun f₁ u => ?_) (fun u v hu hv => ?_)
    · refine TensorProduct.induction_on u (by rw [TensorProduct.tmul_zero]; simp) (fun f₂ f₃ => ?_) (fun a b ha hb => ?_)
      · conv_lhs => rw [pi_eq_sum_single k f₁, pi_eq_sum_single k f₂, pi_eq_sum_single k f₃]
        simp_rw [TensorProduct.sum_tmul, TensorProduct.tmul_sum]
        exact Finset.sum_congr rfl (fun g₁ _ => Finset.sum_congr rfl (fun g₂ _ =>
          Finset.sum_congr rfl (fun g₃ _ => by
            rw [TensorProduct.tmul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul,
              smul_smul, ← TensorProduct.smul_tmul', TensorProduct.tmul_smul, smul_smul]
            congr 1; change f₁ g₁ * f₃ g₃ * f₂ g₂ = f₁ g₁ * (f₂ g₂ * f₃ g₃); ring)))
      · rw [TensorProduct.tmul_add]; conv_lhs => rw [ha, hb]
        simp_rw [map_add, add_smul, Finset.sum_add_distrib]
    · conv_lhs => rw [hu, hv]
      simp_rw [map_add, add_smul, Finset.sum_add_distrib]
  rw [hrep t₁, hrep t₂]
  exact Finset.sum_congr rfl (fun g₁ _ => Finset.sum_congr rfl (fun g₂ _ =>
    Finset.sum_congr rfl (fun g₃ _ => by rw [h g₁ g₂ g₃])))

lemma piPairEval_constComul (k : Type u) [Field k] (Γ : Type u) [Group Γ] [Fintype Γ]
    [DecidableEq Γ] (g₁ g₂ : Γ) (f : Γ → k) :
    piPairEval k Γ g₁ g₂ (constComul k Γ f) = f (g₁ * g₂) := by
  simp [constComul, piPairEval, map_sum, Pi.single_apply]

/-- Canonical `HopfAlgebra k (Γ → k)` structure for any finite group `Γ`. -/
noncomputable abbrev constHopfAlgebra (k : Type u) [Field k] (Γ : Type u) [Group Γ] [Fintype Γ]
    [DecidableEq Γ] : HopfAlgebra k (Γ → k) where
  comul := constComul k Γ
  counit := constCounit k Γ
  coassoc := LinearMap.ext (fun f => pi_tensor3_ext (fun g₁ g₂ g₃ => by
    let ev : (Γ → k) ⊗[k] ((Γ → k) ⊗[k] (Γ → k)) →ₗ[k] k :=
      TensorProduct.lift
        { toFun := fun f₁ => (f₁ g₁) • piPairEval k Γ g₂ g₃
          map_add' := fun _ _ => by apply LinearMap.ext; intro; simp [add_smul]
          map_smul' := fun _ _ => by apply LinearMap.ext; intro; simp [mul_smul] }
    have hev : ∀ (a b c : Γ → k), ev (a ⊗ₜ[k] (b ⊗ₜ[k] c)) = a g₁ * (b g₂ * c g₃) :=
      fun _ _ _ => rfl
    have hlhs : ev ((TensorProduct.assoc k (Γ → k) (Γ → k) (Γ → k))
        ((constComul k Γ).rTensor (Γ → k) (constComul k Γ f))) = f ((g₁ * g₂) * g₃) := by
      have hstep : ∀ (u v : Γ → k),
          ev ((TensorProduct.assoc k (Γ → k) (Γ → k) (Γ → k)) (constComul k Γ u ⊗ₜ[k] v)) =
            u (g₁ * g₂) * v g₃ := fun u v => by
        dsimp only [constComul, LinearMap.coe_mk, AddHom.coe_mk]
        simp only [TensorProduct.sum_tmul, TensorProduct.smul_tmul', map_sum,
          TensorProduct.assoc_tmul, hev, Pi.single_apply]
        rw [Finset.sum_eq_single g₁]
        · rw [Finset.sum_eq_single g₂]
          · simp
          · intro b _ hb; simp [hb.symm]
          · intro h; exact (h (Finset.mem_univ g₂)).elim
        · intro a _ ha; simp [ha.symm]
        · intro h; exact (h (Finset.mem_univ g₁)).elim
      change ev ((TensorProduct.assoc k (Γ → k) (Γ → k) (Γ → k))
        ((constComul k Γ).rTensor (Γ → k)
          (∑ a : Γ, ∑ b : Γ, f (a * b) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1)))) = _
      simp_rw [map_sum, map_smul, LinearMap.rTensor_tmul, hstep, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single (g₁ * g₂)]
      · rw [Finset.sum_eq_single g₃]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ g₃)).elim
      · intro a _ ha; simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ (g₁ * g₂))).elim
    have hrhs : ev ((constComul k Γ).lTensor (Γ → k) (constComul k Γ f)) = f (g₁ * (g₂ * g₃)) := by
      have hstep : ∀ (u v : Γ → k), ev (u ⊗ₜ[k] constComul k Γ v) = u g₁ * v (g₂ * g₃) :=
        fun u v => by
          change u g₁ * piPairEval k Γ g₂ g₃ (constComul k Γ v) = _
          rw [piPairEval_constComul]
      change ev ((constComul k Γ).lTensor (Γ → k)
        (∑ a : Γ, ∑ b : Γ, f (a * b) • (Pi.single a 1 ⊗ₜ[k] Pi.single b 1))) = _
      simp_rw [map_sum, map_smul, LinearMap.lTensor_tmul, hstep, Pi.single_apply, smul_eq_mul]
      rw [Finset.sum_eq_single g₁]
      · rw [Finset.sum_eq_single (g₂ * g₃)]
        · simp
        · intro b _ hb; simp [hb.symm]
        · intro h; exact (h (Finset.mem_univ (g₂ * g₃))).elim
      · intro a _ ha; simp [ha.symm]
      · intro h; exact (h (Finset.mem_univ g₁)).elim
    exact hlhs.trans ((congrArg f (mul_assoc g₁ g₂ g₃)).trans hrhs.symm)))
  rTensor_counit_comp_comul := LinearMap.ext (fun f => by
    simp only [constComul, constCounit, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, LinearMap.map_smul, LinearMap.rTensor_tmul, Pi.single_apply, eq_comm]
    rw [Finset.sum_eq_single (1 : Γ)]
    · simp only [↓reduceIte, one_mul, ← TensorProduct.tmul_smul, ← TensorProduct.tmul_sum]
      rw [← pi_eq_sum_single k f]; rfl
    · intro g _ hg; simp [hg]
    · intro h; exact (h (Finset.mem_univ 1)).elim)
  lTensor_counit_comp_comul := LinearMap.ext (fun f => by
    simp only [constComul, constCounit, LinearMap.comp_apply, LinearMap.coe_mk, AddHom.coe_mk,
      map_sum, LinearMap.map_smul, LinearMap.lTensor_tmul, Pi.single_apply, eq_comm]
    have hinner : ∀ g : Γ,
        (∑ h : Γ, f (g * h) • (Pi.single g (1 : k) ⊗ₜ[k] (if h = 1 then (1 : k) else 0))) =
          (f g • Pi.single g (1 : k)) ⊗ₜ[k] (1 : k) := fun g => by
      rw [Finset.sum_eq_single (1 : Γ)]
      · simp [TensorProduct.smul_tmul']
      · intro h _ hh; simp [hh]
      · intro h; exact (h (Finset.mem_univ 1)).elim
    refine (Finset.sum_congr rfl (fun g _ => hinner g)).trans ?_
    rw [← TensorProduct.sum_tmul, ← pi_eq_sum_single k f]; rfl)
  counit_one := rfl
  mul_compr₂_counit := LinearMap.ext (fun _ => LinearMap.ext (fun _ => rfl))
  comul_one := pi_tensor_ext (fun g₁ g₂ => by
    rw [piPairEval_constComul]; change (1 : k) = piPairEval k Γ g₁ g₂ (1 ⊗ₜ[k] 1); simp [piPairEval])
  mul_compr₂_comul := LinearMap.ext (fun f₁ => LinearMap.ext (fun f₂ =>
    pi_tensor_ext (fun g₁ g₂ => by
      change piPairEval k Γ g₁ g₂ (constComul k Γ (f₁ * f₂)) =
        piPairEval k Γ g₁ g₂ (constComul k Γ f₁ * constComul k Γ f₂)
      have hmul : ∀ u v : (Γ → k) ⊗[k] (Γ → k),
          piPairEval k Γ g₁ g₂ (u * v) = piPairEval k Γ g₁ g₂ u * piPairEval k Γ g₁ g₂ v := by
        intro u v
        refine TensorProduct.induction_on u (by simp) (fun a₁ a₂ => ?_) (fun x y hx hy => by
          simp [add_mul, map_add, hx, hy])
        refine TensorProduct.induction_on v (by simp) (fun b₁ b₂ => ?_) (fun x y hx hy => by
          simp [mul_add, map_add, hx, hy])
        simp only [Algebra.TensorProduct.tmul_mul_tmul, piPairEval, TensorProduct.lift.tmul,
          LinearMap.coe_mk, AddHom.coe_mk, Pi.mul_apply]; ring
      rw [hmul, piPairEval_constComul, piPairEval_constComul, piPairEval_constComul]; rfl)))
  antipode := constAntipode k Γ
  mul_antipode_rTensor_comul := LinearMap.ext (fun f => by
    funext x
    simp [constComul, constAntipode, constCounit, map_sum, Pi.single_apply])
  mul_antipode_lTensor_comul := LinearMap.ext (fun f => by
    funext x
    simp [constComul, constAntipode, constCounit, map_sum, Pi.single_apply])

/-- Distinct `k`-algebra homomorphisms `A →ₐ[k] k` are `k`-linearly independent; in particular,
if `A` is finite-dimensional over `k`, then `A →ₐ[k] k` is finite. -/
lemma algHom_finite (k : Type u) [Field k] (A : Type u) [CommRing A] [Algebra k A]
    [Module.Finite k A] : Finite (A →ₐ[k] k) := by
  classical
  have hli : LinearIndependent k (fun χ : A →ₐ[k] k => χ.toLinearMap) := by
    rw [linearIndependent_iff']
    intro s
    induction s using Finset.induction_on with
    | empty => intro _ _ _ h; exact (Finset.notMem_empty _ h).elim
    | insert χ₀ s hnot ih =>
      intro c hsum
      have hsub : ∀ χ ∈ s, c χ = 0 := by
        intro χ₁ hχ₁
        have hne : χ₁ ≠ χ₀ := fun h => hnot (h ▸ hχ₁)
        have hex : ∃ a₀ : A, χ₁ a₀ ≠ χ₀ a₀ := by
          by_contra! hall
          exact hne (AlgHom.ext hall)
        obtain ⟨a₀, ha₀⟩ := hex
        have hsum' : ∑ χ ∈ s, (c χ * (χ a₀ - χ₀ a₀)) • χ.toLinearMap = 0 := by
          ext b
          have h1 := LinearMap.congr_fun hsum (a₀ * b)
          have h2 := congrArg (χ₀ a₀ * ·) (LinearMap.congr_fun hsum b)
          have heval : ∀ (t : Finset (A →ₐ[k] k)) (w : (A →ₐ[k] k) → k) (y : A),
              (∑ χ ∈ t, w χ • χ.toLinearMap) y = ∑ χ ∈ t, w χ * χ y := by
            intro t w y; induction t using Finset.induction_on with
            | empty => simp
            | insert χ t ht iht => simp [Finset.sum_insert ht, iht]
          rw [heval, Finset.sum_insert hnot] at h1 h2
          rw [heval, LinearMap.zero_apply]; simp only [LinearMap.zero_apply, mul_zero] at h1 h2
          simp only [map_mul] at h1
          rw [mul_add, Finset.mul_sum] at h2
          have hring : ∑ x ∈ s, c x * (x a₀ - χ₀ a₀) * x b =
              (c χ₀ * (χ₀ a₀ * χ₀ b) + ∑ x ∈ s, c x * (x a₀ * x b)) -
              (χ₀ a₀ * (c χ₀ * χ₀ b) + ∑ x ∈ s, χ₀ a₀ * (c x * x b)) := by
            have hs : ∑ x ∈ s, c x * (x a₀ - χ₀ a₀) * x b =
                (∑ x ∈ s, c x * (x a₀ * x b)) - (∑ x ∈ s, χ₀ a₀ * (c x * x b)) := by
              rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl (fun _ _ => by ring)
            rw [hs]; ring
          rw [hring, h1, h2, sub_self]
        have h0 := ih _ hsum' χ₁ hχ₁
        exact (mul_eq_zero.mp h0).resolve_right (sub_ne_zero.mpr ha₀)
      rw [Finset.sum_insert hnot,
        Finset.sum_eq_zero (fun χ hχ => by rw [hsub χ hχ, zero_smul]), add_zero] at hsum
      have hc₀ : c χ₀ = 0 := by
        have h1 := LinearMap.congr_fun hsum 1
        simpa using h1
      intro χ hχ
      rcases Finset.mem_insert.mp hχ with rfl | hs
      · exact hc₀
      · exact hsub χ hs
  exact Module.Finite.finite_basis (Module.Basis.span hli) |> fun h => h

/-- Uniqueness of local idempotents: if `f` is an idempotent, `u * f = u`, `u * u = u`, and
`u - c • f` is nilpotent (`c : k`), then `u = c • f`. -/
lemma idempotent_eq_smul_of_nilpotent {k A : Type u} [Field k] [CommRing A] [Algebra k A]
    {f u : A} (hf : f * f = f) (huf : u * f = u) (hu : u * u = u) {c : k}
    (hnil : IsNilpotent (u - c • f)) : u = c • f := by
  by_cases hf0 : f = 0
  · rw [hf0, mul_zero] at huf; rw [← huf, hf0, smul_zero]
  · let z : A := u - c • f
    have hzf : z * f = z := by
      dsimp only [z]; rw [sub_mul, huf, smul_mul_assoc, hf]
    have hu_eq : u = c • f + z := by dsimp only [z]; abel
    have hexpand : (c * c - c) • f = (1 - 2 * c) • z - z * z := by
      have h1 : (c • f + z) * (c • f + z) = c • f + z := by rwa [← hu_eq]
      have h2 : (c • f + z) * (c • f + z) =
          (c * c) • f + (2 * c) • z + z * z := by
        have hfz : f * z = z := by rw [mul_comm, hzf]
        calc (c • f + z) * (c • f + z)
            = c • f * (c • f) + (c • f * z + z * (c • f)) + z * z := by ring
          _ = (c * c) • f + (c • z + c • z) + z * z := by
              rw [smul_mul_smul_comm, hf, smul_mul_assoc, hfz, mul_smul_comm, hzf]
          _ = (c * c) • f + (2 * c) • z + z * z := by
              rw [← add_smul, two_mul]
      rw [h1] at h2
      rw [sub_smul, sub_smul, one_smul]
      have h3 : (c * c) • f - c • f = z - (2 * c) • z - z * z := by
        have h4 : (c * c) • f + (2 * c) • z + z * z = c • f + z := h2.symm
        calc (c * c) • f - c • f
            = ((c * c) • f + (2 * c) • z + z * z) - (2 * c) • z - z * z - c • f := by abel
          _ = (c • f + z) - (2 * c) • z - z * z - c • f := by rw [h4]
          _ = z - (2 * c) • z - z * z := by abel
      exact h3
    have hcf_nil : IsNilpotent ((c * c - c) • f) := by
      rw [hexpand]
      exact (Commute.all _ _).isNilpotent_sub (hnil.smul _) ((Commute.all z z).isNilpotent_mul_left hnil)
    have hcc : c * c - c = 0 := by
      by_contra hne
      obtain ⟨n, hn⟩ := hcf_nil
      have hpow : ∀ m : ℕ, m ≥ 1 → f ^ m = f := by
        intro m hm; induction m with
        | zero => omega
        | succ m ihm =>
          cases m with
          | zero => exact pow_one f
          | succ m => rw [pow_succ, ihm (by omega), hf]
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero] at hn
        have : Nontrivial A := ⟨⟨f, 0, hf0⟩⟩
        exact one_ne_zero hn
      · rw [smul_pow, hpow n hpos] at hn
        have : f = 0 := by
          have hinv := congrArg (fun t : A => ((c * c - c) ^ n)⁻¹ • t) hn
          rw [smul_smul, inv_mul_cancel₀ (pow_ne_zero n hne), one_smul, smul_zero] at hinv
          exact hinv
        exact hf0 this
    have hc01 : c = 0 ∨ c = 1 := by
      have : c * (c - 1) = 0 := by rw [mul_sub, mul_one]; exact hcc
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (sub_eq_zero.mp h1)
    have hidem_nil : ∀ {w : A}, w * w = w → IsNilpotent w → w = 0 := by
      intro w hw ⟨n, hn⟩
      rcases Nat.eq_zero_or_pos n with rfl | hpos
      · rw [pow_zero] at hn
        have : Nontrivial A := ⟨⟨f, 0, hf0⟩⟩
        exact (one_ne_zero hn).elim
      · have hwp : ∀ m : ℕ, m ≥ 1 → w ^ m = w := by
          intro m hm; induction m with
          | zero => omega
          | succ m ihm =>
            cases m with
            | zero => exact pow_one w
            | succ m => rw [pow_succ, ihm (by omega), hw]
        rw [← hwp n hpos]; exact hn
    rcases hc01 with rfl | rfl
    · simp only [zero_smul, sub_zero] at hnil ⊢
      exact hidem_nil hu hnil
    · simp only [one_smul] at hnil ⊢
      have hfu : (f - u) * (f - u) = f - u := by
        calc (f - u) * (f - u) = f * f - u * f - f * u + u * u := by ring
          _ = f - u - u + u := by rw [hf, huf, mul_comm f u, huf, hu]
          _ = f - u := by abel
      have hfu_nil : IsNilpotent (f - u) := by
        have : f - u = -(u - f) := by abel
        rw [this]; exact hnil.neg
      exact (sub_eq_zero.mp (hidem_nil hfu hfu_nil)).symm

/-- Helper wrapper for the coordinate Hopf algebra `O(Γ) = (Γ → k)` of a constant finite group
scheme, avoiding instance conflict with `Pi.instCoalgebraStruct`. -/
structure ConstCoord (k Γ : Type u) : Type u where
  ofFun : Γ → k

namespace ConstCoord

instance instCommRing (k Γ : Type u) [Field k] : CommRing (ConstCoord k Γ) where
  zero := ⟨0⟩
  one := ⟨1⟩
  add x y := ⟨x.ofFun + y.ofFun⟩
  neg x := ⟨-x.ofFun⟩
  sub x y := ⟨x.ofFun - y.ofFun⟩
  mul x y := ⟨x.ofFun * y.ofFun⟩
  nsmul n x := ⟨n • x.ofFun⟩
  zsmul z x := ⟨z • x.ofFun⟩
  npow n x := ⟨x.ofFun ^ n⟩
  natCast n := ⟨n⟩
  intCast z := ⟨z⟩
  add_assoc _ _ _ := congrArg mk (add_assoc _ _ _)
  zero_add _ := congrArg mk (zero_add _)
  add_zero _ := congrArg mk (add_zero _)
  nsmul_zero _ := congrArg mk (zero_nsmul _)
  nsmul_succ n _ := congrArg mk (succ_nsmul _ n)
  add_comm _ _ := congrArg mk (add_comm _ _)
  sub_eq_add_neg _ _ := congrArg mk (sub_eq_add_neg _ _)
  zsmul_zero' _ := congrArg mk (zero_zsmul _)
  zsmul_succ' n _ := congrArg mk (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n _ := congrArg mk (SubNegMonoid.zsmul_neg' n _)
  neg_add_cancel _ := congrArg mk (neg_add_cancel _)
  left_distrib _ _ _ := congrArg mk (left_distrib _ _ _)
  right_distrib _ _ _ := congrArg mk (right_distrib _ _ _)
  zero_mul _ := congrArg mk (zero_mul _)
  mul_zero _ := congrArg mk (mul_zero _)
  mul_assoc _ _ _ := congrArg mk (mul_assoc _ _ _)
  one_mul _ := congrArg mk (one_mul _)
  mul_one _ := congrArg mk (mul_one _)
  npow_zero _ := congrArg mk (pow_zero _)
  npow_succ n _ := congrArg mk (pow_succ _ n)
  natCast_zero := congrArg mk Nat.cast_zero
  natCast_succ n := congrArg mk (Nat.cast_succ n)
  intCast_ofNat n := congrArg mk (Int.cast_natCast n)
  intCast_negSucc n := congrArg mk (Int.cast_negSucc n)
  mul_comm _ _ := congrArg mk (mul_comm _ _)

instance instAlgebra (k Γ : Type u) [Field k] : Algebra k (ConstCoord k Γ) where
  smul c x := ⟨c • x.ofFun⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k (Γ → k) c⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  commutes' _ _ := congrArg mk (mul_comm _ _)
  smul_def' _ _ := rfl

def algEquiv (k Γ : Type u) [Field k] : ConstCoord k Γ ≃ₐ[k] (Γ → k) where
  toFun x := x.ofFun
  invFun f := ⟨f⟩
  left_inv x := by cases x; rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

instance instFinite (k Γ : Type u) [Field k] [Fintype Γ] : Module.Finite k (ConstCoord k Γ) :=
  Module.Finite.equiv (algEquiv k Γ).toLinearEquiv.symm

noncomputable instance instHopfAlgebra (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ]
    [DecidableEq Γ] : HopfAlgebra k (ConstCoord k Γ) :=
  let e := (algEquiv k Γ).toLinearEquiv
  let e2 := TensorProduct.congr e.symm e.symm
  { comul := e2.toLinearMap.comp ((constComul k Γ).comp e.toLinearMap)
    counit := (constCounit k Γ).comp e.toLinearMap
    coassoc := LinearMap.ext (fun ⟨f⟩ => by
      have h0 := LinearMap.congr_fun (constHopfAlgebra k Γ).coassoc f
      let e3 := TensorProduct.congr e.symm (TensorProduct.congr e.symm e.symm)
      have hl : (TensorProduct.assoc k (ConstCoord k Γ) (ConstCoord k Γ) (ConstCoord k Γ))
          ((e2.toLinearMap.comp ((constComul k Γ).comp e.toLinearMap)).rTensor (ConstCoord k Γ)
            (e2 (constComul k Γ f))) =
          e3 ((TensorProduct.assoc k (Γ → k) (Γ → k) (Γ → k))
            ((constComul k Γ).rTensor (Γ → k) (constComul k Γ f))) := by
        refine TensorProduct.induction_on (constComul k Γ f) (by simp) (fun a b => ?_)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
        change (TensorProduct.assoc k _ _ _) ((e2 (constComul k Γ a)) ⊗ₜ[k] e.symm b) =
          e3 ((TensorProduct.assoc k _ _ _) ((constComul k Γ a) ⊗ₜ[k] b))
        refine TensorProduct.induction_on (constComul k Γ a) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [TensorProduct.add_tmul, map_add, h1, h2])
      have hr : (e2.toLinearMap.comp ((constComul k Γ).comp e.toLinearMap)).lTensor
          (ConstCoord k Γ) (e2 (constComul k Γ f)) =
          e3 ((constComul k Γ).lTensor (Γ → k) (constComul k Γ f)) := by
        refine TensorProduct.induction_on (constComul k Γ f) (by simp) (fun a b => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hl.trans ((congrArg e3 h0).trans hr.symm))
    rTensor_counit_comp_comul := LinearMap.ext (fun ⟨f⟩ => by
      have h0 := LinearMap.congr_fun (constHopfAlgebra k Γ).rTensor_counit_comp_comul f
      have hl : ((constCounit k Γ).comp e.toLinearMap).rTensor (ConstCoord k Γ)
          (e2 (constComul k Γ f)) =
          (TensorProduct.congr (LinearEquiv.refl k k) e.symm)
            ((constCounit k Γ).rTensor (Γ → k) (constComul k Γ f)) :=
        TensorProduct.induction_on (constComul k Γ f) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hl.trans (congrArg (TensorProduct.congr (LinearEquiv.refl k k) e.symm) h0))
    lTensor_counit_comp_comul := LinearMap.ext (fun ⟨f⟩ => by
      have h0 := LinearMap.congr_fun (constHopfAlgebra k Γ).lTensor_counit_comp_comul f
      have hl : ((constCounit k Γ).comp e.toLinearMap).lTensor (ConstCoord k Γ)
          (e2 (constComul k Γ f)) =
          (TensorProduct.congr e.symm (LinearEquiv.refl k k))
            ((constCounit k Γ).lTensor (Γ → k) (constComul k Γ f)) :=
        TensorProduct.induction_on (constComul k Γ f) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hl.trans (congrArg (TensorProduct.congr e.symm (LinearEquiv.refl k k)) h0))
    counit_one := rfl
    mul_compr₂_counit := LinearMap.ext (fun _ => LinearMap.ext (fun _ => rfl))
    comul_one := by
      have h0 : constComul k Γ 1 = 1 := (constHopfAlgebra k Γ).comul_one
      change e2 (constComul k Γ 1) = 1
      rw [h0]; rfl
    mul_compr₂_comul := LinearMap.ext (fun ⟨f₁⟩ => LinearMap.ext (fun ⟨f₂⟩ => by
      have h0 := LinearMap.congr_fun
        (LinearMap.congr_fun (constHopfAlgebra k Γ).mul_compr₂_comul f₁) f₂
      have hm : ∀ u v : (Γ → k) ⊗[k] (Γ → k), e2 (u * v) = e2 u * e2 v := fun u v =>
        TensorProduct.induction_on u (by simp) (fun a₁ a₂ =>
          TensorProduct.induction_on v (by simp) (fun b₁ b₂ => by
            simp only [e2, Algebra.TensorProduct.tmul_mul_tmul, TensorProduct.congr_tmul]; rfl)
            (fun _ _ h1 h2 => by simp [mul_add, map_add, h1, h2]))
          (fun _ _ h1 h2 => by simp [add_mul, map_add, h1, h2])
      exact (congrArg e2 h0).trans (hm _ _)))
    antipode := e.symm.toLinearMap.comp ((constAntipode k Γ).comp e.toLinearMap)
    mul_antipode_rTensor_comul := LinearMap.ext (fun ⟨f⟩ => by
      have h0 := LinearMap.congr_fun (constHopfAlgebra k Γ).mul_antipode_rTensor_comul f
      have hl : LinearMap.mul' k (ConstCoord k Γ)
          ((e.symm.toLinearMap.comp ((constAntipode k Γ).comp e.toLinearMap)).rTensor
            (ConstCoord k Γ) (e2 (constComul k Γ f))) =
          e.symm (LinearMap.mul' k (Γ → k)
            ((constAntipode k Γ).rTensor (Γ → k) (constComul k Γ f))) :=
        TensorProduct.induction_on (constComul k Γ f) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hl.trans (congrArg e.symm h0))
    mul_antipode_lTensor_comul := LinearMap.ext (fun ⟨f⟩ => by
      have h0 := LinearMap.congr_fun (constHopfAlgebra k Γ).mul_antipode_lTensor_comul f
      have hl : LinearMap.mul' k (ConstCoord k Γ)
          ((e.symm.toLinearMap.comp ((constAntipode k Γ).comp e.toLinearMap)).lTensor
            (ConstCoord k Γ) (e2 (constComul k Γ f))) =
          e.symm (LinearMap.mul' k (Γ → k)
            ((constAntipode k Γ).lTensor (Γ → k) (constComul k Γ f))) :=
        TensorProduct.induction_on (constComul k Γ f) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hl.trans (congrArg e.symm h0)) }

noncomputable def pairEval (k Γ : Type u) [Field k] [Fintype Γ] (g₁ g₂ : Γ) :
    ConstCoord k Γ ⊗[k] ConstCoord k Γ →ₗ[k] k :=
  (piPairEval k Γ g₁ g₂).comp
    (TensorProduct.congr (algEquiv k Γ).toLinearEquiv (algEquiv k Γ).toLinearEquiv).toLinearMap

lemma tensor_ext {k Γ : Type u} [Field k] [Fintype Γ] [DecidableEq Γ]
    {t₁ t₂ : ConstCoord k Γ ⊗[k] ConstCoord k Γ}
    (h : ∀ g₁ g₂ : Γ, pairEval k Γ g₁ g₂ t₁ = pairEval k Γ g₁ g₂ t₂) : t₁ = t₂ :=
  (TensorProduct.congr (algEquiv k Γ).toLinearEquiv (algEquiv k Γ).toLinearEquiv).injective
    (pi_tensor_ext h)

lemma pairEval_comul (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (g₁ g₂ : Γ) (x : ConstCoord k Γ) :
    pairEval k Γ g₁ g₂ (comul (R := k) x) = x.ofFun (g₁ * g₂) := by
  let e := (algEquiv k Γ).toLinearEquiv
  have hcancel : (TensorProduct.congr e e)
      ((TensorProduct.congr e.symm e.symm) (constComul k Γ x.ofFun)) =
      constComul k Γ x.ofFun :=
    (TensorProduct.congr e e).apply_symm_apply _
  change piPairEval k Γ g₁ g₂ ((TensorProduct.congr e e)
    ((TensorProduct.congr e.symm e.symm) (constComul k Γ x.ofFun))) = _
  rw [hcancel, piPairEval_constComul]

end ConstCoord

/-- Connected-étale bialgebra retraction over an algebraically closed field `k`: for any
finite-dimensional commutative Hopf `k`-algebra `A`, writing `Γ = WithConv (A →ₐ[k] k)` (a finite
group), there exist `k`-bialgebra homomorphisms `s : A →ₐc[k] ConstCoord k Γ` and
`π : ConstCoord k Γ →ₐc[k] A` with `s.comp π = id`, and every `φ : A →ₐc[k] ConstCoord k Δ` into a
finite constant group scheme factors through `s`. -/
lemma connected_etale_retraction (k : Type u) [Field k] [IsAlgClosed k]
    (A : Type u) [CommRing A] [HopfAlgebra k A] [Module.Finite k A] :
    ∃ (Γ : Type u) (_ : Group Γ) (_ : Fintype Γ) (_ : DecidableEq Γ)
      (s : A →ₐc[k] ConstCoord k Γ) (π : ConstCoord k Γ →ₐc[k] A),
      s.comp π = BialgHom.id k (ConstCoord k Γ) ∧
      (∀ (Δ : Type u) [Group Δ] [Fintype Δ] [DecidableEq Δ] (φ : A →ₐc[k] ConstCoord k Δ),
        ∃ (g : ConstCoord k Γ →ₐc[k] ConstCoord k Δ), g.comp s = φ) := by
  classical
  let Γ : Type u := WithConv (A →ₐ[k] k)
  have hfin_raw : Finite (A →ₐ[k] k) := algHom_finite k A
  have : Finite Γ := Finite.of_surjective (fun χ : A →ₐ[k] k => (toConv χ : Γ))
    (fun g => ⟨g.ofConv, rfl⟩)
  let fΓ : Fintype Γ := Fintype.ofFinite Γ
  let dΓ : DecidableEq Γ := Classical.decEq Γ
  -- Every maximal (hence every prime) ideal of the Artinian ring A is ker χ for a unique χ : Γ
  have : IsArtinianRing A := isArtinian_of_tower k inferInstance
  have hprime_eq : ∀ p : Ideal A, p.IsPrime → ∃ χ : Γ, p = RingHom.ker χ.ofConv.toRingHom := by
    intro p hp
    have hmax : p.IsMaximal := IsArtinianRing.isPrime_iff_isMaximal p |>.mp hp
    let _ : Field (A ⧸ p) := Ideal.Quotient.field p
    have : Module.Finite k (A ⧸ p) :=
      Module.Finite.of_surjective (Ideal.Quotient.mkₐ k p).toLinearMap
        Ideal.Quotient.mk_surjective
    have : Algebra.IsIntegral k (A ⧸ p) := Algebra.IsIntegral.of_finite k (A ⧸ p)
    have hbij : Function.Bijective (algebraMap k (A ⧸ p)) :=
      IsAlgClosed.algebraMap_bijective_of_isIntegral
    let e : k ≃ₐ[k] (A ⧸ p) := AlgEquiv.ofBijective (Algebra.ofId k (A ⧸ p)) hbij
    let χ : A →ₐ[k] k := e.symm.toAlgHom.comp (Ideal.Quotient.mkₐ k p)
    refine ⟨toConv χ, ?_⟩
    ext a
    simp only [RingHom.mem_ker, AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
      χ, AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk]
    constructor
    · intro ha; exact (map_eq_zero_iff e.symm.toAlgHom e.symm.injective).mpr
        (Ideal.Quotient.eq_zero_iff_mem.mpr ha)
    · intro h0
      exact Ideal.Quotient.eq_zero_iff_mem.mp
        ((map_eq_zero_iff e.symm.toAlgHom e.symm.injective).mp h0)
  -- Every element killed by all χ : Γ lies in nilradical A, hence is nilpotent
  have hnil_of_ker : ∀ a : A, (∀ χ : Γ, χ.ofConv a = 0) → IsNilpotent a := by
    intro a ha
    change a ∈ nilradical A
    rw [nilradical_eq_sInf, Ideal.mem_sInf]
    intro p hp
    obtain ⟨χ, rfl⟩ := hprime_eq p hp
    exact ha χ
  -- Uniform nilpotency exponent N for J = ⨅ χ : Γ, ker χ
  let kerI : Γ → Ideal A := fun χ => RingHom.ker χ.ofConv.toRingHom
  let J : Ideal A := ⨅ χ : Γ, kerI χ
  have hJ_nil : J ≤ nilradical A := fun a ha =>
    hnil_of_ker a (fun χ => (Ideal.mem_iInf.mp ha) χ)
  obtain ⟨N, hJN⟩ : ∃ N : ℕ, J ^ N = ⊥ := by
    have : IsNoetherianRing A :=
      isNoetherianRing_iff.mpr (isNoetherian_of_tower k (inferInstance : IsNoetherian k A))
    have hfg : J.FG := IsNoetherian.noetherian J
    have hle_rad : J ≤ (⊥ : Ideal A).radical := hJ_nil
    obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad hfg
    exact ⟨N, le_bot_iff.mp hN⟩
  let M : ℕ := max N 1
  have hJM : J ^ M = ⊥ := by
    have hle : J ^ M ≤ J ^ N := Ideal.pow_le_pow_right (le_max_left N 1)
    exact le_bot_iff.mp (hJN ▸ hle)
  have hMpos : 1 ≤ M := le_max_right N 1
  -- Pairwise coprimality of (kerI χ)^M and intersection = ⊥ → CRT idempotents e : Γ → A
  have hcop : Pairwise (fun χ₁ χ₂ : Γ => IsCoprime (kerI χ₁ ^ M) (kerI χ₂ ^ M)) := by
    intro χ₁ χ₂ hne
    have hex : ∃ a : A, χ₁.ofConv a ≠ χ₂.ofConv a := by
      by_contra! hall
      exact hne (WithConv.ext (AlgHom.ext hall))
    obtain ⟨a, ha⟩ := hex
    have hcop1 : IsCoprime (kerI χ₁) (kerI χ₂) := by
      rw [Ideal.isCoprime_iff_exists]
      let d : k := (χ₂.ofConv a - χ₁.ofConv a)⁻¹
      refine ⟨d • (a - algebraMap k A (χ₁.ofConv a)), ?_,
        d • (algebraMap k A (χ₂.ofConv a) - a), ?_, ?_⟩
      · change χ₁.ofConv _ = 0; simp
      · change χ₂.ofConv _ = 0; simp
      · calc d • (a - algebraMap k A (χ₁.ofConv a)) +
              d • (algebraMap k A (χ₂.ofConv a) - a)
            = d • algebraMap k A (χ₂.ofConv a - χ₁.ofConv a) := by
              rw [← smul_add, map_sub]; congr 1; abel
          _ = algebraMap k A (d * (χ₂.ofConv a - χ₁.ofConv a)) := by
              rw [Algebra.smul_def, ← map_mul]
          _ = 1 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr ha.symm), map_one]
    exact hcop1.pow
  have hinfM : (⨅ χ : Γ, kerI χ ^ M) = ⊥ := by
    have h1 : (Finset.univ.inf fun χ : Γ => kerI χ ^ M) = ∏ χ : Γ, kerI χ ^ M := by
      have hrec : ∀ s : Finset Γ, (s.inf fun χ => kerI χ ^ M) = ∏ χ ∈ s, kerI χ ^ M := by
        intro s; refine Finset.induction_on s (by simp) (fun a t hat iht => ?_)
        rw [Finset.inf_insert, Finset.prod_insert hat, iht]
        have hca : IsCoprime (kerI a ^ M) (∏ χ ∈ t, kerI χ ^ M) :=
          IsCoprime.prod_right (fun b hb => hcop (fun hab => hat (hab ▸ hb)))
        exact (Ideal.mul_eq_inf_of_coprime (Ideal.isCoprime_iff_sup_eq.mp hca)).symm
      exact hrec Finset.univ
    have hprod_pow : (∏ χ : Γ, kerI χ) ^ M = ∏ χ : Γ, kerI χ ^ M :=
      (Finset.prod_pow Finset.univ M (fun χ : Γ => kerI χ)).symm
    rw [← Finset.inf_univ_eq_iInf, h1, ← hprod_pow]
    have hle : (∏ χ : Γ, kerI χ) ≤ J :=
      le_iInf (fun χ => Ideal.prod_le_inf.trans (Finset.inf_le (Finset.mem_univ χ)))
    exact le_bot_iff.mp ((pow_le_pow_left' hle M).trans (le_of_eq hJM))
  let crt : A ≃+* (∀ χ : Γ, A ⧸ kerI χ ^ M) :=
    (RingEquiv.quotientBot A).symm.trans
      ((Ideal.quotEquivOfEq hinfM.symm).trans
        (Ideal.quotientInfRingEquivPiQuotient (fun χ => kerI χ ^ M) (fun χ₁ χ₂ h => hcop h)))
  have hcrt_apply : ∀ (a : A) (χ : Γ), crt a χ = Ideal.Quotient.mk (kerI χ ^ M) a := fun _ _ => rfl
  let e : Γ → A := fun χ => crt.symm (Pi.single χ 1)
  have he_crt : ∀ χ ψ : Γ, crt (e χ) ψ = if ψ = χ then 1 else 0 := fun χ ψ => by
    simp only [e, RingEquiv.apply_symm_apply]
    by_cases h : ψ = χ
    · subst h; rw [if_pos rfl]; exact Pi.single_eq_same ψ 1
    · rw [if_neg h]; exact Pi.single_eq_of_ne h 1
  have he_idem : ∀ χ : Γ, e χ * e χ = e χ := fun χ =>
    crt.injective (funext (fun ψ => by
      change crt (e χ) ψ * crt (e χ) ψ = crt (e χ) ψ
      rw [he_crt]; split_ifs <;> simp))
  have he_orth : ∀ χ₁ χ₂ : Γ, χ₁ ≠ χ₂ → e χ₁ * e χ₂ = 0 := fun χ₁ χ₂ hne =>
    crt.injective (funext (fun ψ => by
      change crt (e χ₁) ψ * crt (e χ₂) ψ = 0
      rw [he_crt, he_crt]
      by_cases h1 : ψ = χ₁
      · rw [if_pos h1, if_neg (h1 ▸ hne), mul_zero]
      · rw [if_neg h1, zero_mul]))
  have he_sum : ∑ χ : Γ, e χ = 1 :=
    crt.injective (funext (fun ψ => by
      rw [map_sum, map_one, Finset.sum_apply, Pi.one_apply]
      simp_rw [he_crt]; simp))
  have he_eval : ∀ ψ χ : Γ, ψ.ofConv (e χ) = if ψ = χ then 1 else 0 := by
    intro ψ χ
    have hmod := he_crt χ ψ
    rw [hcrt_apply] at hmod
    have hkerM_le : kerI ψ ^ M ≤ kerI ψ := Ideal.pow_le_self (by omega)
    by_cases h : ψ = χ
    · rw [if_pos h] at hmod ⊢
      have hmem : e χ - 1 ∈ kerI ψ ^ M := Ideal.Quotient.eq.mp hmod
      have h0 : ψ.ofConv (e χ - 1) = 0 := hkerM_le hmem
      rwa [map_sub, map_one, sub_eq_zero] at h0
    · rw [if_neg h] at hmod ⊢
      exact hkerM_le (Ideal.Quotient.eq_zero_iff_mem.mp hmod)
  have he_nil : ∀ (a : A) (χ : Γ), IsNilpotent ((a - algebraMap k A (χ.ofConv a)) * e χ) := by
    intro a χ
    refine ⟨M, ?_⟩
    rw [mul_pow]
    apply crt.injective
    rw [map_zero]
    funext ψ
    change Ideal.Quotient.mk (kerI ψ ^ M) _ = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    by_cases h : ψ = χ
    · subst h
      have hmem : a - algebraMap k A (ψ.ofConv a) ∈ kerI ψ := by
        change ψ.ofConv _ = 0; simp
      exact Ideal.mul_mem_right _ _ (Ideal.pow_mem_pow hmem M)
    · have hmem : e χ ∈ kerI ψ ^ M := by
        have hm : crt (e χ) ψ = 0 := by rw [he_crt, if_neg h]
        rw [hcrt_apply] at hm
        exact Ideal.Quotient.eq_zero_iff_mem.mp hm
      have hpow : (e χ) ^ M = e χ := by
        have hp : ∀ n : ℕ, 1 ≤ n → (e χ) ^ n = e χ := by
          intro n hn; induction n with
          | zero => omega
          | succ n ihn =>
            cases n with
            | zero => exact pow_one _
            | succ n => rw [pow_succ, ihn (by omega), he_idem]
        exact hp M hMpos
      rw [hpow]; exact Ideal.mul_mem_left _ _ hmem
  -- Key Hopf identity: comul (e χ) = ∑ α, ∑ β, (if α * β = χ then 1 else 0) • (e α ⊗ₜ e β)
  have hcomul_e : ∀ χ : Γ, comul (R := k) (e χ) =
      ∑ α : Γ, ∑ β : Γ, (if α * β = χ then (1 : k) else 0) • (e α ⊗ₜ[k] e β) := by
    intro χ
    let f : Γ → Γ → A ⊗[k] A := fun α β => e α ⊗ₜ[k] e β
    have hf_idem : ∀ α β, f α β * f α β = f α β := fun α β => by
      simp [f, Algebra.TensorProduct.tmul_mul_tmul, he_idem]
    have hf_sum : ∑ α : Γ, ∑ β : Γ, f α β = 1 := by
      simp_rw [f, ← TensorProduct.tmul_sum, ← TensorProduct.sum_tmul, he_sum]
      rfl
    have htnil : ∀ (t : A ⊗[k] A) (α β : Γ),
        let μ : A ⊗[k] A →ₐ[k] k :=
          Algebra.TensorProduct.productMap α.ofConv β.ofConv
        IsNilpotent ((t - algebraMap k (A ⊗[k] A) (μ t)) * f α β) := by
      intro t α β μ
      refine TensorProduct.induction_on t ?_ ?_ ?_
      · simp
      · intro a b
        have ha : (a - algebraMap k A (α.ofConv a)) * e α |> IsNilpotent := he_nil a α
        have hb : (b - algebraMap k A (β.ofConv b)) * e β |> IsNilpotent := he_nil b β
        let za : A := (a - algebraMap k A (α.ofConv a)) * e α
        let zb : A := (b - algebraMap k A (β.ofConv b)) * e β
        have hae : a * e α = za + algebraMap k A (α.ofConv a) * e α := by
          dsimp only [za]; ring
        have hbe : b * e β = zb + algebraMap k A (β.ofConv b) * e β := by
          dsimp only [zb]; ring
        have hdecomp : (a ⊗ₜ[k] b - algebraMap k (A ⊗[k] A) (μ (a ⊗ₜ[k] b))) * f α β =
            za ⊗ₜ[k] zb + za ⊗ₜ[k] (algebraMap k A (β.ofConv b) * e β) +
            (algebraMap k A (α.ofConv a) * e α) ⊗ₜ[k] zb := by
          have hμ : μ (a ⊗ₜ[k] b) = α.ofConv a * β.ofConv b := rfl
          have halg : algebraMap k (A ⊗[k] A) (α.ofConv a * β.ofConv b) * f α β =
              (algebraMap k A (α.ofConv a) * e α) ⊗ₜ[k]
                (algebraMap k A (β.ofConv b) * e β) := by
            rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
            simp only [f, ← Algebra.smul_def, TensorProduct.smul_tmul', TensorProduct.tmul_smul,
              smul_smul, mul_comm (α.ofConv a) (β.ofConv b)]
          rw [sub_mul, hμ, halg]
          have htm : (a ⊗ₜ[k] b) * f α β = (a * e α) ⊗ₜ[k] (b * e β) :=
            Algebra.TensorProduct.tmul_mul_tmul a (e α) b (e β)
          rw [htm]
          rw [hae, hbe, TensorProduct.add_tmul, TensorProduct.tmul_add, TensorProduct.tmul_add]
          abel
        rw [hdecomp]
        have hnilL : ∀ {x : A} (y : A), IsNilpotent x → IsNilpotent (x ⊗ₜ[k] y) := by
          intro x y ⟨n, hn⟩; refine ⟨n, ?_⟩
          have hp : ∀ m : ℕ, (x ⊗ₜ[k] y : A ⊗[k] A) ^ m = (x ^ m) ⊗ₜ[k] (y ^ m) := by
            intro m; induction m with
            | zero => simp [Algebra.TensorProduct.one_def]
            | succ m ihm => rw [pow_succ, ihm, Algebra.TensorProduct.tmul_mul_tmul, ← pow_succ, ← pow_succ]
          rw [hp n, hn, TensorProduct.zero_tmul]
        have hnilR : ∀ (x : A) {y : A}, IsNilpotent y → IsNilpotent (x ⊗ₜ[k] y) := by
          intro x y ⟨n, hn⟩; refine ⟨n, ?_⟩
          have hp : ∀ m : ℕ, (x ⊗ₜ[k] y : A ⊗[k] A) ^ m = (x ^ m) ⊗ₜ[k] (y ^ m) := by
            intro m; induction m with
            | zero => simp [Algebra.TensorProduct.one_def]
            | succ m ihm => rw [pow_succ, ihm, Algebra.TensorProduct.tmul_mul_tmul, ← pow_succ, ← pow_succ]
          rw [hp n, hn, TensorProduct.tmul_zero]
        exact (Commute.all _ _).isNilpotent_add
          ((Commute.all _ _).isNilpotent_add (hnilL zb ha) (hnilL _ ha)) (hnilR _ hb)
      · intro x y hx hy
        have : (x + y - algebraMap k (A ⊗[k] A) (μ (x + y))) * f α β =
            (x - algebraMap k (A ⊗[k] A) (μ x)) * f α β +
            (y - algebraMap k (A ⊗[k] A) (μ y)) * f α β := by
          rw [map_add, map_add]; ring
        rw [this]; exact (Commute.all _ _).isNilpotent_add hx hy
    have hΔ_idem : comul (R := k) (e χ) * comul (R := k) (e χ) = comul (R := k) (e χ) := by
      change (Bialgebra.comulAlgHom k A) (e χ) * (Bialgebra.comulAlgHom k A) (e χ) =
        (Bialgebra.comulAlgHom k A) (e χ)
      rw [← map_mul, he_idem]
    calc comul (R := k) (e χ) = comul (R := k) (e χ) * 1 := (mul_one _).symm
      _ = comul (R := k) (e χ) * ∑ α : Γ, ∑ β : Γ, f α β := by rw [hf_sum]
      _ = ∑ α : Γ, ∑ β : Γ, comul (R := k) (e χ) * f α β := by
          simp_rw [Finset.mul_sum]
      _ = ∑ α : Γ, ∑ β : Γ, (if α * β = χ then (1 : k) else 0) • f α β := by
          refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
          let u := comul (R := k) (e χ) * f α β
          have huf : u * f α β = u := by dsimp only [u]; rw [mul_assoc, hf_idem]
          have hu : u * u = u := by
            dsimp only [u]
            calc (comul (R := k) (e χ) * f α β) * (comul (R := k) (e χ) * f α β)
                = (comul (R := k) (e χ) * comul (R := k) (e χ)) * (f α β * f α β) := by ring
              _ = u := by rw [hΔ_idem, hf_idem]
          let c : k := if α * β = χ then 1 else 0
          have hc : (Algebra.TensorProduct.productMap α.ofConv β.ofConv)
              (comul (R := k) (e χ)) = c := by
            have hconv : (Algebra.TensorProduct.productMap α.ofConv β.ofConv)
                (comul (R := k) (e χ)) = (α * β).ofConv (e χ) := by
              have hpm : ∀ t : A ⊗[k] A,
                  (Algebra.TensorProduct.productMap α.ofConv β.ofConv) t =
                  LinearMap.mul' k k (TensorProduct.map α.ofConv.toLinearMap
                    β.ofConv.toLinearMap t) := fun t =>
                TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
                  (fun _ _ h1 h2 => by simp [map_add, h1, h2])
              exact hpm _
            rw [hconv, he_eval]
          have hnil : IsNilpotent (u - c • f α β) := by
            rw [Algebra.smul_def, ← hc]
            have : u - algebraMap k (A ⊗[k] A)
                ((Algebra.TensorProduct.productMap α.ofConv β.ofConv) (comul (R := k) (e χ))) *
                f α β =
                (comul (R := k) (e χ) - algebraMap k (A ⊗[k] A)
                  ((Algebra.TensorProduct.productMap α.ofConv β.ofConv)
                    (comul (R := k) (e χ)))) * f α β := by
              dsimp only [u]; ring
            rw [this]; exact htnil (comul (R := k) (e χ)) α β
          exact idempotent_eq_smul_of_nilpotent (hf_idem α β) huf hu hnil
  have hcounit_e : ∀ χ : Γ, counit (R := k) (e χ) = if (1 : Γ) = χ then 1 else 0 := by
    intro χ
    have h1 : (1 : Γ).ofConv = Bialgebra.counitAlgHom k A := rfl
    simpa [h1] using he_eval 1 χ
  -- Construct s : A →ₐc[k] ConstCoord k Γ
  let sAlg : A →ₐ[k] ConstCoord k Γ :=
    (ConstCoord.algEquiv k Γ).symm.toAlgHom.comp (AlgHom.pi (fun χ : Γ => χ.ofConv))
  let s : A →ₐc[k] ConstCoord k Γ := BialgHom.ofAlgHom sAlg
    (AlgHom.ext (fun _ => rfl))
    (AlgHom.ext (fun a => ConstCoord.tensor_ext (fun α β => by
      change ConstCoord.pairEval k Γ α β (TensorProduct.map sAlg.toLinearMap sAlg.toLinearMap
        (comul (R := k) a)) = ConstCoord.pairEval k Γ α β (comul (R := k) (sAlg a))
      rw [ConstCoord.pairEval_comul]
      have hlhs : ∀ t : A ⊗[k] A,
          ConstCoord.pairEval k Γ α β (TensorProduct.map sAlg.toLinearMap sAlg.toLinearMap t) =
          LinearMap.mul' k k (TensorProduct.map α.ofConv.toLinearMap β.ofConv.toLinearMap t) :=
        fun t => TensorProduct.induction_on t (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      exact hlhs (comul (R := k) a))))
  -- Construct π : ConstCoord k Γ →ₐc[k] A
  let πAlg : ConstCoord k Γ →ₐ[k] A :=
    { toFun := fun v => ∑ χ : Γ, v.ofFun χ • e χ
      map_one' := by change ∑ χ : Γ, (1 : k) • e χ = 1; simp [he_sum]
      map_mul' := fun v₁ v₂ => by
        change (∑ χ : Γ, (v₁.ofFun χ * v₂.ofFun χ) • e χ) =
          (∑ ψ : Γ, v₁.ofFun ψ • e ψ) * (∑ χ : Γ, v₂.ofFun χ • e χ)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun χ _ => ?_)
        rw [Finset.sum_mul, Finset.sum_eq_single χ]
        · rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he_idem, smul_smul]
        · intro ψ _ hne
          rw [Algebra.smul_mul_assoc, Algebra.mul_smul_comm, he_orth ψ χ hne, smul_zero, smul_zero]
        · intro h; exact (h (Finset.mem_univ χ)).elim
      map_zero' := by change ∑ χ : Γ, (0 : k) • e χ = 0; simp
      map_add' := fun v₁ v₂ => by
        change (∑ χ : Γ, (v₁.ofFun χ + v₂.ofFun χ) • e χ) = _
        simp [add_smul, Finset.sum_add_distrib]
      commutes' := fun c => by
        change ∑ χ : Γ, c • e χ = algebraMap k A c
        rw [← Finset.smul_sum, he_sum, Algebra.algebraMap_eq_smul_one] }
  let π : ConstCoord k Γ →ₐc[k] A := BialgHom.ofAlgHom πAlg
    (AlgHom.ext (fun v => by
      change counit (R := k) (∑ χ : Γ, v.ofFun χ • e χ) = v.ofFun 1
      simp [map_sum, hcounit_e]))
    (AlgHom.ext (fun v => by
      change TensorProduct.map πAlg.toLinearMap πAlg.toLinearMap (comul (R := k) v) =
        comul (R := k) (∑ χ : Γ, v.ofFun χ • e χ)
      have hrhs : TensorProduct.map πAlg.toLinearMap πAlg.toLinearMap (comul (R := k) v) =
          ∑ α : Γ, ∑ β : Γ, v.ofFun (α * β) • (e α ⊗ₜ[k] e β) := by
        have hπs : ∀ g : Γ, πAlg ⟨Pi.single g (1 : k)⟩ = e g := fun g => by
          change ∑ χ : Γ, (Pi.single g (1 : k) : Γ → k) χ • e χ = e g
          simp [Pi.single_apply]
        change TensorProduct.map πAlg.toLinearMap πAlg.toLinearMap
          ((TensorProduct.congr (ConstCoord.algEquiv k Γ).toLinearEquiv.symm
            (ConstCoord.algEquiv k Γ).toLinearEquiv.symm)
            (∑ α : Γ, ∑ β : Γ, v.ofFun (α * β) • (Pi.single α 1 ⊗ₜ[k] Pi.single β 1))) = _
        simp only [map_sum, LinearMap.map_smul, LinearEquiv.map_smul,
          TensorProduct.congr_tmul, TensorProduct.map_tmul]
        exact Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => by
          change v.ofFun (α * β) • (πAlg ⟨Pi.single α 1⟩ ⊗ₜ[k] πAlg ⟨Pi.single β 1⟩) = _
          rw [hπs, hπs]))
      have hlhs : comul (R := k) (∑ χ : Γ, v.ofFun χ • e χ) =
          ∑ α : Γ, ∑ β : Γ, v.ofFun (α * β) • (e α ⊗ₜ[k] e β) := by
        simp_rw [map_sum, LinearMap.map_smul, hcomul_e, Finset.smul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun α _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun β _ => ?_)
        simp
      exact hrhs.trans hlhs.symm))
  -- Verify s.comp π = id
  have hsπ : s.comp π = BialgHom.id k (ConstCoord k Γ) := BialgHom.ext (fun v => by
    refine congrArg ConstCoord.mk (funext (fun ψ => ?_))
    change ψ.ofConv (∑ χ : Γ, v.ofFun χ • e χ) = v.ofFun ψ
    simp [map_sum, he_eval])
  -- Verify universal factorization of any φ : A →ₐc[k] ConstCoord k Δ through s
  refine ⟨Γ, inferInstance, fΓ, dΓ, s, π, hsπ, ?_⟩
  intro Δ _ _ _ φ
  let ψ : Δ → Γ := fun x => toConv
    (((Pi.evalAlgHom k (fun _ : Δ => k) x).comp (ConstCoord.algEquiv k Δ).toAlgHom).comp φ.toAlgHom)
  have hψ1 : ψ 1 = 1 := WithConv.ext (AlgHom.ext (fun a =>
    CoalgHomClass.counit_comp_apply φ a))
  have hψmul : ∀ x y : Δ, ψ (x * y) = ψ x * ψ y := fun x y =>
    WithConv.ext (AlgHom.ext (fun a => by
      change (φ a).ofFun (x * y) = LinearMap.mul' k k
        (TensorProduct.map (ψ x).ofConv.toLinearMap (ψ y).ofConv.toLinearMap (comul (R := k) a))
      rw [← ConstCoord.pairEval_comul k Δ x y (φ a),
        ← CoalgHomClass.map_comp_comul_apply φ a]
      have h3 : ∀ t : A ⊗[k] A,
          ConstCoord.pairEval k Δ x y
            (TensorProduct.map (φ : A →ₗ[k] ConstCoord k Δ) (φ : A →ₗ[k] ConstCoord k Δ) t) =
          LinearMap.mul' k k
            (TensorProduct.map (ψ x).ofConv.toLinearMap (ψ y).ofConv.toLinearMap t) :=
        fun t => TensorProduct.induction_on t (by simp)
          (fun a₁ a₂ => by simp [ConstCoord.pairEval, piPairEval, ψ])
          (fun _ _ u v => by rw [map_add, map_add, map_add, map_add, u, v])
      exact h3 (comul (R := k) a)))
  let gAlg : ConstCoord k Γ →ₐ[k] ConstCoord k Δ :=
    (ConstCoord.algEquiv k Δ).symm.toAlgHom.comp
      ((AlgHom.pi (fun x : Δ => Pi.evalAlgHom k (fun _ : Γ => k) (ψ x))).comp
        (ConstCoord.algEquiv k Γ).toAlgHom)
  let g : ConstCoord k Γ →ₐc[k] ConstCoord k Δ := BialgHom.ofAlgHom gAlg
    (AlgHom.ext (fun v => show v.ofFun (ψ 1) = v.ofFun 1 by rw [hψ1]))
    (AlgHom.ext (fun v => ConstCoord.tensor_ext (fun x y => by
      change ConstCoord.pairEval k Δ x y (TensorProduct.map gAlg.toLinearMap gAlg.toLinearMap
        (comul (R := k) v)) = ConstCoord.pairEval k Δ x y (comul (R := k) (gAlg v))
      rw [ConstCoord.pairEval_comul]
      change _ = v.ofFun (ψ (x * y))
      rw [hψmul]
      have hlhs : ConstCoord.pairEval k Δ x y
          (TensorProduct.map gAlg.toLinearMap gAlg.toLinearMap (comul (R := k) v)) =
          ConstCoord.pairEval k Γ (ψ x) (ψ y) (comul (R := k) v) :=
        TensorProduct.induction_on (comul (R := k) v) (by simp) (fun _ _ => rfl)
          (fun _ _ h1 h2 => by simp [map_add, h1, h2])
      rw [hlhs, ConstCoord.pairEval_comul])))
  exact ⟨g, BialgHom.ext (fun _ => rfl)⟩

end MO243396Sec2

namespace MO243396Sec35

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits

universe u

/-! ### Section 3A: Computing `Ext^n(T, T)` and Yoneda composition from a projective resolution -/

/-- A non-negative projective resolution `... → P 2 → P 1 → P 0 → T → 0` in `ModuleCat.{u} R`. -/
structure ProjRes {R : Type u} [Ring R] (T : ModuleCat.{u} R) where
  P : ℕ → ModuleCat.{u} R
  proj : ∀ n : ℕ, Projective (P n)
  d : ∀ n : ℕ, P (n + 1) ⟶ P n
  aug : P 0 ⟶ T
  aug_surj : Function.Surjective aug.hom
  d_comp_aug : d 0 ≫ aug = 0
  d_comp_d : ∀ n : ℕ, d (n + 1) ≫ d n = 0
  exact_aug : ∀ x : P 0, aug.hom x = 0 → ∃ y : P 1, (d 0).hom y = x
  exact_d : ∀ (n : ℕ) (x : P (n + 1)), (d n).hom x = 0 → ∃ y : P (n + 2), (d (n + 1)).hom y = x

namespace ProjRes

variable {R : Type u} [Ring R] {T : ModuleCat.{u} R} (res : ProjRes T)

/-- The `n`-th syzygy `Z_n` (`Z_0 = T`, `Z_1 = ker aug`, `Z_{n+2} = ker (d n)`). -/
def Z : ℕ → ModuleCat.{u} R
  | 0 => T
  | 1 => ModuleCat.of R (LinearMap.ker res.aug.hom)
  | n + 2 => ModuleCat.of R (LinearMap.ker (res.d n).hom)

/-- The inclusion `ι_n : Z_{n+1} ⟶ P_n`. -/
def ι : ∀ n : ℕ, res.Z (n + 1) ⟶ res.P n
  | 0 => ModuleCat.ofHom (LinearMap.ker res.aug.hom).subtype
  | n + 1 => ModuleCat.ofHom (LinearMap.ker (res.d n).hom).subtype

/-- The surjection `π_n : P_n ⟶ Z_n`. -/
def π : ∀ n : ℕ, res.P n ⟶ res.Z n
  | 0 => res.aug
  | 1 => ModuleCat.ofHom ((res.d 0).hom.codRestrict (LinearMap.ker res.aug.hom) (fun y =>
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp res.d_comp_aug) y))
  | n + 2 => ModuleCat.ofHom ((res.d (n + 1)).hom.codRestrict (LinearMap.ker (res.d n).hom)
      (fun y => LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp (res.d_comp_d n)) y))

lemma π_comp_ι (n : ℕ) : res.π (n + 1) ≫ res.ι n = res.d n := by
  cases n <;> rfl

lemma ι_comp_π (n : ℕ) : res.ι n ≫ res.π n = 0 := by
  cases n with
  | zero => ext ⟨x, hx⟩; exact hx
  | succ n =>
    cases n with
    | zero => ext ⟨x, hx⟩; exact Subtype.ext hx
    | succ n => ext ⟨x, hx⟩; exact Subtype.ext hx

lemma π_surj (n : ℕ) : Function.Surjective (res.π n).hom := by
  cases n with
  | zero => exact res.aug_surj
  | succ n =>
    cases n with
    | zero => rintro ⟨x, hx⟩; obtain ⟨y, rfl⟩ := res.exact_aug x hx; exact ⟨y, rfl⟩
    | succ n => rintro ⟨x, hx⟩; obtain ⟨y, rfl⟩ := res.exact_d n x hx; exact ⟨y, rfl⟩

/-- The short exact sequence `0 → Z_{n+1} → P_n → Z_n → 0`. -/
abbrev ses (n : ℕ) : ShortComplex (ModuleCat.{u} R) :=
  ShortComplex.mk (res.ι n) (res.π n) (res.ι_comp_π n)

lemma ses_shortExact (n : ℕ) : (res.ses n).ShortExact := by
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
    intro x
    cases n with
    | zero => exact ⟨fun hx => ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, h⟩ => h ▸ hy⟩
    | succ n =>
      cases n with
      | zero => exact ⟨fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
          fun ⟨⟨_, hy⟩, h⟩ => Subtype.ext (h ▸ hy)⟩
      | succ n => exact ⟨fun hx => ⟨⟨x, congrArg Subtype.val hx⟩, rfl⟩,
          fun ⟨⟨_, hy⟩, h⟩ => Subtype.ext (h ▸ hy)⟩
  · rw [ModuleCat.mono_iff_injective]; cases n <;> exact Subtype.val_injective
  · rw [ModuleCat.epi_iff_surjective]; exact res.π_surj n

/-- Iterated connecting class `δ^{(n)} : Ext^n(T, Z_n)`. -/
noncomputable def deltaClass : ∀ n : ℕ, Ext.{u} T (res.Z n) n
  | 0 => Ext.mk₀ (𝟙 T)
  | n + 1 => (deltaClass n).comp (res.ses_shortExact n).extClass rfl

/-- Descend a cocycle `u : P_n ⟶ T` (`d_n ≫ u = 0`) along the surjection `π_n : P_n ⟶ Z_n`. -/
noncomputable def descCocycle {n : ℕ} (u : res.P n ⟶ T) (hu : res.d n ≫ u = 0) :
    res.Z n ⟶ T :=
  have hkill : res.ι n ≫ u = 0 := by
    ext z
    obtain ⟨y, rfl⟩ := res.π_surj (n + 1) z
    have := LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) y
    rwa [← res.π_comp_ι n] at this
  ModuleCat.ofHom
    { toFun := fun z => u.hom (Classical.choose (res.π_surj n z))
      map_add' := fun z₁ z₂ => by
        let y₁ := Classical.choose (res.π_surj n z₁)
        let y₂ := Classical.choose (res.π_surj n z₂)
        let y₁₂ := Classical.choose (res.π_surj n (z₁ + z₂))
        have hdiff : (res.π n).hom (y₁₂ - (y₁ + y₂)) = 0 := by
          rw [map_sub, map_add, Classical.choose_spec (res.π_surj n (z₁ + z₂)),
            Classical.choose_spec (res.π_surj n z₁),
            Classical.choose_spec (res.π_surj n z₂)]
          exact sub_self _
        obtain ⟨w, hw⟩ :=
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
            (res.ses_shortExact n).exact (y₁₂ - (y₁ + y₂))).mp hdiff
        have huw : u.hom (y₁₂ - (y₁ + y₂)) = 0 := by
          rw [← hw]
          exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hkill) w
        rw [map_sub, map_add, sub_eq_zero] at huw
        exact huw
      map_smul' := fun r z => by
        let y := Classical.choose (res.π_surj n z)
        let yr := Classical.choose (res.π_surj n (r • z))
        have hdiff : (res.π n).hom (yr - r • y) = 0 := by
          rw [map_sub, map_smul, Classical.choose_spec (res.π_surj n (r • z)),
            Classical.choose_spec (res.π_surj n z)]
          exact sub_self _
        obtain ⟨w, hw⟩ :=
          ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
            (res.ses_shortExact n).exact (yr - r • y)).mp hdiff
        have huw : u.hom (yr - r • y) = 0 := by
          rw [← hw]
          exact LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hkill) w
        rw [map_sub, map_smul, sub_eq_zero] at huw
        exact huw }

lemma π_comp_descCocycle {n : ℕ} (u : res.P n ⟶ T) (hu : res.d n ≫ u = 0) :
    res.π n ≫ res.descCocycle u hu = u := by
  have : Epi (res.π n) := (res.ses_shortExact n).epi_g
  ext y
  let z := (res.π n).hom y
  let y' := Classical.choose (res.π_surj n z)
  change u.hom y' = u.hom y
  have hdiff : (res.π n).hom (y' - y) = 0 := by
    rw [map_sub, Classical.choose_spec (res.π_surj n z), sub_self]
  obtain ⟨w, hw⟩ :=
    ((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
      (res.ses_shortExact n).exact (y' - y)).mp hdiff
  obtain ⟨v, rfl⟩ := res.π_surj (n + 1) w
  have huv : u.hom (y' - y) = 0 := by
    rw [← hw]
    change (res.π (n + 1) ≫ res.ι n ≫ u).hom v = 0
    rw [← Category.assoc, res.π_comp_ι n, hu]; rfl
  rwa [map_sub, sub_eq_zero] at huv

/-- The `Ext^n(T, T)` class associated to a cocycle `u : P_n ⟶ T`. -/
noncomputable def extOfCocycle {n : ℕ} (u : res.P n ⟶ T) (hu : res.d n ≫ u = 0) :
    Ext.{u} T T n :=
  (res.deltaClass n).comp (Ext.mk₀ (res.descCocycle u hu)) (add_zero n)

/-- Precomposing with `(ses i).extClass` gives a bijection `Ext(Z_{i+1}, T, m+1) ≃ Ext(Z_i, T, m+2)`
and a surjection `Hom(Z_{i+1}, T) ↠ Ext(Z_i, T, 1)` with kernel `ι_i^* Hom(P_i, T)`. -/
lemma extClass_precomp_surj (i m : ℕ) (α : Ext.{u} (res.Z i) T (m + 1)) :
    ∃ β : Ext.{u} (res.Z (i + 1)) T m,
      (res.ses_shortExact i).extClass.comp β (Nat.add_comm 1 m) = α := by
  have : Projective (res.P i) := res.proj i
  have h0 : (Ext.mk₀ (res.π i)).comp α (zero_add (m + 1)) = 0 :=
    Ext.eq_zero_of_projective _
  exact Ext.contravariant_sequence_exact₃ (res.ses_shortExact i) T α h0 (Nat.add_comm 1 m)

lemma extClass_precomp_inj (i m : ℕ) {β₁ β₂ : Ext.{u} (res.Z (i + 1)) T (m + 1)}
    (h : (res.ses_shortExact i).extClass.comp β₁ (Nat.add_comm 1 (m + 1)) =
      (res.ses_shortExact i).extClass.comp β₂ (Nat.add_comm 1 (m + 1))) : β₁ = β₂ := by
  have : Projective (res.P i) := res.proj i
  have hdiff : (res.ses_shortExact i).extClass.comp (β₁ - β₂) (Nat.add_comm 1 (m + 1)) = 0 := by
    rw [sub_eq_add_neg, Ext.comp_add, Ext.comp_neg, h, add_neg_cancel]
  obtain ⟨γ, hγ⟩ := Ext.contravariant_sequence_exact₁ (res.ses_shortExact i) T (β₁ - β₂)
    (Nat.add_comm 1 (m + 1)) hdiff
  have hγ0 : γ = 0 := Ext.eq_zero_of_projective γ
  rw [hγ0, Ext.comp_zero] at hγ
  exact sub_eq_zero.mp hγ.symm

lemma deltaClass_comp_surj_aux : ∀ (i r : ℕ) (γ : Ext.{u} (res.Z i) T r),
    ∃ g : res.Z (i + r) ⟶ T,
      (res.deltaClass i).comp γ rfl =
        (res.deltaClass (i + r)).comp (Ext.mk₀ g) (add_zero (i + r))
  | i, 0, γ => ⟨Ext.homEquiv₀ γ, by rw [Ext.mk₀_homEquiv₀_apply]; rfl⟩
  | i, r + 1, γ => by
    obtain ⟨β, rfl⟩ := res.extClass_precomp_surj i r γ
    obtain ⟨g, hg⟩ := deltaClass_comp_surj_aux (i + 1) r β
    have hadd : i + 1 + r = i + (r + 1) := by omega
    refine ⟨hadd ▸ g, ?_⟩
    rw [← Ext.comp_assoc (res.deltaClass i) (res.ses_shortExact i).extClass β
      rfl (Nat.add_comm 1 r) (by omega)]
    change (res.deltaClass (i + 1)).comp β (by omega) = _
    have hrec : ∀ (q : ℕ) (hq : i + 1 + r = q) (g₀ : res.Z (i + 1 + r) ⟶ T),
        (res.deltaClass (i + 1)).comp β rfl =
          (res.deltaClass (i + 1 + r)).comp (Ext.mk₀ g₀) (add_zero (i + 1 + r)) →
        (res.deltaClass (i + 1)).comp β hq =
          (res.deltaClass q).comp (Ext.mk₀ (hq ▸ g₀)) (add_zero q) := by
      rintro _ rfl g₀ h; exact h
    exact hrec (i + (r + 1)) hadd g hg

lemma deltaClass_comp_surj (n : ℕ) (α : Ext.{u} T T n) :
    ∃ g : res.Z n ⟶ T, (res.deltaClass n).comp (Ext.mk₀ g) (add_zero n) = α := by
  obtain ⟨g, hg⟩ := res.deltaClass_comp_surj_aux 0 n α
  have hrec : ∀ (q : ℕ) (hq : 0 + n = q) (g₀ : res.Z (0 + n) ⟶ T),
      (res.deltaClass 0).comp α rfl =
        (res.deltaClass (0 + n)).comp (Ext.mk₀ g₀) (add_zero (0 + n)) →
      ∃ g' : res.Z q ⟶ T, (res.deltaClass q).comp (Ext.mk₀ g') (add_zero q) =
        (res.deltaClass 0).comp α hq := by
    rintro _ rfl g₀ h; exact ⟨g₀, h.symm⟩
  obtain ⟨g', hg'⟩ := hrec n (zero_add n) g hg
  exact ⟨g', hg'.trans α.mk₀_id_comp⟩

/-- Every `α : Ext^n(T, T)` is represented by a cocycle `u : P_n ⟶ T`. -/
lemma extOfCocycle_surj (n : ℕ) (α : Ext.{u} T T n) :
    ∃ (u : res.P n ⟶ T) (hu : res.d n ≫ u = 0), res.extOfCocycle u hu = α := by
  obtain ⟨g, hg⟩ := res.deltaClass_comp_surj n α
  have hdu : res.d n ≫ (res.π n ≫ g) = 0 := by
    rw [← res.π_comp_ι n, Category.assoc, ← Category.assoc (res.ι n), res.ι_comp_π n,
      zero_comp, comp_zero]
  refine ⟨res.π n ≫ g, hdu, ?_⟩
  have hdesc : res.descCocycle (res.π n ≫ g) hdu = g := by
    have : Epi (res.π n) := (res.ses_shortExact n).epi_g
    exact (cancel_epi (res.π n)).mp (res.π_comp_descCocycle _ hdu)
  dsimp only [extOfCocycle]; rwa [hdesc]

lemma deltaClass_peel : ∀ (i r : ℕ) (β : Ext.{u} (res.Z i) T (r + 1)),
    (res.deltaClass i).comp β rfl = 0 → β = 0
  | 0, r, β, hβ => by
    have hrec : ∀ (q : ℕ) (hq : 0 + (r + 1) = q),
        (Ext.mk₀ (𝟙 T)).comp β rfl = 0 → (Ext.mk₀ (𝟙 T)).comp β hq = 0 := by
      rintro _ rfl h; exact h
    exact β.mk₀_id_comp.symm.trans (hrec (r + 1) (zero_add (r + 1)) hβ)
  | i + 1, r, β, hβ => by
    change ((res.deltaClass i).comp (res.ses_shortExact i).extClass rfl).comp β rfl = 0 at hβ
    rw [Ext.comp_assoc (res.deltaClass i) (res.ses_shortExact i).extClass β
      rfl (Nat.add_comm 1 (r + 1)) (by omega)] at hβ
    have h1 : (res.ses_shortExact i).extClass.comp β (Nat.add_comm 1 (r + 1)) = 0 :=
      deltaClass_peel i (r + 1) _ (by
        have hrec : ∀ (q : ℕ) (hq : i + (r + 2) = q)
            (γ : Ext.{u} (res.Z i) T (r + 2)),
            (res.deltaClass i).comp γ hq = 0 → (res.deltaClass i).comp γ rfl = 0 := by
          rintro _ rfl _ h; exact h
        exact hrec (i + 1 + (r + 1)) (by omega) _ hβ)
    exact res.extClass_precomp_inj i r
      (h1.trans (Ext.comp_zero _ T (r + 1) (r + 2) (Nat.add_comm 1 (r + 1))).symm)

/-- Exact characterization of vanishing of `extOfCocycle u hu` for `n = m + 1 ≥ 1`: it vanishes if
and only if `u = d_m ≫ w` for some `w : P_m ⟶ T`. -/
lemma extOfCocycle_eq_zero_iff (m : ℕ) (u : res.P (m + 1) ⟶ T) (hu : res.d (m + 1) ≫ u = 0) :
    res.extOfCocycle u hu = 0 ↔ ∃ w : res.P m ⟶ T, res.d m ≫ w = u := by
  let g : res.Z (m + 1) ⟶ T := res.descCocycle u hu
  have hπg : res.π (m + 1) ≫ g = u := res.π_comp_descCocycle u hu
  have hred : (res.deltaClass (m + 1)).comp (Ext.mk₀ g) (add_zero (m + 1)) = 0 ↔
      (res.ses_shortExact m).extClass.comp (Ext.mk₀ g) (add_zero 1) = 0 := by
    constructor
    · intro h0
      change ((res.deltaClass m).comp (res.ses_shortExact m).extClass rfl).comp
        (Ext.mk₀ g) (add_zero (m + 1)) = 0 at h0
      rw [Ext.comp_assoc (res.deltaClass m) (res.ses_shortExact m).extClass (Ext.mk₀ g)
        rfl (add_zero 1) rfl] at h0
      exact res.deltaClass_peel m 0 _ h0
    · intro h0
      change ((res.deltaClass m).comp (res.ses_shortExact m).extClass rfl).comp
        (Ext.mk₀ g) (add_zero (m + 1)) = 0
      rw [Ext.comp_assoc (res.deltaClass m) (res.ses_shortExact m).extClass (Ext.mk₀ g)
        rfl (add_zero 1) rfl, h0, Ext.comp_zero]
  change (res.deltaClass (m + 1)).comp (Ext.mk₀ g) (add_zero (m + 1)) = 0 ↔ _
  rw [hred]
  constructor
  · intro h0
    obtain ⟨w₀, hw₀⟩ := Ext.contravariant_sequence_exact₁ (res.ses_shortExact m) T (Ext.mk₀ g)
      (add_zero 1) h0
    refine ⟨Ext.homEquiv₀ w₀, ?_⟩
    have h1 : Ext.mk₀ (res.ι m ≫ Ext.homEquiv₀ w₀) = Ext.mk₀ g := by
      rw [← Ext.mk₀_comp_mk₀, Ext.mk₀_homEquiv₀_apply]; exact hw₀
    have h2 : res.ι m ≫ Ext.homEquiv₀ w₀ = g := (Ext.mk₀_bijective _ _).1 h1
    rw [← res.π_comp_ι m, Category.assoc, h2, hπg]
  · rintro ⟨w, hw⟩
    have hιw : res.ι m ≫ w = g := by
      have : Epi (res.π (m + 1)) := (res.ses_shortExact (m + 1)).epi_g
      apply (cancel_epi (res.π (m + 1))).mp
      rw [← Category.assoc, res.π_comp_ι m, hw, hπg]
    rw [← hιw, ← Ext.mk₀_comp_mk₀]
    exact (res.ses_shortExact m).extClass_comp_assoc (Ext.mk₀ w)

/-- Yoneda composition via chain-map lifting: if `f : ∀ i, P (a + i) ⟶ P i` lifts a cocycle
`u : P a ⟶ T` (`f 0 ≫ aug = u` and `d (a + i) ≫ f i = f (i + 1) ≫ d i`), then for any cocycle
`v : P b ⟶ T`, `(extOfCocycle u).comp (extOfCocycle v) = extOfCocycle (f b ≫ v)`. -/
lemma extOfCocycle_comp {a b : ℕ}
    (u : res.P a ⟶ T) (hu : res.d a ≫ u = 0)
    (v : res.P b ⟶ T) (hv : res.d b ≫ v = 0)
    (f : ∀ i : ℕ, res.P (a + i) ⟶ res.P i)
    (hf0 : f 0 ≫ res.aug = u)
    (hfd : ∀ i : ℕ, res.d (a + i) ≫ f i = f (i + 1) ≫ res.d i) :
    (res.extOfCocycle u hu).comp (res.extOfCocycle v hv) rfl =
      res.extOfCocycle (f b ≫ v)
        (by rw [← Category.assoc, hfd b, Category.assoc, hv, comp_zero]) := by
  have hg1 : ∀ i : ℕ, ∃ gi : res.Z (a + (i + 1)) ⟶ res.Z (i + 1),
      gi ≫ res.ι i = res.ι (a + i) ≫ f i := fun i => by
    have hcomp0 : (res.ι (a + i) ≫ f i) ≫ res.π i = 0 := by
      have : Epi (res.π (a + i + 1)) := (res.ses_shortExact (a + i + 1)).epi_g
      apply (cancel_epi (res.π (a + i + 1))).mp
      rw [comp_zero, ← Category.assoc, ← Category.assoc, res.π_comp_ι (a + i)]
      cases i with
      | zero =>
        change (res.d a ≫ f 0) ≫ res.aug = 0
        rw [Category.assoc, hf0, hu]
      | succ i =>
        rw [hfd (i + 1), Category.assoc, ← res.π_comp_ι (i + 1),
          Category.assoc (res.π (i + 1 + 1)), res.ι_comp_π (i + 1), comp_zero, comp_zero]
    let liftFun : res.Z (a + (i + 1)) → res.Z (i + 1) := fun z =>
      Classical.choose (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (res.ses_shortExact i).exact ((res.ι (a + i) ≫ f i).hom z)).mp
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp0) z))
    have hlift : ∀ z : res.Z (a + (i + 1)),
        (res.ι i).hom (liftFun z) = (res.ι (a + i) ≫ f i).hom z := fun z =>
      Classical.choose_spec (((ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
        (res.ses_shortExact i).exact ((res.ι (a + i) ≫ f i).hom z)).mp
        (LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hcomp0) z))
    have hadd' : ∀ z₁ z₂ : res.Z (a + (i + 1)), liftFun (z₁ + z₂) = liftFun z₁ + liftFun z₂ :=
      fun z₁ z₂ => (ModuleCat.mono_iff_injective (res.ι i)).mp (res.ses_shortExact i).mono_f (by
        rw [hlift, (res.ι i).hom.map_add, hlift, hlift, (res.ι (a + i) ≫ f i).hom.map_add])
    have hsmul' : ∀ (r : R) (z : res.Z (a + (i + 1))), liftFun (r • z) = r • liftFun z :=
      fun r z => (ModuleCat.mono_iff_injective (res.ι i)).mp (res.ses_shortExact i).mono_f (by
        rw [hlift, (res.ι i).hom.map_smul, hlift, (res.ι (a + i) ≫ f i).hom.map_smul])
    refine ⟨ModuleCat.ofHom { toFun := liftFun, map_add' := hadd', map_smul' := hsmul' }, ?_⟩
    ext z; exact hlift z
  let g : ∀ i : ℕ, res.Z (a + i) ⟶ res.Z i
    | 0 => res.descCocycle u hu
    | i + 1 => Classical.choose (hg1 i)
  have hιg : ∀ i : ℕ, g (i + 1) ≫ res.ι i = res.ι (a + i) ≫ f i :=
    fun i => Classical.choose_spec (hg1 i)
  have hπg : ∀ i : ℕ, f i ≫ res.π i = res.π (a + i) ≫ g i := by
    intro i; cases i with
    | zero => exact hf0.trans (res.π_comp_descCocycle u hu).symm
    | succ i =>
      have : Mono (res.ι i) := (res.ses_shortExact i).mono_f
      apply (cancel_mono (res.ι i)).mp
      have hπa : res.π (a + (i + 1)) ≫ res.ι (a + i) = res.d (a + i) := res.π_comp_ι (a + i)
      rw [Category.assoc, Category.assoc, hιg i, res.π_comp_ι i, ← Category.assoc, hπa, hfd i]
  have hnat : ∀ i : ℕ,
      (res.ses_shortExact (a + i)).extClass.comp (Ext.mk₀ (g (i + 1))) (add_zero 1) =
        (Ext.mk₀ (g i)).comp (res.ses_shortExact i).extClass (zero_add 1) := fun i =>
    ShortComplex.ShortExact.extClass_naturality (res.ses_shortExact (a + i))
      (res.ses_shortExact i)
      { τ₁ := g (i + 1), τ₂ := f i, τ₃ := g i,
        comm₁₂ := hιg i, comm₂₃ := hπg i }
  have hind : ∀ i : ℕ,
      (res.deltaClass (a + i)).comp (Ext.mk₀ (g i)) (add_zero (a + i)) =
        (res.extOfCocycle u hu).comp (res.deltaClass i) rfl := by
    intro i; induction i with
    | zero => exact (res.extOfCocycle u hu).comp_mk₀_id.symm
    | succ i ihi =>
      change ((res.deltaClass (a + i)).comp (res.ses_shortExact (a + i)).extClass rfl).comp
          (Ext.mk₀ (g (i + 1))) (add_zero (a + i + 1)) =
        (res.extOfCocycle u hu).comp
          ((res.deltaClass i).comp (res.ses_shortExact i).extClass rfl) rfl
      rw [← Ext.comp_assoc (res.extOfCocycle u hu) (res.deltaClass i)
        (res.ses_shortExact i).extClass rfl rfl rfl, ← ihi,
        Ext.comp_assoc (res.deltaClass (a + i)) (Ext.mk₀ (g i)) (res.ses_shortExact i).extClass
          (add_zero (a + i)) (zero_add 1) rfl, ← hnat i,
        ← Ext.comp_assoc (res.deltaClass (a + i)) (res.ses_shortExact (a + i)).extClass
          (Ext.mk₀ (g (i + 1))) rfl (add_zero 1) (add_zero (a + i + 1))]
  have hdesc_fb : res.descCocycle (f b ≫ v)
      (by rw [← Category.assoc, hfd b, Category.assoc, hv, comp_zero]) =
      g b ≫ res.descCocycle v hv := by
    have : Epi (res.π (a + b)) := (res.ses_shortExact (a + b)).epi_g
    apply (cancel_epi (res.π (a + b))).mp
    rw [res.π_comp_descCocycle, ← Category.assoc, ← hπg b, Category.assoc, res.π_comp_descCocycle]
  dsimp only [extOfCocycle]
  rw [hdesc_fb, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc (res.deltaClass (a + b)) (Ext.mk₀ (g b)) (Ext.mk₀ (res.descCocycle v hv))
      (add_zero (a + b)) (zero_add 0) (add_zero (a + b)),
    hind b,
    Ext.comp_assoc (res.extOfCocycle u hu) (res.deltaClass b) (Ext.mk₀ (res.descCocycle v hv))
      rfl (add_zero b) rfl]
  rfl

end ProjRes

/-! ### Section 3B: Homogeneous bar resolution, cup product, and odd-degree square-zero -/

/-- Augmentation `ε : MonoidAlgebra k Γ →+* k` sending `single g c ↦ c`. -/
noncomputable def monoidAug (k Γ : Type u) [CommRing k] [Monoid Γ] :
    MonoidAlgebra k Γ →+* k :=
  MonoidAlgebra.liftNCRingHom (RingHom.id k)
    ({ toFun := fun _ => (1 : k), map_one' := rfl,
       map_mul' := fun _ _ => (mul_one 1).symm } : Γ →* k)
    (fun _ _ => mul_comm _ _)

lemma monoidAug_single (k Γ : Type u) [CommRing k] [Monoid Γ] (g : Γ) (c : k) :
    monoidAug k Γ (MonoidAlgebra.single g c) = c := by
  simp [monoidAug, MonoidAlgebra.liftNCRingHom]

/-- Promote a `k`-linear `Γ`-representation to a ring hom `MonoidAlgebra k Γ →+* End_k V`. -/
noncomputable def liftRep {k Γ : Type u} [CommRing k] [Monoid Γ]
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : Γ →* Module.End k V) :
    MonoidAlgebra k Γ →+* Module.End k V :=
  MonoidAlgebra.liftNCRingHom (Algebra.ofId k (Module.End k V)).toRingHom ρ
    (fun _ _ => Algebra.commutes _ _)

lemma liftRep_single {k Γ : Type u} [CommRing k] [Monoid Γ]
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : Γ →* Module.End k V) (g : Γ) (c : k) :
    liftRep ρ (MonoidAlgebra.single g c) = c • ρ g := by
  simp [liftRep, Algebra.smul_def]

/-- Trivial left `MonoidAlgebra k Γ`-module `k`. -/
noncomputable def trivMonoidMod (k Γ : Type u) [CommRing k] [Monoid Γ] :
    ModuleCat.{u} (MonoidAlgebra k Γ) :=
  letI : Module (MonoidAlgebra k Γ) k := Module.compHom k (monoidAug k Γ)
  ModuleCat.of (MonoidAlgebra k Γ) k

/-- Diagonal left translation `g • x = fun i => g * x i` on homogeneous `m`-tuples. -/
def gShift {Γ : Type u} [Group Γ] {m : ℕ} (g : Γ) (x : Fin m → Γ) : Fin m → Γ :=
  fun i => g * x i

lemma gShift_one {Γ : Type u} [Group Γ] {m : ℕ} (x : Fin m → Γ) : gShift 1 x = x := by
  funext i; exact one_mul (x i)

lemma gShift_mul {Γ : Type u} [Group Γ] {m : ℕ} (g₁ g₂ : Γ) (x : Fin m → Γ) :
    gShift (g₁ * g₂) x = gShift g₁ (gShift g₂ x) := by
  funext i; exact mul_assoc g₁ g₂ (x i)

/-- The `Γ`-action on degree-`n` homogeneous bar chains `((Fin (n + 1) → Γ) →₀ k)`. -/
noncomputable def barRep (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    Γ →* Module.End k ((Fin (n + 1) → Γ) →₀ k) where
  toFun g := Finsupp.lmapDomain k k (gShift g)
  map_one' := Finsupp.lhom_ext' (fun x => LinearMap.ext_ring (by simp [gShift_one]))
  map_mul' g₁ g₂ := Finsupp.lhom_ext' (fun x => LinearMap.ext_ring (by simp [gShift_mul]))

/-- Left `MonoidAlgebra k Γ`-module obtained from a `k`-linear left `Γ`-representation. -/
noncomputable def repToMod {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] (ρ : Γ →* Module.End k V) :
    ModuleCat.{u} (MonoidAlgebra k Γ) :=
  letI : Module (MonoidAlgebra k Γ) V := Module.compHom V (liftRep ρ)
  ModuleCat.of (MonoidAlgebra k Γ) V

/-- Promote a `Γ`-equivariant `k`-linear map between `Γ`-representations to a morphism in
`ModuleCat (MonoidAlgebra k Γ)`. -/
noncomputable def repHom {k Γ : Type u} [CommRing k] [Group Γ]
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρV : Γ →* Module.End k V} {ρW : Γ →* Module.End k W}
    (L : V →ₗ[k] W) (hL : ∀ (g : Γ) (v : V), L (ρV g v) = ρW g (L v)) :
    repToMod ρV ⟶ repToMod ρW :=
  have hsmul : ∀ (r : MonoidAlgebra k Γ) (v : V),
      L ((liftRep ρV r) v) = (liftRep ρW r) (L v) := fun r v =>
    MonoidAlgebra.induction_linear r (by simp)
      (fun r₁ r₂ h₁ h₂ => by
        rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂])
      (fun g c => by
        rw [liftRep_single, liftRep_single, LinearMap.smul_apply, LinearMap.smul_apply,
          L.map_smul, hL g v])
  letI : Module (MonoidAlgebra k Γ) V := Module.compHom V (liftRep ρV)
  letI : Module (MonoidAlgebra k Γ) W := Module.compHom W (liftRep ρW)
  ModuleCat.ofHom (X := repToMod ρV) (Y := repToMod ρW)
    { toFun := L, map_add' := L.map_add, map_smul' := hsmul }

/-- Promote a `Γ`-invariant `k`-linear functional `V →ₗ[k] k` to `repToMod ρV ⟶ trivMonoidMod k Γ`. -/
noncomputable def repToTriv {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (L : V →ₗ[k] k) (hL : ∀ (g : Γ) (v : V), L (ρV g v) = L v) :
    repToMod ρV ⟶ trivMonoidMod k Γ :=
  have hsmul : ∀ (r : MonoidAlgebra k Γ) (v : V),
      L ((liftRep ρV r) v) = monoidAug k Γ r * L v := fun r v =>
    MonoidAlgebra.induction_linear r (by simp)
      (fun r₁ r₂ h₁ h₂ => by
        rw [map_add, LinearMap.add_apply, L.map_add, map_add, add_mul, h₁, h₂])
      (fun g c => by
        rw [liftRep_single, LinearMap.smul_apply, L.map_smul, hL g v, monoidAug_single,
          smul_eq_mul])
  letI : Module (MonoidAlgebra k Γ) V := Module.compHom V (liftRep ρV)
  letI : Module (MonoidAlgebra k Γ) k := Module.compHom k (monoidAug k Γ)
  ModuleCat.ofHom (X := repToMod ρV) (Y := trivMonoidMod k Γ)
    { toFun := L, map_add' := L.map_add, map_smul' := hsmul }

lemma repHom_apply {k Γ : Type u} [CommRing k] [Group Γ]
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρV : Γ →* Module.End k V} {ρW : Γ →* Module.End k W}
    (L : V →ₗ[k] W) (hL : ∀ (g : Γ) (v : V), L (ρV g v) = ρW g (L v)) (v : V) :
    (repHom L hL).hom v = L v := rfl

lemma repToTriv_apply {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (L : V →ₗ[k] k) (hL : ∀ (g : Γ) (v : V), L (ρV g v) = L v) (v : V) :
    (repToTriv L hL).hom v = L v := rfl

lemma repHom_ext {k Γ : Type u} [CommRing k] [Group Γ]
    {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
    {ρV : Γ →* Module.End k V} {ρW : Γ →* Module.End k W}
    {f₁ f₂ : repToMod ρV ⟶ repToMod ρW} (h : ∀ v : V, (f₁.hom v : W) = f₂.hom v) : f₁ = f₂ :=
  ModuleCat.hom_ext (LinearMap.ext (fun (v : repToMod ρV) => h v))

lemma repToTriv_ext {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    {f₁ f₂ : repToMod ρV ⟶ trivMonoidMod k Γ} (h : ∀ v : V, (f₁.hom v : k) = f₂.hom v) :
    f₁ = f₂ :=
  ModuleCat.hom_ext (LinearMap.ext (fun (v : repToMod ρV) => h v))

/-- Forgetful `k`-linear evaluation of a morphism `repToMod ρV ⟶ trivMonoidMod k Γ`. -/
noncomputable def evalTriv {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (u : repToMod ρV ⟶ trivMonoidMod k Γ) (v : V) : k :=
  u.hom v

lemma evalTriv_add {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (u : repToMod ρV ⟶ trivMonoidMod k Γ) (v₁ v₂ : V) :
    evalTriv u (v₁ + v₂) = evalTriv u v₁ + evalTriv u v₂ :=
  u.hom.map_add (v₁ : repToMod ρV) (v₂ : repToMod ρV)

lemma evalTriv_zero {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (u : repToMod ρV ⟶ trivMonoidMod k Γ) : evalTriv u 0 = 0 :=
  u.hom.map_zero

lemma triv_inv_of_hom {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (u : repToMod ρV ⟶ trivMonoidMod k Γ) (g : Γ) (v : V) :
    evalTriv u (ρV g v) = evalTriv u v := by
  have h : evalTriv u ((liftRep ρV (MonoidAlgebra.single g (1 : k))) v) =
      monoidAug k Γ (MonoidAlgebra.single g 1) * evalTriv u v :=
    u.hom.map_smul (MonoidAlgebra.single g (1 : k)) (v : repToMod ρV)
  simpa [liftRep_single, monoidAug_single] using h

lemma triv_klinear_of_hom {k Γ : Type u} [CommRing k] [Group Γ]
    {V : Type u} [AddCommGroup V] [Module k V] {ρV : Γ →* Module.End k V}
    (u : repToMod ρV ⟶ trivMonoidMod k Γ) (c : k) (v : V) :
    evalTriv u (c • v) = c * evalTriv u v := by
  have h : evalTriv u ((liftRep ρV (MonoidAlgebra.single (1 : Γ) c)) v) =
      monoidAug k Γ (MonoidAlgebra.single 1 c) * evalTriv u v :=
    u.hom.map_smul (MonoidAlgebra.single (1 : Γ) c) (v : repToMod ρV)
  simpa [liftRep_single, monoidAug_single] using h

lemma finsuppLift_single {k X M : Type u} [CommRing k] [AddCommGroup M] [Module k M]
    (f : X → M) (x : X) (c : k) :
    (Finsupp.lift M k X f) (Finsupp.single x c) = c • f x :=
  (Finsupp.sum_single_index (zero_smul k _))

lemma finsuppLift_single_one {k X M : Type u} [CommRing k] [AddCommGroup M] [Module k M]
    (f : X → M) (x : X) :
    (Finsupp.lift M k X f) (Finsupp.single x (1 : k)) = f x := by
  rw [finsuppLift_single, one_smul]

lemma barRep_single (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) (g : Γ)
    (x : Fin (n + 1) → Γ) (c : k) :
    barRep k Γ n g (Finsupp.single x c) = Finsupp.single (gShift g x) c :=
  Finsupp.mapDomain_single

/-- Degree-`n` homogeneous bar module `P_n(Γ)`. -/
noncomputable abbrev barModObj (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    ModuleCat.{u} (MonoidAlgebra k Γ) :=
  repToMod (barRep k Γ n)

lemma barModObj_projective (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    Projective (barModObj k Γ n) := by
  let R := MonoidAlgebra k Γ
  let V := (Fin (n + 1) → Γ) →₀ k
  let toFreeK : V →ₗ[k] ((Fin n → Γ) →₀ R) :=
    Finsupp.lift ((Fin n → Γ) →₀ R) k (Fin (n + 1) → Γ) (fun x =>
      Finsupp.single (fun j : Fin n => (x 0)⁻¹ * x j.succ) (MonoidAlgebra.single (x 0) 1))
  have hto_single : ∀ (x : Fin (n + 1) → Γ) (d : k),
      toFreeK (Finsupp.single x d) =
        Finsupp.single (fun j : Fin n => (x 0)⁻¹ * x j.succ) (MonoidAlgebra.single (x 0) d) :=
    fun x d => by
      rw [finsuppLift_single, Finsupp.smul_single, MonoidAlgebra.smul_single', mul_one]
  have hto_smul : ∀ (r : R) (v : V),
      toFreeK ((liftRep (barRep k Γ n) r) v) = r • toFreeK v := fun r v => by
    refine MonoidAlgebra.induction_linear r (by simp)
      (fun r₁ r₂ h₁ h₂ => by rw [map_add, LinearMap.add_apply, map_add, h₁, h₂, add_smul])
      (fun g c => ?_)
    refine Finsupp.induction_linear v (by simp)
      (fun v₁ v₂ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, map_add, smul_add]) (fun x d => ?_)
    rw [liftRep_single, LinearMap.smul_apply, barRep_single, Finsupp.smul_single',
      hto_single, hto_single]
    have htail : (fun j : Fin n => (g * x 0)⁻¹ * (g * x j.succ)) =
        (fun j : Fin n => (x 0)⁻¹ * x j.succ) := by
      funext j; rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    dsimp only [gShift]
    rw [htail, Finsupp.smul_single, smul_eq_mul, MonoidAlgebra.single_mul_single]
  let toFree : (barModObj k Γ n) →ₗ[R] ((Fin n → Γ) →₀ R) :=
    { toFun := toFreeK, map_add' := toFreeK.map_add, map_smul' := hto_smul }
  let fromFree : ((Fin n → Γ) →₀ R) →ₗ[R] (barModObj k Γ n) :=
    Finsupp.linearCombination R (fun h : Fin n → Γ =>
      (show barModObj k Γ n from Finsupp.single (Fin.cons 1 h) (1 : k)))
  have hfrom_single : ∀ (h : Fin n → Γ) (r : R),
      fromFree (Finsupp.single h r) =
        r • (show barModObj k Γ n from Finsupp.single (Fin.cons 1 h) (1 : k)) :=
    fun h r => Finsupp.linearCombination_single (R := R) r h
  have hleft : ∀ v : barModObj k Γ n, fromFree (toFree v) = v := fun v => by
    refine Finsupp.induction_linear (v : V)
      (by change fromFree (toFreeK 0) = 0; rw [toFreeK.map_zero, fromFree.map_zero])
      (fun a b ha hb => by
        change fromFree (toFreeK (a + b)) = a + b
        rw [toFreeK.map_add, fromFree.map_add]; exact congrArg₂ (· + ·) ha hb)
      (fun x c => ?_)
    change fromFree (toFreeK (Finsupp.single x c)) = Finsupp.single x c
    rw [hto_single, hfrom_single]
    change (liftRep (barRep k Γ n) (MonoidAlgebra.single (x 0) c))
      (Finsupp.single (Fin.cons 1 (fun j : Fin n => (x 0)⁻¹ * x j.succ)) (1 : k)) =
      Finsupp.single x c
    rw [liftRep_single, LinearMap.smul_apply, barRep_single, Finsupp.smul_single', mul_one]
    congr 1; funext i; refine Fin.cases (mul_one _) (fun j => mul_inv_cancel_left _ _) i
  have hright : ∀ w : (Fin n → Γ) →₀ R, toFree (fromFree w) = w := fun w => by
    refine Finsupp.induction_linear w (by simp)
      (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂]) (fun h r => ?_)
    rw [hfrom_single, toFree.map_smul]
    have h2 : toFreeK (Finsupp.single (Fin.cons (1 : Γ) h) (1 : k)) = Finsupp.single h 1 := by
      rw [hto_single]
      have ht : (fun j : Fin n =>
          ((Fin.cons (1 : Γ) h : Fin (n + 1) → Γ) 0)⁻¹ *
            (Fin.cons (1 : Γ) h : Fin (n + 1) → Γ) j.succ) = h := by
        funext j; rw [Fin.cons_zero, Fin.cons_succ, inv_one, one_mul]
      have h0' : (Fin.cons (1 : Γ) h : Fin (n + 1) → Γ) 0 = 1 := rfl
      rw [ht, h0']; rfl
    change r • toFreeK (Finsupp.single (Fin.cons (1 : Γ) h) (1 : k)) = Finsupp.single h r
    rw [h2, Finsupp.smul_single, smul_eq_mul, mul_one]
  let e : (barModObj k Γ n) ≃ₗ[R] ((Fin n → Γ) →₀ R) :=
    { toFree with invFun := fromFree, left_inv := hleft, right_inv := hright }
  have : Module.Projective R (barModObj k Γ n) :=
    Module.Projective.of_basis ((Finsupp.basisSingleOne : Module.Basis (Fin n → Γ) R _).map e.symm)
  exact ModuleCat.projective_of_categoryTheory_projective _

/-- Degree-`n` bar differential `B_{n+1} →ₗ[k] B_n`. -/
noncomputable def barDLin (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    ((Fin (n + 2) → Γ) →₀ k) →ₗ[k] ((Fin (n + 1) → Γ) →₀ k) :=
  Finsupp.lift _ k _ (fun x =>
    ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • Finsupp.single (x ∘ i.succAbove) (1 : k))

lemma barDLin_single (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) (x : Fin (n + 2) → Γ) :
    barDLin k Γ n (Finsupp.single x 1) =
      ∑ i : Fin (n + 2), ((-1 : k) ^ (i : ℕ)) • Finsupp.single (x ∘ i.succAbove) (1 : k) :=
  finsuppLift_single_one _ x

lemma barDLin_equiv (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) (g : Γ)
    (v : (Fin (n + 2) → Γ) →₀ k) :
    barDLin k Γ n (barRep k Γ (n + 1) g v) = barRep k Γ n g (barDLin k Γ n v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [barRep_single, barDLin_single, barDLin_single, map_sum]
  exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, barRep_single]; rfl)

/-- Bar augmentation `B_0 →ₗ[k] k`. -/
noncomputable def barAugLin (k Γ : Type u) [CommRing k] [Group Γ] :
    ((Fin 1 → Γ) →₀ k) →ₗ[k] k :=
  Finsupp.lift k k _ (fun _ => (1 : k))

lemma barAugLin_single (k Γ : Type u) [CommRing k] [Group Γ] (x : Fin 1 → Γ) :
    barAugLin k Γ (Finsupp.single x 1) = 1 := by simp [barAugLin]

/-- `k`-linear contracting homotopy `s_n : B_n →ₗ[k] B_{n+1}` sending `[x] ↦ [1, x]`. -/
noncomputable def barSLin (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    ((Fin (n + 1) → Γ) →₀ k) →ₗ[k] ((Fin (n + 2) → Γ) →₀ k) :=
  Finsupp.lift _ k _ (fun x => Finsupp.single (Fin.cons 1 x) (1 : k))

lemma barSLin_single (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) (x : Fin (n + 1) → Γ) :
    barSLin k Γ n (Finsupp.single x 1) = Finsupp.single (Fin.cons 1 x) (1 : k) := by
  simp [barSLin]

lemma barD_barS_zero (k Γ : Type u) [CommRing k] [Group Γ] (v : (Fin 1 → Γ) →₀ k) :
    barDLin k Γ 0 (barSLin k Γ 0 v) =
      v - barAugLin k Γ v • Finsupp.single (fun _ => (1 : Γ)) (1 : k) := by
  refine Finsupp.induction_linear v (by simp)
    (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, map_add, add_smul]; abel) (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, smul_eq_mul, mul_smul,
    ← smul_sub]
  congr 1
  rw [barSLin_single, barDLin_single, barAugLin_single, one_smul, Fin.sum_univ_two]
  have h0 : Fin.cons (1 : Γ) x ∘ (0 : Fin 2).succAbove = x := by funext i; simp
  have h1 : Fin.cons (1 : Γ) x ∘ (1 : Fin 2).succAbove = (fun _ => (1 : Γ)) := by
    funext i; rw [Fin.eq_zero i]; rfl
  rw [h0, h1]; simp [sub_eq_add_neg]

lemma barD_barS_succ (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ)
    (v : (Fin (n + 2) → Γ) →₀ k) :
    barDLin k Γ (n + 1) (barSLin k Γ (n + 1) v) + barSLin k Γ n (barDLin k Γ n v) = v := by
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by
      simp only [map_add]
      calc (barDLin k Γ (n + 1) (barSLin k Γ (n + 1) a) +
              barDLin k Γ (n + 1) (barSLin k Γ (n + 1) b)) +
            (barSLin k Γ n (barDLin k Γ n a) + barSLin k Γ n (barDLin k Γ n b))
          = (barDLin k Γ (n + 1) (barSLin k Γ (n + 1) a) + barSLin k Γ n (barDLin k Γ n a)) +
            (barDLin k Γ (n + 1) (barSLin k Γ (n + 1) b) + barSLin k Γ n (barDLin k Γ n b)) := by
            abel
        _ = a + b := by rw [ha, hb])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul, ← smul_add]
  congr 1
  rw [barSLin_single, barDLin_single, barDLin_single, Fin.sum_univ_succ, map_sum]
  have h0 : Fin.cons (1 : Γ) x ∘ (0 : Fin (n + 3)).succAbove = x := by funext i; rfl
  have hsucc : ∀ j : Fin (n + 2),
      Fin.cons (1 : Γ) x ∘ j.succ.succAbove = Fin.cons (1 : Γ) (x ∘ j.succAbove) := fun j => by
    funext r; refine Fin.cases rfl (fun t => ?_) r
    have hss : j.succ.succAbove t.succ = (j.succAbove t).succ := Fin.succ_succAbove_succ j t
    dsimp only [Function.comp_apply]
    rw [hss, Fin.cons_succ, Fin.cons_succ]; rfl
  simp only [Fin.val_zero, pow_zero, one_smul, h0, Fin.val_succ, hsucc, LinearMap.map_smul,
    barSLin_single]
  refine (add_assoc (Finsupp.single x (1 : k)) _ _).trans
    ((congrArg (Finsupp.single x (1 : k) + ·) ?_).trans (add_zero _))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero (fun j _ => by rw [pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel])

lemma barAugLin_comp_barDLin (k Γ : Type u) [CommRing k] [Group Γ] (v : (Fin 2 → Γ) →₀ k) :
    barAugLin k Γ (barDLin k Γ 0 v) = 0 := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, barDLin_single, Fin.sum_univ_two]
  simp [barAugLin_single]

lemma barDLin_comp_barDLin (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ)
    (v : (Fin (n + 3) → Γ) →₀ k) :
    barDLin k Γ n (barDLin k Γ (n + 1) v) = 0 := by
  induction n with
  | zero =>
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun x c => ?_)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul]
    suffices h1 : barDLin k Γ 0 (barDLin k Γ 1 (Finsupp.single x 1)) = 0 by rw [h1, smul_zero]
    let y : Fin 2 → Γ := fun j => (x 0)⁻¹ * x j.succ
    have hx : Finsupp.single x (1 : k) = barRep k Γ 2 (x 0) (barSLin k Γ 1 (Finsupp.single y 1)) := by
      rw [barSLin_single, barRep_single]
      congr 1; funext i; refine Fin.cases (mul_one _).symm (fun j => (mul_inv_cancel_left _ _).symm) i
    rw [hx, barDLin_equiv, barDLin_equiv]
    have hds := eq_sub_of_add_eq (barD_barS_succ k Γ 0 (Finsupp.single y 1))
    rw [hds, map_sub, barD_barS_zero, barAugLin_comp_barDLin, zero_smul, sub_zero, sub_self,
      map_zero]
  | succ n ihn =>
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun x c => ?_)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul]
    suffices h1 : barDLin k Γ (n + 1) (barDLin k Γ (n + 2) (Finsupp.single x 1)) = 0 by
      rw [h1, smul_zero]
    let y : Fin (n + 3) → Γ := fun j => (x 0)⁻¹ * x j.succ
    have hx : Finsupp.single x (1 : k) =
        barRep k Γ (n + 3) (x 0) (barSLin k Γ (n + 2) (Finsupp.single y 1)) := by
      rw [barSLin_single, barRep_single]
      congr 1; funext i; refine Fin.cases (mul_one _).symm (fun j => (mul_inv_cancel_left _ _).symm) i
    rw [hx, barDLin_equiv, barDLin_equiv]
    have hds := eq_sub_of_add_eq (barD_barS_succ k Γ (n + 1) (Finsupp.single y 1))
    have hds' := eq_sub_of_add_eq (barD_barS_succ k Γ n (barDLin k Γ (n + 1) (Finsupp.single y 1)))
    rw [hds, map_sub, hds', ihn, map_zero, sub_zero, sub_self, map_zero]

/-- The homogeneous bar projective resolution of `trivMonoidMod k Γ`. -/
noncomputable abbrev barProjRes (k Γ : Type u) [CommRing k] [Group Γ] :
    ProjRes (trivMonoidMod k Γ) where
  P n := barModObj k Γ n
  proj n := barModObj_projective k Γ n
  d n := repHom (barDLin k Γ n) (barDLin_equiv k Γ n)
  aug := repToTriv (barAugLin k Γ) (fun g v => by
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun x c => by
        rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, barRep_single]
        congr 1; exact (barAugLin_single k Γ _).trans (barAugLin_single k Γ _).symm))
  aug_surj c := let c' : k := c
    ⟨(show barModObj k Γ 0 from Finsupp.single (fun _ => (1 : Γ)) c'), by
      change barAugLin k Γ (Finsupp.single (fun _ => (1 : Γ)) c') = c'
      rw [← Finsupp.smul_single_one _ c', map_smul, barAugLin_single, smul_eq_mul, mul_one]⟩
  d_comp_aug := repToTriv_ext (barAugLin_comp_barDLin k Γ)
  d_comp_d n := repHom_ext (barDLin_comp_barDLin k Γ n)
  exact_aug x hx := let x' : (Fin 1 → Γ) →₀ k := x
    ⟨barSLin k Γ 0 x', (barD_barS_zero k Γ x').trans (by
      have hx' : barAugLin k Γ x' = 0 := hx
      rw [hx', zero_smul, sub_zero])⟩
  exact_d n x hx := ⟨barSLin k Γ (n + 1) x, by
    have hx' : barDLin k Γ n x = 0 := hx
    have h := barD_barS_succ k Γ n x
    rw [hx', map_zero, add_zero] at h
    exact h⟩

/-- Front `(i + 1)`-tuple `(x_0, ..., x_i)` and back `(a + 1)`-tuple `(x_i, ..., x_{i+a})`. -/
def frontTuple {Γ : Type u} (a i : ℕ) (x : Fin (a + i + 1) → Γ) : Fin (i + 1) → Γ :=
  fun r => x ⟨r.1, by omega⟩

def backTuple {Γ : Type u} (a i : ℕ) (x : Fin (a + i + 1) → Γ) : Fin (a + 1) → Γ :=
  fun s => x ⟨i + s.1, by omega⟩

/-- Alexander–Whitney chain-map lift `f_i : B_{a+i} ⟶ B_i` of a bar `a`-cocycle `u`. -/
noncomputable def awLift {k Γ : Type u} [CommRing k] [Group Γ] {a : ℕ}
    (u : barModObj k Γ a ⟶ trivMonoidMod k Γ) (i : ℕ) :
    barModObj k Γ (a + i) ⟶ barModObj k Γ i :=
  repHom
    (Finsupp.lift _ k _ (fun x =>
      evalTriv u (Finsupp.single (backTuple a i x) (1 : k)) •
        Finsupp.single (frontTuple a i x) (1 : k)))
    (fun g v => by
      refine Finsupp.induction_linear v (by simp)
        (fun _ _ h₁ h₂ => by rw [map_add, map_add, map_add, map_add, h₁, h₂])
        (fun x c => by
          rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul, barRep_single]
          congr 1
          rw [finsuppLift_single_one, finsuppLift_single_one]
          have hinv : evalTriv u (Finsupp.single (gShift g (backTuple a i x)) (1 : k)) =
              evalTriv u (Finsupp.single (backTuple a i x) (1 : k)) :=
            (congrArg (evalTriv u) (barRep_single k Γ a g _ 1)).symm.trans
              (triv_inv_of_hom u g (Finsupp.single (backTuple a i x) (1 : k)))
          have hbg : backTuple a i (gShift g x) = gShift g (backTuple a i x) := rfl
          have hfg : frontTuple a i (gShift g x) = gShift g (frontTuple a i x) := rfl
          rw [hbg, hfg, hinv, LinearMap.map_smul, barRep_single]))

lemma awLift_zero {k Γ : Type u} [CommRing k] [Group Γ] {a : ℕ}
    (u : barModObj k Γ a ⟶ trivMonoidMod k Γ) :
    awLift u 0 ≫ (barProjRes k Γ).aug = u := by
  refine repToTriv_ext (fun v => ?_)
  refine Finsupp.induction_linear v (by
      exact (map_zero (awLift u 0 ≫ (barProjRes k Γ).aug).hom).trans (evalTriv_zero u).symm)
    (fun a₁ a₂ h₁ h₂ => by
      exact ((awLift u 0 ≫ (barProjRes k Γ).aug).hom.map_add a₁ a₂).trans
        ((congrArg₂ (· + ·) h₁ h₂).trans (evalTriv_add u a₁ a₂).symm))
    (fun x c => ?_)
  change barAugLin k Γ ((Finsupp.lift _ k _ _) (Finsupp.single x c)) = evalTriv u (Finsupp.single x c)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, triv_klinear_of_hom, smul_eq_mul]
  congr 1
  rw [finsuppLift_single_one, map_smul, barAugLin_single, smul_eq_mul, mul_one]
  have hb : backTuple a 0 x = x := by funext s; simp [backTuple]
  rw [hb]

lemma awLift_comm {k Γ : Type u} [CommRing k] [Group Γ] {a : ℕ}
    (u : barModObj k Γ a ⟶ trivMonoidMod k Γ) (hu : (barProjRes k Γ).d a ≫ u = 0) (i : ℕ) :
    (barProjRes k Γ).d (a + i) ≫ awLift u i = awLift u (i + 1) ≫ (barProjRes k Γ).d i := by
  refine repHom_ext (fun v => ?_)
  let L := fun j => Finsupp.lift ((Fin (j + 1) → Γ) →₀ k) k (Fin (a + j + 1) → Γ) (fun z =>
    evalTriv u (Finsupp.single (backTuple a j z) 1) • Finsupp.single (frontTuple a j z) (1 : k))
  change L i (barDLin k Γ (a + i) v) = barDLin k Γ i (L (i + 1) v)
  refine Finsupp.induction_linear v (by simp)
    (fun _ _ h₁ h₂ => by simp only [map_add, h₁, h₂]) (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
  congr 1
  let xf : Fin (i + 1) → Γ := fun q => x ⟨q.1, by omega⟩
  -- Split LHS sum over Fin (a + i + 2) into t.1 ≤ i (i + 1 terms) and t.1 ≥ i + 1 (a + 1 terms)
  have hcast : a + i + 2 = (i + 1) + (a + 1) := by omega
  rw [barDLin_single, map_sum]
  have hsplit : (∑ t : Fin (a + i + 2),
      L i (((-1 : k) ^ (t : ℕ)) • Finsupp.single (x ∘ t.succAbove) 1)) =
      (∑ r : Fin (i + 1), ((-1 : k) ^ (r : ℕ)) •
        (evalTriv u (Finsupp.single (backTuple a (i + 1) x) 1) •
          Finsupp.single (frontTuple a (i + 1) x ∘ r.castSucc.succAbove) (1 : k))) +
      (∑ s : Fin (a + 1), ((-1 : k) ^ (i + 1 + (s : ℕ))) •
        (evalTriv u (Finsupp.single ((fun q : Fin (a + 2) => x ⟨i + q.1, by omega⟩) ∘
            s.succ.succAbove) 1) •
          Finsupp.single xf (1 : k))) := by
    let e : Fin ((i + 1) + (a + 1)) ≃ Fin (a + i + 2) := finCongr hcast.symm
    rw [← Equiv.sum_comp e, Fin.sum_univ_add]
    congr 1
    · refine Finset.sum_congr rfl (fun r _ => ?_)
      rw [map_smul]
      congr 1
      · rw [finsuppLift_single_one]
        refine congrArg₂ (· • ·) (congrArg (fun t => evalTriv u (Finsupp.single t 1)) ?_)
          (congrArg (fun t => Finsupp.single t (1 : k)) ?_)
        · funext q; dsimp only [backTuple, Function.comp_apply]
          have hle : (e (Fin.castAdd (a + 1) r)).1 ≤ i + q.1 := by
            change r.1 ≤ i + q.1; omega
          congr 1; apply Fin.ext
          change ((e (Fin.castAdd (a + 1) r)).succAbove ⟨i + q.1, by omega⟩).1 = i + 1 + q.1
          rw [Fin.succAbove_of_le_castSucc _ _ (Fin.le_def.mpr hle)]
          change i + q.1 + 1 = i + 1 + q.1; omega
        · funext q; dsimp only [frontTuple, Function.comp_apply]
          congr 1; apply Fin.ext
          by_cases hlt : q.1 < r.1
          · have h1 : (⟨q.1, by omega⟩ : Fin (a + i + 1)).castSucc <
                e (Fin.castAdd (a + 1) r) := Fin.lt_def.mpr hlt
            have h2 : q.castSucc < r.castSucc := Fin.lt_def.mpr hlt
            rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
          · have hle : r.1 ≤ q.1 := Nat.le_of_not_lt hlt
            have h1 : e (Fin.castAdd (a + 1) r) ≤
                (⟨q.1, by omega⟩ : Fin (a + i + 1)).castSucc := Fin.le_def.mpr hle
            have h2 : r.castSucc ≤ q.castSucc := Fin.le_def.mpr hle
            rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl
    · refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [map_smul]
      congr 1
      rw [finsuppLift_single_one]
      refine congrArg₂ (· • ·) (congrArg (fun t => evalTriv u (Finsupp.single t 1)) ?_)
        (congrArg (fun t => Finsupp.single t (1 : k)) ?_)
      · funext q; dsimp only [backTuple, Function.comp_apply]
        congr 1; apply Fin.ext
        by_cases hlt : q.1 < s.1 + 1
        · have h1 : (⟨i + q.1, by omega⟩ : Fin (a + i + 1)).castSucc <
              e (Fin.natAdd (i + 1) s) := Fin.lt_def.mpr (by change i + q.1 < i + 1 + s.1; omega)
          have h2 : q.castSucc < s.succ := Fin.lt_def.mpr hlt
          rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
        · have hle : s.1 + 1 ≤ q.1 := Nat.le_of_not_lt hlt
          have h1 : e (Fin.natAdd (i + 1) s) ≤
              (⟨i + q.1, by omega⟩ : Fin (a + i + 1)).castSucc :=
            Fin.le_def.mpr (by change i + 1 + s.1 ≤ i + q.1; omega)
          have h2 : s.succ ≤ q.castSucc := Fin.le_def.mpr hle
          rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
          change i + q.1 + 1 = i + (q.1 + 1); omega
      · funext q; dsimp only [frontTuple, xf, Function.comp_apply]
        congr 1; apply Fin.ext
        have h1 : (⟨q.1, by omega⟩ : Fin (a + i + 1)).castSucc <
            e (Fin.natAdd (i + 1) s) := Fin.lt_def.mpr (by change q.1 < i + 1 + s.1; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ h1]; rfl
  rw [hsplit]
  -- Use cocycle condition (d a ≫ u) on y = fun q => x (i + q)
  let y : Fin (a + 2) → Γ := fun q => x ⟨i + q.1, by omega⟩
  have hcoc : evalTriv u (barDLin k Γ a (Finsupp.single y 1)) = 0 :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Finsupp.single y 1)
  have hcoc' : (∑ q : Fin (a + 2), (-1 : k) ^ (q : ℕ) *
      evalTriv u (Finsupp.single (y ∘ q.succAbove) 1)) = 0 := by
    rw [barDLin_single] at hcoc
    have hs : ∀ t : Finset (Fin (a + 2)),
        evalTriv u (∑ q ∈ t, ((-1 : k) ^ (q : ℕ)) • Finsupp.single (y ∘ q.succAbove) 1) =
          ∑ q ∈ t, (-1 : k) ^ (q : ℕ) * evalTriv u (Finsupp.single (y ∘ q.succAbove) 1) :=
      fun t => by
        classical
        refine Finset.induction_on t (evalTriv_zero u) (fun q s hqs ihs => by
          rw [Finset.sum_insert hqs, Finset.sum_insert hqs, evalTriv_add, ihs,
            triv_klinear_of_hom])
    exact (hs Finset.univ).symm.trans hcoc
  rw [Fin.sum_univ_succ] at hcoc'
  simp only [Fin.val_zero, pow_zero, one_mul, Fin.val_succ] at hcoc'
  have hy0' : y ∘ (0 : Fin (a + 2)).succAbove = backTuple a (i + 1) x := by
    funext q; dsimp only [y, backTuple, Function.comp_apply]; congr 1; apply Fin.ext
    change i + (q.1 + 1) = i + 1 + q.1; omega
  rw [hy0'] at hcoc'
  have htail_eq : (∑ s : Fin (a + 1), ((-1 : k) ^ (i + 1 + (s : ℕ))) •
      (evalTriv u (Finsupp.single (y ∘ s.succ.succAbove) 1) • Finsupp.single xf (1 : k))) =
      ((-1 : k) ^ (i + 1)) • (evalTriv u (Finsupp.single (backTuple a (i + 1) x) 1) •
        Finsupp.single xf (1 : k)) := by
    have h1 : (∑ s : Fin (a + 1), ((-1 : k) ^ (i + 1 + (s : ℕ))) •
        (evalTriv u (Finsupp.single (y ∘ s.succ.succAbove) 1) •
          Finsupp.single xf (1 : k))) =
        ((-1 : k) ^ i * ∑ s : Fin (a + 1), (-1 : k) ^ ((s : ℕ) + 1) *
          evalTriv u (Finsupp.single (y ∘ s.succ.succAbove) 1)) •
          Finsupp.single xf (1 : k) := by
      rw [Finset.mul_sum, Finset.sum_smul]
      refine Finset.sum_congr rfl (fun s _ => ?_)
      rw [smul_smul]; congr 1
      have hexp : i + 1 + (s : ℕ) = i + ((s : ℕ) + 1) := by omega
      rw [hexp, pow_add, mul_assoc]
    rw [h1, smul_smul]; congr 1
    have hsum_neg : (∑ s : Fin (a + 1), (-1 : k) ^ ((s : ℕ) + 1) *
        evalTriv u (Finsupp.single (y ∘ s.succ.succAbove) 1)) =
        -evalTriv u (Finsupp.single (backTuple a (i + 1) x) 1) := eq_neg_of_add_eq_zero_right hcoc'
    rw [hsum_neg, pow_succ]; ring
  change _ + (∑ s : Fin (a + 1), ((-1 : k) ^ (i + 1 + (s : ℕ))) •
      (evalTriv u (Finsupp.single (y ∘ s.succ.succAbove) 1) • Finsupp.single xf (1 : k))) = _
  rw [htail_eq]
  have hrhs : barDLin k Γ i (L (i + 1) (Finsupp.single x 1)) =
      evalTriv u (Finsupp.single (backTuple a (i + 1) x) 1) •
        barDLin k Γ i (Finsupp.single (frontTuple a (i + 1) x) 1) := by
    dsimp only [L]; rw [finsuppLift_single_one, LinearMap.map_smul]
  rw [hrhs, barDLin_single]; conv_rhs => rw [Fin.sum_univ_castSucc, smul_add, Finset.smul_sum]
  congr 1
  · exact Finset.sum_congr rfl (fun r _ => by rw [smul_comm]; rfl)
  · rw [smul_comm, Fin.val_last]
    have hlast : frontTuple a (i + 1) x ∘ (Fin.last (i + 1)).succAbove = xf := by
      funext q; rw [Function.comp_apply, Fin.succAbove_last]; rfl
    rw [hlast]

/-! #### Total bar square `Q_* = Tot(B_* ⊗_k B_*)` and diagonal homotopy `Δ ~ τ ∘ Δ` -/

/-- Basis index of `Q_m = ⨁_{p + q = m} B_p ⊗_k B_q`. -/
abbrev QIdx (Γ : Type u) (m : ℕ) : Type u :=
  Σ p : Fin (m + 1), (Fin (p.1 + 1) → Γ) × (Fin (m - p.1 + 1) → Γ)

def qShift {Γ : Type u} [Group Γ] {m : ℕ} (g : Γ) (z : QIdx Γ m) : QIdx Γ m :=
  ⟨z.1, gShift g z.2.1, gShift g z.2.2⟩

noncomputable def qRep (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    Γ →* Module.End k (QIdx Γ m →₀ k) where
  toFun g := Finsupp.lmapDomain k k (qShift g)
  map_one' := Finsupp.lhom_ext' (fun z => LinearMap.ext_ring (by
    rcases z with ⟨p, x, y⟩
    have hq : qShift 1 (⟨p, x, y⟩ : QIdx Γ m) = ⟨p, x, y⟩ := by
      dsimp only [qShift]; rw [gShift_one, gShift_one]
    change Finsupp.mapDomain (qShift 1) (Finsupp.single (⟨p, x, y⟩ : QIdx Γ m) (1 : k)) =
      Finsupp.single (⟨p, x, y⟩ : QIdx Γ m) (1 : k)
    rw [Finsupp.mapDomain_single, hq]))
  map_mul' g₁ g₂ := Finsupp.lhom_ext' (fun z => LinearMap.ext_ring (by
    rcases z with ⟨p, x, y⟩
    have hq : qShift (g₁ * g₂) (⟨p, x, y⟩ : QIdx Γ m) =
        qShift g₁ (qShift g₂ ⟨p, x, y⟩) := by
      dsimp only [qShift]; rw [gShift_mul, gShift_mul]
    change Finsupp.mapDomain (qShift (g₁ * g₂)) (Finsupp.single (⟨p, x, y⟩ : QIdx Γ m) (1 : k)) =
      Finsupp.mapDomain (qShift g₁)
        (Finsupp.mapDomain (qShift g₂) (Finsupp.single (⟨p, x, y⟩ : QIdx Γ m) (1 : k)))
    rw [Finsupp.mapDomain_single, Finsupp.mapDomain_single, Finsupp.mapDomain_single, hq]))

lemma qRep_single (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (g : Γ) (z : QIdx Γ m) (c : k) :
    qRep k Γ m g (Finsupp.single z c) = Finsupp.single (qShift g z) c :=
  Finsupp.mapDomain_single

/-- Horizontal differential on a basis element of `Q_{m+1}`. -/
noncomputable def qDHor (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (z : QIdx Γ (m + 1)) :
    QIdx Γ m →₀ k :=
  if hp : 0 < z.1.1 then
    ∑ i : Fin (z.1.1 + 1), ((-1 : k) ^ (i : ℕ)) •
      Finsupp.single (⟨⟨z.1.1 - 1, Nat.sub_lt_right_of_lt_add hp z.1.2⟩,
        fun r => z.2.1 (i.succAbove (Fin.cast (Nat.sub_add_cancel hp) r)),
        fun s => z.2.2 (Fin.cast (by
          change m - (z.1.1 - 1) + 1 = m + 1 - z.1.1 + 1
          have := z.1.2; omega) s)⟩ : QIdx Γ m) (1 : k)
  else 0

/-- Vertical differential on a basis element of `Q_{m+1}`. -/
noncomputable def qDVer (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (z : QIdx Γ (m + 1)) :
    QIdx Γ m →₀ k :=
  if hq : z.1.1 ≤ m then
    ∑ j : Fin (m + 1 - z.1.1 + 1), ((-1 : k) ^ (z.1.1 + (j : ℕ))) •
      Finsupp.single (⟨⟨z.1.1, Nat.lt_succ_of_le hq⟩, z.2.1,
        fun s => z.2.2 (j.succAbove (Fin.cast (by
          change m - z.1.1 + 1 = m + 1 - z.1.1; omega) s))⟩ : QIdx Γ m) (1 : k)
  else 0

/-- Total differential `qD m : Q_{m+1} →ₗ[k] Q_m`. -/
noncomputable def qD (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    (QIdx Γ (m + 1) →₀ k) →ₗ[k] (QIdx Γ m →₀ k) :=
  Finsupp.lift _ k _ (fun z => qDHor k Γ m z + qDVer k Γ m z)

lemma qD_single (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (z : QIdx Γ (m + 1)) :
    qD k Γ m (Finsupp.single z (1 : k)) = qDHor k Γ m z + qDVer k Γ m z :=
  finsuppLift_single_one _ z

lemma qD_equiv (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (g : Γ) (v : QIdx Γ (m + 1) →₀ k) :
    qD k Γ m (qRep k Γ (m + 1) g v) = qRep k Γ m g (qD k Γ m v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun z c => ?_)
  rw [← Finsupp.smul_single_one z c, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rcases z with ⟨p, x, y⟩
  rw [qRep_single, qD_single, qD_single, map_add]; dsimp only [qShift]; congr 1
  · dsimp only [qDHor]; split_ifs
    · rw [map_sum]; exact Finset.sum_congr rfl (fun i _ => by rw [map_smul, qRep_single]; rfl)
    · simp
  · dsimp only [qDVer]; split_ifs
    · rw [map_sum]; exact Finset.sum_congr rfl (fun j _ => by rw [map_smul, qRep_single]; rfl)
    · simp

/-- `k`-linear contracting homotopy `qS m : Q_m →ₗ[k] Q_{m+1}`. -/
noncomputable def qS (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    (QIdx Γ m →₀ k) →ₗ[k] (QIdx Γ (m + 1) →₀ k) :=
  Finsupp.lift _ k _ (fun z =>
    Finsupp.single (⟨⟨z.1.1 + 1, Nat.succ_lt_succ z.1.2⟩, Fin.cons 1 z.2.1,
      fun s => z.2.2 (Fin.cast (by
        change m + 1 - (z.1.1 + 1) + 1 = m - z.1.1 + 1; omega) s)⟩ : QIdx Γ (m + 1)) (1 : k) +
    if h0 : z.1.1 = 0 then
      Finsupp.single (⟨0, fun _ => 1,
        Fin.cons 1 (fun s : Fin (m + 1) => z.2.2 (Fin.cast (by rw [h0, Nat.sub_zero]) s))⟩ :
        QIdx Γ (m + 1)) (1 : k)
    else 0)

lemma qS_single (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (z : QIdx Γ m) :
    qS k Γ m (Finsupp.single z (1 : k)) =
      Finsupp.single (⟨⟨z.1.1 + 1, Nat.succ_lt_succ z.1.2⟩, Fin.cons 1 z.2.1,
        fun s => z.2.2 (Fin.cast (by
          change m + 1 - (z.1.1 + 1) + 1 = m - z.1.1 + 1; omega) s)⟩ : QIdx Γ (m + 1)) (1 : k) +
      if h0 : z.1.1 = 0 then
        Finsupp.single (⟨0, fun _ => 1,
          Fin.cons 1 (fun s : Fin (m + 1) => z.2.2 (Fin.cast (by rw [h0, Nat.sub_zero]) s))⟩ :
          QIdx Γ (m + 1)) (1 : k)
      else 0 :=
  finsuppLift_single_one _ z

lemma qD_qS_zero (k Γ : Type u) [CommRing k] [Group Γ] (z : QIdx Γ 0) :
    qD k Γ 0 (qS k Γ 0 (Finsupp.single z (1 : k))) =
      Finsupp.single z (1 : k) - Finsupp.single ⟨0, fun _ => 1, fun _ => 1⟩ (1 : k) := by
  rcases z with ⟨p, x, y⟩
  have hp0 : p = 0 := Fin.eq_zero p
  subst hp0
  have h1 : qS k Γ 0 (Finsupp.single (⟨0, x, y⟩ : QIdx Γ 0) (1 : k)) =
      Finsupp.single (⟨1, Fin.cons 1 x, y⟩ : QIdx Γ 1) (1 : k) +
      Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 y⟩ : QIdx Γ 1) (1 : k) := by
    rw [qS_single]; dsimp only
    have h0v : ((0 : Fin 1) : ℕ) = 0 := rfl
    rw [dif_pos h0v]; rfl
  rw [h1, map_add]
  have ha : qD k Γ 0 (Finsupp.single (⟨1, Fin.cons 1 x, y⟩ : QIdx Γ 1) (1 : k)) =
      Finsupp.single (⟨0, x, y⟩ : QIdx Γ 0) (1 : k) -
      Finsupp.single (⟨0, fun _ => 1, y⟩ : QIdx Γ 0) (1 : k) := by
    rw [qD_single]
    have hv : qDVer k Γ 0 ⟨1, Fin.cons 1 x, y⟩ = 0 := by simp [qDVer]
    rw [hv, add_zero]; dsimp only [qDHor]
    have h1pos : 0 < ((1 : Fin 2) : ℕ) := Nat.zero_lt_one
    rw [dif_pos h1pos]
    exact (Fin.sum_univ_two _).trans (by
      have ht0 : (fun r : Fin 1 => (Fin.cons (1 : Γ) x : Fin 2 → Γ)
          ((0 : Fin 2).succAbove r)) = x := by funext r; rw [Fin.eq_zero r]; rfl
      have ht1 : (fun r : Fin 1 => (Fin.cons (1 : Γ) x : Fin 2 → Γ)
          ((1 : Fin 2).succAbove r)) = (fun _ => 1) := by funext r; rw [Fin.eq_zero r]; rfl
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        sub_eq_add_neg]
      exact congrArg₂ (· + ·) (congrArg (Finsupp.single · 1) (by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ht0 rfl))))
        (congrArg (- ·) (congrArg (Finsupp.single · 1) (by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ht1 rfl))))))
  have hb : qD k Γ 0 (Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 y⟩ : QIdx Γ 1) (1 : k)) =
      Finsupp.single (⟨0, fun _ => 1, y⟩ : QIdx Γ 0) (1 : k) -
      Finsupp.single (⟨0, fun _ => 1, fun _ => 1⟩ : QIdx Γ 0) (1 : k) := by
    rw [qD_single]
    have hh : qDHor k Γ 0 ⟨0, fun _ => 1, Fin.cons 1 y⟩ = 0 := by simp [qDHor]
    rw [hh, zero_add]; dsimp only [qDVer]
    have h0le : ((0 : Fin 2) : ℕ) ≤ 0 := Nat.zero_le 0
    rw [dif_pos h0le]
    exact (Fin.sum_univ_two _).trans (by
      have ht0 : (fun s : Fin 1 => (Fin.cons (1 : Γ) y : Fin 2 → Γ)
          ((0 : Fin 2).succAbove s)) = y := by funext s; rw [Fin.eq_zero s]; rfl
      have ht1 : (fun s : Fin 1 => (Fin.cons (1 : Γ) y : Fin 2 → Γ)
          ((1 : Fin 2).succAbove s)) = (fun _ => 1) := by funext s; rw [Fin.eq_zero s]; rfl
      simp only [Fin.val_zero, zero_add, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
        sub_eq_add_neg]
      exact congrArg₂ (· + ·) (congrArg (Finsupp.single · 1) (by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ht0))))
        (congrArg (- ·) (congrArg (Finsupp.single · 1) (by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext rfl ht1))))))
  rw [ha, hb]; abel

lemma qD_qS_succ (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (v : QIdx Γ (m + 1) →₀ k) :
    qD k Γ (m + 1) (qS k Γ (m + 1) v) + qS k Γ m (qD k Γ m v) = v := by
  refine Finsupp.induction_linear v (by simp)
    (fun a b ha hb => by
      simp only [map_add]
      calc (qD k Γ (m + 1) (qS k Γ (m + 1) a) + qD k Γ (m + 1) (qS k Γ (m + 1) b)) +
            (qS k Γ m (qD k Γ m a) + qS k Γ m (qD k Γ m b))
          = (qD k Γ (m + 1) (qS k Γ (m + 1) a) + qS k Γ m (qD k Γ m a)) +
            (qD k Γ (m + 1) (qS k Γ (m + 1) b) + qS k Γ m (qD k Γ m b)) := by abel
        _ = a + b := by rw [ha, hb])
    (fun z c => ?_)
  rw [← Finsupp.smul_single_one z c, map_smul, map_smul, map_smul, map_smul, ← smul_add]
  congr 1
  rcases z with ⟨p, x, y⟩
  let w1 : QIdx Γ (m + 2) :=
    ⟨⟨p.1 + 1, Nat.succ_lt_succ p.2⟩, Fin.cons 1 x,
      fun s => y (Fin.cast (by change m + 2 - (p.1 + 1) + 1 = m + 1 - p.1 + 1; omega) s)⟩
  by_cases hp0 : p.1 = 0
  · -- Case p = 0
    have hpeq : p = 0 := Fin.ext hp0
    subst hpeq
    have hqs : qS k Γ (m + 1) (Finsupp.single (⟨0, x, y⟩ : QIdx Γ (m + 1)) 1) =
        Finsupp.single w1 1 +
        Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 y⟩ : QIdx Γ (m + 2)) 1 := by
      rw [qS_single]; simp [w1]
    rw [hqs, map_add]
    -- qD(w1) = ([x,y] - [1,y]) - ∑_j (-1)^j [cons 1 x, y ∘ j]
    have hdw1 : qD k Γ (m + 1) (Finsupp.single w1 (1 : k)) =
        (Finsupp.single (⟨0, x, y⟩ : QIdx Γ (m + 1)) (1 : k) -
         Finsupp.single (⟨0, fun _ => 1, y⟩ : QIdx Γ (m + 1)) (1 : k)) +
        ∑ j : Fin (m + 2), ((-1 : k) ^ (1 + (j : ℕ))) •
          Finsupp.single (⟨⟨1, by omega⟩, Fin.cons 1 x, y ∘ j.succAbove⟩ : QIdx Γ (m + 1))
            (1 : k) := by
      rw [qD_single]
      refine congrArg₂ (· + ·) ?_ ?_
      · dsimp only [qDHor, w1]
        have h1pos : 0 < ((0 : Fin (m + 2)) : ℕ) + 1 := Nat.zero_lt_one
        rw [dif_pos h1pos]
        refine (Fin.sum_univ_two _).trans ?_
        simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_one, pow_one, neg_smul,
          sub_eq_add_neg]
        have ht0 : (fun r : Fin 1 => (Fin.cons (1 : Γ) x : Fin 2 → Γ)
            ((0 : Fin 2).succAbove r)) = x := by funext r; rw [Fin.eq_zero r]; rfl
        have ht1 : (fun r : Fin 1 => (Fin.cons (1 : Γ) x : Fin 2 → Γ)
            ((1 : Fin 2).succAbove r)) = (fun _ => 1) := by funext r; rw [Fin.eq_zero r]; rfl
        exact congrArg₂ (· + ·) (congrArg (Finsupp.single · 1)
            (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext ht0 rfl))))
          (congrArg (- ·) (congrArg (Finsupp.single · 1)
            (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext ht1 rfl)))))
      · dsimp only [qDVer, w1]
        rw [dif_pos (show ((0 : Fin (m + 2)) : ℕ) + 1 ≤ m + 1 from Nat.succ_le_succ (Nat.zero_le m))]
        rfl
    have hdw2 : qD k Γ (m + 1)
        (Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 y⟩ : QIdx Γ (m + 2)) (1 : k)) =
        Finsupp.single (⟨0, fun _ => 1, y⟩ : QIdx Γ (m + 1)) (1 : k) +
        ∑ j : Fin (m + 2), ((-1 : k) ^ ((j : ℕ) + 1)) •
          Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 (y ∘ j.succAbove)⟩ : QIdx Γ (m + 1))
            (1 : k) := by
      rw [qD_single]
      have hh : qDHor k Γ (m + 1) ⟨0, fun _ => 1, Fin.cons 1 y⟩ = 0 := by simp [qDHor]
      rw [hh, zero_add]; dsimp only [qDVer]
      rw [dif_pos (show ((0 : Fin (m + 3)) : ℕ) ≤ m + 1 from Nat.zero_le _), Fin.sum_univ_succ]
      simp only [zero_add, Fin.val_zero, pow_zero, one_smul, Fin.val_succ]
      congr 1
      · refine Finset.sum_congr rfl (fun j _ => congrArg (((-1 : k) ^ ((j : ℕ) + 1)) • ·)
          (congrArg (Finsupp.single · 1) (Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext rfl ?_)))))
        funext s; refine Fin.cases rfl (fun t => ?_) s
        have hss : j.succ.succAbove t.succ = (j.succAbove t).succ := Fin.succ_succAbove_succ j t
        change (Fin.cons (1 : Γ) y : Fin (m + 3) → Γ) (j.succ.succAbove t.succ) =
          y (j.succAbove t)
        rw [hss]; rfl
    have hsd : qS k Γ m (qD k Γ m (Finsupp.single (⟨0, x, y⟩ : QIdx Γ (m + 1)) (1 : k))) =
        (∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) •
          Finsupp.single (⟨⟨1, by omega⟩, Fin.cons 1 x, y ∘ j.succAbove⟩ : QIdx Γ (m + 1)) (1 : k)) +
        (∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) •
          Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 (y ∘ j.succAbove)⟩ : QIdx Γ (m + 1)) (1 : k)) := by
      have hd : qD k Γ m (Finsupp.single (⟨0, x, y⟩ : QIdx Γ (m + 1)) (1 : k)) =
          ∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) •
            Finsupp.single (⟨0, x, y ∘ j.succAbove⟩ : QIdx Γ m) (1 : k) := by
        rw [qD_single]
        have hh : qDHor k Γ m ⟨0, x, y⟩ = 0 := by simp [qDHor]
        rw [hh, zero_add]; dsimp only [qDVer]
        have h0le : ((0 : Fin (m + 2)) : ℕ) ≤ m := Nat.zero_le m
        rw [dif_pos h0le]
        exact Finset.sum_congr rfl (fun j _ => by
          have hexp : ((0 : Fin (m + 2)) : ℕ) + (j : ℕ) = (j : ℕ) := zero_add _
          rw [hexp]; rfl)
      rw [hd, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [map_smul, ← smul_add]; congr 1
      rw [qS_single]; dsimp only
      exact congrArg (_ + ·) (dif_pos (rfl : ((0 : Fin (m + 2)) : ℕ) = 0))
    rw [hdw1, hdw2, hsd]
    have hc1 : (∑ j : Fin (m + 2), ((-1 : k) ^ (1 + (j : ℕ))) •
        Finsupp.single (⟨⟨1, by omega⟩, Fin.cons 1 x, y ∘ j.succAbove⟩ : QIdx Γ (m + 1)) (1 : k)) +
        (∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) •
        Finsupp.single (⟨⟨1, by omega⟩, Fin.cons 1 x, y ∘ j.succAbove⟩ : QIdx Γ (m + 1)) (1 : k)) =
        0 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro j _
      rw [Nat.add_comm 1, pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel]
    have hc2 : (∑ j : Fin (m + 2), ((-1 : k) ^ ((j : ℕ) + 1)) •
        Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 (y ∘ j.succAbove)⟩ : QIdx Γ (m + 1)) (1 : k)) +
        (∑ j : Fin (m + 2), ((-1 : k) ^ (j : ℕ)) •
        Finsupp.single (⟨0, fun _ => 1, Fin.cons 1 (y ∘ j.succAbove)⟩ : QIdx Γ (m + 1)) (1 : k)) =
        0 := by
      rw [← Finset.sum_add_distrib]; apply Finset.sum_eq_zero; intro j _
      rw [pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel]
    have hrearr : ∀ (a b c d e f : QIdx Γ (m + 1) →₀ k),
        ((a - b) + c + (b + d)) + (e + f) = a + (c + e) + (d + f) := by intros; abel
    rw [hrearr, hc1, hc2, add_zero, add_zero]
  · -- Case p.1 > 0
    have hppos : 0 < p.1 := Nat.pos_of_ne_zero hp0
    have hqs : qS k Γ (m + 1) (Finsupp.single (⟨p, x, y⟩ : QIdx Γ (m + 1)) (1 : k)) =
        Finsupp.single w1 (1 : k) := by rw [qS_single, dif_neg hp0, add_zero]
    rw [hqs, qD_single, qD_single, map_add]
    have hhor : qDHor k Γ (m + 1) w1 + qS k Γ m (qDHor k Γ m ⟨p, x, y⟩) =
        Finsupp.single (⟨p, x, y⟩ : QIdx Γ (m + 1)) (1 : k) := by
      obtain ⟨a, ha⟩ : ∃ a, p.1 = a + 1 := ⟨p.1 - 1, (Nat.sub_add_cancel hppos).symm⟩
      rcases p with ⟨pv, hplt⟩; dsimp only at ha hp0 hppos w1; subst ha
      dsimp only [qDHor]
      rw [dif_pos (Nat.succ_pos _), dif_pos (Nat.succ_pos _), Fin.sum_univ_succ, map_sum]
      simp only [Fin.val_zero, pow_zero, one_smul, Fin.val_succ, LinearMap.map_smul]
      have hqsterm : (∑ i : Fin (a + 2), ((-1 : k) ^ (i : ℕ)) •
          qS k Γ m (Finsupp.single (⟨⟨a, Nat.sub_lt_right_of_lt_add (Nat.succ_pos a) hplt⟩,
            fun r => x (i.succAbove r),
            fun s => y (Fin.cast (by change m - a + 1 = m + 1 - (a + 1) + 1; omega) s)⟩ :
              QIdx Γ m) (1 : k))) =
          ∑ i : Fin (a + 2), ((-1 : k) ^ (i : ℕ)) •
            Finsupp.single (⟨⟨a + 1, hplt⟩,
              fun r : Fin (a + 2) =>
                (Fin.cons (1 : Γ) x : Fin (a + 3) → Γ) (i.succ.succAbove r),
              y⟩ : QIdx Γ (m + 1)) (1 : k) := by
        simp_rw [qS_single, smul_add, Finset.sum_add_distrib]
        have hmain : ∀ i : Fin (a + 2),
            (⟨⟨a + 1, hplt⟩,
              Fin.cons (1 : Γ) (fun r : Fin (a + 1) => x (i.succAbove r)),
              y⟩ : QIdx Γ (m + 1)) =
            ⟨⟨a + 1, hplt⟩,
              fun r : Fin (a + 2) =>
                (Fin.cons (1 : Γ) x : Fin (a + 3) → Γ) (i.succ.succAbove r),
              y⟩ := fun i => by
          refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ rfl))
          funext r; refine Fin.cases rfl (fun t => ?_) r
          have hss : i.succ.succAbove t.succ = (i.succAbove t).succ := Fin.succ_succAbove_succ i t
          change x (i.succAbove t) =
            (Fin.cons (1 : Γ) x : Fin (a + 3) → Γ) (i.succ.succAbove t.succ)
          rw [hss]; rfl
        refine (congrArg₂ (· + ·) (Finset.sum_congr rfl (fun (i : Fin (a + 2)) _ =>
          congrArg (fun z => ((-1 : k) ^ (i : ℕ)) • z)
            (congrArg (fun t => Finsupp.single t (1 : k)) (hmain i))))
          ?_).trans (add_zero _)
        by_cases ha0 : a = 0
        · subst ha0
          have hsum0 : (∑ i : Fin 2, (-1 : k) ^ (i : ℕ)) = 0 := by rw [Fin.sum_univ_two]; simp
          refine (Finset.sum_congr rfl (fun (i : Fin 2) _ =>
            congrArg (fun z => ((-1 : k) ^ (i : ℕ)) • z) (dif_pos rfl))).trans ?_
          exact (Finset.sum_smul (s := Finset.univ)
            (f := fun i : Fin 2 => (-1 : k) ^ (i : ℕ)) (x := _)).symm.trans
            (by rw [hsum0, zero_smul])
        · exact Finset.sum_eq_zero (fun i _ => by rw [dif_neg ha0, smul_zero])
      have hqsterm' : (∑ i : Fin (a + 2), ((-1 : k) ^ (i : ℕ)) •
          qS k Γ m (Finsupp.single (⟨⟨a, _⟩,
            fun r => x (i.succAbove (Fin.cast rfl r)),
            fun s => y (Fin.cast (by change m - a + 1 = m + 1 - (a + 1) + 1; omega) s)⟩ :
              QIdx Γ m) (1 : k))) = _ := hqsterm
      refine (congrArg (_ + ·) hqsterm').trans ?_
      refine (add_assoc _ _ _).trans ?_
      rw [← Finset.sum_add_distrib]
      refine (congrArg _ (Finset.sum_eq_zero (fun i _ => ?_))).trans (add_zero _)
      rw [pow_succ, mul_neg, mul_one, neg_smul]; exact neg_add_cancel _
    have hver : qDVer k Γ (m + 1) w1 + qS k Γ m (qDVer k Γ m ⟨p, x, y⟩) = 0 := by
      dsimp only [qDVer, w1]
      by_cases hle : p.1 ≤ m
      · rw [dif_pos (show p.1 + 1 ≤ m + 1 from Nat.succ_le_succ hle), dif_pos hle, map_sum]
        have hej_eq : m + 1 - p.1 + 1 = m + 1 + 1 - (p.1 + 1) + 1 :=
          congrArg (· + 1) (Nat.add_sub_add_right (m + 1) 1 p.1).symm
        let ej : Fin (m + 1 - p.1 + 1) ≃ Fin (m + 1 + 1 - (p.1 + 1) + 1) := finCongr hej_eq
        refine (congrArg₂ (· + ·) (Equiv.sum_comp ej _).symm rfl).trans
          (Finset.sum_add_distrib.symm.trans ?_)
        apply Finset.sum_eq_zero; intro j _
        rw [map_smul, qS_single]; dsimp only
        rw [dif_neg hp0, add_zero]
        have hej : (ej j : ℕ) = (j : ℕ) := rfl
        have hsj : ∀ (s : Fin (m + 1 - (p.1 + 1) + 1))
            (h1 : m + 1 - (p.1 + 1) + 1 = m + 1 + 1 - (p.1 + 1))
            (h2 : m + 1 + 1 - (p.1 + 1) + 1 = m + 1 - p.1 + 1)
            (h3 : m + 1 - (p.1 + 1) + 1 = m + 1 - p.1),
            y (Fin.cast h2 ((ej j).succAbove (Fin.cast h1 s))) =
            y (j.succAbove (Fin.cast h3 s)) := fun s h1 h2 h3 => by
          congr 1; apply Fin.ext
          by_cases hlt : s.1 < j.1
          · have ha : (Fin.cast h1 s).castSucc < ej j := Fin.lt_def.mpr hlt
            have hb : (Fin.cast h3 s).castSucc < j := Fin.lt_def.mpr hlt
            change ((ej j).succAbove (Fin.cast h1 s) : ℕ) = (j.succAbove (Fin.cast h3 s) : ℕ)
            rw [Fin.succAbove_of_castSucc_lt _ _ ha, Fin.succAbove_of_castSucc_lt _ _ hb]; rfl
          · have hle' := Nat.le_of_not_lt hlt
            have ha : ej j ≤ (Fin.cast h1 s).castSucc := Fin.le_def.mpr hle'
            have hb : j ≤ (Fin.cast h3 s).castSucc := Fin.le_def.mpr hle'
            change ((ej j).succAbove (Fin.cast h1 s) : ℕ) = (j.succAbove (Fin.cast h3 s) : ℕ)
            rw [Fin.succAbove_of_le_castSucc _ _ ha, Fin.succAbove_of_le_castSucc _ _ hb]; rfl
        rw [hej, show p.1 + 1 + (j : ℕ) = (p.1 + (j : ℕ)) + 1 by omega,
          pow_succ, mul_neg, mul_one, neg_smul]
        refine (congrArg (fun z => -(((-1 : k) ^ (p.1 + (j : ℕ))) •
            Finsupp.single z (1 : k)) + _) ?_).trans (neg_add_cancel _)
        exact Sigma.ext rfl (heq_of_eq (Prod.ext rfl (funext (fun s => hsj s (by omega) (by omega) (by omega)))))
      · have hgt : ¬ p.1 + 1 ≤ m + 1 := fun h => hle (Nat.le_of_succ_le_succ h)
        rw [dif_neg hgt, dif_neg hle, map_zero, add_zero]
    calc (qDHor k Γ (m + 1) w1 + qDVer k Γ (m + 1) w1) +
          (qS k Γ m (qDHor k Γ m ⟨p, x, y⟩) + qS k Γ m (qDVer k Γ m ⟨p, x, y⟩))
        = (qDHor k Γ (m + 1) w1 + qS k Γ m (qDHor k Γ m ⟨p, x, y⟩)) +
          (qDVer k Γ (m + 1) w1 + qS k Γ m (qDVer k Γ m ⟨p, x, y⟩)) := by abel
      _ = Finsupp.single (⟨p, x, y⟩ : QIdx Γ (m + 1)) 1 := by rw [hhor, hver, add_zero]

/-- Alexander–Whitney diagonal `awDiag m : B_m →ₗ[k] Q_m`. -/
noncomputable def awDiag (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    ((Fin (m + 1) → Γ) →₀ k) →ₗ[k] (QIdx Γ m →₀ k) :=
  Finsupp.lift _ k _ (fun x =>
    ∑ p : Fin (m + 1), Finsupp.single
      (⟨p, fun r => x ⟨r.1, by have := p.2; have := r.2; omega⟩,
        fun s => x ⟨p.1 + s.1, by have := p.2; have := s.2; omega⟩⟩ : QIdx Γ m) (1 : k))

lemma awDiag_single (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (x : Fin (m + 1) → Γ) :
    awDiag k Γ m (Finsupp.single x (1 : k)) =
      ∑ p : Fin (m + 1), Finsupp.single
        (⟨p, fun r => x ⟨r.1, by have := p.2; have := r.2; omega⟩,
          fun s => x ⟨p.1 + s.1, by have := p.2; have := s.2; omega⟩⟩ : QIdx Γ m) (1 : k) :=
  finsuppLift_single_one _ x

lemma awDiag_equiv (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (g : Γ)
    (v : (Fin (m + 1) → Γ) →₀ k) :
    awDiag k Γ m (barRep k Γ m g v) = qRep k Γ m g (awDiag k Γ m v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
  congr 1
  rw [barRep_single, awDiag_single, awDiag_single, map_sum]
  exact Finset.sum_congr rfl (fun p _ => by rw [qRep_single]; rfl)

lemma qD_awDiag (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (v : (Fin (m + 2) → Γ) →₀ k) :
    qD k Γ m (awDiag k Γ (m + 1) v) = awDiag k Γ m (barDLin k Γ m v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
  congr 1
  have hlhs : qD k Γ m (awDiag k Γ (m + 1) (Finsupp.single x 1)) =
      (∑ p : Fin (m + 1), qDHor k Γ m
        ⟨p.succ, fun r => x ⟨r.1, by have := p.2; have := r.2; omega⟩,
          fun s => x ⟨p.1 + 1 + s.1, Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left s.2 (p.1 + 1)) (by
              change p.1 + 1 + (m + 1 - (p.1 + 1) + 1) ≤ m + 2; have := p.2; omega)⟩⟩) +
      (∑ p : Fin (m + 1), qDVer k Γ m
        ⟨p.castSucc, fun r => x ⟨r.1, by have := p.2; have := r.2; omega⟩,
          fun s => x ⟨p.1 + s.1, Nat.lt_of_lt_of_le
            (Nat.add_lt_add_left s.2 p.1) (by
              change p.1 + (m + 1 - p.1 + 1) ≤ m + 2; have := p.2; omega)⟩⟩) := by
    rw [awDiag_single, map_sum]
    simp_rw [qD_single]
    rw [Finset.sum_add_distrib]
    congr 1
    · rw [Fin.sum_univ_succ]
      refine (add_eq_right.mpr ?_).trans rfl
      simp [qDHor]
    · rw [Fin.sum_univ_castSucc]
      refine (add_eq_left.mpr ?_).trans rfl
      simp [qDVer]
  rw [hlhs, ← Finset.sum_add_distrib]
  have hrhs : awDiag k Γ m (barDLin k Γ m (Finsupp.single x 1)) =
      ∑ p : Fin (m + 1), ∑ t : Fin (m + 2), ((-1 : k) ^ (t : ℕ)) •
        Finsupp.single (⟨p, fun r => x (t.succAbove ⟨r.1, by have := p.2; have := r.2; omega⟩),
          fun s => x (t.succAbove ⟨p.1 + s.1, by have := p.2; have := s.2; omega⟩)⟩ :
          QIdx Γ m) (1 : k) := by
    rw [barDLin_single, map_sum]
    have hterm : ∀ t : Fin (m + 2),
        awDiag k Γ m (((-1 : k) ^ (t : ℕ)) • Finsupp.single (x ∘ t.succAbove) 1) =
          ∑ p : Fin (m + 1), ((-1 : k) ^ (t : ℕ)) •
            Finsupp.single (⟨p, fun r => x (t.succAbove ⟨r.1, by have := p.2; have := r.2; omega⟩),
              fun s => x (t.succAbove ⟨p.1 + s.1, by have := p.2; have := s.2; omega⟩)⟩ :
              QIdx Γ m) (1 : k) := fun t => by
      rw [map_smul, awDiag_single, Finset.smul_sum]; rfl
    simp_rw [hterm]
    exact Finset.sum_comm
  rw [hrhs]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  dsimp only [qDHor, qDVer]
  rw [dif_pos (show 0 < (p.succ : ℕ) from Nat.succ_pos p.1),
    dif_pos (show (p.castSucc : ℕ) ≤ m from Nat.le_of_lt_succ p.2),
    Fin.sum_univ_castSucc, Fin.sum_univ_succ]
  -- The boundary terms i = last (p.1 + 1) and j = 0 cancel!
  have hcancel : ((-1 : k) ^ (p.1 + 1)) • Finsupp.single
      (⟨p, fun r => x ⟨((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩ : ℕ), by have := ((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩).2; omega⟩,
        fun s => x ⟨p.1 + 1 + s.1, by omega⟩⟩ : QIdx Γ m) (1 : k) +
      ((-1 : k) ^ (p.1 + 0)) • Finsupp.single
      (⟨p, fun r => x ⟨r.1, by omega⟩,
        fun s => x ⟨p.1 + ((0 : Fin (m + 1 - p.1 + 1)).succAbove ⟨s.1, by omega⟩).1,
          by omega⟩⟩ : QIdx Γ m) (1 : k) = 0 := by
    have hsame : (⟨p, fun r => x ⟨((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩ : ℕ), by have := ((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩).2; omega⟩,
        fun s => x ⟨p.1 + 1 + s.1, by omega⟩⟩ : QIdx Γ m) =
      ⟨p, fun r => x ⟨r.1, by omega⟩,
        fun s => x ⟨p.1 + ((0 : Fin (m + 1 - p.1 + 1)).succAbove ⟨s.1, by omega⟩).1,
          by omega⟩⟩ := by
      congr 2
      · funext r; congr 1; apply Fin.ext
        change ((Fin.last (p.1 + 1)).succAbove _ : ℕ) = r.1
        rw [Fin.succAbove_last]; rfl
      · funext s; congr 1; apply Fin.ext; change p.1 + 1 + s.1 = p.1 + (s.1 + 1); omega
    rw [hsame, add_zero, pow_succ, mul_neg, mul_one, neg_smul, neg_add_cancel]
  have hrearr : ∀ (a b c d : QIdx Γ m →₀ k), (a + b) + (c + d) = (a + d) + (b + c) := by
    intros; abel
  simp only [Fin.val_castSucc, Fin.val_last, Fin.val_zero, Fin.val_succ]
  have hp_eq : (⟨p.1 + 1 - 1, by omega⟩ : Fin (m + 1)) = p := Fin.ext (Nat.add_sub_cancel _ _)
  rw [hrearr]
  have hbc : ((-1 : k) ^ (p.1 + 1)) • Finsupp.single
      (⟨⟨p.1 + 1 - 1, by omega⟩,
        fun r => x ⟨((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩ : ℕ), by have := ((Fin.last (p.1 + 1)).succAbove ⟨r.1, by omega⟩).2; omega⟩,
        fun s => x ⟨p.1 + 1 + s.1, by omega⟩⟩ : QIdx Γ m) (1 : k) +
      ((-1 : k) ^ (p.1 + 0)) • Finsupp.single
      (⟨⟨p.1, p.2⟩, fun r => x ⟨r.1, by omega⟩,
        fun s => x ⟨p.1 + ((0 : Fin (m + 1 - p.1 + 1)).succAbove
          ⟨s.1, by have hs := s.2; change s.1 < m - p.1 + 1 at hs; omega⟩).1,
          by have := ((0 : Fin (m + 1 - p.1 + 1)).succAbove
            ⟨s.1, by have hs := s.2; change s.1 < m - p.1 + 1 at hs; omega⟩).2; omega⟩⟩ :
          QIdx Γ m) (1 : k) = 0 := hcancel
  refine (Eq.trans (congrArg₂ (fun u v : QIdx Γ m →₀ k => u + v) rfl hbc)
    (@add_zero (QIdx Γ m →₀ k) _ _)).trans ?_
  -- Split ∑ t : Fin (m + 2) into (p.1 + 1) + (m + 1 - p.1)
  let e : Fin ((p.1 + 1) + (m + 1 - p.1)) ≃ Fin (m + 2) := finCongr (by omega)
  conv_rhs => rw [← Equiv.sum_comp e, Fin.sum_univ_add]
  refine congrArg₂ (fun u v : QIdx Γ m →₀ k => u + v) ?_ ?_
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    let ti : Fin (m + 2) := e (Fin.castAdd (m + 1 - p.1) i)
    have hti : (ti : ℕ) = i.1 := rfl
    refine congrArg (((-1 : k) ^ i.1) • ·) (congrArg (fun z : QIdx Γ m => Finsupp.single z 1) ?_)
    refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext ?_ ?_))
    · funext r; dsimp only; congr 1; apply Fin.ext
      change (i.castSucc.succAbove (Fin.cast rfl r) : ℕ) = (ti.succAbove ⟨r.1, _⟩ : ℕ)
      by_cases hlt : r.1 < i.1
      · have h1 : (Fin.cast rfl r : Fin (p.1 + 1)).castSucc < i.castSucc := Fin.lt_def.mpr hlt
        have h2 : (⟨r.1, by omega⟩ : Fin (m + 1)).castSucc < ti := Fin.lt_def.mpr hlt
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      · have hle := Nat.le_of_not_lt hlt
        have h1 : i.castSucc ≤ (Fin.cast rfl r : Fin (p.1 + 1)).castSucc := Fin.le_def.mpr hle
        have h2 : ti ≤ (⟨r.1, by omega⟩ : Fin (m + 1)).castSucc := Fin.le_def.mpr hle
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl
    · funext s; have hs : s.1 < m - p.1 + 1 := s.2
      dsimp only; congr 1; apply Fin.ext
      change p.1 + 1 + s.1 = (ti.succAbove ⟨p.1 + s.1, _⟩ : ℕ)
      have hle : ti ≤ (⟨p.1 + s.1, by omega⟩ : Fin (m + 1)).castSucc :=
        Fin.le_def.mpr (by change i.1 ≤ p.1 + s.1; have := i.2; omega)
      rw [Fin.succAbove_of_le_castSucc _ _ hle]
      change p.1 + 1 + s.1 = p.1 + s.1 + 1; omega
  · refine Finset.sum_congr rfl (fun j _ => ?_)
    let tj : Fin (m + 2) := e (Fin.natAdd (p.1 + 1) j)
    have htj : (tj : ℕ) = p.1 + 1 + j.1 := rfl
    have hexp : p.1 + (j.1 + 1) = (tj : ℕ) := by rw [htj]; omega
    rw [hexp]
    refine congrArg (((-1 : k) ^ (tj : ℕ)) • ·)
      (congrArg (fun z : QIdx Γ m => Finsupp.single z 1) ?_)
    refine Sigma.ext (Fin.ext rfl) (heq_of_eq (Prod.ext ?_ ?_))
    · funext r; dsimp only; congr 1; apply Fin.ext
      have hr : r.1 < p.1 + 1 := r.2
      change r.1 = (tj.succAbove ⟨r.1, _⟩ : ℕ)
      have hlt : (⟨r.1, by omega⟩ : Fin (m + 1)).castSucc < tj :=
        Fin.lt_def.mpr (by change r.1 < p.1 + 1 + j.1; omega)
      rw [Fin.succAbove_of_castSucc_lt _ _ hlt]; rfl
    · funext s; have hs : s.1 < m - p.1 + 1 := s.2
      dsimp only; congr 1; apply Fin.ext
      have hsc : m - p.1 + 1 = m + 1 - p.1 := by have := p.2; omega
      change p.1 + (j.succ.succAbove (Fin.cast hsc s) : ℕ) = (tj.succAbove ⟨p.1 + s.1, _⟩ : ℕ)
      by_cases hlt : s.1 < j.1 + 1
      · have h1 : (Fin.cast hsc s).castSucc < j.succ := Fin.lt_def.mpr hlt
        have h2 : (⟨p.1 + s.1, by omega⟩ : Fin (m + 1)).castSucc < tj :=
          Fin.lt_def.mpr (by change p.1 + s.1 < p.1 + 1 + j.1; omega)
        rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
      · have hle := Nat.le_of_not_lt hlt
        have h1 : j.succ ≤ (Fin.cast hsc s).castSucc := Fin.le_def.mpr hle
        have h2 : tj ≤ (⟨p.1 + s.1, by omega⟩ : Fin (m + 1)).castSucc :=
          Fin.le_def.mpr (by change p.1 + 1 + j.1 ≤ p.1 + s.1; omega)
        rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]
        change p.1 + (s.1 + 1) = p.1 + s.1 + 1; omega

/-- Signed factor swap `qSwap m : Q_m →ₗ[k] Q_m`, `⟨p, x, y⟩ ↦ (-1)^{p(m-p)} ⟨m-p, y, x⟩`. -/
noncomputable def qSwap (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    (QIdx Γ m →₀ k) →ₗ[k] (QIdx Γ m →₀ k) :=
  Finsupp.lift _ k _ (fun z =>
    ((-1 : k) ^ (z.1.1 * (m - z.1.1))) • Finsupp.single
      (⟨⟨m - z.1.1, by omega⟩, z.2.2,
        fun r => z.2.1 (Fin.cast (by
          change m - (m - z.1.1) + 1 = z.1.1 + 1
          have := z.1.2; omega) r)⟩ : QIdx Γ m) (1 : k))

lemma qSwap_single (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (z : QIdx Γ m) :
    qSwap k Γ m (Finsupp.single z (1 : k)) =
      ((-1 : k) ^ (z.1.1 * (m - z.1.1))) • Finsupp.single
        (⟨⟨m - z.1.1, by omega⟩, z.2.2,
          fun r => z.2.1 (Fin.cast (by
            change m - (m - z.1.1) + 1 = z.1.1 + 1
            have := z.1.2; omega) r)⟩ : QIdx Γ m) (1 : k) :=
  finsuppLift_single_one _ z

lemma qSwap_equiv (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (g : Γ) (v : QIdx Γ m →₀ k) :
    qSwap k Γ m (qRep k Γ m g v) = qRep k Γ m g (qSwap k Γ m v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun z c => ?_)
  rw [← Finsupp.smul_single_one z c, map_smul, map_smul, map_smul, map_smul]
  congr 1; rw [qRep_single, qSwap_single, qSwap_single, map_smul, qRep_single]; rfl

lemma qD_qSwap (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (v : QIdx Γ (m + 1) →₀ k) :
    qD k Γ m (qSwap k Γ (m + 1) v) = qSwap k Γ m (qD k Γ m v) := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun z c => ?_)
  rw [← Finsupp.smul_single_one z c, map_smul, map_smul, map_smul, map_smul]
  congr 1; rcases z with ⟨p, x, y⟩
  rw [qSwap_single, map_smul, qD_single, qD_single]
  dsimp only
  rw [smul_add, map_add, add_comm (qSwap k Γ m _)]
  congr 1
  · -- qDHor(swap) = swap(qDVer)
    dsimp only [qDHor, qDVer]
    by_cases hle : p.1 ≤ m
    · rw [dif_pos (by omega : 0 < m + 1 - p.1), dif_pos hle, Finset.smul_sum, map_sum]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      rw [LinearMap.map_smul, smul_smul, qSwap_single, smul_smul]
      refine congrArg₂ (· • ·) ?_ (congrArg (Finsupp.single · (1 : k)) ?_)
      · rw [← pow_add, ← pow_add]; congr 1
        have hmul : p.1 * (m + 1 - p.1) = p.1 * (m - p.1) + p.1 := by
          rw [show m + 1 - p.1 = (m - p.1) + 1 by omega, mul_add, mul_one]
        change p.1 * (m + 1 - p.1) + (j : ℕ) = p.1 + (j : ℕ) + p.1 * (m - p.1)
        omega
      · have hfin : m + 1 - p.1 - 1 = m - p.1 := by omega
        refine Sigma.ext (Fin.ext hfin) ?_
        have hpair : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂)
            (u₁ : Fin (q₁ + 1) → Γ) (u₂ : Fin (q₂ + 1) → Γ)
            (v₁ : Fin (m - q₁ + 1) → Γ) (v₂ : Fin (m - q₂ + 1) → Γ),
            (∀ a (ha1 : a < q₁ + 1) (ha2 : a < q₂ + 1), u₁ ⟨a, ha1⟩ = u₂ ⟨a, ha2⟩) →
            (∀ b (hb1 : b < m - q₁ + 1) (hb2 : b < m - q₂ + 1), v₁ ⟨b, hb1⟩ = v₂ ⟨b, hb2⟩) →
            HEq ((u₁, v₁) : (Fin (q₁ + 1) → Γ) × (Fin (m - q₁ + 1) → Γ)) (u₂, v₂) := by
          rintro q _ rfl u₁ u₂ v₁ v₂ hu hv
          exact heq_of_eq (Prod.ext (funext (fun a => hu a.1 a.2 a.2))
            (funext (fun b => hv b.1 b.2 b.2)))
        exact hpair _ _ hfin _ _ _ _ (fun _ _ _ => rfl) (fun _ _ _ => rfl)
    · rw [dif_neg (by omega : ¬(0 < m + 1 - p.1)), dif_neg hle, smul_zero, map_zero]
  · -- qDVer(swap) = swap(qDHor)
    dsimp only [qDVer, qDHor]
    by_cases hp : 0 < p.1
    · rw [dif_pos (by omega : m + 1 - p.1 ≤ m), dif_pos hp, Finset.smul_sum, map_sum]
      let e : Fin (p.1 + 1) ≃ Fin (m + 1 - (m + 1 - p.1) + 1) := finCongr (by omega)
      rw [← Equiv.sum_comp e]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      rw [LinearMap.map_smul, smul_smul, qSwap_single, smul_smul]
      refine congrArg₂ (· • ·) ?_ (congrArg (Finsupp.single · (1 : k)) ?_)
      · rw [← pow_add, ← pow_add]
        change (-1 : k) ^ (p.1 * (m + 1 - p.1) + (m + 1 - p.1 + (i : ℕ))) =
          (-1 : k) ^ ((i : ℕ) + (p.1 - 1) * (m - (p.1 - 1)))
        set q := m + 1 - p.1
        have hmq : m - (p.1 - 1) = q := by omega
        rw [hmq]
        have hexp : p.1 * q + (q + (i : ℕ)) = ((i : ℕ) + (p.1 - 1) * q) + 2 * q := by
          have hmul : p.1 * q = (p.1 - 1) * q + q := by
            have hp1 : p.1 = (p.1 - 1) + 1 := by omega
            conv_lhs => rw [hp1]
            rw [add_mul, one_mul]
          omega
        rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
      · have hfin : m + 1 - p.1 = m - (p.1 - 1) := by omega
        refine Sigma.ext (Fin.ext hfin) ?_
        have hpair : ∀ (q₁ q₂ : ℕ) (hq : q₁ = q₂)
            (u₁ : Fin (q₁ + 1) → Γ) (u₂ : Fin (q₂ + 1) → Γ)
            (v₁ : Fin (m - q₁ + 1) → Γ) (v₂ : Fin (m - q₂ + 1) → Γ),
            (∀ a (ha1 : a < q₁ + 1) (ha2 : a < q₂ + 1), u₁ ⟨a, ha1⟩ = u₂ ⟨a, ha2⟩) →
            (∀ b (hb1 : b < m - q₁ + 1) (hb2 : b < m - q₂ + 1), v₁ ⟨b, hb1⟩ = v₂ ⟨b, hb2⟩) →
            HEq ((u₁, v₁) : (Fin (q₁ + 1) → Γ) × (Fin (m - q₁ + 1) → Γ)) (u₂, v₂) := by
          rintro q _ rfl u₁ u₂ v₁ v₂ hu hv
          exact heq_of_eq (Prod.ext (funext (fun a => hu a.1 a.2 a.2))
            (funext (fun b => hv b.1 b.2 b.2)))
        refine hpair _ _ hfin _ _ _ _ (fun _ _ _ => rfl) (fun b hb1 hb2 => ?_)
        congr 1; apply Fin.ext
        by_cases hlt : b < i.1
        · have h1 : (⟨b, by omega⟩ : Fin (m + 1 - (m + 1 - p.1))).castSucc < e i :=
            Fin.lt_def.mpr hlt
          have h2 : (⟨b, by omega⟩ : Fin p.1).castSucc < i := Fin.lt_def.mpr hlt
          change ((e i).succAbove ⟨b, by omega⟩).1 = (i.succAbove ⟨b, by omega⟩).1
          rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ h2]; rfl
        · have hle := Nat.le_of_not_lt hlt
          have h1 : e i ≤ (⟨b, by omega⟩ : Fin (m + 1 - (m + 1 - p.1))).castSucc :=
            Fin.le_def.mpr hle
          have h2 : i ≤ (⟨b, by omega⟩ : Fin p.1).castSucc := Fin.le_def.mpr hle
          change ((e i).succAbove ⟨b, by omega⟩).1 = (i.succAbove ⟨b, by omega⟩).1
          rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ h2]; rfl
    · rw [dif_neg (by omega : ¬(m + 1 - p.1 ≤ m)), dif_neg hp, smul_zero, map_zero]

/-- Difference `awDiff m = awDiag m - qSwap m ∘ awDiag m : B_m →ₗ[k] Q_m`. -/
noncomputable def awDiff (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) :
    ((Fin (m + 1) → Γ) →₀ k) →ₗ[k] (QIdx Γ m →₀ k) :=
  awDiag k Γ m - (qSwap k Γ m).comp (awDiag k Γ m)

lemma awDiff_zero (k Γ : Type u) [CommRing k] [Group Γ] (v : (Fin 1 → Γ) →₀ k) :
    awDiff k Γ 0 v = 0 := by
  refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
    (fun x c => ?_)
  rw [← Finsupp.smul_single_one x c, map_smul]
  suffices awDiff k Γ 0 (Finsupp.single x 1) = 0 by rw [this, smul_zero]
  change awDiag k Γ 0 (Finsupp.single x 1) -
    qSwap k Γ 0 (awDiag k Γ 0 (Finsupp.single x 1)) = 0
  rw [awDiag_single, Fin.sum_univ_one, qSwap_single]; simp

lemma awDiff_equiv (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (g : Γ)
    (v : (Fin (m + 1) → Γ) →₀ k) :
    awDiff k Γ m (barRep k Γ m g v) = qRep k Γ m g (awDiff k Γ m v) := by
  simp only [awDiff, LinearMap.sub_apply, LinearMap.comp_apply, awDiag_equiv, qSwap_equiv, map_sub]

lemma qD_awDiff (k Γ : Type u) [CommRing k] [Group Γ] (m : ℕ) (v : (Fin (m + 2) → Γ) →₀ k) :
    qD k Γ m (awDiff k Γ (m + 1) v) = awDiff k Γ m (barDLin k Γ m v) := by
  simp only [awDiff, LinearMap.sub_apply, LinearMap.comp_apply, map_sub, qD_awDiag, qD_qSwap]

/-- `Γ`-equivariant chain homotopy `awHom m : B_m →ₗ[k] Q_{m+1}` with
`qD m ∘ awHom m + awHom (m - 1) ∘ barD (m - 1) = awDiff m`. -/
noncomputable def awHom (k Γ : Type u) [CommRing k] [Group Γ] :
    ∀ m : ℕ, ((Fin (m + 1) → Γ) →₀ k) →ₗ[k] (QIdx Γ (m + 1) →₀ k)
  | 0 => 0
  | m + 1 => Finsupp.lift _ k _ (fun x =>
      qRep k Γ (m + 2) (x 0) (qS k Γ (m + 1)
        ((awDiff k Γ (m + 1) - (awHom k Γ m).comp (barDLin k Γ m))
          (Finsupp.single (gShift (x 0)⁻¹ x) 1))))

lemma awHom_equiv (k Γ : Type u) [CommRing k] [Group Γ] :
    ∀ (m : ℕ) (g : Γ) (v : (Fin (m + 1) → Γ) →₀ k),
      awHom k Γ m (barRep k Γ m g v) = qRep k Γ (m + 1) g (awHom k Γ m v)
  | 0, _, _ => by simp [awHom]
  | m + 1, g, v => by
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun x c => ?_)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul]
    congr 1
    have hnorm : gShift (g * x 0)⁻¹ (gShift g x) = gShift (x 0)⁻¹ x := by
      funext i; dsimp only [gShift]; rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]
    let fn := awDiff k Γ (m + 1) - (awHom k Γ m).comp (barDLin k Γ m)
    rw [barRep_single]
    have h1 : awHom k Γ (m + 1) (Finsupp.single (gShift g x) (1 : k)) =
        qRep k Γ (m + 2) (g * x 0)
          (qS k Γ (m + 1) (fn (Finsupp.single (gShift (g * x 0)⁻¹ (gShift g x)) 1))) := by
      simp [awHom, fn, gShift]
    have h2 : awHom k Γ (m + 1) (Finsupp.single x (1 : k)) =
        qRep k Γ (m + 2) (x 0)
          (qS k Γ (m + 1) (fn (Finsupp.single (gShift (x 0)⁻¹ x) 1))) := by
      simp [awHom, fn]
    rw [h1, h2, hnorm, map_mul]; rfl

lemma awHom_spec (k Γ : Type u) [CommRing k] [Group Γ] :
    ∀ (m : ℕ) (v : (Fin (m + 2) → Γ) →₀ k),
      qD k Γ (m + 1) (awHom k Γ (m + 1) v) + awHom k Γ m (barDLin k Γ m v) =
        awDiff k Γ (m + 1) v := by
  intro m; induction m with
  | zero =>
    intro v
    refine Finsupp.induction_linear v (by simp)
      (fun _ _ h₁ h₂ => by simp only [map_add]; rw [← h₁, ← h₂]; abel) (fun x c => ?_)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    have h0 : awHom k Γ 0 (barDLin k Γ 0 (Finsupp.single x 1)) = 0 := rfl
    rw [h0, add_zero]
    let y := gShift (x 0)⁻¹ x
    have h1 : awHom k Γ 1 (Finsupp.single x 1) =
        qRep k Γ 2 (x 0) (qS k Γ 1 (awDiff k Γ 1 (Finsupp.single y 1))) := by
      simp [awHom, y]
    rw [h1, qD_equiv]
    have hdy : qD k Γ 0 (awDiff k Γ 1 (Finsupp.single y 1)) = 0 := by
      rw [qD_awDiff, awDiff_zero]
    have hqs := qD_qS_succ k Γ 0 (awDiff k Γ 1 (Finsupp.single y 1))
    rw [hdy, map_zero, add_zero] at hqs
    rw [hqs, ← awDiff_equiv, barRep_single]
    exact congrArg (awDiff k Γ 1) (congrArg (fun t => Finsupp.single t (1 : k))
      (funext (fun i => mul_inv_cancel_left (x 0) (x i))))
  | succ m ihm =>
    intro v
    refine Finsupp.induction_linear v (by simp)
      (fun _ _ h₁ h₂ => by simp only [map_add]; rw [← h₁, ← h₂]; abel) (fun x c => ?_)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, map_smul, map_smul, ← smul_add]
    congr 1
    let y := gShift (x 0)⁻¹ x
    let w := awDiff k Γ (m + 2) (Finsupp.single y 1) -
      awHom k Γ (m + 1) (barDLin k Γ (m + 1) (Finsupp.single y 1))
    have h1 : awHom k Γ (m + 2) (Finsupp.single x 1) =
        qRep k Γ (m + 3) (x 0) (qS k Γ (m + 2) w) := by simp [awHom, y, w]
    have hdw : qD k Γ (m + 1) w = 0 := by
      dsimp only [w]
      rw [map_sub, qD_awDiff]
      have hih := eq_sub_of_add_eq (ihm (barDLin k Γ (m + 1) (Finsupp.single y 1)))
      rw [hih, barDLin_comp_barDLin, map_zero, sub_zero, sub_self]
    have hqs := qD_qS_succ k Γ (m + 1) w
    rw [hdw, map_zero, add_zero] at hqs
    have hxy : barRep k Γ (m + 2) (x 0) (Finsupp.single y 1) = Finsupp.single x 1 := by
      rw [barRep_single]; congr 1; funext i; exact mul_inv_cancel_left (x 0) (x i)
    rw [h1, qD_equiv, hqs]
    dsimp only [w]
    rw [map_sub, ← awDiff_equiv, ← awHom_equiv, ← barDLin_equiv, hxy, sub_add_cancel]

/-- Odd-degree square-zero theorem: if `k` is a field with `(2 : k) ≠ 0` and `Γ` is any group,
then for every `r : ℕ` and every `α : Ext^{2r+1}_{k[Γ]}(k, k)`, `α.comp α rfl = 0`. -/
lemma odd_pairLin_exists (k Γ : Type u) [Field k] [Group Γ] (r : ℕ)
    (u : barModObj k Γ (2 * r + 1) ⟶ trivMonoidMod k Γ)
    (hu : (barProjRes k Γ).d (2 * r + 1) ≫ u = 0) :
    ∃ pairLin : (QIdx Γ ((2 * r + 1) + (2 * r + 1)) →₀ k) →ₗ[k] k,
      (∀ g v, pairLin (qRep k Γ ((2 * r + 1) + (2 * r + 1)) g v) = pairLin v) ∧
      (∀ v, pairLin (qD k Γ ((2 * r + 1) + (2 * r + 1)) v) = 0) ∧
      (∀ x : Fin ((2 * r + 1) + (2 * r + 1) + 1) → Γ,
        pairLin (awDiff k Γ ((2 * r + 1) + (2 * r + 1)) (Finsupp.single x 1)) =
          2 * evalTriv (awLift u (2 * r + 1) ≫ u) (Finsupp.single x 1)) := by
  let a : ℕ := 2 * r + 1
  let pairLin : (QIdx Γ (a + a) →₀ k) →ₗ[k] k :=
    Finsupp.lift k k _ (fun z =>
      if hpa : z.1.1 = a then
        evalTriv u (Finsupp.single (fun i : Fin (a + 1) => z.2.1 ⟨i.1, by omega⟩) 1) *
        evalTriv u (Finsupp.single (fun j : Fin (a + 1) => z.2.2 ⟨j.1, by omega⟩) 1)
      else 0)
  have hpair_inv : ∀ (g : Γ) (v : QIdx Γ (a + a) →₀ k),
      pairLin (qRep k Γ (a + a) g v) = pairLin v := fun g v => by
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun z c => ?_)
    rw [← Finsupp.smul_single_one z c, map_smul, map_smul, map_smul]
    congr 1; rcases z with ⟨p, x, y⟩
    dsimp only [qRep, MonoidHom.coe_mk, OneHom.coe_mk, Finsupp.lmapDomain_apply]
    rw [Finsupp.mapDomain_single]
    simp only [pairLin, finsuppLift_single_one, qShift]
    split_ifs with hpa
    · have hx : evalTriv u (Finsupp.single (gShift g (fun i : Fin (a + 1) => x ⟨i.1, by omega⟩)) 1) =
          evalTriv u (Finsupp.single (fun i : Fin (a + 1) => x ⟨i.1, by omega⟩) 1) :=
        (congrArg (evalTriv u) (barRep_single k Γ a g _ 1)).symm.trans (triv_inv_of_hom u g _)
      have hy : evalTriv u (Finsupp.single (gShift g (fun j : Fin (a + 1) => y ⟨j.1, by omega⟩)) 1) =
          evalTriv u (Finsupp.single (fun j : Fin (a + 1) => y ⟨j.1, by omega⟩) 1) :=
        (congrArg (evalTriv u) (barRep_single k Γ a g _ 1)).symm.trans (triv_inv_of_hom u g _)
      exact congrArg₂ (· * ·) hx hy
    · rfl
  have hpair_qD : ∀ v : QIdx Γ (a + a + 1) →₀ k, pairLin (qD k Γ (a + a) v) = 0 := fun v => by
    refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
      (fun z c => ?_)
    rw [← Finsupp.smul_single_one z c, map_smul, map_smul]
    suffices pairLin (qDHor k Γ (a + a) z) + pairLin (qDVer k Γ (a + a) z) = 0 by
      rw [qD_single, map_add, this, smul_zero]
    rcases z with ⟨p, x, y⟩
    have hh0 : pairLin (qDHor k Γ (a + a) ⟨p, x, y⟩) = 0 := by
      dsimp only [qDHor]; split_ifs with hp
      · rw [map_sum]
        by_cases hpa : p.1 - 1 = a
        · have hp1 : p.1 = a + 1 := by omega
          have hsum : (∑ i : Fin (p.1 + 1), pairLin (((-1 : k) ^ (i : ℕ)) • Finsupp.single
              (⟨⟨p.1 - 1, by dsimp only [a] at *; omega⟩, fun q => x (i.succAbove ⟨q.1, by dsimp only [a] at *; omega⟩),
                fun s => y ⟨s.1, by dsimp only [a] at *; omega⟩⟩ : QIdx Γ (a + a)) 1)) =
              evalTriv u (barDLin k Γ a (Finsupp.single (fun q : Fin (a + 2) => x ⟨q.1, by dsimp only [a] at *; omega⟩) 1)) *
              evalTriv u (Finsupp.single (fun s : Fin (a + 1) => y ⟨s.1, by dsimp only [a] at *; omega⟩) 1) := by
            have hms : evalTriv u (barDLin k Γ a
                (Finsupp.single (fun q : Fin (a + 2) => x ⟨q.1, by dsimp only [a] at *; omega⟩) 1)) =
              ∑ i : Fin (a + 2), evalTriv u (((-1 : k) ^ (i : ℕ)) • Finsupp.single
                ((fun q : Fin (a + 2) => x ⟨q.1, by dsimp only [a] at *; omega⟩) ∘ i.succAbove) 1) :=
              (congrArg (evalTriv u) (barDLin_single k Γ a _)).trans
                (map_sum u.hom.toAddMonoidHom _ Finset.univ)
            rw [hms, Finset.sum_mul]
            let e : Fin (a + 2) ≃ Fin (p.1 + 1) := finCongr (by dsimp only [a] at *; omega)
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl (fun i _ => ?_)
            rw [map_smul, smul_eq_mul, triv_klinear_of_hom, mul_assoc]
            congr 1
            · simp only [pairLin, finsuppLift_single_one, dif_pos hpa]
              congr 3; funext q; congr 1; apply Fin.ext
              change ((e i).succAbove _ : ℕ) = (i.succAbove q : ℕ)
              by_cases hlt : q.1 < i.1
              · have hlt' : (⟨q.1, by dsimp only [a] at *; omega⟩ : Fin p.1).castSucc < e i :=
                  Fin.lt_def.mpr hlt
                rw [Fin.succAbove_of_castSucc_lt (e i) _ hlt',
                  Fin.succAbove_of_castSucc_lt i q (Fin.lt_def.mpr hlt)]; rfl
              · have hle := Nat.le_of_not_lt hlt
                have hle' : e i ≤ (⟨q.1, by dsimp only [a] at *; omega⟩ : Fin p.1).castSucc :=
                  Fin.le_def.mpr hle
                rw [Fin.succAbove_of_le_castSucc (e i) _ hle',
                  Fin.succAbove_of_le_castSucc i q (Fin.le_def.mpr hle)]; rfl
          refine hsum.trans ?_
          let x' : Fin (a + 2) → Γ := fun q => x ⟨q.1, by dsimp only [a] at *; omega⟩
          have hdu : evalTriv u (barDLin k Γ a (Finsupp.single x' 1)) = 0 :=
            LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Finsupp.single x' 1)
          rw [hdu, zero_mul]
        · apply Finset.sum_eq_zero; intro i _
          rw [map_smul]; rw [finsuppLift_single_one, dif_neg hpa, smul_zero]
      · exact map_zero _
    have hv0 : pairLin (qDVer k Γ (a + a) ⟨p, x, y⟩) = 0 := by
      dsimp only [qDVer]; split_ifs with hq
      · rw [map_sum]
        by_cases hpa : p.1 = a
        · have hsum : (∑ j : Fin (a + a + 1 - p.1 + 1), pairLin (((-1 : k) ^ (p.1 + (j : ℕ))) •
              Finsupp.single (⟨⟨p.1, by dsimp only [a] at *; omega⟩, x,
                fun s => y (j.succAbove ⟨s.1, by dsimp only [a] at *; omega⟩)⟩ : QIdx Γ (a + a)) 1)) =
              ((-1 : k) ^ p.1 * evalTriv u (Finsupp.single (fun q : Fin (a + 1) => x ⟨q.1, by dsimp only [a] at *; omega⟩) 1)) *
              evalTriv u (barDLin k Γ a (Finsupp.single (fun s : Fin (a + 2) => y ⟨s.1, by dsimp only [a] at *; omega⟩) 1)) := by
            have hms : evalTriv u (barDLin k Γ a
                (Finsupp.single (fun s : Fin (a + 2) => y ⟨s.1, by dsimp only [a] at *; omega⟩) 1)) =
              ∑ j : Fin (a + 2), evalTriv u (((-1 : k) ^ (j : ℕ)) • Finsupp.single
                ((fun s : Fin (a + 2) => y ⟨s.1, by dsimp only [a] at *; omega⟩) ∘ j.succAbove) 1) :=
              (congrArg (evalTriv u) (barDLin_single k Γ a _)).trans
                (map_sum u.hom.toAddMonoidHom _ Finset.univ)
            rw [hms, Finset.mul_sum]
            let e : Fin (a + 2) ≃ Fin (a + a + 1 - p.1 + 1) := finCongr (by dsimp only [a] at *; omega)
            rw [← Equiv.sum_comp e]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [map_smul, smul_eq_mul, triv_klinear_of_hom]
            have hpe : pairLin (Finsupp.single (⟨⟨p.1, by dsimp only [a] at *; omega⟩, x,
                fun s => y ((e j).succAbove ⟨s.1, by dsimp only [a] at *; omega⟩)⟩ : QIdx Γ (a + a)) 1) =
                evalTriv u (Finsupp.single (fun q : Fin (a + 1) => x ⟨q.1, by dsimp only [a] at *; omega⟩) 1) *
                evalTriv u (Finsupp.single ((fun s : Fin (a + 2) => y ⟨s.1, by dsimp only [a] at *; omega⟩) ∘ j.succAbove) 1) := by
              simp only [pairLin, finsuppLift_single_one, dif_pos hpa]
              congr 3; funext s; dsimp only [Function.comp_apply]; congr 1; apply Fin.ext
              change ((e j).succAbove _ : ℕ) = (j.succAbove s : ℕ)
              by_cases hlt : s.1 < j.1
              · have hlt' : (⟨s.1, by dsimp only [a] at *; omega⟩ :
                    Fin (a + a + 1 - p.1)).castSucc < e j := Fin.lt_def.mpr hlt
                rw [Fin.succAbove_of_castSucc_lt (e j) _ hlt',
                  Fin.succAbove_of_castSucc_lt j s (Fin.lt_def.mpr hlt)]; rfl
              · have hle := Nat.le_of_not_lt hlt
                have hle' : e j ≤ (⟨s.1, by dsimp only [a] at *; omega⟩ :
                    Fin (a + a + 1 - p.1)).castSucc := Fin.le_def.mpr hle
                rw [Fin.succAbove_of_le_castSucc (e j) _ hle',
                  Fin.succAbove_of_le_castSucc j s (Fin.le_def.mpr hle)]; rfl
            rw [hpe]
            have hej : (e j : ℕ) = (j : ℕ) := rfl
            rw [hej, pow_add]; ring
          refine hsum.trans ?_
          let y' : Fin (a + 2) → Γ := fun s => y ⟨s.1, by dsimp only [a] at *; omega⟩
          have hdu : evalTriv u (barDLin k Γ a (Finsupp.single y' 1)) = 0 :=
            LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Finsupp.single y' 1)
          rw [hdu, mul_zero]
        · apply Finset.sum_eq_zero; intro j _
          rw [map_smul]; rw [finsuppLift_single_one, dif_neg hpa, smul_zero]
      · exact map_zero _
    rw [hh0, hv0, add_zero]
  -- Evaluate pairLin (awDiff (a + a) (single x 1)) = 2 * (awLift u a ≫ u) (single x 1)
  have hpair_diff : ∀ x : Fin (a + a + 1) → Γ,
      pairLin (awDiff k Γ (a + a) (Finsupp.single x 1)) =
        2 * evalTriv (awLift u a ≫ u) (Finsupp.single x 1) := fun x => by
    have hcup : evalTriv (awLift u a ≫ u) (Finsupp.single x 1) =
        evalTriv u (Finsupp.single (frontTuple a a x) 1) *
        evalTriv u (Finsupp.single (backTuple a a x) 1) :=
      (congrArg (evalTriv u) (finsuppLift_single_one (k := k)
        (fun z : Fin (a + a + 1) → Γ =>
          evalTriv u (Finsupp.single (backTuple a a z) 1) •
            Finsupp.single (frontTuple a a z) 1) x)).trans
        ((triv_klinear_of_hom u _ _).trans (mul_comm _ _))
    have hd1 : pairLin (awDiag k Γ (a + a) (Finsupp.single x 1)) =
        evalTriv u (Finsupp.single (frontTuple a a x) 1) *
        evalTriv u (Finsupp.single (backTuple a a x) 1) := by
      simp only [awDiag, finsuppLift_single_one, map_sum]
      rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (a + a + 1))]
      · dsimp only [pairLin]; rw [finsuppLift_single_one, dif_pos rfl]; rfl
      · intro p _ hne
        have hpne : p.1 ≠ a := fun h => hne (Fin.ext h)
        rw [finsuppLift_single_one, dif_neg hpne]
      · intro h; exact (h (Finset.mem_univ _)).elim
    have hd2 : pairLin (qSwap k Γ (a + a) (awDiag k Γ (a + a) (Finsupp.single x 1))) =
        -(evalTriv u (Finsupp.single (frontTuple a a x) 1) *
          evalTriv u (Finsupp.single (backTuple a a x) 1)) := by
      simp only [awDiag, finsuppLift_single_one, map_sum]
      rw [Finset.sum_eq_single (⟨a, by omega⟩ : Fin (a + a + 1))]
      · have hsign : (-1 : k) ^ (a * (a + a - a)) = -1 := by
          rw [Nat.add_sub_cancel]
          have hodd : Odd (a * a) := Odd.mul ⟨r, rfl⟩ ⟨r, rfl⟩
          exact hodd.neg_one_pow
        rw [qSwap, finsuppLift_single_one]; dsimp only
        rw [hsign, neg_one_smul, map_neg]
        congr 1
        have hsub : a + a - a = a := Nat.add_sub_cancel a a
        simp only [pairLin, finsuppLift_single_one,
          dif_pos hsub]
        rw [mul_comm]; rfl
      · intro p _ hne
        have hpne : a + a - p.1 ≠ a := fun h => hne (Fin.ext (by dsimp only [a] at *; omega))
        dsimp only [qSwap, pairLin]
        rw [finsuppLift_single_one, map_smul, finsuppLift_single_one, dif_neg hpne, smul_zero]
      · intro h; exact (h (Finset.mem_univ _)).elim
    change pairLin (awDiag k Γ (a + a) (Finsupp.single x 1) -
      qSwap k Γ (a + a) (awDiag k Γ (a + a) (Finsupp.single x 1))) = _
    rw [map_sub, hd1, hd2, hcup]; ring
  exact ⟨pairLin, hpair_inv, hpair_qD, hpair_diff⟩

/-- Odd-degree square-zero theorem: if `k` is a field with `(2 : k) ≠ 0` and `Γ` is any group,
then for every `r : ℕ` and every `α : Ext^{2r+1}_{k[Γ]}(k, k)`, `α.comp α rfl = 0`. -/
lemma odd_ext_sq_zero (k Γ : Type u) [Field k] [Group Γ] (h2 : (2 : k) ≠ 0) (r : ℕ)
    (α : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) (2 * r + 1)) :
    α.comp α rfl = 0 := by
  let res := barProjRes k Γ
  let m : ℕ := (2 * r + 1) + 2 * r
  have hm : (2 * r + 1) + (2 * r + 1) = m + 1 := rfl
  obtain ⟨u, hu, hα⟩ := res.extOfCocycle_surj (2 * r + 1) α
  have hcomp := res.extOfCocycle_comp u hu u hu (awLift u) (awLift_zero u) (awLift_comm u hu)
  refine (congrArg₂ (fun x y => Ext.comp x y rfl) hα.symm hα.symm).trans (hcomp.trans ?_)
  obtain ⟨pairLin, hpair_inv, hpair_qD, hpair_diff⟩ := odd_pairLin_exists k Γ r u hu
  let wLin : ((Fin (m + 1) → Γ) →₀ k) →ₗ[k] k :=
    (2 : k)⁻¹ • (pairLin.comp (awHom k Γ m))
  let w : res.P m ⟶ trivMonoidMod k Γ := repToTriv wLin (fun g v => by
    change (2 : k)⁻¹ • pairLin (awHom k Γ m (barRep k Γ m g v)) =
      (2 : k)⁻¹ • pairLin (awHom k Γ m v)
    rw [awHom_equiv]; exact congrArg ((2 : k)⁻¹ • ·) (hpair_inv g (awHom k Γ m v)))
  let cup : barModObj k Γ (m + 1) ⟶ trivMonoidMod k Γ := awLift u (2 * r + 1) ≫ u
  have hcup_coc : res.d (m + 1) ≫ cup = 0 := by
    change (res.d ((2 * r + 1) + (2 * r + 1)) ≫ awLift u (2 * r + 1)) ≫ u = 0
    rw [awLift_comm u hu (2 * r + 1), Category.assoc, hu, comp_zero]
  refine (res.extOfCocycle_eq_zero_iff m cup hcup_coc).mpr ⟨w, ?_⟩
  refine repToTriv_ext (fun v => ?_)
  refine Finsupp.induction_linear v
    (by change wLin (barDLin k Γ m 0) = evalTriv cup 0
        rw [map_zero, map_zero]; exact (map_zero cup.hom.toAddMonoidHom).symm)
    (fun a b ha hb => by
      change wLin (barDLin k Γ m (a + b)) = evalTriv cup (a + b)
      rw [map_add, map_add]
      exact (congrArg₂ (· + ·) ha hb).trans (map_add cup.hom.toAddMonoidHom a b).symm)
    (fun x c => ?_)
  change (2 : k)⁻¹ * pairLin (awHom k Γ m (barDLin k Γ m (Finsupp.single x c))) =
    evalTriv cup (Finsupp.single x c)
  rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, smul_eq_mul,
    triv_klinear_of_hom cup]
  have hs := congrArg pairLin (awHom_spec k Γ m (Finsupp.single x 1))
  have hqD0 : pairLin (qD k Γ (m + 1) (awHom k Γ (m + 1) (Finsupp.single x 1))) = 0 :=
    hpair_qD _
  have hpd : pairLin (awDiff k Γ (m + 1) (Finsupp.single x 1)) =
      2 * evalTriv cup (Finsupp.single x 1) := hpair_diff x
  rw [map_add, hqD0, zero_add, hpd] at hs
  rw [hs, ← mul_assoc, mul_comm (2 : k)⁻¹ c, mul_assoc, ← mul_assoc (2 : k)⁻¹,
    inv_mul_cancel₀ h2, one_mul]

lemma barExact_iff_ext_zero (k Γ : Type u) [CommRing k] [Group Γ] (n : ℕ) :
    (∀ (f : { f : (Fin (n + 2) → Γ) → k // ∀ (g : Γ) (x : Fin (n + 2) → Γ), f (gShift g x) = f x }),
      (∀ y : Fin (n + 3) → Γ,
        (∑ i : Fin (n + 3), (-1 : k) ^ (i : ℕ) * f.1 (y ∘ i.succAbove)) = 0) →
      ∃ (w : { w : (Fin (n + 1) → Γ) → k // ∀ (g : Γ) (x : Fin (n + 1) → Γ), w (gShift g x) = w x }),
        ∀ x : Fin (n + 2) → Γ,
          (∑ i : Fin (n + 2), (-1 : k) ^ (i : ℕ) * w.1 (x ∘ i.succAbove)) = f.1 x) ↔
    (∀ α : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) (n + 1), α = 0) := by
  let res := barProjRes k Γ
  constructor
  · intro hex α
    obtain ⟨u, hu, rfl⟩ := res.extOfCocycle_surj (n + 1) α
    let f : { f : (Fin (n + 2) → Γ) → k // ∀ g x, f (gShift g x) = f x } :=
      ⟨fun x => evalTriv u (Finsupp.single x (1 : k)),
       fun g x => (congrArg (evalTriv u) (barRep_single k Γ (n + 1) g x 1)).symm.trans
         (triv_inv_of_hom u g (Finsupp.single x (1 : k)))⟩
    have hdf : ∀ y : Fin (n + 3) → Γ,
        (∑ i : Fin (n + 3), (-1 : k) ^ (i : ℕ) * f.1 (y ∘ i.succAbove)) = 0 := fun y => by
      have h : evalTriv u (barDLin k Γ (n + 1) (Finsupp.single y (1 : k))) = 0 :=
        LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hu) (Finsupp.single y (1 : k))
      rw [barDLin_single] at h
      have hsum : ∀ (s : Finset (Fin (n + 3))),
          evalTriv u (∑ i ∈ s, ((-1 : k) ^ (i : ℕ)) • Finsupp.single (y ∘ i.succAbove) (1 : k)) =
            ∑ i ∈ s, (-1 : k) ^ (i : ℕ) * f.1 (y ∘ i.succAbove) := fun s => by
        classical
        refine Finset.induction_on s (evalTriv_zero u) (fun a t hat iht => by
          rw [Finset.sum_insert hat, Finset.sum_insert hat, evalTriv_add, iht,
            triv_klinear_of_hom])
      exact (hsum Finset.univ).symm.trans h
    obtain ⟨w, hw⟩ := hex f hdf
    refine (res.extOfCocycle_eq_zero_iff n u hu).mpr
      ⟨repToTriv (Finsupp.lift k k _ w.1) (fun g v => by
        refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
          (fun x c => by
            rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, barRep_single]
            congr 1; simpa using w.2 g x)), ?_⟩
    refine repToTriv_ext (fun v => ?_)
    refine Finsupp.induction_linear v
      (by exact (map_zero _).trans (evalTriv_zero u).symm)
      (fun a₁ a₂ h₁ h₂ =>
        (map_add _ a₁ a₂).trans ((congrArg₂ (· + ·) h₁ h₂).trans (evalTriv_add u a₁ a₂).symm))
      (fun x c => ?_)
    change (Finsupp.lift k k _ w.1) (barDLin k Γ n (Finsupp.single x c)) =
      evalTriv u (Finsupp.single x c)
    rw [← Finsupp.smul_single_one x c, map_smul, map_smul, smul_eq_mul, triv_klinear_of_hom]
    congr 1
    rw [barDLin_single, map_sum]
    refine (Finset.sum_congr rfl (fun i _ => ?_)).trans (hw x)
    rw [map_smul, finsuppLift_single_one, smul_eq_mul]
  · intro hzero f hdf
    let u : barModObj k Γ (n + 1) ⟶ trivMonoidMod k Γ :=
      repToTriv (Finsupp.lift k k _ f.1) (fun g v => by
        refine Finsupp.induction_linear v (by simp) (fun _ _ h₁ h₂ => by simp [map_add, h₁, h₂])
          (fun x c => by
            rw [← Finsupp.smul_single_one x c, map_smul, map_smul, map_smul, barRep_single]
            congr 1; rw [finsuppLift_single_one, finsuppLift_single_one]; exact f.2 g x))
    have hu : res.d (n + 1) ≫ u = 0 := by
      refine repToTriv_ext (fun v => ?_)
      change (Finsupp.lift k k _ f.1) (barDLin k Γ (n + 1) v) = 0
      refine Finsupp.induction_linear v (by simp)
        (fun _ _ h₁ h₂ => by rw [map_add, map_add, h₁, h₂, add_zero]) (fun y c => ?_)
      rw [← Finsupp.smul_single_one y c, map_smul, map_smul, smul_eq_mul]
      suffices (Finsupp.lift k k _ f.1) (barDLin k Γ (n + 1) (Finsupp.single y 1)) = 0 by
        rw [this, mul_zero]
      rw [barDLin_single, map_sum]
      exact (Finset.sum_congr rfl (fun i _ => by
        rw [map_smul, finsuppLift_single_one, smul_eq_mul])).trans (hdf y)
    obtain ⟨w, hw⟩ := (res.extOfCocycle_eq_zero_iff n u hu).mp (hzero (res.extOfCocycle u hu))
    refine ⟨⟨fun x => evalTriv w (Finsupp.single x (1 : k)),
      fun g x => (congrArg (evalTriv w) (barRep_single k Γ n g x 1)).symm.trans
        (triv_inv_of_hom w g (Finsupp.single x (1 : k)))⟩, fun x => ?_⟩
    have hx : evalTriv w (barDLin k Γ n (Finsupp.single x (1 : k))) =
        (Finsupp.lift k k _ f.1) (Finsupp.single x (1 : k)) :=
      LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hw) (Finsupp.single x (1 : k))
    rw [barDLin_single, finsuppLift_single_one] at hx
    have hsum : ∀ (s : Finset (Fin (n + 2))),
        evalTriv w (∑ i ∈ s, ((-1 : k) ^ (i : ℕ)) • Finsupp.single (x ∘ i.succAbove) (1 : k)) =
          ∑ i ∈ s, (-1 : k) ^ (i : ℕ) * evalTriv w (Finsupp.single (x ∘ i.succAbove) (1 : k)) :=
      fun s => by
        classical
        refine Finset.induction_on s (evalTriv_zero w) (fun a t hat iht => by
          rw [Finset.sum_insert hat, Finset.sum_insert hat, evalTriv_add, iht,
            triv_klinear_of_hom])
    exact (hsum Finset.univ).symm.trans hx

/-! ### Section 5: Non-vanishing of `Ext^{m+1}_{k[ℤ/3ℤ]}(k, k)` for all `m` when `char k = 3` -/

/-- Multiplicative wrapper for `ULift.{u} (ZMod 3)` of order `3`. -/
abbrev Cyc3 : Type u := Multiplicative (ULift.{u} (ZMod 3))

/-- Explicit generator `g_j` (`j : ZMod 3`) in `Cyc3`. -/
def cyc3El (j : ZMod 3) : Cyc3 := Multiplicative.ofAdd (ULift.up j)

lemma cyc3El_mul (a b : ZMod 3) : cyc3El.{u} a * cyc3El.{u} b = cyc3El.{u} (a + b) := rfl

lemma zmod3_ne01 : (0 : ZMod 3) ≠ 1 := fun h => by cases h
lemma zmod3_ne02 : (0 : ZMod 3) ≠ 2 := fun h => by cases h
lemma zmod3_ne12 : (1 : ZMod 3) ≠ 2 := fun h => by cases h

lemma cyc3El_inj {a b : ZMod 3} (h : cyc3El.{u} a = cyc3El.{u} b) : a = b :=
  congrArg (ULift.down ∘ Multiplicative.toAdd) h

lemma cyc3_decomp {k : Type u} [CommRing k] (r : MonoidAlgebra k Cyc3.{u}) :
    r = MonoidAlgebra.single (cyc3El 0) (r.coeff (cyc3El 0)) +
        MonoidAlgebra.single (cyc3El 1) (r.coeff (cyc3El 1)) +
        MonoidAlgebra.single (cyc3El 2) (r.coeff (cyc3El 2)) := by
  have hne01 : cyc3El.{u} 0 ≠ cyc3El 1 := fun h => zmod3_ne01 (cyc3El_inj h)
  have hne02 : cyc3El.{u} 0 ≠ cyc3El 2 := fun h => zmod3_ne02 (cyc3El_inj h)
  have hne12 : cyc3El.{u} 1 ≠ cyc3El 2 := fun h => zmod3_ne12 (cyc3El_inj h)
  have hcs : ∀ (a b : Cyc3.{u}) (c : k),
      (MonoidAlgebra.single a c).coeff b = if a = b then c else 0 :=
    fun _ _ _ => Finsupp.single_apply
  refine MonoidAlgebra.ext (Finsupp.ext (fun g => ?_))
  rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
    hcs, hcs, hcs]
  have hg : ∃ j : ZMod 3, g = cyc3El.{u} j := ⟨(Multiplicative.toAdd g).down, rfl⟩
  rcases hg with ⟨j, rfl⟩
  fin_cases j
  · change r.coeff (cyc3El 0) =
      ((if cyc3El 0 = cyc3El 0 then r.coeff (cyc3El 0) else 0) +
       (if cyc3El 1 = cyc3El 0 then r.coeff (cyc3El 1) else 0)) +
      (if cyc3El 2 = cyc3El 0 then r.coeff (cyc3El 2) else 0)
    rw [if_pos rfl, if_neg hne01.symm, if_neg hne02.symm, add_zero, add_zero]
  · change r.coeff (cyc3El 1) =
      ((if cyc3El 0 = cyc3El 1 then r.coeff (cyc3El 0) else 0) +
       (if cyc3El 1 = cyc3El 1 then r.coeff (cyc3El 1) else 0)) +
      (if cyc3El 2 = cyc3El 1 then r.coeff (cyc3El 2) else 0)
    rw [if_neg hne01, if_pos rfl, if_neg hne12.symm, zero_add, add_zero]
  · change r.coeff (cyc3El 2) =
      ((if cyc3El 0 = cyc3El 2 then r.coeff (cyc3El 0) else 0) +
       (if cyc3El 1 = cyc3El 2 then r.coeff (cyc3El 1) else 0)) +
      (if cyc3El 2 = cyc3El 2 then r.coeff (cyc3El 2) else 0)
    rw [if_neg hne02, if_neg hne12, if_pos rfl, add_zero, zero_add]

/-- 2-periodic free resolution of `k` over `k[ℤ/3ℤ]` in characteristic `3`, proving
`∃ α : Ext^{m+1}_{k[Cyc3]}(k, k), α ≠ 0` for every `m : ℕ`. -/
lemma cyc3_ext_ne_zero (k : Type u) [Field k] [CharP k 3] (m : ℕ) :
    ∃ α : Ext.{u} (trivMonoidMod k Cyc3.{u}) (trivMonoidMod k Cyc3.{u}) (m + 1), α ≠ 0 := by
  let R := MonoidAlgebra k Cyc3.{u}
  let e0 : R := MonoidAlgebra.single (cyc3El 0) 1
  let e1 : R := MonoidAlgebra.single (cyc3El 1) 1
  let e2 : R := MonoidAlgebra.single (cyc3El 2) 1
  let τ : R := e1 - e0
  let ν : R := e0 + e1 + e2
  have hne01 : cyc3El.{u} 0 ≠ cyc3El 1 := fun h => zmod3_ne01 (cyc3El_inj h)
  have hne02 : cyc3El.{u} 0 ≠ cyc3El 2 := fun h => zmod3_ne02 (cyc3El_inj h)
  have hne12 : cyc3El.{u} 1 ≠ cyc3El 2 := fun h => zmod3_ne12 (cyc3El_inj h)
  have hmul : ∀ (a b : ZMod 3) (c d : k),
      MonoidAlgebra.single (cyc3El.{u} a) c * MonoidAlgebra.single (cyc3El.{u} b) d =
        MonoidAlgebra.single (cyc3El.{u} (a + b)) (c * d) := fun a b c d => by
    rw [MonoidAlgebra.single_mul_single, cyc3El_mul]
  have h11 : (1 : ZMod 3) + 1 = 2 := rfl
  have h12 : (1 : ZMod 3) + 2 = 0 := rfl
  have h21 : (2 : ZMod 3) + 1 = 0 := rfl
  have h22 : (2 : ZMod 3) + 2 = 1 := rfl
  have hmul_τ : ∀ r : R, r * τ =
      MonoidAlgebra.single (cyc3El 0) (r.coeff (cyc3El 2) - r.coeff (cyc3El 0)) +
      MonoidAlgebra.single (cyc3El 1) (r.coeff (cyc3El 0) - r.coeff (cyc3El 1)) +
      MonoidAlgebra.single (cyc3El 2) (r.coeff (cyc3El 1) - r.coeff (cyc3El 2)) := fun r => by
    conv_lhs => rw [cyc3_decomp r]
    have hadd : ∀ (g : Cyc3.{u}) (a b : k),
        MonoidAlgebra.single g (a - b) = MonoidAlgebra.single g a - MonoidAlgebra.single g b :=
      fun g a b => by rw [sub_eq_add_neg, MonoidAlgebra.single_add, MonoidAlgebra.single_neg,
        ← sub_eq_add_neg]
    dsimp only [τ, e0, e1]
    simp only [mul_sub, add_mul, hmul, mul_one, zero_add, add_zero, h11, h21, hadd]
    abel
  have hmul_ν : ∀ r : R, r * ν =
      MonoidAlgebra.single (cyc3El 0)
        (r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2)) +
      MonoidAlgebra.single (cyc3El 1)
        (r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2)) +
      MonoidAlgebra.single (cyc3El 2)
        (r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2)) := fun r => by
    conv_lhs => rw [cyc3_decomp r]
    simp only [ν, e0, e1, e2, mul_add, add_mul, hmul, mul_one, zero_add, add_zero,
      h11, h12, h21, h22]
    have hadd : ∀ (g : Cyc3.{u}) (a b c : k),
        MonoidAlgebra.single g (a + b + c) =
          MonoidAlgebra.single g a + MonoidAlgebra.single g b + MonoidAlgebra.single g c :=
      fun g a b c => by rw [MonoidAlgebra.single_add, MonoidAlgebra.single_add]
    rw [hadd, hadd, hadd]; abel
  have hcs : ∀ (a b : Cyc3.{u}) (c : k),
      (MonoidAlgebra.single a c).coeff b = if a = b then c else 0 :=
    fun a b c => Finsupp.single_apply
  have hcoeff0 : ∀ c₀ c₁ c₂ : k,
      (MonoidAlgebra.single (cyc3El.{u} 0) c₀ + MonoidAlgebra.single (cyc3El 1) c₁ +
        MonoidAlgebra.single (cyc3El 2) c₂).coeff (cyc3El 0) = c₀ := fun c₀ c₁ c₂ => by
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hcs, hcs, hcs, if_pos rfl, if_neg hne01.symm, if_neg hne02.symm, add_zero, add_zero]
  have hcoeff1 : ∀ c₀ c₁ c₂ : k,
      (MonoidAlgebra.single (cyc3El.{u} 0) c₀ + MonoidAlgebra.single (cyc3El 1) c₁ +
        MonoidAlgebra.single (cyc3El 2) c₂).coeff (cyc3El 1) = c₁ := fun c₀ c₁ c₂ => by
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hcs, hcs, hcs, if_neg hne01, if_pos rfl, if_neg hne12.symm, zero_add, add_zero]
  have hcoeff2 : ∀ c₀ c₁ c₂ : k,
      (MonoidAlgebra.single (cyc3El.{u} 0) c₀ + MonoidAlgebra.single (cyc3El 1) c₁ +
        MonoidAlgebra.single (cyc3El 2) c₂).coeff (cyc3El 2) = c₂ := fun c₀ c₁ c₂ => by
    rw [MonoidAlgebra.coeff_add, MonoidAlgebra.coeff_add, Finsupp.add_apply, Finsupp.add_apply,
      hcs, hcs, hcs, if_neg hne02, if_neg hne12, if_pos rfl, add_zero, zero_add]
  have haug_r : ∀ r : R,
      monoidAug k Cyc3.{u} r = r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2) :=
    fun r => by conv_lhs => rw [cyc3_decomp r]; simp [map_add, monoidAug_single]
  have h3 : (3 : k) = 0 := CharP.cast_eq_zero k 3
  have haug_τ : monoidAug k Cyc3.{u} τ = 0 := by simp [τ, e0, e1, map_sub, monoidAug_single]
  have haug_ν : monoidAug k Cyc3.{u} ν = 0 := by
    simp only [ν, e0, e1, e2, map_add, monoidAug_single]
    rw [show (1 : k) + 1 + 1 = (3 : k) from by norm_num, h3]
  have hexact_sum : ∀ r : R, r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2) = 0 →
      ∃ y : R, y * τ = r := fun r hs => by
    let y : R := MonoidAlgebra.single (cyc3El 0) (-r.coeff (cyc3El 0)) +
      MonoidAlgebra.single (cyc3El 1) (r.coeff (cyc3El 2)) +
      MonoidAlgebra.single (cyc3El 2) 0
    refine ⟨y, ?_⟩
    rw [hmul_τ y, hcoeff0, hcoeff1, hcoeff2, zero_sub, neg_neg, sub_zero]
    have hmid : -r.coeff (cyc3El 0) - r.coeff (cyc3El 2) = r.coeff (cyc3El 1) := by
      calc -r.coeff (cyc3El 0) - r.coeff (cyc3El 2)
          = r.coeff (cyc3El 1) -
              (r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2)) := by ring
        _ = r.coeff (cyc3El 1) := by rw [hs, sub_zero]
    rw [hmid]; exact (cyc3_decomp r).symm
  let gen : ℕ → R := fun n => if n % 2 = 0 then τ else ν
  let rmul : R → R →ₗ[R] R := fun a =>
    { toFun := fun r => r * a
      map_add' := fun r₁ r₂ => add_mul r₁ r₂ a
      map_smul' := fun s r => mul_assoc s r a }
  let _ : Module R k := Module.compHom k (monoidAug k Cyc3.{u})
  let augHom : ModuleCat.of R R ⟶ trivMonoidMod k Cyc3.{u} :=
    ModuleCat.ofHom (X := ModuleCat.of R R) (Y := trivMonoidMod k Cyc3.{u})
      { toFun := monoidAug k Cyc3.{u}
        map_add' := map_add _
        map_smul' := fun s r => map_mul (monoidAug k Cyc3.{u}) s r }
  have hproj : Projective (ModuleCat.of R R) := by
    have : Module.Projective R R := Module.Projective.of_basis (Module.Basis.singleton PUnit.{1} R)
    exact ModuleCat.projective_of_categoryTheory_projective _
  let res : ProjRes (trivMonoidMod k Cyc3.{u}) :=
    { P := fun _ => ModuleCat.of R R
      proj := fun _ => hproj
      d := fun n => ModuleCat.ofHom (rmul (gen n))
      aug := augHom
      aug_surj := fun c => ⟨(show ModuleCat.of R R from MonoidAlgebra.single (cyc3El 0) (c : k)),
        monoidAug_single k Cyc3.{u} (cyc3El 0) (c : k)⟩
      d_comp_aug := ModuleCat.hom_ext (LinearMap.ext (fun r => by
        change monoidAug k Cyc3.{u} (r * τ) = 0
        rw [map_mul, haug_τ, mul_zero]))
      d_comp_d := fun n => ModuleCat.hom_ext (LinearMap.ext (fun r => by
        change r * gen (n + 1) * gen n = 0
        by_cases hn : n % 2 = 0
        · have hn1 : (n + 1) % 2 ≠ 0 := by omega
          simp only [gen, if_pos hn, if_neg hn1]
          rw [hmul_ν r, hmul_τ, hcoeff0, hcoeff1, hcoeff2]
          simp only [sub_self, MonoidAlgebra.single_zero, add_zero]
        · have hn1 : (n + 1) % 2 = 0 := by omega
          simp only [gen, if_neg hn, if_pos hn1]
          rw [hmul_τ r, hmul_ν, hcoeff0, hcoeff1, hcoeff2]
          have h0 : (r.coeff (cyc3El 2) - r.coeff (cyc3El 0)) +
              (r.coeff (cyc3El 0) - r.coeff (cyc3El 1)) +
              (r.coeff (cyc3El 1) - r.coeff (cyc3El 2)) = 0 := by ring
          simp only [h0, MonoidAlgebra.single_zero, add_zero]))
      exact_aug := fun r hr => hexact_sum r ((haug_r r).symm.trans hr)
      exact_d := fun n r hr => by
        change r * gen n = 0 at hr
        by_cases hn : n % 2 = 0
        · have hn1 : (n + 1) % 2 ≠ 0 := by omega
          simp only [gen, if_pos hn] at hr
          rw [hmul_τ r] at hr
          have h01 : r.coeff (cyc3El 0) = r.coeff (cyc3El 1) := sub_eq_zero.mp
            ((hcoeff1 _ _ _).symm.trans (congrArg (fun f : R => f.coeff (cyc3El 1)) hr))
          have h12' : r.coeff (cyc3El 1) = r.coeff (cyc3El 2) := sub_eq_zero.mp
            ((hcoeff2 _ _ _).symm.trans (congrArg (fun f : R => f.coeff (cyc3El 2)) hr))
          refine ⟨MonoidAlgebra.single (cyc3El 0) (r.coeff (cyc3El 0)), ?_⟩
          change MonoidAlgebra.single (cyc3El 0) (r.coeff (cyc3El 0)) * gen (n + 1) = r
          simp only [gen, if_neg hn1]
          rw [hmul_ν, hcs, hcs, hcs, if_pos rfl, if_neg hne01, if_neg hne02, add_zero, add_zero]
          conv_rhs => rw [cyc3_decomp r, ← h12', ← h01]
        · have hn1 : (n + 1) % 2 = 0 := by omega
          simp only [gen, if_neg hn] at hr
          rw [hmul_ν r] at hr
          have hs : r.coeff (cyc3El 0) + r.coeff (cyc3El 1) + r.coeff (cyc3El 2) = 0 :=
            (hcoeff0 _ _ _).symm.trans (congrArg (fun f : R => f.coeff (cyc3El 0)) hr)
          obtain ⟨y, hy⟩ := hexact_sum r hs
          refine ⟨y, ?_⟩
          change y * gen (n + 1) = r
          simpa only [gen, if_pos hn1] using hy }
  have haug_gen : ∀ n : ℕ, monoidAug k Cyc3.{u} (gen n) = 0 := fun n => by
    dsimp only [gen]; split_ifs <;> assumption
  have hu : res.d (m + 1) ≫ augHom = 0 := ModuleCat.hom_ext (LinearMap.ext (fun r => by
    change monoidAug k Cyc3.{u} (r * gen (m + 1)) = 0
    rw [map_mul, haug_gen, mul_zero]))
  refine ⟨res.extOfCocycle augHom hu, fun hzero => ?_⟩
  obtain ⟨w, hw⟩ := (res.extOfCocycle_eq_zero_iff m augHom hu).mp hzero
  have h1 : (w.hom ((1 : R) * gen m) : k) = monoidAug k Cyc3.{u} (1 : R) :=
    LinearMap.congr_fun (ModuleCat.hom_ext_iff.mp hw) (1 : R)
  rw [one_mul, map_one, show gen m = gen m • (1 : R) from (mul_one _).symm] at h1
  let w1 : k := w.hom (1 : R)
  have hsm : (w.hom (gen m • (1 : R)) : k) = monoidAug k Cyc3.{u} (gen m) * w1 :=
    w.hom.map_smul (gen m) (1 : R)
  rw [hsm, haug_gen, zero_mul] at h1
  exact (one_ne_zero (α := k)) h1.symm

end MO243396Sec35

namespace MO243396Sec4

universe u

/-! ### Section 4: Bar cochains and UCT/Bockstein vanishing for finite groups at odd primes -/

/-- The `i`-th simplicial face `(x_0, ..., x_{n+1}) ↦ (x_0, ..., x̂_i, ..., x_{n+1})`. -/
def sface {Γ : Type*} {n : ℕ} (i : Fin (n + 2)) (x : Fin (n + 2) → Γ) : Fin (n + 1) → Γ :=
  x ∘ i.succAbove

/-- Left diagonal translation of a tuple `(x_0, ..., x_n)` by `g : Γ`. -/
def gshift {Γ : Type*} [Mul Γ] {n : ℕ} (g : Γ) (x : Fin n → Γ) : Fin n → Γ :=
  fun i => g * x i

lemma sface_gshift {Γ : Type*} [Mul Γ] {n : ℕ} (i : Fin (n + 2)) (g : Γ)
    (x : Fin (n + 2) → Γ) : sface i (gshift g x) = gshift g (sface i x) := rfl

lemma sface_sface {Γ : Type*} {n : ℕ} (i j : Fin (n + 2)) (hij : i ≤ j)
    (x : Fin (n + 3) → Γ) :
    sface i (sface j.succ x) = sface j (sface i.castSucc x) := by
  funext m
  change x (j.succ.succAbove (i.succAbove m)) = x (i.castSucc.succAbove (j.succAbove m))
  by_cases hm : m.castSucc < i
  · have hmj : m.castSucc < j := lt_of_lt_of_le hm hij
    have hmj' : m.castSucc.castSucc < j.succ := lt_trans (Fin.castSucc_lt_castSucc_iff.mpr hmj) (j.castSucc_lt_succ)
    rw [Fin.succAbove_of_castSucc_lt _ _ hm, Fin.succAbove_of_castSucc_lt _ _ hmj',
      Fin.succAbove_of_castSucc_lt _ _ hmj,
      Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hm)]
  · have him : i ≤ m.castSucc := not_lt.mp hm
    rw [Fin.succAbove_of_le_castSucc _ _ him]
    by_cases hmj : m.castSucc < j
    · have h1 : m.succ.castSucc < j.succ := Fin.succ_lt_succ_iff.mpr hmj
      have h2 : i.castSucc ≤ m.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr him
      rw [Fin.succAbove_of_castSucc_lt _ _ h1, Fin.succAbove_of_castSucc_lt _ _ hmj,
        Fin.succAbove_of_le_castSucc _ _ h2]; rfl
    · have hjm : j ≤ m.castSucc := not_lt.mp hmj
      have h1 : j.succ ≤ m.succ.castSucc := Fin.succ_le_succ_iff.mpr hjm
      have h2 : i.castSucc ≤ m.succ.castSucc := le_trans (Fin.castSucc_le_castSucc_iff.mpr hij) (le_trans (le_of_lt j.castSucc_lt_succ) h1)
      rw [Fin.succAbove_of_le_castSucc _ _ h1, Fin.succAbove_of_le_castSucc _ _ hjm,
        Fin.succAbove_of_le_castSucc _ _ h2]

/-- Homogeneous `Γ`-invariant `n`-cochains with coefficients in a commutative ring `R`. -/
def BarCochain (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] (n : ℕ) :
    Submodule R ((Fin (n + 1) → Γ) → R) where
  carrier := { f | ∀ (g : Γ) (x : Fin (n + 1) → Γ), f (gshift g x) = f x }
  zero_mem' _ _ := rfl
  add_mem' {f₁ f₂} h₁ h₂ g x := by change f₁ _ + f₂ _ = f₁ x + f₂ x; rw [h₁, h₂]
  smul_mem' c {f} hf g x := by change c * f _ = c * f x; rw [hf]

/-- The homogeneous bar coboundary `δ^n : C^n(Γ, R) →ₗ[R] C^{n+1}(Γ, R)`. -/
def barDelta (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] (n : ℕ) :
    BarCochain R Γ n →ₗ[R] BarCochain R Γ (n + 1) where
  toFun f := ⟨fun x => ∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * f.1 (sface i x),
    fun g x => Finset.sum_congr rfl (fun i _ => by rw [sface_gshift, f.2])⟩
  map_add' f₁ f₂ := by
    ext x; simp only [Submodule.coe_add, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    ext x; simp only [Submodule.coe_smul_of_tower, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)

/-- `δ^{n+1} ∘ δ^n = 0`. -/
lemma barDelta_comp_barDelta (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] (n : ℕ)
    (f : BarCochain R Γ n) :
    barDelta R Γ (n + 1) (barDelta R Γ n f) = 0 := by
  ext x
  change ∑ j : Fin (n + 3), (-1 : R) ^ (j : ℕ) *
    (∑ i : Fin (n + 2), (-1 : R) ^ (i : ℕ) * f.1 (sface i (sface j x))) = 0
  simp_rw [Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  -- Split pairs (i : Fin (n + 2), j : Fin (n + 3)) into j ≤ i.castSucc and i.castSucc < j
  let term : Fin (n + 2) → Fin (n + 3) → R := fun i j =>
    ((-1 : R) ^ (j : ℕ) * (-1 : R) ^ (i : ℕ)) * f.1 (sface i (sface j x))
  change ∑ i : Fin (n + 2), ∑ j : Fin (n + 3), term i j = 0
  have hsplit : ∀ i : Fin (n + 2), ∑ j : Fin (n + 3), term i j =
      (∑ j : Fin (n + 2), if i ≤ j then term i j.succ else 0) +
      (∑ j : Fin (n + 2), if j ≤ i then term i j.castSucc else 0) := by
    intro i
    have h1 : ∑ j : Fin (n + 3), term i j =
        (∑ j : Fin (n + 3), if i.castSucc < j then term i j else 0) +
        (∑ j : Fin (n + 3), if j ≤ i.castSucc then term i j else 0) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      by_cases h : i.castSucc < j
      · rw [if_pos h, if_neg (not_le.mpr h), add_zero]
      · rw [if_neg h, if_pos (not_lt.mp h), zero_add]
    rw [h1]; congr 1
    · rw [Fin.sum_univ_succ]
      have h0 : ¬ (i.castSucc < (0 : Fin (n + 3))) := not_lt_of_ge (Fin.zero_le _)
      rw [if_neg h0, zero_add]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hiff : (i.castSucc < j.succ) ↔ (i ≤ j) := Fin.castSucc_lt_succ_iff
      by_cases h : i ≤ j
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
    · rw [Fin.sum_univ_castSucc]
      have hlast : ¬ (Fin.last (n + 2) ≤ i.castSucc) := not_le_of_gt (Fin.castSucc_lt_last i)
      rw [if_neg hlast, add_zero]
      refine Finset.sum_congr rfl (fun j _ => ?_)
      have hiff : (j.castSucc ≤ i.castSucc) ↔ (j ≤ i) := Fin.castSucc_le_castSucc_iff
      by_cases h : j ≤ i
      · rw [if_pos (hiff.mpr h), if_pos h]
      · rw [if_neg (mt hiff.mp h), if_neg h]
  simp_rw [hsplit, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => if j ≤ i then term i j.castSucc else 0)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun i _ => ?_)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_eq_zero (fun j _ => ?_)
  by_cases h : i ≤ j
  · rw [if_pos h, if_pos h]
    dsimp only [term]
    rw [sface_sface i j h x, Fin.val_succ, Fin.val_castSucc, pow_succ]
    ring
  · rw [if_neg h, if_neg h, add_zero]

/-- Exactness of `C^{n-1}(Γ, R) → C^n(Γ, R) → C^{n+1}(Γ, R)` in degree `n + 1` (vanishing of
`H^{n+1}(Γ, R)`). -/
def BarExact (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] (n : ℕ) : Prop :=
  ∀ f : BarCochain R Γ (n + 1), barDelta R Γ (n + 1) f = 0 →
    ∃ g : BarCochain R Γ n, barDelta R Γ n g = f

/-- Inhomogeneous equivalence `BarCochain R Γ n ≃ₗ[R] ((Fin n → Γ) → R)`. -/
def barInhomEquiv (R : Type*) [CommRing R] (Γ : Type*) [Group Γ] (n : ℕ) :
    BarCochain R Γ n ≃ₗ[R] ((Fin n → Γ) → R) where
  toFun f h := f.1 (Fin.cons 1 h)
  invFun φ := ⟨fun x => φ (fun i => (x 0)⁻¹ * x i.succ), fun g x =>
    congrArg φ (funext (fun i => by dsimp [gshift]; rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]))⟩
  left_inv f := by
    ext x
    have h1 := f.2 (x 0)⁻¹ x
    dsimp only at h1 ⊢
    rw [← h1]; apply congrArg f.1; funext i
    refine Fin.cases ?_ (fun j => rfl) i
    change 1 = (x 0)⁻¹ * x 0; exact (inv_mul_cancel (x 0)).symm
  right_inv φ := by
    funext h; apply congrArg φ; funext i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Averaging/transfer annihilates `H^{n+1}(Γ, ℤ)` by `|Γ|` for any finite group `Γ`. -/
lemma card_smul_coboundary (Γ : Type*) [Group Γ] [Fintype Γ] (n : ℕ)
    (f : BarCochain ℤ Γ (n + 1)) (hf : barDelta ℤ Γ (n + 1) f = 0) :
    ∃ w : BarCochain ℤ Γ n, barDelta ℤ Γ n w = (Fintype.card Γ : ℤ) • f := by
  let w : BarCochain ℤ Γ n :=
    ⟨fun x => (-1 : ℤ) ^ (n + 1) * ∑ y : Γ, f.1 (Fin.snoc x y),
     fun g x => by
       dsimp only; congr 1
       rw [← Equiv.sum_comp (Equiv.mulLeft g) (fun y => f.1 (Fin.snoc (gshift g x) y))]
       refine Finset.sum_congr rfl (fun y _ => ?_)
       have hsnoc : Fin.snoc (gshift g x) (g * y) = gshift g (Fin.snoc x y) := by
         funext i
         refine Fin.lastCases ?_ (fun j => ?_) i
         · simp [gshift]
         · simp [gshift]
       change f.1 (Fin.snoc (gshift g x) (g * y)) = f.1 (Fin.snoc x y)
       rw [hsnoc, f.2]⟩
  refine ⟨w, ?_⟩
  ext z
  have hsum : ∑ y : Γ, (barDelta ℤ Γ (n + 1) f).1 (Fin.snoc z y) = 0 := by
    rw [hf]; exact Finset.sum_const_zero
  have hexpand : ∀ y : Γ, (barDelta ℤ Γ (n + 1) f).1 (Fin.snoc z y) =
      (∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) * f.1 (Fin.snoc (sface i z) y)) +
      (-1 : ℤ) ^ (n + 2) * f.1 z := by
    intro y
    change ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) * f.1 (sface i (Fin.snoc z y)) = _
    rw [Fin.sum_univ_castSucc]
    congr 1
    · refine Finset.sum_congr rfl (fun i _ => ?_)
      congr 2; apply congrArg f.1; funext j
      refine Fin.lastCases ?_ (fun r => ?_) j
      · change (Fin.snoc z y : Fin (n + 3) → Γ) (i.castSucc.succAbove (Fin.last (n + 1))) =
          (Fin.snoc (sface i z) y : Fin (n + 2) → Γ) (Fin.last (n + 1))
        have hlt : i.castSucc < (Fin.last (n + 1)).succ := by
          rw [Fin.succ_last]; exact Fin.castSucc_lt_last i
        rw [Fin.succAbove_of_lt_succ _ _ hlt, Fin.succ_last, Fin.snoc_last, Fin.snoc_last]
      · change (Fin.snoc z y : Fin (n + 3) → Γ) (i.castSucc.succAbove r.castSucc) =
          (Fin.snoc (sface i z) y : Fin (n + 2) → Γ) r.castSucc
        rw [Fin.snoc_castSucc]
        by_cases h : r.castSucc < i
        · have h' : r.castSucc.castSucc < i.castSucc := Fin.castSucc_lt_castSucc_iff.mpr h
          rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.snoc_castSucc]
          change z r.castSucc = z (i.succAbove r)
          rw [Fin.succAbove_of_castSucc_lt _ _ h]
        · have hle : i ≤ r.castSucc := not_lt.mp h
          have hle' : i.castSucc ≤ r.castSucc.castSucc := Fin.castSucc_le_castSucc_iff.mpr hle
          rw [Fin.succAbove_of_le_castSucc _ _ hle']
          have hsr : r.castSucc.succ = r.succ.castSucc := rfl
          rw [hsr, Fin.snoc_castSucc]
          change z r.succ = z (i.succAbove r)
          rw [Fin.succAbove_of_le_castSucc _ _ hle]
    · congr 2; apply congrArg f.1; funext j
      change (Fin.snoc z y : Fin (n + 3) → Γ) ((Fin.last (n + 2)).succAbove j) = z j
      rw [Fin.succAbove_last, Fin.snoc_castSucc]
  simp_rw [hexpand] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Finset.sum_comm] at hsum
  simp_rw [← Finset.mul_sum] at hsum
  have hbw : (barDelta ℤ Γ n w).1 z =
      (-1 : ℤ) ^ (n + 1) * ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) *
        ∑ y : Γ, f.1 (Fin.snoc (sface i z) y) := by
    change ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) *
      ((-1 : ℤ) ^ (n + 1) * ∑ y : Γ, f.1 (Fin.snoc (sface i z) y)) = _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun i _ => by ring)
  change (barDelta ℤ Γ n w).1 z = (Fintype.card Γ : ℤ) * f.1 z
  have hsign : (-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  have hmul := congrArg ((-1 : ℤ) ^ (n + 1) * ·) hsum
  simp only [mul_add, mul_zero, nsmul_eq_mul] at hmul
  rw [← hbw, show (-1 : ℤ) ^ (n + 2) = -((-1 : ℤ) ^ (n + 1)) from by rw [pow_succ]; ring] at hmul
  have hmul' : (barDelta ℤ Γ n w).1 z -
      ((-1 : ℤ) ^ (n + 1) * (-1 : ℤ) ^ (n + 1)) * ((Fintype.card Γ : ℤ) * f.1 z) = 0 := by
    linarith
  rw [hsign, one_mul, sub_eq_zero] at hmul'
  exact hmul'

/-- Explicit setoid of cohomologous integral bar `(n + 1)`-cocycles. -/
def barCocycle (Γ : Type*) [Group Γ] (n : ℕ) : Type _ :=
  { f : BarCochain ℤ Γ (n + 1) // barDelta ℤ Γ (n + 1) f = 0 }

def barSetoid (Γ : Type*) [Group Γ] (n : ℕ) : Setoid (barCocycle Γ n) where
  r f g := ∃ w : BarCochain ℤ Γ n, barDelta ℤ Γ n w = f.1 - g.1
  iseqv :=
    { refl := fun f => ⟨0, by rw [map_zero, sub_self]⟩
      symm := fun ⟨w, hw⟩ => ⟨-w, by rw [map_neg, hw, neg_sub]⟩
      trans := fun ⟨w₁, hw₁⟩ ⟨w₂, hw₂⟩ => ⟨w₁ + w₂, by rw [map_add, hw₁, hw₂]; abel⟩ }

/-- The integral cohomology group `H^{n+1}(Γ, ℤ) = ker δ^{n+1} / range δ^n`. -/
def BarIntCohom (Γ : Type*) [Group Γ] (n : ℕ) : Type _ :=
  Quotient (barSetoid Γ n)

lemma barIntCohom_finite (Γ : Type*) [Group Γ] [Fintype Γ] (n : ℕ) :
    Finite (BarIntCohom Γ n) := by
  let c : ℕ := Fintype.card Γ
  have hc : 0 < c := Fintype.card_pos
  have : NeZero c := ⟨Nat.ne_of_gt hc⟩
  let sameMod : Setoid (barCocycle Γ n) :=
    { r := fun f g => ∀ x, ((f.1.1 x : ℤ) : ZMod c) = ((g.1.1 x : ℤ) : ZMod c)
      iseqv := ⟨fun _ _ => rfl, fun h x => (h x).symm, fun h₁ h₂ x => (h₁ x).trans (h₂ x)⟩ }
  have hle : ∀ f g : barCocycle Γ n, sameMod.r f g → (barSetoid Γ n).r f g := by
    intro f g hfg
    have hdiv : ∀ x, (c : ℤ) ∣ (f.1.1 x - g.1.1 x) := fun x =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ c).mp (by rw [Int.cast_sub, hfg x, sub_self])
    let q : BarCochain ℤ Γ (n + 1) :=
      ⟨fun x => (f.1.1 x - g.1.1 x) / (c : ℤ),
       fun γ x => by dsimp only; rw [f.1.2, g.1.2]⟩
    have hcq : (c : ℤ) • q = f.1 - g.1 := by
      ext x; exact Int.mul_ediv_cancel' (hdiv x)
    have hqd : barDelta ℤ Γ (n + 1) q = 0 := by
      have h1 : (c : ℤ) • barDelta ℤ Γ (n + 1) q = 0 := by
        rw [← map_smul, hcq, map_sub, f.2, g.2, sub_self]
      ext x
      have h2 : (c : ℤ) * (barDelta ℤ Γ (n + 1) q).1 x = 0 := congrFun (congrArg Subtype.val h1) x
      exact (mul_eq_zero.mp h2).resolve_left (Nat.cast_ne_zero.mpr (Nat.ne_of_gt hc))
    obtain ⟨w, hw⟩ := card_smul_coboundary Γ n q hqd
    exact ⟨w, hw.trans hcq⟩
  let toMod : Quotient sameMod → ((Fin (n + 2) → Γ) → ZMod c) :=
    Quotient.lift (fun f x => ((f.1.1 x : ℤ) : ZMod c)) (fun _ _ h => funext h)
  have hinj : Function.Injective toMod := by
    intro a b hab
    obtain ⟨f, rfl⟩ := Quotient.exists_rep a
    obtain ⟨g, rfl⟩ := Quotient.exists_rep b
    exact Quotient.sound (fun x => congrFun hab x)
  have : Finite (Quotient sameMod) := Finite.of_injective toMod hinj
  let proj : Quotient sameMod → BarIntCohom Γ n :=
    Quotient.lift (fun f => Quotient.mk (barSetoid Γ n) f)
      (fun f g h => Quotient.sound (hle f g h))
  exact Finite.of_surjective proj (fun y => by
    obtain ⟨f, rfl⟩ := Quotient.exists_rep y
    exact ⟨Quotient.mk sameMod f, rfl⟩)

/-- Mod-`p` reduction of bar cochains `C^n(Γ, ℤ) →+ C^n(Γ, ZMod p)`. -/
def barMod (p : ℕ) (Γ : Type*) [Group Γ] (n : ℕ) :
    BarCochain ℤ Γ n →+ BarCochain (ZMod p) Γ n where
  toFun f := ⟨fun x => ((f.1 x : ℤ) : ZMod p), fun g x => by dsimp only; rw [f.2]⟩
  map_zero' := by ext x; exact Int.cast_zero
  map_add' f₁ f₂ := by ext x; exact Int.cast_add _ _

lemma barMod_surjective (p : ℕ) [NeZero p] (Γ : Type*) [Group Γ] (n : ℕ) :
    Function.Surjective (barMod p Γ n) := by
  intro f
  let φ : (Fin n → Γ) → ℤ := fun h => (f.1 (Fin.cons 1 h)).val
  refine ⟨(barInhomEquiv ℤ Γ n).symm φ, ?_⟩
  apply (barInhomEquiv (ZMod p) Γ n).injective
  funext h
  have h1 : barInhomEquiv ℤ Γ n ((barInhomEquiv ℤ Γ n).symm φ) h = φ h := by
    rw [LinearEquiv.apply_symm_apply]
  exact (congrArg (Int.cast (R := ZMod p)) h1).trans (by
    dsimp only [φ, barInhomEquiv]; rw [Int.cast_natCast]; exact ZMod.natCast_zmod_val _)

lemma barMod_delta (p : ℕ) (Γ : Type*) [Group Γ] (n : ℕ) (f : BarCochain ℤ Γ n) :
    barMod p Γ (n + 1) (barDelta ℤ Γ n f) = barDelta (ZMod p) Γ n (barMod p Γ n f) := by
  ext x; simp [barMod, barDelta]

lemma barMod_eq_zero_iff (p : ℕ) (Γ : Type*) [Group Γ] (n : ℕ) (f : BarCochain ℤ Γ n) :
    barMod p Γ n f = 0 ↔ ∃ g : BarCochain ℤ Γ n, (p : ℤ) • g = f := by
  constructor
  · intro h
    have hdvd : ∀ x, (p : ℤ) ∣ f.1 x := fun x =>
      (ZMod.intCast_zmod_eq_zero_iff_dvd (f.1 x) p).mp
        (by simpa [barMod] using congrFun (congrArg Subtype.val h) x)
    refine ⟨⟨fun x => f.1 x / (p : ℤ), fun g x => by dsimp only; rw [f.2]⟩, ?_⟩
    ext x; exact Int.mul_ediv_cancel' (hdvd x)
  · rintro ⟨g, rfl⟩
    ext x; simp [barMod]

/-- Multiplication by `p` on `BarIntCohom Γ n`. -/
def mulPCohom (p : ℕ) (Γ : Type*) [Group Γ] (n : ℕ) :
    BarIntCohom Γ n → BarIntCohom Γ n :=
  Quotient.lift
    (fun f => Quotient.mk (barSetoid Γ n)
      ⟨(p : ℤ) • f.1, by rw [map_smul, f.2, smul_zero]⟩)
    (fun f g ⟨w, hw⟩ => Quotient.sound
      ⟨(p : ℤ) • w, by rw [map_smul, hw, smul_sub]⟩)

/-- Key UCT/Bockstein pigeonhole lemma: for a finite group `Γ` and a prime `p`, if
`H^{2m+1}(Γ, ZMod p) = 0` for all `m : ℕ`, then `H^n(Γ, ZMod p) = 0` for all `n ≥ 1`. -/
lemma barExact_all_of_odd (p : ℕ) [hp : Fact p.Prime] (Γ : Type*) [Group Γ] [Fintype Γ]
    (hodd : ∀ m : ℕ, BarExact (ZMod p) Γ (2 * m)) :
    ∀ n : ℕ, BarExact (ZMod p) Γ n := by
  have hp0 : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hcancel : ∀ {k : ℕ} {u v : BarCochain ℤ Γ k}, (p : ℤ) • u = (p : ℤ) • v → u = v := by
    intro k u v huv; ext x
    have hx : (p : ℤ) * u.1 x = (p : ℤ) * v.1 x := congrFun (congrArg Subtype.val huv) x
    exact mul_left_cancel₀ hp0 hx
  have hinj_even : ∀ m : ℕ, Function.Injective (mulPCohom p Γ (2 * m + 1)) := by
    intro m y₁ y₂ hy
    obtain ⟨f₁, rfl⟩ := Quotient.exists_rep y₁
    obtain ⟨f₂, rfl⟩ := Quotient.exists_rep y₂
    obtain ⟨w, hw⟩ := Quotient.exact (s := barSetoid Γ (2 * m + 1)) hy
    have hw' : barDelta ℤ Γ (2 * m + 1) w = (p : ℤ) • (f₁.1 - f₂.1) :=
      hw.trans (smul_sub (p : ℤ) f₁.1 f₂.1).symm
    have hwmod : barDelta (ZMod p) Γ (2 * m + 1) (barMod p Γ (2 * m + 1) w) = 0 := by
      rw [← barMod_delta, hw']
      exact (barMod_eq_zero_iff p Γ _ _).mpr ⟨f₁.1 - f₂.1, rfl⟩
    obtain ⟨ubar, hubar⟩ := hodd m (barMod p Γ (2 * m + 1) w) hwmod
    obtain ⟨u, rfl⟩ := barMod_surjective p Γ (2 * m) ubar
    have hdiff : barMod p Γ (2 * m + 1) (w - barDelta ℤ Γ (2 * m) u) = 0 := by
      rw [map_sub, barMod_delta, hubar, sub_self]
    obtain ⟨v, hv⟩ := (barMod_eq_zero_iff p Γ _ _).mp hdiff
    apply Quotient.sound
    refine ⟨v, hcancel ?_⟩
    rw [← map_smul, hv, map_sub, barDelta_comp_barDelta, sub_zero, hw']
  have hsurj_odd : ∀ m : ℕ, Function.Surjective (mulPCohom p Γ (2 * m + 2)) := by
    intro m y
    obtain ⟨f, rfl⟩ := Quotient.exists_rep y
    have hfmod : barDelta (ZMod p) Γ (2 * m + 3) (barMod p Γ (2 * m + 3) f.1) = 0 := by
      rw [← barMod_delta, f.2, map_zero]
    have hodd1 : BarExact (ZMod p) Γ (2 * m + 2) := hodd (m + 1)
    obtain ⟨wbar, hwbar⟩ := hodd1 (barMod p Γ (2 * m + 3) f.1) hfmod
    obtain ⟨w, rfl⟩ := barMod_surjective p Γ (2 * m + 2) wbar
    have hdiff : barMod p Γ (2 * m + 3) (f.1 - barDelta ℤ Γ (2 * m + 2) w) = 0 := by
      rw [map_sub, barMod_delta, hwbar, sub_self]
    obtain ⟨g, hg⟩ := (barMod_eq_zero_iff p Γ _ _).mp hdiff
    have hgd : barDelta ℤ Γ (2 * m + 3) g = 0 := hcancel (by
      rw [← map_smul, hg, map_sub, f.2, barDelta_comp_barDelta, sub_zero, smul_zero])
    refine ⟨Quotient.mk (barSetoid Γ (2 * m + 2)) ⟨g, hgd⟩, Quotient.sound ⟨-w, ?_⟩⟩
    change barDelta ℤ Γ (2 * m + 2) (-w) = (p : ℤ) • g - f.1
    rw [hg, map_neg]; abel
  intro n
  rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
  · simpa only [two_mul] using hodd m
  · have : Finite (BarIntCohom Γ (2 * m + 1)) := barIntCohom_finite Γ (2 * m + 1)
    have : Finite (BarIntCohom Γ (2 * m + 2)) := barIntCohom_finite Γ (2 * m + 2)
    have hsurj_even : Function.Surjective (mulPCohom p Γ (2 * m + 1)) :=
      Finite.surjective_of_injective (hinj_even m)
    have hinj_odd : Function.Injective (mulPCohom p Γ (2 * m + 2)) :=
      Finite.injective_iff_surjective.mpr (hsurj_odd m)
    intro fbar hfbar
    obtain ⟨f, rfl⟩ := barMod_surjective p Γ (2 * m + 2) fbar
    have hdf : barMod p Γ (2 * m + 3) (barDelta ℤ Γ (2 * m + 2) f) = 0 := by
      rw [barMod_delta, hfbar]
    obtain ⟨z, hz⟩ := (barMod_eq_zero_iff p Γ _ _).mp hdf
    have hzd : barDelta ℤ Γ (2 * m + 3) z = 0 := hcancel (by
      rw [← map_smul, hz, barDelta_comp_barDelta, smul_zero])
    let z0 : barCocycle Γ (2 * m + 2) := ⟨0, map_zero _⟩
    have hz0 : mulPCohom p Γ (2 * m + 2) (Quotient.mk (barSetoid Γ (2 * m + 2)) ⟨z, hzd⟩) =
        mulPCohom p Γ (2 * m + 2) (Quotient.mk (barSetoid Γ (2 * m + 2)) z0) :=
      Quotient.sound ⟨f, by change barDelta ℤ Γ (2 * m + 2) f = (p : ℤ) • z - (p : ℤ) • 0; rw [smul_zero, sub_zero, hz]⟩
    obtain ⟨u, hu⟩ := Quotient.exact (s := barSetoid Γ (2 * m + 2)) (hinj_odd hz0)
    have hu' : barDelta ℤ Γ (2 * m + 2) u = z := by
      change barDelta ℤ Γ (2 * m + 2) u = z - 0 at hu; rwa [sub_zero] at hu
    let f' : BarCochain ℤ Γ (2 * m + 2) := f - (p : ℤ) • u
    have hf'd : barDelta ℤ Γ (2 * m + 2) f' = 0 := by
      simp only [f', map_sub, map_smul, hu', hz, sub_self]
    obtain ⟨y, hy⟩ := hsurj_even (Quotient.mk (barSetoid Γ (2 * m + 1)) ⟨f', hf'd⟩)
    obtain ⟨g, rfl⟩ := Quotient.exists_rep y
    obtain ⟨w, hw⟩ := Quotient.exact (s := barSetoid Γ (2 * m + 1)) hy
    change barDelta ℤ Γ (2 * m + 1) w = (p : ℤ) • g.1 - f' at hw
    refine ⟨barMod p Γ (2 * m + 1) (-w), ?_⟩
    rw [← barMod_delta, map_neg, hw]
    have heq : -((p : ℤ) • g.1 - f') = f - (p : ℤ) • (g.1 + u) := by
      simp only [f', smul_add]; abel
    rw [heq, map_sub, (barMod_eq_zero_iff p Γ _ _).mpr ⟨g.1 + u, rfl⟩, sub_zero]

/-- Field extension invariance: for a finite group `Γ` and any field `k` of characteristic `p`,
`BarExact k Γ n ↔ BarExact (ZMod p) Γ n` (via rank-nullity on the inhomogeneous bar differential
matrix with entries in `ZMod p`). -/
lemma barExact_field_iff (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p]
    (Γ : Type u) [Group Γ] [Fintype Γ] (n : ℕ) :
    BarExact k Γ n ↔ BarExact (ZMod p) Γ n := by
  -- Use a `k`-basis of `k` over `ZMod p` (as a `ZMod p`-vector space)!
  let _ : Algebra (ZMod p) k := ZMod.algebra k p
  let B := Module.Basis.ofVectorSpace (ZMod p) k
  let emb : ∀ m, BarCochain (ZMod p) Γ m → BarCochain k Γ m := fun m f =>
    ⟨fun x => algebraMap (ZMod p) k (f.1 x), fun g x => by dsimp only; rw [f.2]⟩
  let proj : ∀ m, Module.Basis.ofVectorSpaceIndex (ZMod p) k →
      BarCochain k Γ m → BarCochain (ZMod p) Γ m := fun m b f =>
    ⟨fun x => (B.repr (f.1 x)) b, fun g x => by dsimp only; rw [f.2]⟩
  have hemb_delta : ∀ m (f : BarCochain (ZMod p) Γ m),
      barDelta k Γ m (emb m f) = emb (m + 1) (barDelta (ZMod p) Γ m f) := by
    intro m f; ext x
    change ∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) * algebraMap (ZMod p) k (f.1 (sface i x)) =
      algebraMap (ZMod p) k (∑ i : Fin (m + 2), (-1 : ZMod p) ^ (i : ℕ) * f.1 (sface i x))
    simp only [map_sum, map_mul, map_pow, map_neg, map_one]
  have hproj_delta : ∀ m b (f : BarCochain k Γ m),
      barDelta (ZMod p) Γ m (proj m b f) = proj (m + 1) b (barDelta k Γ m f) := by
    intro m b f; ext x
    change ∑ i : Fin (m + 2), (-1 : ZMod p) ^ (i : ℕ) * (B.repr (f.1 (sface i x))) b =
      (B.repr (∑ i : Fin (m + 2), (-1 : k) ^ (i : ℕ) * f.1 (sface i x))) b
    simp only [map_sum, Finsupp.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have hsm : (-1 : k) ^ (i : ℕ) * f.1 (sface i x) =
        ((-1 : ZMod p) ^ (i : ℕ)) • f.1 (sface i x) := by
      rw [Algebra.smul_def, map_pow, map_neg, map_one]
    rw [hsm, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
  have h1 : (1 : k) ≠ 0 := one_ne_zero
  have hex_b : ∃ b, (B.repr (1 : k)) b ≠ 0 := by
    by_contra! hall
    exact h1 (B.repr.injective (by rw [map_zero]; ext b; exact hall b))
  obtain ⟨b₀, hb₀⟩ := hex_b
  constructor
  · intro hk f hf
    have hkf : barDelta k Γ (n + 1) (emb (n + 1) f) = 0 := by
      rw [hemb_delta, hf]; ext x; exact map_zero _
    obtain ⟨g, hg⟩ := hk (emb (n + 1) f) hkf
    let c₀ : ZMod p := (B.repr (1 : k)) b₀
    refine ⟨c₀⁻¹ • proj n b₀ g, ?_⟩
    rw [map_smul, hproj_delta, hg]
    ext x
    change c₀⁻¹ * (B.repr (algebraMap (ZMod p) k (f.1 x))) b₀ = f.1 x
    have hsm : algebraMap (ZMod p) k (f.1 x) = (f.1 x) • (1 : k) := by
      rw [Algebra.smul_def, mul_one]
    rw [hsm, LinearEquiv.map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul]
    change c₀⁻¹ * (f.1 x * c₀) = f.1 x
    rw [mul_comm (f.1 x) c₀, ← mul_assoc, inv_mul_cancel₀ hb₀, one_mul]
  · intro hfp f hf
    classical
    -- Decompose f over the finite set of basis elements appearing in {f.1 x | x : Fin (n+2) → Γ}
    let supp : Finset (Module.Basis.ofVectorSpaceIndex (ZMod p) k) :=
      Finset.univ.biUnion (fun x : Fin (n + 2) → Γ => (B.repr (f.1 x)).support)
    have hgb : ∀ b, ∃ g : BarCochain (ZMod p) Γ n, barDelta (ZMod p) Γ n g = proj (n + 1) b f := by
      intro b; apply hfp
      rw [hproj_delta, hf]; ext x; simp [proj]
    choose gb hgb using hgb
    refine ⟨∑ b ∈ supp, B b • emb n (gb b), ?_⟩
    rw [map_sum]
    ext x
    have hlhs : (∑ b ∈ supp, barDelta k Γ n (B b • emb n (gb b))).1 x =
        ∑ b ∈ supp, B b * algebraMap (ZMod p) k ((proj (n + 1) b f).1 x) := by
      simp_rw [LinearMap.map_smul, hemb_delta, hgb]
      change (∑ b ∈ supp, B b • emb (n + 1) (proj (n + 1) b f)).1 x = _
      have hval : ∀ s : Finset (Module.Basis.ofVectorSpaceIndex (ZMod p) k),
          (∑ b ∈ s, B b • emb (n + 1) (proj (n + 1) b f)).1 x =
          ∑ b ∈ s, B b * algebraMap (ZMod p) k ((proj (n + 1) b f).1 x) := by
        classical
        intro s; refine Finset.induction_on s rfl (fun a s has ih => ?_)
        rw [Finset.sum_insert has, Finset.sum_insert has, ← ih]; rfl
      exact hval supp
    rw [hlhs]
    have hsub : (B.repr (f.1 x)).support ⊆ supp :=
      Finset.subset_biUnion_of_mem (fun y => (B.repr (f.1 x)) |> fun _ => (B.repr (f.1 y)).support)
        (Finset.mem_univ x)
    have hrepr := B.linearCombination_repr (f.1 x)
    rw [Finsupp.linearCombination_apply, Finsupp.sum] at hrepr
    have hsum_eq : ∑ b ∈ supp, B b * algebraMap (ZMod p) k ((B.repr (f.1 x)) b) =
        ∑ b ∈ (B.repr (f.1 x)).support, B b * algebraMap (ZMod p) k ((B.repr (f.1 x)) b) :=
      (Finset.sum_subset hsub (fun b _ hbnot => by
        rw [Finsupp.notMem_support_iff.mp hbnot, map_zero, mul_zero])).symm
    change ∑ b ∈ supp, B b * algebraMap (ZMod p) k ((B.repr (f.1 x)) b) = f.1 x
    rw [hsum_eq]; conv_rhs => rw [← hrepr]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    rw [Algebra.smul_def, mul_comm]

end MO243396Sec4

namespace MO243396Sec6

open CategoryTheory CategoryTheory.Abelian Polynomial
open scoped DirectSum

universe u

/-! ### Part 6A: Universe-lifted algebraically closed field of characteristic `3` -/

lemma exists_algClosed_field_char3 :
    ∃ (k : Type u) (_ : Field k) (_ : IsAlgClosed k) (_ : CharP k 3), (2 : k) ≠ 0 := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let k₀ : Type := AlgebraicClosure (ZMod 3)
  have : CharP k₀ 3 := charP_of_injective_algebraMap (algebraMap (ZMod 3) k₀).injective 3
  let k : Type u := ULift.{u} k₀
  let e : k₀ ≃+* k := ULift.ringEquiv.symm
  have hk_char : CharP k 3 :=
    ⟨fun n => by
      rw [← map_natCast e.toRingHom, map_eq_zero_iff e.toRingHom e.injective]
      exact CharP.cast_eq_zero_iff k₀ 3 n⟩
  have hk_alg : IsAlgClosed k :=
    IsAlgClosed.of_exists_root k (fun p _ hirr => by
      let q : k₀[X] := p.map e.symm.toRingHom
      have hqdeg : q.degree ≠ 0 := by
        rw [Polynomial.degree_map_eq_of_injective e.symm.injective]
        exact hirr.degree_pos.ne'
      obtain ⟨x, hx⟩ := IsAlgClosed.exists_root q hqdeg
      refine ⟨e x, ?_⟩
      have h0 : e (Polynomial.eval x q) = 0 := by rw [hx, map_zero]
      have hev : e (Polynomial.eval x q) = Polynomial.eval (e x) p := by
        rw [Polynomial.eval_map]
        exact Polynomial.induction_on' p
          (fun a b ha hb => by rw [Polynomial.eval₂_add, map_add, ha, hb, Polynomial.eval_add])
          (fun n c => by
            rw [Polynomial.eval₂_monomial, map_mul, map_pow,
              show e (e.symm.toRingHom c) = c from e.apply_symm_apply c,
              Polynomial.eval_monomial])
      exact hev.symm.trans h0)
  have h2 : (2 : k) ≠ 0 := by
    intro h
    have hdvd : 3 ∣ 2 := (CharP.cast_eq_zero_iff k 3 2).mp h
    omega
  exact ⟨k, inferInstance, hk_alg, hk_char, h2⟩

/-! ### Part 6B: Composition, identity, and natural-isomorphism functoriality on `Ext` -/

/-- Projective presentation short exact sequence `0 → K → P → X → 0` for any `X : ModuleCat R`. -/
lemma exists_proj_ses {R : Type u} [Ring R] (X : ModuleCat.{u} R) :
    ∃ (S : ShortComplex (ModuleCat.{u} R)) (_ : S.ShortExact) (_ : Projective S.X₂),
      S.X₃ = X := by
  let P : ModuleCat.{u} R := ModuleCat.of R (X →₀ R)
  have hP : Projective P := by
    have : Module.Projective R (X →₀ R) := Module.Projective.of_basis Finsupp.basisSingleOne
    exact ModuleCat.projective_of_categoryTheory_projective _
  let gLin : (X →₀ R) →ₗ[R] X := Finsupp.linearCombination R id
  have hgsurj : Function.Surjective gLin := fun x =>
    ⟨Finsupp.single x 1, by simp [gLin]⟩
  let K : ModuleCat.{u} R := ModuleCat.of R (LinearMap.ker gLin)
  let S : ShortComplex (ModuleCat.{u} R) :=
    ShortComplex.mk (ModuleCat.ofHom (X := K) (Y := P) (LinearMap.ker gLin).subtype)
      (ModuleCat.ofHom (X := P) (Y := X) gLin)
      (by ext ⟨y, hy⟩; exact hy)
  have hS : S.ShortExact :=
    { exact := by
        rw [ShortComplex.ShortExact.moduleCat_exact_iff_function_exact]
        intro y; exact ⟨fun hy => ⟨⟨y, hy⟩, rfl⟩, fun ⟨⟨_, hz⟩, h⟩ => h ▸ hz⟩
      mono_f := (ModuleCat.mono_iff_injective _).mpr Subtype.val_injective
      epi_g := (ModuleCat.epi_iff_surjective _).mpr hgsurj }
  exact ⟨S, hS, hP, rfl⟩

lemma ext_peel_succ {R : Type u} [Ring R] {X Y : ModuleCat.{u} R} {m : ℕ}
    (e : Ext.{u} X Y (m + 1)) :
    ∃ (S : ShortComplex (ModuleCat.{u} R)) (hS : S.ShortExact),
      ∃ (hX : S.X₃ = X) (β : Ext.{u} S.X₁ Y m),
        e = hX ▸ hS.extClass.comp β (Nat.add_comm 1 m) := by
  obtain ⟨S, hS, hP, hX⟩ := exists_proj_ses X
  cases hX
  have h0 : (Ext.mk₀ S.g).comp e (zero_add (m + 1)) = 0 := Ext.eq_zero_of_projective _
  obtain ⟨β, hβ⟩ := Ext.contravariant_sequence_exact₃ hS Y e h0 (Nat.add_comm 1 m)
  exact ⟨S, hS, rfl, β, hβ.symm⟩

/-- Natural isomorphism invariance of `mapExactFunctor` on `ModuleCat`. -/
lemma mapExactFunctor_congr_iso {R : Type u} [Ring R] {D : Type*} [Category* D] [Abelian D]
    [HasExt.{u} D]
    (F₁ F₂ : ModuleCat.{u} R ⥤ D)
    [F₁.Additive] [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
    [F₂.Additive] [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
    (η : F₁ ≅ F₂) :
    ∀ {n : ℕ} {X Y : ModuleCat.{u} R} (e : Ext.{u} X Y n),
      (e.mapExactFunctor F₁).comp (Ext.mk₀ (η.hom.app Y)) (add_zero n) =
        (Ext.mk₀ (η.hom.app X)).comp (e.mapExactFunctor F₂) (zero_add n)
  | 0, X, Y, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mk₀_comp_mk₀, Ext.mk₀_comp_mk₀,
      η.hom.naturality f]
  | m + 1, X, Y, e => by
    obtain ⟨S, hS, rfl, β, rfl⟩ := ext_peel_succ e
    have hnat : (hS.map_of_exact F₁).extClass.comp (Ext.mk₀ (η.hom.app S.X₁)) (add_zero 1) =
        (Ext.mk₀ (η.hom.app S.X₃)).comp (hS.map_of_exact F₂).extClass (zero_add 1) :=
      ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F₁) (hS.map_of_exact F₂)
        (S.mapNatTrans η.hom)
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass]
    exact ((Ext.comp_assoc (hS.map_of_exact F₁).extClass (β.mapExactFunctor F₁)
      (Ext.mk₀ (η.hom.app Y)) (Nat.add_comm 1 m) (add_zero m) (by omega)).trans
      (congrArg ((hS.map_of_exact F₁).extClass.comp · (Nat.add_comm 1 m))
        (mapExactFunctor_congr_iso F₁ F₂ η β))).trans
      (((Ext.comp_assoc (hS.map_of_exact F₁).extClass (Ext.mk₀ (η.hom.app S.X₁))
        (β.mapExactFunctor F₂) (add_zero 1) (zero_add m) (Nat.add_comm 1 m)).symm.trans
        (congrArg (·.comp (β.mapExactFunctor F₂) (Nat.add_comm 1 m)) hnat)).trans
        (Ext.comp_assoc (Ext.mk₀ (η.hom.app S.X₃)) (hS.map_of_exact F₂).extClass
          (β.mapExactFunctor F₂) (zero_add 1) (Nat.add_comm 1 m) (by omega)))

/-- `mapExactFunctor` commutes with composition of exact functors out of `ModuleCat`. -/
lemma mapExactFunctor_comp_functor {R : Type u} [Ring R]
    {D E : Type*} [Category* D] [Category* E] [Abelian D] [Abelian E]
    [HasExt.{u} D] [HasExt.{u} E]
    (F : ModuleCat.{u} R ⥤ D)
    [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (G : D ⥤ E)
    [G.Additive] [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    [Limits.PreservesFiniteLimits (F ⋙ G)] [Limits.PreservesFiniteColimits (F ⋙ G)] :
    ∀ {n : ℕ} {X Y : ModuleCat.{u} R} (e : Ext.{u} X Y n),
      (e.mapExactFunctor F).mapExactFunctor G = e.mapExactFunctor (F ⋙ G)
  | 0, X, Y, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀]; rfl
  | m + 1, X, Y, e => by
    obtain ⟨S, hS, rfl, β, rfl⟩ := ext_peel_succ e
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
      Ext.mapExactFunctor_extClass, Ext.mapExactFunctor_extClass,
      mapExactFunctor_comp_functor F G β]
    have hec : (hS.map_of_exact F).extClass.mapExactFunctor G =
        (hS.map_of_exact (F ⋙ G)).extClass :=
      Ext.mapExactFunctor_extClass G (hS.map_of_exact F)
    exact congrArg (·.comp (β.mapExactFunctor (F ⋙ G)) (Nat.add_comm 1 m)) hec

/-- `mapExactFunctor (𝟭 (ModuleCat R))` is the identity. -/
lemma mapExactFunctor_id_functor {R : Type u} [Ring R] :
    ∀ {n : ℕ} {X Y : ModuleCat.{u} R} (e : Ext.{u} X Y n),
      e.mapExactFunctor (𝟭 (ModuleCat.{u} R)) = e
  | 0, X, Y, e => by
    obtain ⟨f, rfl⟩ := (Ext.mk₀_bijective X Y).2 e
    rw [Ext.mapExactFunctor_mk₀]; rfl
  | m + 1, X, Y, e => by
    obtain ⟨S, hS, rfl, β, rfl⟩ := ext_peel_succ e
    rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_extClass, mapExactFunctor_id_functor β]
    rfl

/-- Compatibility of conjugated `mapExactFunctor` with natural isomorphisms and composition. -/
noncomputable def conjMap {R : Type u} [Ring R] {D : Type*} [Category* D] [Abelian D]
    [HasExt.{u} D]
    (F : ModuleCat.{u} R ⥤ D)
    [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {T₁ : ModuleCat.{u} R} {T₂ : D} (ι : F.obj T₁ ≅ T₂) (n : ℕ) (e : Ext.{u} T₁ T₁ n) :
    Ext.{u} T₂ T₂ n :=
  (Ext.mk₀ ι.inv).comp ((e.mapExactFunctor F).comp (Ext.mk₀ ι.hom) (add_zero n)) (zero_add n)

lemma conjMap_congr_iso {R : Type u} [Ring R] {D : Type*} [Category* D] [Abelian D]
    [HasExt.{u} D]
    (F₁ F₂ : ModuleCat.{u} R ⥤ D)
    [F₁.Additive] [Limits.PreservesFiniteLimits F₁] [Limits.PreservesFiniteColimits F₁]
    [F₂.Additive] [Limits.PreservesFiniteLimits F₂] [Limits.PreservesFiniteColimits F₂]
    (η : F₁ ≅ F₂) {T₁ : ModuleCat.{u} R} {T₂ : D}
    (ι₁ : F₁.obj T₁ ≅ T₂) (ι₂ : F₂.obj T₁ ≅ T₂)
    (hι : η.hom.app T₁ ≫ ι₂.hom = ι₁.hom) (n : ℕ) (e : Ext.{u} T₁ T₁ n) :
    conjMap F₁ ι₁ n e = conjMap F₂ ι₂ n e := by
  have hinv : ι₁.inv ≫ η.hom.app T₁ = ι₂.inv := by
    rw [← cancel_mono ι₂.hom, Category.assoc, hι, ι₁.inv_hom_id, ι₂.inv_hom_id]
  dsimp only [conjMap]
  rw [← hι, ← Ext.mk₀_comp_mk₀,
    ← Ext.comp_assoc (e.mapExactFunctor F₁) (Ext.mk₀ (η.hom.app T₁)) (Ext.mk₀ ι₂.hom)
      (add_zero n) (zero_add 0) (add_zero n),
    mapExactFunctor_congr_iso F₁ F₂ η e,
    Ext.comp_assoc (Ext.mk₀ (η.hom.app T₁)) (e.mapExactFunctor F₂) (Ext.mk₀ ι₂.hom)
      (zero_add n) (add_zero n) (zero_add n),
    ← Ext.comp_assoc (Ext.mk₀ ι₁.inv) (Ext.mk₀ (η.hom.app T₁)) _
      (zero_add 0) (zero_add n) (zero_add n),
    Ext.mk₀_comp_mk₀, hinv]

lemma conjMap_id {R : Type u} [Ring R] (T : ModuleCat.{u} R) (n : ℕ) (e : Ext.{u} T T n) :
    conjMap (𝟭 (ModuleCat.{u} R)) (Iso.refl T) n e = e := by
  dsimp only [conjMap, Iso.refl_hom, Iso.refl_inv]
  rw [mapExactFunctor_id_functor, e.comp_mk₀_id, e.mk₀_id_comp]

lemma conjMap_comp {R₁ R₂ R₃ : Type u} [Ring R₁] [Ring R₂] [Ring R₃]
    (F : ModuleCat.{u} R₁ ⥤ ModuleCat.{u} R₂)
    [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    (G : ModuleCat.{u} R₂ ⥤ ModuleCat.{u} R₃)
    [G.Additive] [Limits.PreservesFiniteLimits G] [Limits.PreservesFiniteColimits G]
    [Limits.PreservesFiniteLimits (F ⋙ G)] [Limits.PreservesFiniteColimits (F ⋙ G)]
    {T₁ : ModuleCat.{u} R₁} {T₂ : ModuleCat.{u} R₂} {T₃ : ModuleCat.{u} R₃}
    (ι₁ : F.obj T₁ ≅ T₂) (ι₂ : G.obj T₂ ≅ T₃) (n : ℕ) (e : Ext.{u} T₁ T₁ n) :
    conjMap G ι₂ n (conjMap F ι₁ n e) = conjMap (F ⋙ G) (G.mapIso ι₁ ≪≫ ι₂) n e := by
  dsimp only [conjMap]
  rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp,
    Ext.mapExactFunctor_mk₀, Ext.mapExactFunctor_mk₀, mapExactFunctor_comp_functor]
  simp only [Iso.trans_hom, Iso.trans_inv, Functor.mapIso_hom, Functor.mapIso_inv]
  rw [← Ext.mk₀_comp_mk₀ (G.map ι₁.hom) ι₂.hom, ← Ext.mk₀_comp_mk₀ ι₂.inv (G.map ι₁.inv),
    Ext.comp_assoc (Ext.mk₀ (G.map ι₁.inv)) _ (Ext.mk₀ ι₂.hom) (zero_add n) (add_zero n)
      (zero_add n),
    Ext.comp_assoc (e.mapExactFunctor (F ⋙ G)) (Ext.mk₀ (G.map ι₁.hom)) (Ext.mk₀ ι₂.hom)
      (add_zero n) (zero_add 0) (add_zero n),
    ← Ext.comp_assoc (Ext.mk₀ ι₂.inv) (Ext.mk₀ (G.map ι₁.inv)) _
      (zero_add 0) (zero_add n) (zero_add n)]

/-! ### Part 6C: Degree-0 finite module generation contradiction on graded rings -/

lemma not_module_finite_of_deg_zero_action
    {M : ℕ → Type u} [∀ n, AddCommGroup (M n)] [DirectSum.GRing M]
    {R : Type u} [Ring R] (ψ : R →+* ⨁ n, M n)
    (hψ : ∀ r : R, ∃ m₀ : M 0, ψ r = DirectSum.of M 0 m₀)
    (hne : ∀ n : ℕ, ∃ x : M (n + 1), x ≠ 0) :
    ¬ (letI : Module R (⨁ n, M n) := Module.compHom (⨁ n, M n) ψ
       Module.Finite R (⨁ n, M n)) := by
  classical
  let _ : Module R (⨁ n, M n) := Module.compHom (⨁ n, M n) ψ
  intro hfg
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := ⨁ n, M n)
  let D : ℕ := s.sup (fun v : ⨁ n, M n => v.support.sup id)
  let K : Submodule R (⨁ n, M n) :=
    { carrier := { v | v (D + 1) = 0 }
      zero_mem' := rfl
      add_mem' := fun {u v} hu hv => by
        change (u + v) (D + 1) = 0
        rw [DirectSum.add_apply, hu, hv, add_zero]
      smul_mem' := fun r v hv => by
        change (ψ r * v) (D + 1) = 0
        obtain ⟨m₀, hm₀⟩ := hψ r
        rw [hm₀]
        have hrepr : v = ∑ n ∈ v.support, DirectSum.of M n (v n) := by
          ext i
          rw [DFinsupp.finsetSum_apply]
          by_cases hi : i ∈ v.support
          · rw [Finset.sum_eq_single i]
            · exact (DirectSum.of_eq_same i (v i)).symm
            · intro j _ hji; exact DirectSum.of_eq_of_ne j i (v j) hji.symm
            · intro h; exact (h hi).elim
          · rw [Finset.sum_eq_zero]
            · exact Decidable.not_not.mp (mt (DFinsupp.mem_support_toFun v i).mpr hi)
            · intro j hj
              have hji : i ≠ j := fun h => hi (h ▸ hj)
              exact DirectSum.of_eq_of_ne j i (v j) hji
        have hnotmem : D + 1 ∉ v.support := fun hmem =>
          (DFinsupp.mem_support_toFun v (D + 1)).mp hmem hv
        conv_lhs => rw [hrepr]
        rw [Finset.mul_sum, DFinsupp.finsetSum_apply]
        apply Finset.sum_eq_zero
        intro n hn
        rw [DirectSum.of_mul_of]
        have hne' : D + 1 ≠ 0 + n := fun h => hnotmem ((show n = D + 1 by omega) ▸ hn)
        exact DirectSum.of_eq_of_ne _ _ _ hne' }
  have hsK : (s : Set (⨁ n, M n)) ≤ K := by
    intro v hvs
    change v (D + 1) = 0
    by_contra hnz
    have hmem : D + 1 ∈ v.support := (DFinsupp.mem_support_toFun v (D + 1)).mpr hnz
    have h1 : D + 1 ≤ v.support.sup id := Finset.le_sup (f := id) hmem
    have h2 : v.support.sup id ≤ D := Finset.le_sup (f := fun w : ⨁ n, M n => w.support.sup id) hvs
    omega
  have htop : K = ⊤ := top_unique (hs ▸ Submodule.span_le.mpr hsK)
  obtain ⟨x, hx⟩ := hne D
  have hmem : DirectSum.of M (D + 1) x ∈ K := htop.symm ▸ Submodule.mem_top
  have hx0 : x = 0 := by
    change (DirectSum.of M (D + 1) x) (D + 1) = 0 at hmem
    rwa [DirectSum.of_eq_same] at hmem
  exact hx hx0

end MO243396Sec6

namespace MO243396Proof

/-! ### Section 7: Constant group scheme cohomology and disproof of `OMA.S_mo_243396.main` -/

section FinalDisproof

open scoped TensorProduct
open CategoryTheory CategoryTheory.Abelian Coalgebra WithConv
open scoped DirectSum
open OMA.S_mo_243396
open MO243396Sec12 MO243396Sec2 MO243396Sec35 MO243396Sec4 MO243396Sec6

universe u

/-- Constant finite group scheme `constScheme k Γ` over `k` with coordinate Hopf algebra
`ConstCoord k Γ`. -/
noncomputable def constScheme (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    FiniteGroupScheme.{u} k where
  coord := ConstCoord k Γ

/-- Natural isomorphism between `restrictScalars g ⋙ restrictScalars f` and
`restrictScalars (g.comp f)` for composable ring homomorphisms `f : R₁ →+* R₂`, `g : R₂ →+* R₃`. -/
noncomputable def restrictScalarsCompNatIso {R₁ R₂ R₃ : Type u} [Ring R₁] [Ring R₂] [Ring R₃]
    (f : R₁ →+* R₂) (g : R₂ →+* R₃) :
    ModuleCat.restrictScalars.{u} g ⋙ ModuleCat.restrictScalars.{u} f ≅
      ModuleCat.restrictScalars.{u} (g.comp f) :=
  NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        ((ModuleCat.restrictScalars.{u} g ⋙ ModuleCat.restrictScalars.{u} f).obj M) ≃ₗ[R₁]
          (ModuleCat.restrictScalars.{u} (g.comp f)).obj M))
    (fun _ => rfl)

/-- Natural isomorphism `restrictScalars (RingHom.id R) ≅ 𝟭 (ModuleCat R)`. -/
noncomputable def restrictScalarsIdNatIso (R : Type u) [Ring R] :
    ModuleCat.restrictScalars.{u} (RingHom.id R) ≅ 𝟭 (ModuleCat.{u} R) :=
  NatIso.ofComponents
    (fun M => LinearEquiv.toModuleIso
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl } :
        ((ModuleCat.restrictScalars.{u} (RingHom.id R)).obj M) ≃ₗ[R] M))
    (fun _ => rfl)

/-- `cohomologyMap (BialgHom.id k G.coord)` is the identity ring homomorphism on `H^*(G, k)`. -/
lemma cohomologyMap_id {k : Type u} [Field k] (G : FiniteGroupScheme.{u} k) :
    cohomologyMap (G := G) (H := G) (BialgHom.id k G.coord) = RingHom.id (cohomologyRing G) := by
  have hgmap : groupAlgebraMap (G := G) (H := G) (BialgHom.id k G.coord) =
      RingHom.id (groupAlgebra G) := RingHom.ext (fun _ => rfl)
  apply RingHom.ext; intro x
  refine DirectSum.induction_on x (by rw [map_zero, RingHom.id_apply]) (fun n e => ?_)
    (fun a b ha hb => by rw [map_add, ha, hb]; rfl)
  rw [RingHom.id_apply]
  unfold cohomologyMap
  rw [DirectSum.toSemiring_of, AddMonoidHom.comp_apply]
  congr 1
  let η₁ := ModuleCat.restrictScalarsCongr.{u} hgmap
  let η : ModuleCat.restrictScalars.{u}
      (groupAlgebraMap (G := G) (H := G) (BialgHom.id k G.coord)) ≅ 𝟭 _ :=
    η₁ ≪≫ restrictScalarsIdNatIso (groupAlgebra G)
  refine (conjMap_congr_iso _ (𝟭 _) η
    (restrictTrivialIso (G := G) (H := G) (BialgHom.id k G.coord))
    (Iso.refl (trivialModule G)) (by ext; rfl) n e).trans
    (conjMap_id (trivialModule G) n e)

/-- Functoriality of `cohomologyMap`: for `f₁ : G₁.Hom G₂` (`G₂.coord →ₐc G₁.coord`) and
`f₂ : G₂.Hom G₃` (`G₃.coord →ₐc G₂.coord`), we have `f₁.comp f₂ : G₁.Hom G₃` and
`cohomologyMap (f₁.comp f₂) = (cohomologyMap f₁).comp (cohomologyMap f₂)`. -/
lemma cohomologyMap_comp {k : Type u} [Field k] {G₁ G₂ G₃ : FiniteGroupScheme.{u} k}
    (f₁ : G₁.Hom G₂) (f₂ : G₂.Hom G₃) :
    cohomologyMap (G := G₁) (H := G₃) (f₁.comp f₂) =
      (cohomologyMap f₁).comp (cohomologyMap f₂) := by
  have hgmap : (groupAlgebraMap f₂).comp (groupAlgebraMap f₁) =
      groupAlgebraMap (G := G₁) (H := G₃) (f₁.comp f₂) := RingHom.ext (fun _ => rfl)
  apply RingHom.ext; intro x
  refine DirectSum.induction_on x (by rw [map_zero, map_zero]) (fun n e => ?_)
    (fun a b ha hb => by rw [map_add, map_add, ha, hb])
  rw [RingHom.comp_apply]
  unfold cohomologyMap
  simp only [DirectSum.toSemiring_of, AddMonoidHom.comp_apply]
  congr 1
  change conjMap _ _ n e = conjMap _ _ n (conjMap _ _ n e)
  let F₂ := ModuleCat.restrictScalars.{u} (groupAlgebraMap f₂)
  let F₁ := ModuleCat.restrictScalars.{u} (groupAlgebraMap f₁)
  let η := restrictScalarsCompNatIso (groupAlgebraMap f₁) (groupAlgebraMap f₂) ≪≫
    ModuleCat.restrictScalarsCongr.{u} hgmap
  have : Limits.PreservesFiniteLimits (F₂ ⋙ F₁) := Limits.comp_preservesFiniteLimits F₂ F₁
  have : Limits.PreservesFiniteColimits (F₂ ⋙ F₁) := Limits.comp_preservesFiniteColimits F₂ F₁
  exact ((conjMap_comp F₂ F₁ (restrictTrivialIso f₂) (restrictTrivialIso f₁) n e).trans
    (conjMap_congr_iso (F₂ ⋙ F₁) _ η
      (F₁.mapIso (restrictTrivialIso f₂) ≪≫ restrictTrivialIso f₁)
      (restrictTrivialIso (G := G₁) (H := G₃) (f₁.comp f₂))
      (by ext; rfl) n e)).symm

/-- Augmented ring isomorphism `groupAlgebra (constScheme k Γ) ≃+* MonoidAlgebra k Γ`. -/
lemma monoidAlg_coeff_sum {k Γ ι : Type u} [CommRing k] [Fintype ι]
    (f : ι → MonoidAlgebra k Γ) (g : Γ) :
    (∑ i : ι, f i).coeff g = ∑ i : ι, (f i).coeff g := by
  classical
  have h : ∀ s : Finset ι, (∑ i ∈ s, f i).coeff g = ∑ i ∈ s, (f i).coeff g := fun s =>
    Finset.induction_on s rfl (fun i s hi ih => by
      rw [Finset.sum_insert hi, Finset.sum_insert hi, ← ih]; rfl)
  exact h Finset.univ

lemma monoidAlg_single_sum {k Γ ι : Type u} [CommRing k] [Fintype ι]
    (x : Γ) (f : ι → k) :
    MonoidAlgebra.single x (∑ i : ι, f i) = ∑ i : ι, MonoidAlgebra.single x (f i) := by
  classical
  have h : ∀ s : Finset ι,
      MonoidAlgebra.single x (∑ i ∈ s, f i) = ∑ i ∈ s, MonoidAlgebra.single x (f i) := fun s =>
    Finset.induction_on s (MonoidAlgebra.single_zero x) (fun i s hi ih => by
      rw [Finset.sum_insert hi, Finset.sum_insert hi, MonoidAlgebra.single_add, ih])
  exact h Finset.univ

noncomputable def constGroupAlgebraEquiv (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ]
    [DecidableEq Γ] :
    groupAlgebra (constScheme k Γ) ≃+* MonoidAlgebra k Γ where
  toFun α := ∑ g : Γ, MonoidAlgebra.single g (α.ofConv ⟨Pi.single g (1 : k)⟩)
  invFun r := toConv
    { toFun := fun v => ∑ g : Γ, r.coeff g * v.ofFun g
      map_add' := fun v₁ v₂ => by
        change (∑ g : Γ, r.coeff g * (v₁.ofFun g + v₂.ofFun g)) = _
        simp_rw [mul_add, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        change (∑ g : Γ, r.coeff g * (c * v.ofFun g)) = c * ∑ g : Γ, r.coeff g * v.ofFun g
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun g _ => by ring) }
  left_inv α := WithConv.ext (LinearMap.ext (fun v => by
    change (∑ g : Γ, (∑ h : Γ, MonoidAlgebra.single h
      (α.ofConv ⟨Pi.single h (1 : k)⟩)).coeff g * v.ofFun g) = α.ofConv v
    have hcoeff : ∀ g : Γ, (∑ h : Γ, MonoidAlgebra.single h
        (α.ofConv ⟨Pi.single h (1 : k)⟩)).coeff g = α.ofConv ⟨Pi.single g (1 : k)⟩ := fun g => by
      have hmap : (∑ h : Γ, MonoidAlgebra.single h (α.ofConv ⟨Pi.single h (1 : k)⟩)).coeff g =
          ∑ h : Γ, (MonoidAlgebra.single h (α.ofConv ⟨Pi.single h (1 : k)⟩)).coeff g := by
        exact monoidAlg_coeff_sum _ g
      rw [hmap, Finset.sum_eq_single g]
      · exact Finsupp.single_eq_same
      · intro h _ hne; exact Finsupp.single_eq_of_ne hne.symm
      · intro h; exact (h (Finset.mem_univ g)).elim
    have hv : v = ∑ g : Γ, v.ofFun g • (⟨Pi.single g (1 : k)⟩ : ConstCoord k Γ) := by
      have h0 := pi_eq_sum_single k v.ofFun
      refine congrArg ConstCoord.mk (h0.trans ?_)
      have heval : ∀ (f : Γ → (Γ → k)),
          (∑ g : Γ, (⟨f g⟩ : ConstCoord k Γ)).ofFun = ∑ g : Γ, f g := fun f => by
        exact map_sum (ConstCoord.algEquiv k Γ).toAddMonoidHom _ Finset.univ
      exact (heval _).symm
    let αL : ConstCoord k Γ →ₗ[k] k := α.ofConv
    change (∑ g : Γ, (∑ h : Γ, MonoidAlgebra.single h
      (α.ofConv ⟨Pi.single h (1 : k)⟩)).coeff g * v.ofFun g) = αL v
    conv_rhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl (fun g _ => ?_)
    rw [hcoeff g, αL.map_smul, smul_eq_mul, mul_comm]; rfl))
  right_inv r := MonoidAlgebra.ext (Finsupp.ext (fun g => by
    have hmap : (∑ h : Γ, MonoidAlgebra.single h
        (∑ x : Γ, r.coeff x * (Pi.single h (1 : k) : Γ → k) x)).coeff g =
        ∑ h : Γ, (MonoidAlgebra.single h
          (∑ x : Γ, r.coeff x * (Pi.single h (1 : k) : Γ → k) x)).coeff g :=
      monoidAlg_coeff_sum _ g
    refine hmap.trans ?_
    rw [Finset.sum_eq_single g]
    · refine (Finsupp.single_eq_same : _ = ∑ x : Γ, r.coeff x *
        (Pi.single g (1 : k) : Γ → k) x).trans ?_
      rw [Finset.sum_eq_single g]
      · simp
      · intro x _ hne; simp [Pi.single_eq_of_ne hne]
      · intro h; exact (h (Finset.mem_univ g)).elim
    · intro h _ hne; exact Finsupp.single_eq_of_ne hne.symm
    · intro h; exact (h (Finset.mem_univ g)).elim))
  map_mul' α β := by
    simp_rw [Finset.sum_mul, Finset.mul_sum, MonoidAlgebra.single_mul_single]
    let αL : ConstCoord k Γ →ₗ[k] k := α.ofConv
    let βL : ConstCoord k Γ →ₗ[k] k := β.ofConv
    let eS : (Γ → k) ≃ₗ[k] ConstCoord k Γ := (ConstCoord.algEquiv k Γ).toLinearEquiv.symm
    have hprod : ∀ x : Γ,
        (α * β).ofConv ⟨Pi.single x (1 : k)⟩ =
          ∑ a : Γ, ∑ b : Γ, if a * b = x then
            αL ⟨Pi.single a (1 : k)⟩ * βL ⟨Pi.single b (1 : k)⟩ else 0 := fun x => by
      let F : ((Γ → k) ⊗[k] (Γ → k)) →ₗ[k] k :=
        (LinearMap.mul' k k).comp
          ((TensorProduct.map αL βL).comp (TensorProduct.congr eS eS).toLinearMap)
      change F (∑ a : Γ, ∑ b : Γ, (Pi.single x (1 : k) : Γ → k) (a * b) •
        (Pi.single a (1 : k) ⊗ₜ[k] Pi.single b (1 : k))) = _
      rw [map_sum]; refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [map_sum]; refine Finset.sum_congr rfl (fun b _ => ?_)
      rw [F.map_smul, smul_eq_mul]
      have hFt : F (Pi.single a (1 : k) ⊗ₜ[k] Pi.single b (1 : k)) =
          αL ⟨Pi.single a (1 : k)⟩ * βL ⟨Pi.single b (1 : k)⟩ := rfl
      rw [hFt, Pi.single_apply]
      by_cases hab : a * b = x
      · rw [if_pos hab, if_pos hab, one_mul]
      · rw [if_neg hab, if_neg hab, zero_mul]
    simp_rw [hprod]
    have hsplit : ∀ x : Γ,
        MonoidAlgebra.single x (∑ a : Γ, ∑ b : Γ, if a * b = x then
          αL ⟨Pi.single a (1 : k)⟩ * βL ⟨Pi.single b (1 : k)⟩ else 0) =
        ∑ a : Γ, ∑ b : Γ, if a * b = x then
          MonoidAlgebra.single (a * b)
            (αL ⟨Pi.single a (1 : k)⟩ * βL ⟨Pi.single b (1 : k)⟩) else 0 := fun x => by
      simp_rw [monoidAlg_single_sum]
      exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun b _ => by
        split_ifs with h
        · rw [h]
        · exact MonoidAlgebra.single_zero x))
    simp_rw [hsplit]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun b _ =>
      (Finset.sum_ite_eq Finset.univ (a * b)
        (fun _ => MonoidAlgebra.single (a * b)
          (αL ⟨Pi.single a (1 : k)⟩ * βL ⟨Pi.single b (1 : k)⟩))).trans
        (if_pos (Finset.mem_univ _)))
  map_add' α β := by
    simp_rw [show ∀ g, (α + β).ofConv ⟨Pi.single g (1 : k)⟩ =
      α.ofConv ⟨Pi.single g (1 : k)⟩ + β.ofConv ⟨Pi.single g (1 : k)⟩ from fun _ => rfl,
      MonoidAlgebra.single_add, Finset.sum_add_distrib]

lemma cohomologyMap_of {k : Type u} [Field k] {G H : FiniteGroupScheme.{u} k}
    (φ : G.Hom H) (n : ℕ) (e : Ext.{u} (trivialModule H) (trivialModule H) n) :
    cohomologyMap φ (DirectSum.of _ n e) =
      DirectSum.of _ n (exactFunctorExtDeg (ModuleCat.restrictScalars.{u} (groupAlgebraMap φ))
        (restrictTrivialIso φ) n e) := by
  unfold cohomologyMap; rw [DirectSum.toSemiring_of, AddMonoidHom.comp_apply]

lemma constGroupAlgebraEquiv_aug (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ] [DecidableEq Γ]
    (α : groupAlgebra (constScheme k Γ)) :
    monoidAug k Γ (constGroupAlgebraEquiv k Γ α) = augmentation (constScheme k Γ) α := by
  change monoidAug k Γ (∑ g : Γ, MonoidAlgebra.single g (α.ofConv ⟨Pi.single g (1 : k)⟩)) =
    α.ofConv 1
  rw [map_sum]
  simp_rw [monoidAug_single]
  let αL : ConstCoord k Γ →ₗ[k] k := α.ofConv
  change (∑ x : Γ, αL ⟨Pi.single x (1 : k)⟩) = αL 1
  rw [← map_sum]
  congr 1
  refine congrArg ConstCoord.mk ?_
  change (∑ g : Γ, (⟨Pi.single g (1 : k)⟩ : ConstCoord k Γ)).ofFun = (1 : Γ → k)
  have h1 : (∑ g : Γ, (⟨Pi.single g (1 : k)⟩ : ConstCoord k Γ)).ofFun =
      ∑ g : Γ, Pi.single g (1 : k) :=
    map_sum (ConstCoord.algEquiv k Γ).toAddMonoidHom _ Finset.univ
  rw [h1]; funext g; simp [Pi.single_apply]

/-- Degree-preserving multiplicative bijection
`Ext^n_{k[Γ]}(k, k) ≃+ Ext^n_{k(constScheme k Γ)}(k, k)`. -/
lemma cohomologyMap_retract {k : Type u} [Field k] {G H : FiniteGroupScheme.{u} k}
    (s : G.Hom H) (π : H.Hom G) (h : s.comp π = BialgHom.id k G.coord) :
    Function.Injective (cohomologyMap π) := fun x₁ x₂ hx => by
  have hcomp : (cohomologyMap s).comp (cohomologyMap π) = RingHom.id (cohomologyRing G) :=
    (cohomologyMap_comp s π).symm.trans ((congrArg cohomologyMap h).trans (cohomologyMap_id G))
  exact (RingHom.congr_fun hcomp x₁).symm.trans
    ((congrArg (cohomologyMap s) hx).trans (RingHom.congr_fun hcomp x₂))

/-- `conjExtAddHom` preserves Yoneda composition. -/
lemma conjExtAddHom_mul {C : Type*} [Category* C] [Abelian C] [HasExt.{u} C]
    {S T : C} (ι : S ≅ T) {a b : ℕ} (α : Ext.{u} S S a) (β : Ext.{u} S S b) :
    conjExtAddHom ι (a + b) (α.comp β rfl) =
      (conjExtAddHom ι a α).comp (conjExtAddHom ι b β) rfl :=
  have hins : β = (Ext.mk₀ ι.hom).comp ((Ext.mk₀ ι.inv).comp β (zero_add b)) (zero_add b) :=
    (β.mk₀_id_comp.symm.trans (congrArg (fun z => z.comp β (zero_add b))
      ((congrArg Ext.mk₀ ι.hom_inv_id.symm).trans (Ext.mk₀_comp_mk₀ ι.hom ι.inv).symm))).trans
      (Ext.comp_assoc (Ext.mk₀ ι.hom) (Ext.mk₀ ι.inv) β (zero_add 0) (zero_add b) (zero_add b))
  have hmid : (α.comp β rfl).comp (Ext.mk₀ ι.hom) (add_zero (a + b)) =
      (α.comp (Ext.mk₀ ι.hom) (add_zero a)).comp (conjExtAddHom ι b β) rfl :=
    (congrArg (fun x => (α.comp x rfl).comp (Ext.mk₀ ι.hom) (add_zero (a + b))) hins).trans
      ((congrArg (fun w => w.comp (Ext.mk₀ ι.hom) (add_zero (a + b)))
        (Ext.comp_assoc α (Ext.mk₀ ι.hom) ((Ext.mk₀ ι.inv).comp β (zero_add b))
          (add_zero a) (zero_add b) rfl).symm).trans
        ((Ext.comp_assoc (α.comp (Ext.mk₀ ι.hom) (add_zero a))
          ((Ext.mk₀ ι.inv).comp β (zero_add b)) (Ext.mk₀ ι.hom)
          rfl (add_zero b) (add_zero (a + b))).trans
          (congrArg ((α.comp (Ext.mk₀ ι.hom) (add_zero a)).comp · rfl)
            (Ext.comp_assoc (Ext.mk₀ ι.inv) β (Ext.mk₀ ι.hom)
              (zero_add b) (add_zero b) (zero_add b)))))
  have hassoc : (Ext.mk₀ ι.inv).comp
      ((α.comp (Ext.mk₀ ι.hom) (add_zero a)).comp (conjExtAddHom ι b β) rfl)
      (zero_add (a + b)) =
      ((Ext.mk₀ ι.inv).comp (α.comp (Ext.mk₀ ι.hom) (add_zero a)) (zero_add a)).comp
        (conjExtAddHom ι b β) rfl :=
    (Ext.comp_assoc (Ext.mk₀ ι.inv) (α.comp (Ext.mk₀ ι.hom) (add_zero a))
      (conjExtAddHom ι b β) (zero_add a) rfl (congrArg (· + b) (zero_add a))).symm
  (congrArg (fun y => (Ext.mk₀ ι.inv).comp y (zero_add (a + b))) hmid).trans hassoc

/-- `exactFunctorExtDeg` preserves Yoneda composition. -/
lemma exactFunctorExtDeg_mul {C D : Type*} [Category* C] [Category* D]
    [Abelian C] [Abelian D] [HasExt.{u} C] [HasExt.{u} D]
    (F : C ⥤ D) [F.Additive] [Limits.PreservesFiniteLimits F] [Limits.PreservesFiniteColimits F]
    {T₁ : C} {T₂ : D} (ι : F.obj T₁ ≅ T₂) {a b : ℕ}
    (α : Ext.{u} T₁ T₁ a) (β : Ext.{u} T₁ T₁ b) :
    exactFunctorExtDeg F ι (a + b) (α.comp β rfl) =
      (exactFunctorExtDeg F ι a α).comp (exactFunctorExtDeg F ι b β) rfl :=
  (congrArg (conjExtAddHom ι (a + b)) (Ext.mapExactFunctor_comp F α β rfl)).trans
    (conjExtAddHom_mul ι (α.mapExactFunctor F) (β.mapExactFunctor F))

lemma constScheme_ext_equiv (k Γ : Type u) [Field k] [Group Γ] [Fintype Γ] [DecidableEq Γ] :
    ∃ (Φ : ∀ n : ℕ, Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) n →+
        Ext.{u} (trivialModule (constScheme k Γ)) (trivialModule (constScheme k Γ)) n),
      (∀ n : ℕ, Function.Bijective (Φ n)) ∧
      (∀ {a b : ℕ} (α : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) a)
        (β : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) b),
        Φ (a + b) (α.comp β rfl) = (Φ a α).comp (Φ b β) rfl) := by
  let e := constGroupAlgebraEquiv k Γ
  let F := ModuleCat.restrictScalars.{u} e.toRingHom
  let G := ModuleCat.restrictScalars.{u} e.symm.toRingHom
  let ιF : F.obj (trivMonoidMod k Γ) ≅ trivialModule (constScheme k Γ) :=
    LinearEquiv.toModuleIso
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_add' := fun _ _ => rfl,
         map_smul' := fun α (c : k) =>
           congrArg (· * c) (constGroupAlgebraEquiv_aug k Γ α) } :
        F.obj (trivMonoidMod k Γ) ≃ₗ[groupAlgebra (constScheme k Γ)]
          trivialModule (constScheme k Γ))
  let ιG : G.obj (trivialModule (constScheme k Γ)) ≅ trivMonoidMod k Γ :=
    LinearEquiv.toModuleIso
      ({ toFun := id, invFun := id, left_inv := fun _ => rfl, right_inv := fun _ => rfl,
         map_add' := fun _ _ => rfl,
         map_smul' := fun r (c : k) => congrArg (· * c) (by
           have := constGroupAlgebraEquiv_aug k Γ (e.symm r)
           rw [e.apply_symm_apply] at this; exact this.symm) } :
        G.obj (trivialModule (constScheme k Γ)) ≃ₗ[MonoidAlgebra k Γ] trivMonoidMod k Γ)
  let Φ : ∀ n, _ →+ _ := exactFunctorExtDeg F ιF
  let Ψ : ∀ n, _ →+ _ := exactFunctorExtDeg G ιG
  have hΨΦ : ∀ (n : ℕ) (x : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) n),
      Ψ n (Φ n x) = x := fun n x => by
    have : Limits.PreservesFiniteLimits (F ⋙ G) := Limits.comp_preservesFiniteLimits F G
    have : Limits.PreservesFiniteColimits (F ⋙ G) := Limits.comp_preservesFiniteColimits F G
    have hcomp : e.toRingHom.comp e.symm.toRingHom = RingHom.id (MonoidAlgebra k Γ) :=
      RingHom.ext e.apply_symm_apply
    let η : F ⋙ G ≅ 𝟭 _ := restrictScalarsCompNatIso e.symm.toRingHom e.toRingHom ≪≫
      (ModuleCat.restrictScalarsCongr.{u} hcomp ≪≫ restrictScalarsIdNatIso _)
    exact (conjMap_comp F G ιF ιG n x).trans
      ((conjMap_congr_iso (F ⋙ G) (𝟭 _) η (G.mapIso ιF ≪≫ ιG) (Iso.refl _) (by ext; rfl) n x).trans
        (conjMap_id _ n x))
  have hΦΨ : ∀ (n : ℕ)
      (y : Ext.{u} (trivialModule (constScheme k Γ)) (trivialModule (constScheme k Γ)) n),
      Φ n (Ψ n y) = y := fun n y => by
    have : Limits.PreservesFiniteLimits (G ⋙ F) := Limits.comp_preservesFiniteLimits G F
    have : Limits.PreservesFiniteColimits (G ⋙ F) := Limits.comp_preservesFiniteColimits G F
    have hcomp : e.symm.toRingHom.comp e.toRingHom =
        RingHom.id (groupAlgebra (constScheme k Γ)) := RingHom.ext e.symm_apply_apply
    let η : G ⋙ F ≅ 𝟭 _ := restrictScalarsCompNatIso e.toRingHom e.symm.toRingHom ≪≫
      (ModuleCat.restrictScalarsCongr.{u} hcomp ≪≫ restrictScalarsIdNatIso _)
    exact (conjMap_comp G F ιG ιF n y).trans
      ((conjMap_congr_iso (G ⋙ F) (𝟭 _) η (F.mapIso ιG ≪≫ ιF) (Iso.refl _) (by ext; rfl) n y).trans
        (conjMap_id _ n y))
  exact ⟨Φ, fun n => Function.bijective_iff_has_inverse.mpr ⟨Ψ n, hΨΦ n, hΦΨ n⟩,
    fun α β => exactFunctorExtDeg_mul F ιF α β⟩

/-- Disproof of `OMA.S_mo_243396.main`: over `k = ULift.{u} (AlgebraicClosure (ZMod 3))` (of prime
characteristic `p = 3`), the constant finite group scheme `G = constScheme k (ℤ/3ℤ)` admits no
morphism `φ : G → H` of finite group schemes over `k` such that `H^*(H, k)` is a regular ring and
`H^*(G, k)` is finitely generated as a `H^*(H, k)`-module. -/
theorem not_main : ¬ (type_of% @OMA.S_mo_243396.main.{u}) := by
  intro hmain
  have hp3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  obtain ⟨k, hfk, halgk, hchark, h2ne⟩ := exists_algClosed_field_char3.{u}
  let _ : Field k := hfk
  let _ : IsAlgClosed k := halgk
  let _ : CharP k 3 := hchark
  let dCyc3 : DecidableEq Cyc3.{u} := inferInstance
  let G : FiniteGroupScheme.{u} k := constScheme k Cyc3.{u}
  obtain ⟨H, φ, ⟨hcomm, hreg⟩, hfg⟩ := hmain 3 k G
  -- Step 1: H^*(H, k) is a regular ring, hence reduced.
  have hH_red : ∀ x : cohomologyRing H, x * x = 0 → x = 0 :=
    @isRegularRing_isReduced (cohomologyRing H) (commRingOfMulComm hcomm) hreg
  -- Step 2: Connected-étale split retraction over algebraically closed k.
  obtain ⟨Γ, hgrpΓ, hfinΓ, hdecΓ, s, π, hsπ, hfac⟩ := connected_etale_retraction k H.coord
  let _ : Group Γ := hgrpΓ
  let _ : Fintype Γ := hfinΓ
  let _ : DecidableEq Γ := hdecΓ
  let H₀ : FiniteGroupScheme.{u} k := constScheme k Γ
  let hs_hom : H₀.Hom H := s
  let hπ_hom : H.Hom H₀ := π
  obtain ⟨g, hgs⟩ := hfac Cyc3.{u} φ
  let hg_hom : G.Hom H₀ := g
  -- Injectivity of cohomologyMap hπ_hom implies H^*(H₀, k) is reduced.
  have hπ_inj : Function.Injective (cohomologyMap hπ_hom) :=
    cohomologyMap_retract (G := H₀) (H := H) hs_hom hπ_hom
      (BialgHom.ext (fun z => show s (π z) = z from BialgHom.congr_fun hsπ z))
  have hH0_red : ∀ x : cohomologyRing H₀, x * x = 0 → x = 0 := fun x hx =>
    hπ_inj ((map_zero (cohomologyMap hπ_hom)).symm ▸
      hH_red _ ((map_mul (cohomologyMap hπ_hom) x x).symm.trans
        (hx.symm ▸ map_zero (cohomologyMap hπ_hom))))
  -- Step 3: Odd-degree cohomology Ext^{2r+1}_{k[Γ]}(k, k) vanishes since elements square to 0.
  obtain ⟨ΦΓ, hΦΓ_bij, hΦΓ_mul⟩ := constScheme_ext_equiv k Γ
  have hodd_ext_zero : ∀ (r : ℕ)
      (α : Ext.{u} (trivMonoidMod k Γ) (trivMonoidMod k Γ) (2 * r + 1)), α = 0 := fun r α => by
    have hsq : α.comp α rfl = 0 := odd_ext_sq_zero k Γ h2ne r α
    let M₀ := fun n : ℕ => Ext.{u} (trivialModule H₀) (trivialModule H₀) n
    let x : cohomologyRing H₀ := DirectSum.of M₀ (2 * r + 1) (ΦΓ (2 * r + 1) α)
    have hxsq : x * x = 0 := by
      change DirectSum.of M₀ _ (ΦΓ _ α) * DirectSum.of M₀ _ (ΦΓ _ α) = 0
      rw [DirectSum.of_mul_of]
      change DirectSum.of M₀ _ ((ΦΓ _ α).comp (ΦΓ _ α) rfl) = 0
      rw [← hΦΓ_mul, hsq, map_zero, map_zero]
    have hx0 : x = 0 := hH0_red x hxsq
    have hΦ0 : ΦΓ (2 * r + 1) α = 0 := by
      have h0 : x (2 * r + 1) = 0 := DFunLike.congr_fun hx0 (2 * r + 1)
      exact (DirectSum.of_eq_same (2 * r + 1) (ΦΓ (2 * r + 1) α)).symm.trans h0
    exact (hΦΓ_bij (2 * r + 1)).1 (hΦ0.trans (map_zero (ΦΓ (2 * r + 1))).symm)
  -- Step 4: UCT/Bockstein pigeonhole on finite H^*(Γ, ℤ) + field change forces BarExact k Γ n ∀ n.
  have hodd_bar_k : ∀ r : ℕ, BarExact k Γ (2 * r) := fun r f hdf => by
    have hiff := (barExact_iff_ext_zero k Γ (2 * r)).mpr (hodd_ext_zero r)
    obtain ⟨w, hw⟩ := hiff ⟨f.1, f.2⟩ (fun y => congrFun (congrArg Subtype.val hdf) y)
    exact ⟨⟨w.1, w.2⟩, Subtype.ext (funext hw)⟩
  have hodd_bar_Fp : ∀ r : ℕ, BarExact (ZMod 3) Γ (2 * r) :=
    fun r => (barExact_field_iff 3 k Γ (2 * r)).mp (hodd_bar_k r)
  have hall_bar_Fp : ∀ n : ℕ, BarExact (ZMod 3) Γ n := barExact_all_of_odd 3 Γ hodd_bar_Fp
  have hall_bar_k : ∀ n : ℕ, BarExact k Γ n :=
    fun n => (barExact_field_iff 3 k Γ n).mpr (hall_bar_Fp n)
  have hall_ext_zero : ∀ (n : ℕ)
      (β : Ext.{u} (trivialModule H₀) (trivialModule H₀) (n + 1)), β = 0 := fun n β => by
    obtain ⟨α, rfl⟩ := (hΦΓ_bij (n + 1)).2 β
    have hα0 : α = 0 := ((barExact_iff_ext_zero k Γ n).mp (fun f hdf => by
      obtain ⟨w, hw⟩ := hall_bar_k n ⟨f.1, f.2⟩ (Subtype.ext (funext hdf))
      exact ⟨⟨w.1, w.2⟩, fun x => congrFun (congrArg Subtype.val hw) x⟩)) α
    rw [hα0, map_zero]
  -- Step 5: cohomologyMap φ lands entirely in degree 0, contradicting finite generation of H^*(G,k)
  -- since Ext^{n+1}_{k[ℤ/3ℤ]}(k, k) ≠ 0 for every n : ℕ!
  have hH0_deg0 : ∀ y : cohomologyRing H₀,
      ∃ e₀ : Ext.{u} (trivialModule H₀) (trivialModule H₀) 0,
        y = DirectSum.of _ 0 e₀ := fun y =>
    DirectSum.induction_on y ⟨0, (map_zero _).symm⟩
      (fun n β => by
        cases n with
        | zero => exact ⟨β, rfl⟩
        | succ n => rw [hall_ext_zero n β, map_zero]; exact ⟨0, (map_zero _).symm⟩)
      (fun a b ⟨ea, ha⟩ ⟨eb, hb⟩ => ⟨ea + eb, by rw [ha, hb, map_add]⟩)
  have hφ_deg0 : ∀ r : cohomologyRing H,
      ∃ e₀ : Ext.{u} (trivialModule G) (trivialModule G) 0,
        cohomologyMap φ r = DirectSum.of _ 0 e₀ := fun r => by
    have hgs' : hg_hom.comp hs_hom = φ := BialgHom.ext (fun z => show g (s z) = φ z from BialgHom.congr_fun hgs z)
    have hfac_map : cohomologyMap φ r = cohomologyMap hg_hom (cohomologyMap hs_hom r) :=
      (RingHom.congr_fun (congrArg cohomologyMap hgs'.symm) r).trans
        (RingHom.congr_fun (cohomologyMap_comp hg_hom hs_hom) r)
    obtain ⟨e₀, he₀⟩ := hH0_deg0 (cohomologyMap hs_hom r)
    rw [hfac_map, he₀]
    exact ⟨exactFunctorExtDeg (ModuleCat.restrictScalars.{u} (groupAlgebraMap hg_hom))
      (restrictTrivialIso hg_hom) 0 e₀, (cohomologyMap_of hg_hom 0 e₀).trans rfl⟩
  obtain ⟨ΦG, hΦG_bij, _⟩ := constScheme_ext_equiv k Cyc3.{u}
  have hG_ne : ∀ n : ℕ,
      ∃ β : Ext.{u} (trivialModule G) (trivialModule G) (n + 1), β ≠ 0 := fun n => by
    obtain ⟨α, hα⟩ := cyc3_ext_ne_zero k n
    refine ⟨ΦG (n + 1) α, fun h0 => hα ((hΦG_bij (n + 1)).1 (h0.trans (map_zero _).symm))⟩
  exact not_module_finite_of_deg_zero_action (cohomologyMap φ) hφ_deg0 hG_ne hfg

end FinalDisproof

end MO243396Proof

/-- Disproof of MathOverflow 243396. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_243396.main) :=
  MO243396Proof.not_main

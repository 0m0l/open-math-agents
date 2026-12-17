import OMAStatements.S_mo_293035
import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.RingTheory.NoetherNormalization
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.HasGoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Localization.Integral

/-!
# Dimension of irreducible components after base change to a field extension

We prove `OMA.S_mo_293035.main`: if `X` is an integral scheme of finite type over a field `k`
and `k' / k` is a field extension, then every irreducible component `Z` of the base change
`X' = X ×_{Spec k} Spec k'` has the same topological Krull dimension as `X`.

The proof proceeds in four steps:
1. Integral injective extensions preserve `ringKrullDim`. For any finitely generated `k`-domain `A`,
   Noether normalization provides an integral injection `MvPolynomial (Fin d) k →ₐ[k] A`,
   so `ringKrullDim A = d = Algebra.trdeg k (FractionRing A)`. In particular, every nonempty
   affine open `U ⊆ X` has `ringKrullDim Γ(X, U) = d` where `(d : Cardinal) = trdeg k k(X)`.
2. For any such `A` with Noether normalization `g : MvPolynomial (Fin d) k →ₐ[k] A`, the base
   change `g' : MvPolynomial (Fin d) k' →ₐ[k'] A ⊗[k] k'` is integral, and every nonzero
   polynomial in `MvPolynomial (Fin d) k'` maps to a non-zero-divisor in `A ⊗[k] k'` (by
   embedding `A ⊗[k] k'` into `K ⊗[F_P] L`). Hence every minimal prime `p'` of `A ⊗[k] k'`
   contracts to `⊥`, giving `ringKrullDim ((A ⊗[k] k') ⧸ p') = d`.
3. Pulling back an affine open `U ⊆ X` along `X' ⟶ X` gives an open `U' ≅ Spec (Γ(X, U) ⊗[k] k')`.
   Every irreducible component `Z'` of `U'` has topological Krull dimension `d`.
4. Covering chains of irreducible closed sets in `X` and in `Z ⊆ X'` by affine opens centered
   at a point of the smallest closed set in the chain yields `topologicalKrullDim X = d` and
   `topologicalKrullDim Z = d`.
-/

namespace OMA.P_mo_293035

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open TopologicalSpace Topology
open scoped TensorProduct Cardinal

noncomputable section

section RingDim

/-- An injective integral ring extension preserves `ringKrullDim`. -/
lemma ringKrullDim_eq_of_isIntegral_of_injective {R S : Type*} [CommRing R] [CommRing S]
    [Nontrivial S] [Algebra R S] [Algebra.IsIntegral R S]
    (hinj : Function.Injective (algebraMap R S)) :
    ringKrullDim S = ringKrullDim R := by
  have : Nontrivial R :=
    ⟨⟨(0 : R), (1 : R), fun h ↦ (zero_ne_one (α := S)) (by simpa using congrArg (algebraMap R S) h)⟩⟩
  apply le_antisymm
  · refine Order.krullDim_le_of_strictMono (PrimeSpectrum.comap (algebraMap R S)) ?_
    intro P Q hPQ
    exact Ideal.IsIntegral.comap_lt_comap hPQ
  · unfold ringKrullDim Order.krullDim
    refine ciSup_le fun l ↦ ?_
    have hker : RingHom.ker (algebraMap R S) ≤ l.head.asIdeal := by
      simp [(RingHom.injective_iff_ker_eq_bot _).mp hinj]
    obtain ⟨P, -, hP_prime, hP_over⟩ :=
      Ideal.exists_ideal_over_prime_of_isIntegral l.head.asIdeal (⊥ : Ideal S) hker
    have : P.IsPrime := hP_prime
    have : P.LiesOver l.head.asIdeal := ⟨hP_over.symm⟩
    obtain ⟨L, hLen, -, -⟩ := Ideal.exists_ltSeries_of_hasGoingUp l P
    rw [← hLen]
    exact le_ciSup (f := fun M : LTSeries (PrimeSpectrum S) ↦ (M.length : WithBot ℕ∞))
      (OrderTop.bddAbove _) L

/-- The Krull dimension of `MvPolynomial (Fin d) k` over a field `k` equals `d`. -/
lemma mvPolynomial_ringKrullDim (k : Type*) [Field k] (d : ℕ) :
    ringKrullDim (MvPolynomial (Fin d) k) = d := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field,
    Nat.card_fin, zero_add]

end RingDim

section TrdegDim

/-- Given an injective integral Noether normalization `g : MvPolynomial (Fin d) k →ₐ[k] A`
into a `k`-domain `A` with fraction field `K`, both `ringKrullDim A` and
`Algebra.trdeg k K` equal `d`. -/
lemma trdeg_and_ringKrullDim_of_noetherNorm {k A K : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Field K] [Algebra A K] [IsFractionRing A K] [Algebra k K]
    [IsScalarTower k A K] {d : ℕ} (g : MvPolynomial (Fin d) k →ₐ[k] A)
    (hg_inj : Function.Injective g) (hg_int : g.IsIntegral) :
    Algebra.trdeg k K = (d : Cardinal.{0}) ∧ ringKrullDim A = d := by
  let P := MvPolynomial (Fin d) k
  have hdimA : ringKrullDim A = d := by
    let : Algebra P A := g.toRingHom.toAlgebra
    have : Algebra.IsIntegral P A := ⟨hg_int⟩
    rw [ringKrullDim_eq_of_isIntegral_of_injective hg_inj, mvPolynomial_ringKrullDim]
  refine ⟨le_antisymm ?_ ?_, hdimA⟩
  · let h : P →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp g
    have hh_inj : Function.Injective h := (IsFractionRing.injective A K).comp hg_inj
    let x : Fin d → K := fun i ↦ h (MvPolynomial.X i)
    let S₀ : Subalgebra k K := Algebra.adjoin k (Set.range x)
    have hmem : ∀ p : P, h p ∈ S₀ := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C c =>
        change algebraMap A K (g (algebraMap k P c)) ∈ S₀
        rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply]
        exact S₀.algebraMap_mem c
      | add p q hp hq =>
        simpa [map_add] using S₀.add_mem hp hq
      | mul_X p i hp =>
        change algebraMap A K (g (p * MvPolynomial.X i)) ∈ S₀
        rw [map_mul, map_mul]
        exact S₀.mul_mem hp (Algebra.subset_adjoin ⟨i, rfl⟩)
    let φ : P →ₐ[k] S₀ := h.codRestrict S₀ hmem
    have hφ_inj : Function.Injective φ := by
      intro p q hpq
      apply hh_inj
      exact congrArg Subtype.val hpq
    let : Algebra P A := g.toRingHom.toAlgebra
    let : Algebra P K := h.toRingHom.toAlgebra
    have : IsScalarTower P A K := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.IsIntegral P A := ⟨hg_int⟩
    have : Algebra.IsAlgebraic P A := inferInstance
    have : Algebra.IsAlgebraic A K :=
      (IsFractionRing.comap_isAlgebraic_iff (A := A) (K := K) (C := K)).mpr inferInstance
    have : Algebra.IsAlgebraic P K := Algebra.IsAlgebraic.trans P A K
    let : Algebra P S₀ := φ.toRingHom.toAlgebra
    have : IsScalarTower P S₀ K := IsScalarTower.of_algebraMap_eq' rfl
    have : Algebra.IsAlgebraic S₀ K :=
      ⟨fun z ↦ (Algebra.IsAlgebraic.isAlgebraic (R := P) z).extendScalars hφ_inj⟩
    have hle := Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range x)
    have hcard : #(Set.range x) ≤ (d : Cardinal.{0}) := by
      simpa [Cardinal.mk_fin] using Cardinal.mk_range_le (f := x)
    exact hle.trans hcard
  · let h : P →ₐ[k] K := (IsScalarTower.toAlgHom k A K).comp g
    have hh_inj : Function.Injective h := (IsFractionRing.injective A K).comp hg_inj
    have htrP : Algebra.trdeg k P = (d : Cardinal.{0}) := by
      rw [MvPolynomial.trdeg_of_isDomain, Cardinal.lift_id, Cardinal.mk_fin]
    rw [← htrP]
    exact trdeg_le_of_injective h hh_inj

/-- Any finitely generated `k`-domain `A` with fraction field `K` of transcendence degree `d`
over `k` has Krull dimension `d` and admits a Noether normalization with `d` variables. -/
lemma finiteType_domain_noetherNorm_dim {k A K : Type} [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra A K] [IsFractionRing A K]
    [Algebra k K] [IsScalarTower k A K] {d : ℕ} (htr : Algebra.trdeg k K = (d : Cardinal.{0})) :
    ringKrullDim A = d ∧
      ∃ g : MvPolynomial (Fin d) k →ₐ[k] A, Function.Injective g ∧ g.IsIntegral := by
  obtain ⟨d₀, g₀, hg₀_inj, hg₀_int⟩ := exists_integral_inj_algHom_of_fg k A
  obtain ⟨htr₀, hdim₀⟩ := trdeg_and_ringKrullDim_of_noetherNorm (K := K) g₀ hg₀_inj hg₀_int
  have hd : d₀ = d := Nat.cast_injective (htr₀.symm.trans htr)
  subst hd
  exact ⟨hdim₀, g₀, hg₀_inj, hg₀_int⟩

end TrdegDim

section BaseChangeAlg

/-- Helper showing that the natural map `F_P ⊗[k] k' →ₐ[k] FractionRing (MvPolynomial (Fin d) k')`
is injective, by clearing denominators over `P = MvPolynomial (Fin d) k`. -/
lemma fractionRing_tensor_to_fractionRing_injective {k k' : Type} [Field k] [Field k']
    [Algebra k k'] (d : ℕ)
    [Algebra (FractionRing (MvPolynomial (Fin d) k)) (FractionRing (MvPolynomial (Fin d) k'))]
    [IsScalarTower k (FractionRing (MvPolynomial (Fin d) k))
      (FractionRing (MvPolynomial (Fin d) k'))]
    (hmap : ∀ p : MvPolynomial (Fin d) k,
      algebraMap (FractionRing (MvPolynomial (Fin d) k))
        (FractionRing (MvPolynomial (Fin d) k'))
        (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) p) =
      algebraMap (MvPolynomial (Fin d) k') (FractionRing (MvPolynomial (Fin d) k'))
        (MvPolynomial.map (algebraMap k k') p)) :
    Function.Injective
      (Algebra.TensorProduct.lift
        (IsScalarTower.toAlgHom k (FractionRing (MvPolynomial (Fin d) k))
          (FractionRing (MvPolynomial (Fin d) k')))
        (IsScalarTower.toAlgHom k k' (FractionRing (MvPolynomial (Fin d) k')))
        (fun _ _ ↦ Commute.all _ _)) := by
  intro z₁ z₂ hzeq
  let P := MvPolynomial (Fin d) k
  let P' := MvPolynomial (Fin d) k'
  let F_P := FractionRing P
  let L := FractionRing P'
  have hz :
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k F_P L)
        (IsScalarTower.toAlgHom k k' L) (fun _ _ ↦ Commute.all _ _) (z₁ - z₂) = 0 := by
    rw [map_sub, hzeq, sub_self]
  suffices ∀ z : F_P ⊗[k] k',
      Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k F_P L)
        (IsScalarTower.toAlgHom k k' L) (fun _ _ ↦ Commute.all _ _) z = 0 → z = 0 from
    sub_eq_zero.mp (this (z₁ - z₂) hz)
  intro z hlift
  have hrep : ∀ w : F_P ⊗[k] k', ∃ l : List (P × P × k'),
      (∀ t ∈ l, t.2.1 ≠ 0) ∧
      w = (l.map fun t ↦ (algebraMap P F_P t.1 / algebraMap P F_P t.2.1) ⊗ₜ[k] t.2.2).sum := by
    intro w
    induction w using TensorProduct.induction_on with
    | zero => exact ⟨[], by simp, by simp⟩
    | tmul q c' =>
      obtain ⟨u, v, hv_mem, hv⟩ := IsFractionRing.div_surjective P q
      refine ⟨[(u, v, c')], ?_, ?_⟩
      · intro t ht
        rw [List.mem_singleton] at ht
        subst ht
        exact nonZeroDivisors.ne_zero hv_mem
      · simp [hv]
    | add w₁ w₂ hw₁ hw₂ =>
      obtain ⟨l₁, hl₁, rfl⟩ := hw₁
      obtain ⟨l₂, hl₂, rfl⟩ := hw₂
      refine ⟨l₁ ++ l₂, ?_, ?_⟩
      · intro t ht
        rcases List.mem_append.mp ht with h | h
        · exact hl₁ t h
        · exact hl₂ t h
      · simp [List.map_append, List.sum_append]
  obtain ⟨l, hl_nz, rfl⟩ := hrep z
  let ι : P ⊗[k] k' →ₐ[k] F_P ⊗[k] k' :=
    Algebra.TensorProduct.map (IsScalarTower.toAlgHom k P F_P) (AlgHom.id k k')
  have hclear : ∀ m : List (P × P × k'), (∀ t ∈ m, t.2.1 ≠ 0) →
      ∃ p : P, p ≠ 0 ∧
        (algebraMap P F_P p ⊗ₜ[k] (1 : k')) *
          (m.map fun t ↦ (algebraMap P F_P t.1 / algebraMap P F_P t.2.1) ⊗ₜ[k] t.2.2).sum ∈
            Set.range ι := by
    intro m hm
    induction m with
    | nil => exact ⟨1, one_ne_zero, ⟨0, by simp⟩⟩
    | cons t m ih =>
      have ht_nz : t.2.1 ≠ 0 := hm t (by simp)
      obtain ⟨p, hp_nz, w, hw⟩ := ih fun s hs ↦ hm s (List.mem_cons_of_mem t hs)
      refine ⟨t.2.1 * p, mul_ne_zero ht_nz hp_nz, ?_⟩
      have hterm : (algebraMap P F_P (t.2.1 * p) ⊗ₜ[k] (1 : k')) *
          ((algebraMap P F_P t.1 / algebraMap P F_P t.2.1) ⊗ₜ[k] t.2.2) =
          ι ((p * t.1) ⊗ₜ[k] t.2.2) := by
        have hv_ne : algebraMap P F_P t.2.1 ≠ 0 := by
          simpa using (IsFractionRing.injective P F_P).ne ht_nz
        simp only [ι, map_mul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
          Algebra.TensorProduct.map_tmul, IsScalarTower.coe_toAlgHom', AlgHom.id_apply]
        congr 1
        rw [mul_comm (algebraMap P F_P t.2.1), mul_assoc, mul_div_cancel₀ _ hv_ne]
      have htail : (algebraMap P F_P (t.2.1 * p) ⊗ₜ[k] (1 : k')) *
          (m.map fun s ↦ (algebraMap P F_P s.1 / algebraMap P F_P s.2.1) ⊗ₜ[k] s.2.2).sum =
          ι ((t.2.1 ⊗ₜ[k] (1 : k')) * w) := by
        have hmul : algebraMap P F_P (t.2.1 * p) ⊗ₜ[k] (1 : k') =
            (algebraMap P F_P t.2.1 ⊗ₜ[k] (1 : k')) * (algebraMap P F_P p ⊗ₜ[k] (1 : k')) := by
          simp [map_mul, Algebra.TensorProduct.tmul_mul_tmul]
        rw [hmul, mul_assoc, ← hw, map_mul]
        simp [ι]
      rw [List.map_cons, List.sum_cons, mul_add, hterm, htail]
      exact ⟨(p * t.1) ⊗ₜ[k] t.2.2 + (t.2.1 ⊗ₜ[k] (1 : k')) * w, by simp⟩
  obtain ⟨V, hV_nz, w, hw⟩ := hclear l hl_nz
  let Φ := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k F_P L)
    (IsScalarTower.toAlgHom k k' L) (fun _ _ ↦ Commute.all _ _)
  have hΦw : Φ (ι w) = 0 := by
    rw [hw, map_mul, hlift, mul_zero]
  let e : P ⊗[k] k' ≃+* P' :=
    (Algebra.TensorProduct.comm k P k').toRingEquiv.trans
      (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) k k').toRingEquiv
  have hcomp : ∀ u : P ⊗[k] k', Φ (ι u) = algebraMap P' L (e u) := by
    intro u
    induction u using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | tmul p c' =>
      change Φ (algebraMap P F_P p ⊗ₜ[k] c') =
        algebraMap P' L (MvPolynomial.algebraTensorAlgEquiv (σ := Fin d) k k' (c' ⊗ₜ[k] p))
      rw [MvPolynomial.algebraTensorAlgEquiv_tmul]
      simp only [Φ, Algebra.TensorProduct.lift_tmul, IsScalarTower.coe_toAlgHom']
      induction p using MvPolynomial.induction_on with
      | C a =>
        rw [hmap (MvPolynomial.C a), MvPolynomial.map_C]
        rw [← MvPolynomial.algebraMap_eq (R := k'), ← IsScalarTower.algebraMap_apply k k' P',
          ← IsScalarTower.algebraMap_apply k P' L, Algebra.smul_def,
          map_mul, ← IsScalarTower.algebraMap_apply k' P' L, mul_comm]
        rfl
      | add p q hp hq =>
        simp only [map_add, add_mul, smul_add] at hp hq ⊢
        rw [hp, hq]
      | mul_X p i hp =>
        have hXi : algebraMap F_P L (algebraMap P F_P (MvPolynomial.X i)) =
            algebraMap P' L (MvPolynomial.X i) := by
          simpa using hmap (MvPolynomial.X i)
        have hmapX : MvPolynomial.map (algebraMap k k') (p * MvPolynomial.X i) =
            MvPolynomial.map (algebraMap k k') p * MvPolynomial.X i := by simp
        rw [map_mul, map_mul]
        calc
          (algebraMap F_P L (algebraMap P F_P p) *
              algebraMap F_P L (algebraMap P F_P (MvPolynomial.X i))) * algebraMap k' L c'
            = (algebraMap F_P L (algebraMap P F_P p) * algebraMap k' L c') *
                algebraMap F_P L (algebraMap P F_P (MvPolynomial.X i)) := by ring
          _ = (algebraMap P' L (c' • MvPolynomial.map (algebraMap k k') p)) *
                algebraMap P' L (MvPolynomial.X i) := by rw [hp, hXi]
          _ = algebraMap P' L (c' • (MvPolynomial.map (algebraMap k k') p * MvPolynomial.X i)) := by
              rw [← map_mul, Algebra.smul_mul_assoc]
          _ = algebraMap P' L (c' • MvPolynomial.map (algebraMap k k') (p * MvPolynomial.X i)) := by
              rw [hmapX]
  have hw0 : w = 0 := by
    apply e.injective
    apply IsFractionRing.injective P' L
    rw [← hcomp w, hΦw, map_zero, map_zero]
  have hwz : (algebraMap P F_P V ⊗ₜ[k] (1 : k')) *
      (l.map fun t ↦ (algebraMap P F_P t.1 / algebraMap P F_P t.2.1) ⊗ₜ[k] t.2.2).sum = 0 := by
    rw [← hw, hw0, map_zero]
  have hV_ne : algebraMap P F_P V ≠ 0 := by
    simpa using (IsFractionRing.injective P F_P).ne hV_nz
  have hinv := congrArg ((algebraMap P F_P V)⁻¹ ⊗ₜ[k] (1 : k') * ·) hwz
  simpa [← mul_assoc, Algebra.TensorProduct.tmul_mul_tmul, inv_mul_cancel₀ hV_ne,
    ← Algebra.TensorProduct.one_def] using hinv

/-- Every minimal prime `p'` of `A ⊗[k] k'` yields a quotient `(A ⊗[k] k') ⧸ p'`
of Krull dimension `d`, provided `A` admits an integral injection from `MvPolynomial (Fin d) k`. -/
lemma ringKrullDim_quotient_minimalPrime_tensor_eq {k k' A : Type} [Field k] [Field k']
    [Algebra k k'] [CommRing A] [IsDomain A] [Algebra k A] {d : ℕ}
    (g : MvPolynomial (Fin d) k →ₐ[k] A) (hg_inj : Function.Injective g)
    (hg_int : g.IsIntegral) (p' : Ideal (A ⊗[k] k')) (hp' : p' ∈ minimalPrimes (A ⊗[k] k')) :
    ringKrullDim ((A ⊗[k] k') ⧸ p') = d := by
  let P := MvPolynomial (Fin d) k
  let P' := MvPolynomial (Fin d) k'
  let ιk' : k' →+* A ⊗[k] k' :=
    (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := k')).toRingHom
  let g' : P' →+* A ⊗[k] k' :=
    MvPolynomial.eval₂Hom ιk' fun i ↦ g (MvPolynomial.X i) ⊗ₜ[k] (1 : k')
  have hg'_int : g'.IsIntegral := by
    intro z
    let : Algebra P' (A ⊗[k] k') := g'.toAlgebra
    show _root_.IsIntegral P' z
    induction z using TensorProduct.induction_on with
    | zero => exact isIntegral_zero
    | tmul a c' =>
      have hmul : a ⊗ₜ[k] c' = (1 ⊗ₜ[k] c') * (a ⊗ₜ[k] (1 : k')) := by
        simp [Algebra.TensorProduct.tmul_mul_tmul]
      rw [hmul]
      refine IsIntegral.mul ?_ ?_
      · have hc' : (1 : A) ⊗ₜ[k] c' = algebraMap P' (A ⊗[k] k') (MvPolynomial.C c') := by
          change (1 : A) ⊗ₜ[k] c' = g' (MvPolynomial.C c')
          dsimp only [g']
          rw [MvPolynomial.eval₂Hom_C]
          rfl
        rw [hc']
        exact isIntegral_algebraMap
      · obtain ⟨q, hq_monic, hqa⟩ := hg_int a
        let ιP : P →+* P' := MvPolynomial.map (algebraMap k k')
        let ιA : A →+* A ⊗[k] k' := Algebra.TensorProduct.includeLeftRingHom
        have hsq : g'.comp ιP = ιA.comp g.toRingHom := by
          apply MvPolynomial.ringHom_ext
          · intro c
            dsimp only [RingHom.coe_comp, Function.comp_apply, ιP, g', ιA]
            rw [MvPolynomial.map_C, MvPolynomial.eval₂Hom_C]
            change (1 : A) ⊗ₜ[k] algebraMap k k' c = g (algebraMap k P c) ⊗ₜ[k] (1 : k')
            rw [AlgHom.commutes, ← mul_one (algebraMap k k' c), ← mul_one (algebraMap k A c),
              ← Algebra.smul_def, ← Algebra.smul_def, TensorProduct.smul_tmul]
          · intro i
            dsimp only [RingHom.coe_comp, Function.comp_apply, ιP, g', ιA]
            rw [MvPolynomial.map_X, MvPolynomial.eval₂Hom_X']
            rfl
        refine ⟨q.map ιP, hq_monic.map ιP, ?_⟩
        change (q.map ιP).eval₂ g' (a ⊗ₜ[k] (1 : k')) = 0
        rw [Polynomial.eval₂_map, hsq]
        change Polynomial.eval₂ (ιA.comp g.toRingHom) (ιA a) q = 0
        rw [← Polynomial.hom_eval₂, hqa, map_zero]
    | add x y hx hy => exact hx.add hy
  have hg'_reg : ∀ p : P', p ≠ 0 → IsSMulRegular (A ⊗[k] k') (g' p) := by
    let F_P := FractionRing P
    let K := FractionRing A
    let L := FractionRing P'
    have hPF_unit : ∀ y : nonZeroDivisors P, IsUnit (((algebraMap A K).comp g.toRingHom) y.1) := by
      intro y
      have hy : (((algebraMap A K).comp g.toRingHom) y.1) ≠ 0 := by
        simpa using ((IsFractionRing.injective A K).comp hg_inj).ne (nonZeroDivisors.ne_zero y.2)
      exact IsUnit.mk0 _ hy
    let kPF : F_P →+* K := IsLocalization.lift (M := nonZeroDivisors P) hPF_unit
    let : Algebra F_P K := kPF.toAlgebra
    have : IsScalarTower k F_P K := IsScalarTower.of_algebraMap_eq' (by
      ext c
      change algebraMap k K c = kPF (algebraMap P F_P (MvPolynomial.C c))
      rw [IsLocalization.lift_eq]
      change algebraMap k K c = algebraMap A K (g (algebraMap k P c))
      rw [AlgHom.commutes, ← IsScalarTower.algebraMap_apply k A K])
    have hPL_unit : ∀ y : nonZeroDivisors P,
        IsUnit (((algebraMap P' L).comp (MvPolynomial.map (algebraMap k k'))) y.1) := by
      intro y
      have hy : (((algebraMap P' L).comp (MvPolynomial.map (algebraMap k k'))) y.1) ≠ 0 := by
        simpa using ((IsFractionRing.injective P' L).comp
          (MvPolynomial.map_injective (algebraMap k k') (algebraMap k k').injective)).ne
          (nonZeroDivisors.ne_zero y.2)
      exact IsUnit.mk0 _ hy
    let ιP_L : F_P →+* L := IsLocalization.lift (M := nonZeroDivisors P) hPL_unit
    let : Algebra F_P L := ιP_L.toAlgebra
    have : IsScalarTower k F_P L := IsScalarTower.of_algebraMap_eq' (by
      ext c
      change algebraMap k L c = ιP_L (algebraMap P F_P (MvPolynomial.C c))
      rw [IsLocalization.lift_eq]
      change algebraMap k L c = algebraMap P' L (MvPolynomial.map (algebraMap k k') (MvPolynomial.C c))
      rw [MvPolynomial.map_C, ← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply k' P' L,
        ← IsScalarTower.algebraMap_apply k k' L])
    have hmap : ∀ p : P, algebraMap F_P L (algebraMap P F_P p) =
        algebraMap P' L (MvPolynomial.map (algebraMap k k') p) := by
      intro p
      change ιP_L (algebraMap P F_P p) = _
      exact IsLocalization.lift_eq hPL_unit p
    let Φ_K : K →+* K ⊗[F_P] L := Algebra.TensorProduct.includeLeftRingHom
    let Φ_k' : k' →+* K ⊗[F_P] L :=
      (Algebra.TensorProduct.includeRight (R := F_P) (A := K) (B := L)).toRingHom.comp
        (algebraMap k' L)
    let Φ_K' : K →ₐ[k] K ⊗[F_P] L :=
      ⟨Φ_K, fun c ↦ by
        change algebraMap k K c ⊗ₜ[F_P] (1 : L) = algebraMap k (K ⊗[F_P] L) c
        rw [Algebra.TensorProduct.algebraMap_apply]⟩
    let Φ_k'' : k' →ₐ[k] K ⊗[F_P] L :=
      ⟨Φ_k', fun c ↦ by
        change (1 : K) ⊗ₜ[F_P] algebraMap k' L (algebraMap k k' c) = algebraMap k (K ⊗[F_P] L) c
        rw [Algebra.TensorProduct.algebraMap_apply, ← IsScalarTower.algebraMap_apply k k' L,
          IsScalarTower.algebraMap_apply k F_P L,
          ← mul_one (algebraMap F_P L (algebraMap k F_P c)), ← Algebra.smul_def,
          ← TensorProduct.smul_tmul, Algebra.smul_def, mul_one,
          ← IsScalarTower.algebraMap_apply k F_P K]⟩
    let Φ : A ⊗[k] k' →ₐ[k] K ⊗[F_P] L :=
      Algebra.TensorProduct.lift
        (Φ_K'.comp (IsScalarTower.toAlgHom k A K)) Φ_k'' (fun _ _ ↦ Commute.all _ _)
    have hΦ_inj : Function.Injective Φ := by
      let m₁ : A ⊗[k] k' →ₐ[k] K ⊗[k] k' :=
        Algebra.TensorProduct.map (IsScalarTower.toAlgHom k A K) (AlgHom.id k k')
      have hm₁ : Function.Injective m₁ := by
        change Function.Injective (LinearMap.rTensor k' (IsScalarTower.toAlgHom k A K).toLinearMap)
        exact Module.Flat.rTensor_preserves_injective_linearMap (M := k')
          (IsScalarTower.toAlgHom k A K).toLinearMap (IsFractionRing.injective A K)
      let c₂ : K ⊗[F_P] (F_P ⊗[k] k') ≃ₐ[K] K ⊗[k] k' :=
        Algebra.TensorProduct.cancelBaseChange k F_P K K k'
      let ψ : F_P ⊗[k] k' →ₐ[k] L :=
        Algebra.TensorProduct.lift (IsScalarTower.toAlgHom k F_P L)
          (IsScalarTower.toAlgHom k k' L) (fun _ _ ↦ Commute.all _ _)
      have hψ_inj : Function.Injective ψ :=
        fractionRing_tensor_to_fractionRing_injective d hmap
      let ψ_F : F_P ⊗[k] k' →ₐ[F_P] L :=
        ⟨ψ.toRingHom, fun q ↦ by
          change ψ (q ⊗ₜ[k] (1 : k')) = algebraMap F_P L q
          simp [ψ]⟩
      let m₃ : K ⊗[F_P] (F_P ⊗[k] k') →ₐ[F_P] K ⊗[F_P] L :=
        Algebra.TensorProduct.map (AlgHom.id F_P K) ψ_F
      have hm₃ : Function.Injective m₃ := by
        change Function.Injective (LinearMap.lTensor K ψ_F.toLinearMap)
        exact Module.Flat.lTensor_preserves_injective_linearMap (M := K) ψ_F.toLinearMap hψ_inj
      have hfac : ∀ z : A ⊗[k] k', Φ z = m₃ (c₂.symm (m₁ z)) := by
        intro z
        induction z using TensorProduct.induction_on with
        | zero => simp
        | tmul a c' =>
          simp only [Φ, m₃, c₂, m₁, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
            IsScalarTower.coe_toAlgHom', AlgHom.id_apply, Algebra.TensorProduct.map_tmul,
            Algebra.TensorProduct.cancelBaseChange_symm_tmul, AlgHom.coe_mk,
            RingHom.coe_comp, Function.comp_apply,
            Algebra.TensorProduct.includeLeftRingHom_apply, Φ_K', Φ_K, Φ_k'', Φ_k']
          simp [ψ_F, ψ]
        | add x y hx hy => simp [map_add, hx, hy]
      intro z₁ z₂ hz
      apply hm₁
      apply c₂.symm.injective
      apply hm₃
      rw [← hfac z₁, ← hfac z₂, hz]
    intro p hp
    have hΦg' : ∀ q : P',
        Φ (g' q) = (1 : K) ⊗ₜ[F_P] algebraMap P' L q := by
      intro q
      induction q using MvPolynomial.induction_on with
      | C c' =>
        dsimp only [g']
        rw [MvPolynomial.eval₂Hom_C]
        change Φ ((1 : A) ⊗ₜ[k] c') = (1 : K) ⊗ₜ[F_P] algebraMap P' L (MvPolynomial.C c')
        simp [Φ, Φ_k'', Φ_k', IsScalarTower.algebraMap_apply k' P' L]
        rfl
      | add p₁ p₂ h₁ h₂ => simp [map_add, TensorProduct.tmul_add, h₁, h₂]
      | mul_X q i hq =>
        have hXi : Φ (g' (MvPolynomial.X i)) = (1 : K) ⊗ₜ[F_P] algebraMap P' L (MvPolynomial.X i) := by
          have h1 : Φ (g' (MvPolynomial.X i)) =
              algebraMap A K (g (MvPolynomial.X i)) ⊗ₜ[F_P] (1 : L) := by
            dsimp only [g']
            rw [MvPolynomial.eval₂Hom_X']
            simp [Φ, Φ_K', Φ_K]
          have h2 : algebraMap A K (g (MvPolynomial.X i)) =
              algebraMap F_P K (algebraMap P F_P (MvPolynomial.X i)) := by
            change _ = kPF (algebraMap P F_P (MvPolynomial.X i))
            rw [IsLocalization.lift_eq]
            rfl
          have h3 : algebraMap P' L (MvPolynomial.X i) =
              algebraMap F_P L (algebraMap P F_P (MvPolynomial.X i)) := by
            simpa using (hmap (MvPolynomial.X i)).symm
          rw [h1, h2, h3, ← mul_one (algebraMap F_P K _), ← Algebra.smul_def,
            TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
        rw [map_mul, map_mul, hq, hXi, Algebra.TensorProduct.tmul_mul_tmul, one_mul, map_mul]
    have hunit : IsUnit (Φ (g' p)) := by
      rw [hΦg' p]
      have hpL : algebraMap P' L p ≠ 0 := by
        simpa using (IsFractionRing.injective P' L).ne hp
      exact (IsUnit.mk0 _ hpL).map Algebra.TensorProduct.includeRight.toRingHom
    intro x y hxy
    have hxy' : Φ (g' p) * Φ x = Φ (g' p) * Φ y := by
      simpa [← map_mul, smul_eq_mul] using congrArg Φ hxy
    exact hΦ_inj (hunit.mul_left_cancel hxy')
  have hnot : ∀ p : P', p ≠ 0 → g' p ∉ p' := by
    intro p hp
    have hreg : g' p ∈ nonZeroDivisors (A ⊗[k] k') :=
      mem_nonZeroDivisors_iff_left.mpr fun x hx ↦
        hg'_reg p hp (by simpa [smul_eq_mul, mul_comm] using hx)
    exact Set.disjoint_right.mp (Ideal.disjoint_nonZeroDivisors_of_mem_minimalPrimes hp') hreg
  have : p'.IsPrime := hp'.isPrime
  have : IsDomain ((A ⊗[k] k') ⧸ p') := Ideal.Quotient.isDomain p'
  let q' : P' →+* (A ⊗[k] k') ⧸ p' := (Ideal.Quotient.mk p').comp g'
  have hq'_inj : Function.Injective q' := by
    rw [RingHom.injective_iff_ker_eq_bot, eq_bot_iff]
    intro p hp
    by_contra hp0
    have : g' p ∈ p' := Ideal.Quotient.eq_zero_iff_mem.mp (by simpa [q'] using hp)
    exact hnot p hp0 this
  have hq'_int : q'.IsIntegral := by
    intro x
    obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨Q, hQ_monic, hQz⟩ := hg'_int z
    let : Algebra P' ((A ⊗[k] k') ⧸ p') := q'.toAlgebra
    refine ⟨Q, hQ_monic, ?_⟩
    change Q.eval₂ q' (Ideal.Quotient.mk p' z) = 0
    rw [← Polynomial.hom_eval₂ Q g' (Ideal.Quotient.mk p') z, hQz, map_zero]
  let : Algebra P' ((A ⊗[k] k') ⧸ p') := q'.toAlgebra
  have : Algebra.IsIntegral P' ((A ⊗[k] k') ⧸ p') := ⟨hq'_int⟩
  rw [ringKrullDim_eq_of_isIntegral_of_injective hq'_inj, mvPolynomial_ringKrullDim]

end BaseChangeAlg

section SchemeDim

/-- Homeomorphic spaces have the same topological Krull dimension. -/
lemma topologicalKrullDim_eq_of_homeomorph {T₁ T₂ : Type*} [TopologicalSpace T₁]
    [TopologicalSpace T₂] (e : T₁ ≃ₜ T₂) :
    topologicalKrullDim T₁ = topologicalKrullDim T₂ :=
  e.isHomeomorph.topologicalKrullDim_eq

/-- For a prime ideal `p` of `R`,
`topologicalKrullDim (PrimeSpectrum.zeroLocus (p : Set R)) = ringKrullDim (R ⧸ p)`. -/
lemma topologicalKrullDim_zeroLocus_prime {R : Type*} [CommRing R] (p : Ideal R) [_hp_prime : p.IsPrime] :
    topologicalKrullDim (PrimeSpectrum.zeroLocus (p : Set R)) = ringKrullDim (R ⧸ p) := by
  let f := PrimeSpectrum.comap (Ideal.Quotient.mk p)
  have hf : Topology.IsClosedEmbedding f :=
    PrimeSpectrum.isClosedEmbedding_comap_of_surjective _ _ Ideal.Quotient.mk_surjective
  have hrange : Set.range f = PrimeSpectrum.zeroLocus (p : Set R) := by
    rw [← hf.isClosed_range.closure_eq, PrimeSpectrum.closure_range_comap, Ideal.mk_ker]
  let e : PrimeSpectrum (R ⧸ p) ≃ₜ PrimeSpectrum.zeroLocus (p : Set R) :=
    hf.toIsEmbedding.toHomeomorph.trans (Homeomorph.setCongr hrange)
  rw [← PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim]
  exact (topologicalKrullDim_eq_of_homeomorph e).symm

/-- Lifting an irreducible component along an open immersion `U ⟶ X` (when it meets `U`)
produces an irreducible component of `U`. -/
lemma mem_irreducibleComponents_open_preimage {X : Scheme.{0}} (U : X.Opens) {Z : Set X}
    (hZ : Z ∈ irreducibleComponents X) (hZU : (Z ∩ U).Nonempty) :
    (U.ι.base ⁻¹' Z) ∈ irreducibleComponents U := by
  have hZ_irred : IsIrreducible Z := hZ.1
  have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
  let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding U.ι.base U.ι.isOpenEmbedding
  let Z₀ : IrreducibleCloseds X := ⟨Z, hZ_irred, hZ_closed⟩
  have hZ₀ : (U.ι.base ⁻¹' (Z₀ : Set X)).Nonempty := by
    obtain ⟨x, hxZ, hxU⟩ := hZU
    exact ⟨⟨x, hxU⟩, hxZ⟩
  let Z' := e.symm ⟨Z₀, hZ₀⟩
  have hZ'_set : (Z' : Set U) = U.ι.base ⁻¹' Z := rfl
  rw [← hZ'_set]
  refine ⟨Z'.isIrreducible, fun W hW hZW ↦ ?_⟩
  let W' : IrreducibleCloseds U := ⟨closure W, hW.closure, isClosed_closure⟩
  have hle : Z' ≤ W' := hZW.trans subset_closure
  have hle₀ : Z₀ ≤ (e W').1 := by
    have hmon : (⟨Z₀, hZ₀⟩ : {V : IrreducibleCloseds X | (U.ι.base ⁻¹' (V : Set X)).Nonempty}) ≤
        e W' := by
      simpa [Z'] using e.monotone hle
    exact hmon
  have hmax : (e W').1 ≤ Z₀ :=
    hZ.2 (e W').1.isIrreducible (hle₀ : Z ≤ (e W').1)
  have hW'eq : W' = Z' := by
    have : e W' = ⟨Z₀, hZ₀⟩ := Subtype.ext (le_antisymm hmax hle₀)
    simpa [Z'] using congrArg e.symm this
  have hW'eq_set : (W' : Set U) = (Z' : Set U) :=
    congrArg (fun V : IrreducibleCloseds U ↦ (V : Set U)) hW'eq
  exact fun x hx ↦ hW'eq_set ▸ subset_closure hx

/-- Images of irreducible components under a homeomorphism are irreducible components. -/
lemma homeomorph_image_mem_irreducibleComponents {T₁ T₂ : Type*} [TopologicalSpace T₁]
    [TopologicalSpace T₂] (e : T₁ ≃ₜ T₂) {Z : Set T₁} (hZ : Z ∈ irreducibleComponents T₁) :
    e '' Z ∈ irreducibleComponents T₂ := by
  refine ⟨hZ.1.image e e.continuous.continuousOn, fun W hW hZW ↦ ?_⟩
  have hle : Z ≤ e.symm '' W := by
    intro x hx
    exact ⟨e x, hZW ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
  have hsub := hZ.2 (hW.image e.symm e.symm.continuous.continuousOn) hle
  intro y hy
  obtain ⟨x, hxZ, rfl⟩ : ∃ x ∈ Z, e x = y := by
    refine ⟨e.symm y, hsub ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
  exact ⟨x, hxZ, rfl⟩

/-- Restricting a pullback `X ×_{Spec k} Spec k'` to the preimage of an affine open `U ⊆ X`
produces a scheme isomorphic to `Spec (Γ(X, U) ⊗[k] k')`. -/
noncomputable def preimagePullbackIsoSpecTensor {k k' : Type} [Field k] [Field k'] [Algebra k k']
    (X : Scheme.{0}) (f : X ⟶ Spec (CommRingCat.of k))
    (U : X.Opens) (hU : IsAffineOpen U) [Algebra k Γ(X, U)]
    (hAlgU : algebraMap k Γ(X, U) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top).hom) :
    ((pullback.fst f (Spec.map (CommRingCat.ofHom (algebraMap k k')))) ⁻¹ᵁ U).toScheme ≅
      Spec (CommRingCat.of (Γ(X, U) ⊗[k] k')) := by
  let g := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let φ : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top
  let p := pullback.fst f g
  let q := pullback.snd f g
  have hsq1 : IsPullback (p ∣_ U) (p ⁻¹ᵁ U).ι U.ι p :=
    isPullback_morphismRestrict p U
  have hsq2 : IsPullback p q f g := IsPullback.of_hasPullback f g
  have hpasted : IsPullback (p ∣_ U) ((p ⁻¹ᵁ U).ι ≫ q) (U.ι ≫ f) g :=
    hsq1.paste_vert hsq2
  have hcomm : hU.isoSpec.inv ≫ (U.ι ≫ f) = Spec.map φ := by
    rw [← Category.assoc]
    change hU.fromSpec ≫ f = Spec.map φ
    rw [← IsAffineOpen.SpecMap_appLE_fromSpec f (isAffineOpen_top _) hU (by simp),
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp]
  have hsq_spec : IsPullback ((p ∣_ U) ≫ hU.isoSpec.hom) ((p ⁻¹ᵁ U).ι ≫ q) (Spec.map φ) g := by
    rw [Iso.inv_comp_eq] at hcomm
    exact hpasted.of_iso (Iso.refl _) hU.isoSpec (Iso.refl _) (Iso.refl _)
      (by simp) (by simp) (by simpa [Category.comp_id] using hcomm) (by simp)
  have hφ_eq : φ = CommRingCat.ofHom (algebraMap k Γ(X, U)) := by
    ext x
    exact congrArg (fun m ↦ m x) hAlgU.symm
  rw [hφ_eq] at hsq_spec
  exact hsq_spec.isoPullback ≪≫ pullbackSpecIso k Γ(X, U) k'

private lemma finiteType_of_ringHom_eq {R S : Type*} [CommRing R] [CommRing S]
    [hAlg : Algebra R S] {f : R →+* S} (hf : f.FiniteType) (h : algebraMap R S = f) :
    Algebra.FiniteType R S := by
  have heq : hAlg = f.toAlgebra :=
    Algebra.algebra_ext _ _ fun r ↦ congrArg (fun m ↦ m r) h
  rw [heq]
  exact hf

/-- For an integral scheme `X` of finite type over `k`, the global function field `X.functionField`
is a `k`-algebra compatible with the restriction `Γ(X, U) ⟶ X.functionField` on every nonempty
affine open `U ⊆ X`. -/
lemma affineOpen_ring_data {k : Type} [Field k] (X : Scheme.{0})
    (f : X ⟶ Spec (CommRingCat.of k)) [IsIntegral X] [LocallyOfFiniteType f]
    (U : X.Opens) (hU : IsAffineOpen U) [hU_ne : Nonempty U]
    [Algebra k X.functionField] [Algebra k Γ(X, U)]
    (hAlgK : algebraMap k X.functionField =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
        (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base (genericPoint X)) trivial ≫
        f.stalkMap (genericPoint X)).hom)
    (hAlgU : algebraMap k Γ(X, U) =
      ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top).hom) :
    IsDomain Γ(X, U) ∧ Algebra.FiniteType k Γ(X, U) ∧
      IsFractionRing Γ(X, U) X.functionField ∧ IsScalarTower k Γ(X, U) X.functionField := by
  let ψ_kK : CommRingCat.of k ⟶ X.functionField :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base (genericPoint X)) trivial ≫
      f.stalkMap (genericPoint X)
  let φ : CommRingCat.of k ⟶ Γ(X, U) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top
  have hfrac : IsFractionRing Γ(X, U) X.functionField :=
    functionField_isFractionRing_of_isAffineOpen X U hU
  have hdom : IsDomain Γ(X, U) :=
    (IsFractionRing.injective Γ(X, U) X.functionField).isDomain
  have hft : Algebra.FiniteType k Γ(X, U) := by
    have h1 : ((Scheme.ΓSpecIso (CommRingCat.of k)).inv).hom.FiniteType :=
      RingHom.FiniteType.of_surjective _
        (Scheme.ΓSpecIso (CommRingCat.of k)).symm.commRingCatIsoToRingEquiv.surjective
    have h2 : (f.appLE ⊤ U le_top).hom.FiniteType :=
      f.finiteType_appLE (isAffineOpen_top _) hU (by simp)
    have hφ_ft : φ.hom.FiniteType := RingHom.finiteType_stableUnderComposition _ _ h1 h2
    exact finiteType_of_ringHom_eq hφ_ft hAlgU
  have htower : IsScalarTower k Γ(X, U) X.functionField := by
    apply IsScalarTower.of_algebraMap_eq'
    ext c
    rw [hAlgK, RingHom.coe_comp, Function.comp_apply, hAlgU]
    change ψ_kK.hom c = (φ ≫ X.germToFunctionField U).hom c
    have hξ : genericPoint X ∈ U :=
      ((genericPoint_spec X).mem_open_set_iff U.isOpen).mpr (by simpa using hU_ne)
    have hgerm : f.appLE ⊤ U le_top ≫ X.germToFunctionField U =
        (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base (genericPoint X)) trivial ≫
          f.stalkMap (genericPoint X) := by
      rw [Scheme.Hom.germ_stalkMap f ⊤ (genericPoint X) trivial]
      simp only [Scheme.Hom.appLE, Category.assoc]
      congr 1
      exact X.presheaf.germ_res (homOfLE (by simp)) (genericPoint X) hξ
    have hcomp : ψ_kK = φ ≫ X.germToFunctionField U := by
      simp [ψ_kK, φ, Category.assoc, hgerm]
    exact congrArg (fun m ↦ m c) hcomp
  exact ⟨hdom, hft, hfrac, htower⟩

/-- An irreducible closed subset `V` of `↥U` contained in `Z' : Set U`
pulls back to an irreducible closed subset of `↥Z'`. -/
lemma irreducibleCloseds_subtype_preimage {U : Type*} [TopologicalSpace U] {Z' : Set U}
    (V : IrreducibleCloseds U) (hVZ : (V : Set U) ⊆ Z') :
    IsIrreducible (Subtype.val ⁻¹' (V : Set U) : Set ↥Z') ∧
      IsClosed (Subtype.val ⁻¹' (V : Set U) : Set ↥Z') := by
  refine ⟨⟨?_, ?_⟩, V.isClosed.preimage continuous_subtype_val⟩
  · obtain ⟨u, hu⟩ := V.isIrreducible.nonempty
    exact ⟨⟨u, hVZ hu⟩, hu⟩
  · intro A B hA hB
    rw [isOpen_induced_iff] at hA hB
    obtain ⟨A₀, hA₀, rfl⟩ := hA
    obtain ⟨B₀, hB₀, rfl⟩ := hB
    rintro ⟨⟨a, haZ⟩, haV, haA⟩ ⟨⟨b, hbZ⟩, hbV, hbB⟩
    obtain ⟨u, huV, huA₀, huB₀⟩ :=
      V.isIrreducible.isPreirreducible A₀ B₀ hA₀ hB₀ ⟨a, haV, haA⟩ ⟨b, hbV, hbB⟩
    exact ⟨⟨u, hVZ huV⟩, huV, huA₀, huB₀⟩

theorem solution_impl : type_of% @OMA.S_mo_293035.main := by
  intro k k' _ _ _ X f _ _ _ Z hZ
  let ψ_kK : CommRingCat.of k ⟶ X.functionField :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
      (Spec (CommRingCat.of k)).presheaf.germ ⊤ (f.base (genericPoint X)) trivial ≫
      f.stalkMap (genericPoint X)
  let : Algebra k X.functionField := ψ_kK.hom.toAlgebra
  have hX_nonempty : Nonempty X := inferInstance
  obtain ⟨x_init⟩ := hX_nonempty
  obtain ⟨_, ⟨(U₀ : X.Opens), hU₀, rfl⟩, hx₀, -⟩ :=
    X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x_init) isOpen_univ
  have : Nonempty U₀ := ⟨⟨x_init, hx₀⟩⟩
  let φ₀ : CommRingCat.of k ⟶ Γ(X, U₀) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U₀ le_top
  let : Algebra k Γ(X, U₀) := φ₀.hom.toAlgebra
  have ⟨hdom₀, hft₀, hfrac₀, htower₀⟩ := affineOpen_ring_data X f U₀ hU₀ rfl rfl
  obtain ⟨d, g₀, hg₀_inj, hg₀_int⟩ := exists_integral_inj_algHom_of_fg k Γ(X, U₀)
  obtain ⟨htr, -⟩ := trdeg_and_ringKrullDim_of_noetherNorm (K := X.functionField) g₀ hg₀_inj hg₀_int
  have hdimU : ∀ (U : X.Opens) (hU : IsAffineOpen U) [Nonempty U],
      topologicalKrullDim U.toScheme = d := by
    intro U hU hUne
    let φ : CommRingCat.of k ⟶ Γ(X, U) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top
    let : Algebra k Γ(X, U) := φ.hom.toAlgebra
    have ⟨hdomU, hftU, hfracU, htowerU⟩ := affineOpen_ring_data X f U hU rfl rfl
    obtain ⟨hdim_alg, -⟩ := finiteType_domain_noetherNorm_dim (A := Γ(X, U))
      (K := X.functionField) htr
    have he_homeo : ↥U.toScheme ≃ₜ PrimeSpectrum Γ(X, U) := hU.isoSpec.hom.homeomorph
    rw [topologicalKrullDim_eq_of_homeomorph he_homeo,
      PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim, hdim_alg]
  have hdimX : topologicalKrullDim X = d := by
    apply le_antisymm
    · unfold topologicalKrullDim Order.krullDim
      have : Nonempty (LTSeries (IrreducibleCloseds ↥X)) :=
        ⟨RelSeries.singleton _ ⟨Set.univ, IrreducibleSpace.isIrreducible_univ ↥X, isClosed_univ⟩⟩
      refine ciSup_le fun l ↦ ?_
      obtain ⟨x, hx⟩ := l.head.isIrreducible.nonempty
      obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
      have : Nonempty U := ⟨⟨x, hxU⟩⟩
      let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding U.ι.base U.ι.isOpenEmbedding
      have hne : ∀ i, (U.ι.base ⁻¹' (l i : Set X)).Nonempty := by
        intro i
        exact ⟨⟨x, hxU⟩, l.strictMono.monotone (Fin.zero_le i) hx⟩
      let l' : LTSeries (IrreducibleCloseds U.toScheme) :=
        ⟨l.length, fun i ↦ e.symm ⟨l i, hne i⟩, fun _ ↦
          e.symm.strictMono (Subtype.mk_lt_mk.mpr (l.strictMono Fin.castSucc_lt_succ))⟩
      have hle : (l'.length : WithBot ℕ∞) ≤ topologicalKrullDim U.toScheme :=
        le_ciSup (f := fun M : LTSeries (IrreducibleCloseds U.toScheme) ↦ (M.length : WithBot ℕ∞))
          (OrderTop.bddAbove _) l'
      exact hle.trans_eq (hdimU U hU)
    · rw [← hdimU U₀ hU₀]
      exact U₀.ι.isOpenEmbedding.isInducing.topologicalKrullDim_le
  let g := Spec.map (CommRingCat.ofHom (algebraMap k k'))
  let p := pullback.fst f g
  have hdim_open_comp : ∀ (U : X.Opens) (hU : IsAffineOpen U),
      (Z ∩ (p ⁻¹ᵁ U : Set ↥(pullback f g : Scheme.{0}))).Nonempty →
      topologicalKrullDim ↥((p ⁻¹ᵁ U).ι.base ⁻¹' Z) = d := by
    intro U hU hZU
    have hpU_ne : Nonempty U := by
      obtain ⟨z, -, hzU⟩ := hZU
      exact ⟨⟨p.base z, hzU⟩⟩
    let φ : CommRingCat.of k ⟶ Γ(X, U) :=
      (Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫ f.appLE ⊤ U le_top
    let : Algebra k Γ(X, U) := φ.hom.toAlgebra
    have ⟨hdomU, hftU, hfracU, htowerU⟩ := affineOpen_ring_data X f U hU rfl rfl
    obtain ⟨-, gU, hgU_inj, hgU_int⟩ :=
      finiteType_domain_noetherNorm_dim (A := Γ(X, U)) (K := X.functionField) htr
    let U' := p ⁻¹ᵁ U
    let Z' : Set U' := U'.ι.base ⁻¹' Z
    have hZ' : Z' ∈ irreducibleComponents U' :=
      mem_irreducibleComponents_open_preimage U' hZ hZU
    let e_scheme := preimagePullbackIsoSpecTensor (k' := k') X f U hU rfl
    let e_homeo : ↥U'.toScheme ≃ₜ PrimeSpectrum (Γ(X, U) ⊗[k] k') := e_scheme.hom.homeomorph
    have hZ'' : e_homeo '' Z' ∈ irreducibleComponents (PrimeSpectrum (Γ(X, U) ⊗[k] k')) :=
      homeomorph_image_mem_irreducibleComponents e_homeo hZ'
    rw [← PrimeSpectrum.zeroLocus_minimalPrimes] at hZ''
    obtain ⟨p', hp', hp'_eq⟩ := hZ''
    change PrimeSpectrum.zeroLocus (p' : Set (Γ(X, U) ⊗[k] k')) = e_homeo '' Z' at hp'_eq
    have : p'.IsPrime := hp'.isPrime
    have hinv_mem : ∀ y : ↥(e_homeo '' Z'), e_homeo.symm y.1 ∈ Z' := by
      intro y
      obtain ⟨x, hx, hxy⟩ := y.2
      rw [← hxy, e_homeo.symm_apply_apply]
      exact hx
    let hsub : ↥Z' ≃ₜ ↥(e_homeo '' Z') :=
      { toFun := fun x ↦ ⟨e_homeo x.1, x.1, x.2, rfl⟩
        invFun := fun y ↦ ⟨e_homeo.symm y.1, hinv_mem y⟩
        left_inv := fun x ↦ Subtype.ext (e_homeo.symm_apply_apply x.1)
        right_inv := fun y ↦ Subtype.ext (e_homeo.apply_symm_apply y.1)
        continuous_toFun := (e_homeo.continuous.comp continuous_subtype_val).subtype_mk
          (fun x ↦ ⟨x.1, x.2, rfl⟩)
        continuous_invFun := (e_homeo.symm.continuous.comp continuous_subtype_val).subtype_mk
          hinv_mem }
    have hdim_Z' : topologicalKrullDim ↥Z' = topologicalKrullDim ↥(e_homeo '' Z') :=
      topologicalKrullDim_eq_of_homeomorph hsub
    rw [hdim_Z', ← hp'_eq, topologicalKrullDim_zeroLocus_prime p',
      ringKrullDim_quotient_minimalPrime_tensor_eq gU hgU_inj hgU_int p' hp']
  have hdimZ : topologicalKrullDim Z = d := by
    apply le_antisymm
    · unfold topologicalKrullDim Order.krullDim
      have hZ_univ : IsIrreducible (Set.univ : Set ↥Z) := by
        simpa using (irreducibleCloseds_subtype_preimage
          ⟨Z, hZ.1, isClosed_of_mem_irreducibleComponents Z hZ⟩ le_rfl).1
      have : Nonempty (LTSeries (IrreducibleCloseds ↥Z)) :=
        ⟨RelSeries.singleton _ ⟨Set.univ, hZ_univ, isClosed_univ⟩⟩
      refine ciSup_le fun l ↦ ?_
      obtain ⟨z, hz⟩ := l.head.isIrreducible.nonempty
      obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p.base z.1)) isOpen_univ
      let U' := p ⁻¹ᵁ U
      let Z' : Set U' := U'.ι.base ⁻¹' Z
      have hZU : (Z ∩ (U' : Set ↥(pullback f g : Scheme.{0}))).Nonempty :=
        ⟨z.1, z.2, hxU⟩
      have hZ_closed : IsClosed Z := isClosed_of_mem_irreducibleComponents Z hZ
      let e := IrreducibleCloseds.orderIsoOfIsOpenEmbedding U'.ι.base U'.ι.isOpenEmbedding
      let liftZ (W : IrreducibleCloseds ↥Z) :
          IrreducibleCloseds ↥(pullback f g : Scheme.{0}) :=
        IrreducibleCloseds.map Subtype.val continuous_subtype_val W
      have hliftZ_sub : ∀ W, (liftZ W : Set ↥(pullback f g : Scheme.{0})) ⊆ Z := by
        intro W
        change closure (Subtype.val '' (W : Set ↥Z)) ⊆ Z
        exact closure_minimal (fun _ ⟨w, _, h⟩ ↦ h ▸ w.2) hZ_closed
      have hne : ∀ i, (U'.ι.base ⁻¹' (liftZ (l i) : Set _)).Nonempty := by
        intro i
        refine ⟨⟨z.1, hxU⟩, ?_⟩
        exact subset_closure ⟨z, l.strictMono.monotone (Fin.zero_le i) hz, rfl⟩
      let V (i : Fin (l.length + 1)) : IrreducibleCloseds U' := e.symm ⟨liftZ (l i), hne i⟩
      have hVZ' : ∀ i, (V i : Set U') ⊆ Z' := by
        intro i u hu
        exact hliftZ_sub (l i) hu
      let Y (i : Fin (l.length + 1)) : IrreducibleCloseds ↥Z' :=
        ⟨Subtype.val ⁻¹' (V i : Set U'),
          (irreducibleCloseds_subtype_preimage (V i) (hVZ' i)).1,
          (irreducibleCloseds_subtype_preimage (V i) (hVZ' i)).2⟩
      have hY_step : ∀ i : Fin l.length, Y i.castSucc < Y i.succ := by
        intro i
        have hV_strict : V i.castSucc < V i.succ :=
          e.symm.strictMono (Subtype.mk_lt_mk.mpr
            (IrreducibleCloseds.map_strictMono_of_isInducing IsInducing.subtypeVal
              (l.strictMono Fin.castSucc_lt_succ)))
        refine lt_of_le_of_ne (fun u hu ↦ hV_strict.le hu) (fun heq ↦ hV_strict.ne ?_)
        ext u
        constructor
        · intro hu
          have hmem : (⟨u, hVZ' i.castSucc hu⟩ : ↥Z') ∈ Y i.castSucc := hu
          rw [heq] at hmem
          exact hmem
        · intro hu
          have hmem : (⟨u, hVZ' i.succ hu⟩ : ↥Z') ∈ Y i.succ := hu
          rw [← heq] at hmem
          exact hmem
      let l' : LTSeries (IrreducibleCloseds ↥Z') := ⟨l.length, Y, hY_step⟩
      have hle : (l'.length : WithBot ℕ∞) ≤ topologicalKrullDim ↥Z' :=
        le_ciSup (f := fun M : LTSeries (IrreducibleCloseds ↥Z') ↦ (M.length : WithBot ℕ∞))
          (OrderTop.bddAbove _) l'
      exact hle.trans_eq (hdim_open_comp U hU hZU)
    · have hZ_irred : IsIrreducible Z := hZ.1
      obtain ⟨z₀, hz₀⟩ := hZ_irred.nonempty
      obtain ⟨_, ⟨(U : X.Opens), hU, rfl⟩, hxU, -⟩ :=
        X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (p.base z₀)) isOpen_univ
      let U' := p ⁻¹ᵁ U
      let Z' : Set U' := U'.ι.base ⁻¹' Z
      have hZU : (Z ∩ (U' : Set ↥(pullback f g : Scheme.{0}))).Nonempty := ⟨z₀, hz₀, hxU⟩
      rw [← hdim_open_comp U hU hZU]
      let ι : ↥Z' → ↥Z := Set.codRestrict (U'.ι.base ∘ Subtype.val) Z fun w ↦ w.2
      have hι : Topology.IsInducing ι :=
        (U'.ι.isOpenEmbedding.isInducing.comp IsInducing.subtypeVal).codRestrict _
      exact hι.topologicalKrullDim_le
  exact hdimZ.trans hdimX.symm

end SchemeDim

end

end OMA.P_mo_293035

theorem OMA.solution : type_of% @OMA.S_mo_293035.main :=
  OMA.P_mo_293035.solution_impl

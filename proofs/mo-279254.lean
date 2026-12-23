import OMAStatements.S_mo_279254
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Countable.Defs
import Mathlib.Data.Finsupp.Encodable
import Mathlib.Tactic.Ring

namespace MO279254Proof

open OMA.S_mo_279254

section Helpers

variable {k : Type*} [Field k] {d : ℕ}

private lemma coordGen_ne_zero (i : Fin d) : coordGen k i ≠ 0 := by
  unfold coordGen
  intro h
  have h0 : (MvPolynomial.X i : MvPolynomial (Fin d) k) = 0 :=
    IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
      (by simpa using h)
  exact MvPolynomial.X_ne_zero i h0

private lemma algHom_ext_coordGen
    {f g : FractionRing (MvPolynomial (Fin d) k) →ₐ[k] FractionRing (MvPolynomial (Fin d) k)}
    (h : ∀ i : Fin d, f (coordGen k i) = g (coordGen k i)) : f = g := by
  apply AlgHom.coe_ringHom_injective
  apply IsFractionRing.ringHom_ext (A := MvPolynomial (Fin d) k)
  intro p
  have h1 : f.toRingHom.comp (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) =
      g.toRingHom.comp (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) := by
    have h2 : f.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) =
        g.comp (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))) := by
      apply MvPolynomial.algHom_ext
      intro i
      exact h i
    exact congrArg AlgHom.toRingHom h2
  exact RingHom.congr_fun h1 p

private lemma cremona_ext {σ τ : CremonaGroup k d}
    (h : ∀ i : Fin d, σ (coordGen k i) = τ (coordGen k i)) : σ = τ := by
  have h1 : σ.toAlgHom = τ.toAlgHom := algHom_ext_coordGen h
  ext x
  exact AlgHom.congr_fun h1 x

-- Lift an injective k-algebra map MvPolynomial (Fin d) k →ₐ[k] K to K →ₐ[k] K.
private noncomputable def liftToFrac
    (f : MvPolynomial (Fin d) k →ₐ[k] FractionRing (MvPolynomial (Fin d) k))
    (hf : Function.Injective f) :
    FractionRing (MvPolynomial (Fin d) k) →ₐ[k] FractionRing (MvPolynomial (Fin d) k) :=
  IsFractionRing.liftAlgHom hf

private lemma liftToFrac_algebraMap
    (f : MvPolynomial (Fin d) k →ₐ[k] FractionRing (MvPolynomial (Fin d) k))
    (hf : Function.Injective f) (p : MvPolynomial (Fin d) k) :
    liftToFrac f hf (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) p) =
      f p :=
  IsLocalization.lift_eq _ p

private lemma liftToFrac_coordGen
    (f : MvPolynomial (Fin d) k →ₐ[k] FractionRing (MvPolynomial (Fin d) k))
    (hf : Function.Injective f) (i : Fin d) :
    liftToFrac f hf (coordGen k i) = f (MvPolynomial.X i) :=
  liftToFrac_algebraMap f hf (MvPolynomial.X i)

-- Lift a k-algebra automorphism of MvPolynomial (Fin d) k to CremonaGroup k d.
private noncomputable def liftPolyEquiv
    (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) : CremonaGroup k d :=
  let inc := IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
  let hinc : Function.Injective inc :=
    IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
  let hf_inj : Function.Injective (inc.comp e.toAlgHom) := fun _ _ h => e.injective (hinc h)
  let hg_inj : Function.Injective (inc.comp e.symm.toAlgHom) := fun _ _ h => e.symm.injective (hinc h)
  let f : FractionRing (MvPolynomial (Fin d) k) →ₐ[k] FractionRing (MvPolynomial (Fin d) k) :=
    liftToFrac (inc.comp e.toAlgHom) hf_inj
  let g : FractionRing (MvPolynomial (Fin d) k) →ₐ[k] FractionRing (MvPolynomial (Fin d) k) :=
    liftToFrac (inc.comp e.symm.toAlgHom) hg_inj
  AlgEquiv.ofAlgHom f g
    (algHom_ext_coordGen fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g]
      rw [liftToFrac_coordGen, AlgHom.comp_apply]
      change liftToFrac (inc.comp e.toAlgHom) hf_inj
        (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (e.symm (MvPolynomial.X i))) = _
      rw [liftToFrac_algebraMap]
      simp [inc, coordGen])
    (algHom_ext_coordGen fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g]
      rw [liftToFrac_coordGen, AlgHom.comp_apply]
      change liftToFrac (inc.comp e.symm.toAlgHom) hg_inj
        (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (e (MvPolynomial.X i))) = _
      rw [liftToFrac_algebraMap]
      simp [inc, coordGen])

private lemma liftPolyEquiv_coordGen
    (e : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) (i : Fin d) :
    liftPolyEquiv e (coordGen k i) =
      algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) (e (MvPolynomial.X i)) := by
  unfold liftPolyEquiv
  simp only [AlgEquiv.ofAlgHom_apply]
  exact liftToFrac_coordGen _ _ i

end Helpers

-- Part 1: Standard Cremona involution X_i ↦ X_i⁻¹.
private theorem part1 (k : Type*) [Field k] (d : ℕ) (hd : 1 ≤ d) :
    ∃ σ : CremonaGroup k d,
      σ ≠ 1 ∧ σ * σ = 1 ∧
      ∀ i : Fin d, σ (coordGen k i) = (coordGen k i)⁻¹ := by
  let K := FractionRing (MvPolynomial (Fin d) k)
  let fpoly : MvPolynomial (Fin d) k →ₐ[k] K :=
    MvPolynomial.aeval (fun i : Fin d => (coordGen k i)⁻¹)
  have hf_inj : Function.Injective fpoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let N' : ℕ := p.support.sup (fun m => Finset.univ.sup (fun i : Fin d => m i))
    have hle' : ∀ m ∈ p.support, ∀ i : Fin d, m i ≤ N' := fun m hm i =>
      le_trans (Finset.le_sup (f := fun i : Fin d => m i) (Finset.mem_univ i))
        (Finset.le_sup (f := fun m => Finset.univ.sup (fun i : Fin d => m i)) hm)
    -- Define q = ∑ m ∈ p.support, C (p.coeff m) * ∏ i, X_i^(N' - m i)
    let shift : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) :=
      fun m => Finsupp.equivFunOnFinite.symm (fun i => N' - m i)
    let q : MvPolynomial (Fin d) k :=
      ∑ m ∈ p.support, MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)
    have hq_ne : q ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp0
      intro hq0
      have hc : MvPolynomial.coeff (shift m₀) q = 0 := by rw [hq0, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_sum] at hc
      have hsingle : ∑ m ∈ p.support, MvPolynomial.coeff (shift m₀)
          (MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)) =
          MvPolynomial.coeff m₀ p := by
        rw [Finset.sum_eq_single m₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro m hm hne
          rw [MvPolynomial.coeff_monomial]
          have hne_s : shift m ≠ shift m₀ := by
            intro hs
            apply hne
            ext i
            have hi := congrFun (congrArg Finsupp.equivFunOnFinite hs) i
            simp only [shift, Equiv.apply_symm_apply] at hi
            have h1 := hle' m hm i
            have h2 := hle' m₀ hm₀ i
            omega
          simp [hne_s]
        · intro h; exact absurd hm₀ h
      rw [hsingle] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀) hc
    have hmul_eq : (∏ i : Fin d, coordGen k i ^ N') * fpoly p =
        algebraMap (MvPolynomial (Fin d) k) K q := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum, fpoly, MvPolynomial.aeval_monomial, q]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
        map_mul, map_prod, map_pow]
      have hprod : (∏ i : Fin d, coordGen k i ^ N') * (∏ i : Fin d, (coordGen k i)⁻¹ ^ m i) =
          ∏ i : Fin d, coordGen k i ^ (N' - m i) := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        have hmi : m i ≤ N' := hle' m hm i
        have hne : coordGen k i ≠ 0 := coordGen_ne_zero (k := k) i
        rw [inv_pow, ← div_eq_mul_inv]
        exact (pow_sub₀ _ hne hmi).symm
      calc (∏ i : Fin d, coordGen k i ^ N') *
            (algebraMap k K (MvPolynomial.coeff m p) * ∏ i : Fin d, (coordGen k i)⁻¹ ^ m i)
          = algebraMap k K (MvPolynomial.coeff m p) * ((∏ i : Fin d, coordGen k i ^ N') *
              ∏ i : Fin d, (coordGen k i)⁻¹ ^ m i) := by ring
        _ = algebraMap k K (MvPolynomial.coeff m p) * ∏ i : Fin d, coordGen k i ^ (N' - m i) := by
              rw [hprod]
        _ = algebraMap (MvPolynomial (Fin d) k) K (MvPolynomial.C (MvPolynomial.coeff m p)) *
              ∏ i : Fin d, coordGen k i ^ shift m i := by
              rw [← MvPolynomial.algebraMap_eq,
                ← IsScalarTower.algebraMap_apply k (MvPolynomial (Fin d) k) K]
              rfl
    rw [hp, mul_zero] at hmul_eq
    have hq0 : q = 0 :=
      IsFractionRing.injective (MvPolynomial (Fin d) k) K (by rw [map_zero]; exact hmul_eq.symm)
    exact hq_ne hq0
  let σhom : K →ₐ[k] K := liftToFrac fpoly hf_inj
  have hσ_coord : ∀ i : Fin d, σhom (coordGen k i) = (coordGen k i)⁻¹ := fun i => by
    dsimp only [σhom]
    rw [liftToFrac_coordGen]
    simp [fpoly]
  have hσ_sq : σhom.comp σhom = AlgHom.id k K := by
    apply algHom_ext_coordGen
    intro i
    rw [AlgHom.comp_apply, hσ_coord, map_inv₀, hσ_coord, inv_inv]
    rfl
  let σ : CremonaGroup k d := AlgEquiv.ofAlgHom σhom σhom hσ_sq hσ_sq
  have hσ_ne : σ ≠ 1 := by
    intro h1
    let i0 : Fin d := ⟨0, by omega⟩
    have h0 : σ (coordGen k i0) = coordGen k i0 := by rw [h1]; rfl
    rw [show σ (coordGen k i0) = (coordGen k i0)⁻¹ from hσ_coord i0] at h0
    have hsq : coordGen k i0 ^ 2 = 1 := by
      rw [sq, ← mul_inv_cancel₀ (coordGen_ne_zero (k := k) i0), h0]
    have hpoly : (MvPolynomial.X i0 : MvPolynomial (Fin d) k) ^ 2 = 1 :=
      IsFractionRing.injective (MvPolynomial (Fin d) k) K (by simpa [coordGen] using hsq)
    have hdeg := congrArg MvPolynomial.totalDegree hpoly
    simp [MvPolynomial.totalDegree_X_pow] at hdeg
  refine ⟨σ, hσ_ne, ?_, hσ_coord⟩
  apply cremona_ext
  intro i
  change σhom (σhom (coordGen k i)) = coordGen k i
  rw [hσ_coord, map_inv₀, hσ_coord, inv_inv]

-- Part 2: de Jonquières subgroup, infinite order, non-abelianness for d ≥ 2.
private noncomputable def deJonqPoly {k : Type*} [Field k] {d : ℕ} (hd : 2 ≤ d)
    (f : Polynomial k) : MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k :=
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let fwd : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
    MvPolynomial.aeval (fun i : Fin d =>
      if i = i0 then MvPolynomial.X i0 + Polynomial.aeval (MvPolynomial.X i1) f
      else MvPolynomial.X i)
  let bwd : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
    MvPolynomial.aeval (fun i : Fin d =>
      if i = i0 then MvPolynomial.X i0 - Polynomial.aeval (MvPolynomial.X i1) f
      else MvPolynomial.X i)
  have hfwd_poly : ∀ g : Polynomial k,
      fwd (Polynomial.aeval (MvPolynomial.X i1) g) = Polynomial.aeval (MvPolynomial.X i1) g := by
    intro g
    rw [← Polynomial.aeval_algHom_apply]
    simp [fwd, h01.symm]
  have hbwd_poly : ∀ g : Polynomial k,
      bwd (Polynomial.aeval (MvPolynomial.X i1) g) = Polynomial.aeval (MvPolynomial.X i1) g := by
    intro g
    rw [← Polynomial.aeval_algHom_apply]
    simp [bwd, h01.symm]
  AlgEquiv.ofAlgHom fwd bwd
    (MvPolynomial.algHom_ext fun i => by
      by_cases hi : i = i0
      · subst hi; simp [fwd, bwd, hfwd_poly]
      · simp [fwd, bwd, hi])
    (MvPolynomial.algHom_ext fun i => by
      by_cases hi : i = i0
      · subst hi; simp [fwd, bwd, hbwd_poly]
      · simp [fwd, bwd, hi])

-- Monomial shear X_a ↦ X_a * X_b, X_i ↦ X_i (i ≠ a) for a ≠ b.
private noncomputable def shearAut {k : Type*} [Field k] {d : ℕ} (a b : Fin d) (hab : a ≠ b) :
    CremonaGroup k d :=
  let K := FractionRing (MvPolynomial (Fin d) k)
  let fwdPoly : MvPolynomial (Fin d) k →ₐ[k] K :=
    MvPolynomial.aeval (fun i : Fin d => if i = a then coordGen k a * coordGen k b else coordGen k i)
  let bwdPoly : MvPolynomial (Fin d) k →ₐ[k] K :=
    MvPolynomial.aeval (fun i : Fin d => if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i)
  have hfwd_inj : Function.Injective fwdPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let shift : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) :=
      fun m => m + Finsupp.single b (m a)
    let q : MvPolynomial (Fin d) k :=
      ∑ m ∈ p.support, MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)
    have hq_ne : q ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp0
      intro hq0
      have hc : MvPolynomial.coeff (shift m₀) q = 0 := by rw [hq0, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_sum] at hc
      have hsingle : ∑ m ∈ p.support, MvPolynomial.coeff (shift m₀)
          (MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)) =
          MvPolynomial.coeff m₀ p := by
        rw [Finset.sum_eq_single m₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro m _ hne
          rw [MvPolynomial.coeff_monomial]
          have hne_s : shift m ≠ shift m₀ := by
            intro hs
            apply hne
            have ha : m a = m₀ a := by
              have := congrFun (congrArg DFunLike.coe hs) a
              simp [shift, hab] at this
              exact this
            ext i
            have hi := congrFun (congrArg DFunLike.coe hs) i
            by_cases hib : i = b
            · subst hib; simp [shift] at hi; omega
            · simp [shift, hib] at hi; exact hi
          simp [hne_s]
        · intro h; exact absurd hm₀ h
      rw [hsingle] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀) hc
    have heq : fwdPoly p = algebraMap (MvPolynomial (Fin d) k) K q := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, fwdPoly, MvPolynomial.aeval_monomial, Algebra.algebraMap_eq_smul_one, q]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [map_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow,
        Algebra.smul_def, mul_one]
      congr 1
      have hprod : (∏ i : Fin d, (if i = a then coordGen k a * coordGen k b else coordGen k i) ^ m i) =
          ∏ i : Fin d, coordGen k i ^ shift m i := by
        have hL : (∏ i : Fin d, (if i = a then coordGen k a * coordGen k b else coordGen k i) ^ m i) =
            coordGen k b ^ m a * ∏ i : Fin d, coordGen k i ^ m i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, mul_pow]
          have herase : ∏ i ∈ Finset.univ.erase a,
              (if i = a then coordGen k a * coordGen k b else coordGen k i) ^ m i =
              ∏ i ∈ Finset.univ.erase a, coordGen k i ^ m i :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [herase]
          ring
        have hR : (∏ i : Fin d, coordGen k i ^ shift m i) =
            coordGen k b ^ m a * ∏ i : Fin d, coordGen k i ^ m i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
          have herase : ∏ i ∈ Finset.univ.erase b, coordGen k i ^ shift m i =
              ∏ i ∈ Finset.univ.erase b, coordGen k i ^ m i :=
            Finset.prod_congr rfl fun i hi => by simp [shift, (Finset.mem_erase.mp hi).1]
          rw [herase]
          simp only [shift, Finsupp.add_apply, Finsupp.single_eq_same, pow_add]
          ring
        rw [hL, hR]
      exact hprod
    rw [hp] at heq
    exact hq_ne (IsFractionRing.injective (MvPolynomial (Fin d) k) K (by rw [map_zero]; exact heq.symm))
  have hbwd_inj : Function.Injective bwdPoly := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    let N : ℕ := p.support.sup (fun m => m a)
    have hle : ∀ m ∈ p.support, m a ≤ N := fun m hm =>
      Finset.le_sup (f := fun m => m a) hm
    let shift : (Fin d →₀ ℕ) → (Fin d →₀ ℕ) :=
      fun m => m + Finsupp.single b (N - m a)
    let q : MvPolynomial (Fin d) k :=
      ∑ m ∈ p.support, MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)
    have hq_ne : q ≠ 0 := by
      obtain ⟨m₀, hm₀⟩ := MvPolynomial.support_nonempty.mpr hp0
      intro hq0
      have hc : MvPolynomial.coeff (shift m₀) q = 0 := by rw [hq0, MvPolynomial.coeff_zero]
      rw [MvPolynomial.coeff_sum] at hc
      have hsingle : ∑ m ∈ p.support, MvPolynomial.coeff (shift m₀)
          (MvPolynomial.monomial (shift m) (MvPolynomial.coeff m p)) =
          MvPolynomial.coeff m₀ p := by
        rw [Finset.sum_eq_single m₀]
        · simp [MvPolynomial.coeff_monomial]
        · intro m hm hne
          rw [MvPolynomial.coeff_monomial]
          have hne_s : shift m ≠ shift m₀ := by
            intro hs
            apply hne
            have ha : m a = m₀ a := by
              have := congrFun (congrArg DFunLike.coe hs) a
              simp [shift, hab] at this
              exact this
            ext i
            have hi := congrFun (congrArg DFunLike.coe hs) i
            by_cases hib : i = b
            · subst hib
              simp [shift] at hi
              have h1 := hle m hm
              have h2 := hle m₀ hm₀
              omega
            · simp [shift, hib] at hi; exact hi
          simp [hne_s]
        · intro h; exact absurd hm₀ h
      rw [hsingle] at hc
      exact (MvPolynomial.mem_support_iff.mp hm₀) hc
    have hmul_eq : coordGen k b ^ N * bwdPoly p = algebraMap (MvPolynomial (Fin d) k) K q := by
      conv_lhs => rw [p.as_sum]
      simp only [map_sum, Finset.mul_sum, bwdPoly, MvPolynomial.aeval_monomial,
        Algebra.algebraMap_eq_smul_one, q]
      refine Finset.sum_congr rfl fun m hm => ?_
      simp only [map_mul, MvPolynomial.monomial_eq,
        Finsupp.prod_fintype _ _ (fun _ => pow_zero _), map_prod, map_pow,
        Algebra.smul_def, mul_one]
      have hprod : coordGen k b ^ N *
          (∏ i : Fin d, (if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i) ^ m i) =
          ∏ i : Fin d, coordGen k i ^ shift m i := by
        have hL : coordGen k b ^ N *
            (∏ i : Fin d, (if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i) ^ m i) =
            coordGen k b ^ (N - m a) * ∏ i : Fin d, coordGen k i ^ m i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ a),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ a)]
          simp only [↓reduceIte, mul_pow]
          have herase : ∏ i ∈ Finset.univ.erase a,
              (if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i) ^ m i =
              ∏ i ∈ Finset.univ.erase a, coordGen k i ^ m i :=
            Finset.prod_congr rfl fun i hi => by simp [(Finset.mem_erase.mp hi).1]
          rw [herase]
          have hsub : coordGen k b ^ N * (coordGen k b)⁻¹ ^ m a = coordGen k b ^ (N - m a) := by
            rw [inv_pow, ← div_eq_mul_inv]
            exact (pow_sub₀ _ (coordGen_ne_zero (k := k) b) (hle m hm)).symm
          calc coordGen k b ^ N * (coordGen k a ^ m a * (coordGen k b)⁻¹ ^ m a *
                ∏ i ∈ Finset.univ.erase a, coordGen k i ^ m i)
              = (coordGen k b ^ N * (coordGen k b)⁻¹ ^ m a) *
                (coordGen k a ^ m a * ∏ i ∈ Finset.univ.erase a, coordGen k i ^ m i) := by ring
            _ = coordGen k b ^ (N - m a) *
                (coordGen k a ^ m a * ∏ i ∈ Finset.univ.erase a, coordGen k i ^ m i) := by rw [hsub]
        have hR : (∏ i : Fin d, coordGen k i ^ shift m i) =
            coordGen k b ^ (N - m a) * ∏ i : Fin d, coordGen k i ^ m i := by
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ b),
            ← Finset.mul_prod_erase _ _ (Finset.mem_univ b)]
          have herase : ∏ i ∈ Finset.univ.erase b, coordGen k i ^ shift m i =
              ∏ i ∈ Finset.univ.erase b, coordGen k i ^ m i :=
            Finset.prod_congr rfl fun i hi => by simp [shift, (Finset.mem_erase.mp hi).1]
          rw [herase]
          simp only [shift, Finsupp.add_apply, Finsupp.single_eq_same, pow_add]
          ring
        rw [hL, hR]
      calc coordGen k b ^ N * (algebraMap k K (MvPolynomial.coeff m p) *
            ∏ i : Fin d, (if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i) ^ m i)
          = algebraMap k K (MvPolynomial.coeff m p) * (coordGen k b ^ N *
            ∏ i : Fin d, (if i = a then coordGen k a * (coordGen k b)⁻¹ else coordGen k i) ^ m i) := by ring
        _ = algebraMap k K (MvPolynomial.coeff m p) * ∏ i : Fin d, coordGen k i ^ shift m i := by
            rw [hprod]
    rw [hp, mul_zero] at hmul_eq
    exact hq_ne (IsFractionRing.injective (MvPolynomial (Fin d) k) K (by rw [map_zero]; exact hmul_eq.symm))
  let f := liftToFrac fwdPoly hfwd_inj
  let g := liftToFrac bwdPoly hbwd_inj
  AlgEquiv.ofAlgHom f g
    (algHom_ext_coordGen fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, liftToFrac_coordGen, bwdPoly,
        MvPolynomial.aeval_X]
      by_cases hi : i = a
      · subst hi
        simp only [↓reduceIte, map_mul, map_inv₀, liftToFrac_coordGen, fwdPoly, MvPolynomial.aeval_X,
          hab.symm, mul_assoc]
        rw [mul_inv_cancel₀ (coordGen_ne_zero (k := k) b), mul_one]
      · simp [hi, liftToFrac_coordGen, fwdPoly])
    (algHom_ext_coordGen fun i => by
      simp only [AlgHom.comp_apply, AlgHom.id_apply, f, g, liftToFrac_coordGen, fwdPoly,
        MvPolynomial.aeval_X]
      by_cases hi : i = a
      · subst hi
        simp only [↓reduceIte, map_mul, liftToFrac_coordGen, bwdPoly, MvPolynomial.aeval_X,
          hab.symm, mul_assoc]
        rw [inv_mul_cancel₀ (coordGen_ne_zero (k := k) b), mul_one]
      · simp [hi, liftToFrac_coordGen, bwdPoly])

private theorem part2 (k : Type*) [Field k] (d : ℕ) (hd : 2 ≤ d) :
    (∃ φ : Multiplicative (Polynomial k) →* CremonaGroup k d,
      Function.Injective φ ∧
      (∀ p : ℕ, CharP k p → ∀ f : Multiplicative (Polynomial k), φ f ^ p = 1) ∧
      (CharZero k →
        ∀ f : Multiplicative (Polynomial k), f ≠ 1 → ∀ m : ℕ, m ≠ 0 → φ f ^ m ≠ 1)) ∧
    Infinite (CremonaGroup k d) ∧
    ∃ α β : CremonaGroup k d,
      (∀ m : ℕ, m ≠ 0 → α ^ m ≠ 1) ∧ α * β ≠ β * α := by
  let i0 : Fin d := ⟨0, by omega⟩
  let i1 : Fin d := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by intro h; have := congrArg Fin.val h; dsimp only [i0, i1] at this; omega
  let φ : Multiplicative (Polynomial k) →* CremonaGroup k d :=
    { toFun := fun f => liftPolyEquiv (deJonqPoly hd (Multiplicative.toAdd f))
      map_one' := by
        apply cremona_ext
        intro i
        rw [liftPolyEquiv_coordGen]
        by_cases hi : i = i0
        · subst hi; simp [deJonqPoly, i0, coordGen]
        · simp [deJonqPoly, i0, hi, coordGen]
      map_mul' := fun f g => by
        apply cremona_ext
        intro i
        change liftPolyEquiv (deJonqPoly hd (Multiplicative.toAdd f + Multiplicative.toAdd g))
            (coordGen k i) =
          liftPolyEquiv (deJonqPoly hd (Multiplicative.toAdd f))
            (liftPolyEquiv (deJonqPoly hd (Multiplicative.toAdd g)) (coordGen k i))
        rw [liftPolyEquiv_coordGen, liftPolyEquiv_coordGen]
        by_cases hi : i = i0
        · subst hi
          simp only [deJonqPoly, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, i0, ↓reduceIte,
            map_add]
          rw [liftPolyEquiv_coordGen]
          simp only [deJonqPoly, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, i0, ↓reduceIte,
            map_add, add_assoc]
          congr 1
          have hpoly : ∀ h : Polynomial k,
              liftPolyEquiv (deJonqPoly hd (Multiplicative.toAdd f))
                (algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
                  (Polynomial.aeval (MvPolynomial.X i1) h)) =
              algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
                (Polynomial.aeval (MvPolynomial.X i1) h) := by
            intro h
            have h1 : algebraMap (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
                (Polynomial.aeval (MvPolynomial.X i1) h) =
                Polynomial.aeval (coordGen k i1) h := by
              change (IsScalarTower.toAlgHom k (MvPolynomial (Fin d) k)
                (FractionRing (MvPolynomial (Fin d) k))) (Polynomial.aeval (MvPolynomial.X i1) h) =
                Polynomial.aeval (coordGen k i1) h
              rw [← Polynomial.aeval_algHom_apply]; rfl
            rw [h1, ← Polynomial.aeval_algHom_apply]
            congr 1
            rw [liftPolyEquiv_coordGen]
            simp [deJonqPoly, i0, i1, h01.symm, coordGen]
          congr 1
          exact (hpoly (Multiplicative.toAdd g)).symm
        · simp only [deJonqPoly, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, i0, hi, ↓reduceIte]
          rw [liftPolyEquiv_coordGen]
          simp [deJonqPoly, i0, hi] }
  have hφ_inj : Function.Injective φ := by
    intro f g hfg
    have h0 := congrArg (fun σ : CremonaGroup k d => σ (coordGen k i0)) hfg
    simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, liftPolyEquiv_coordGen, deJonqPoly,
      AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X, i0, ↓reduceIte] at h0
    have hpoly : MvPolynomial.X i0 + Polynomial.aeval (MvPolynomial.X i1) (Multiplicative.toAdd f) =
        MvPolynomial.X i0 + Polynomial.aeval (MvPolynomial.X i1) (Multiplicative.toAdd g) :=
      IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) h0
    have haeval : Polynomial.aeval (MvPolynomial.X i1) (Multiplicative.toAdd f) =
        Polynomial.aeval (MvPolynomial.X i1) (Multiplicative.toAdd g) :=
      add_left_cancel hpoly
    -- Evaluate at X_i1 ↦ X (in Polynomial k) to recover f = g
    let eval1 : MvPolynomial (Fin d) k →ₐ[k] Polynomial k :=
      MvPolynomial.aeval (fun i : Fin d => if i = i1 then Polynomial.X else 0)
    have hrec : ∀ p : Polynomial k, eval1 (Polynomial.aeval (MvPolynomial.X i1) p) = p := by
      intro p
      rw [← Polynomial.aeval_algHom_apply]
      simp [eval1]
    have hfg' : Multiplicative.toAdd f = Multiplicative.toAdd g := by
      rw [← hrec (Multiplicative.toAdd f), ← hrec (Multiplicative.toAdd g), haeval]
    exact Multiplicative.toAdd.injective hfg'
  refine ⟨⟨φ, hφ_inj, ?_, ?_⟩, ?_, ?_⟩
  · intro p hp f
    rw [← map_pow]
    have hfp : f ^ p = 1 := by
      apply Multiplicative.toAdd.injective
      rw [toAdd_pow, toAdd_one, nsmul_eq_mul]
      have hp0 : (p : Polynomial k) = 0 := by
        rw [← Polynomial.C_eq_natCast, CharP.cast_eq_zero k p, map_zero]
      rw [hp0, zero_mul]
    rw [hfp, map_one]
  · intro hcz f hf m hm hpow
    rw [← map_pow, ← map_one φ] at hpow
    have hfm : f ^ m = 1 := hφ_inj hpow
    have hadd : m • Multiplicative.toAdd f = 0 := by
      have := congrArg Multiplicative.toAdd hfm
      simpa using this
    rw [nsmul_eq_mul] at hadd
    have hm0 : (m : Polynomial k) ≠ 0 := by
      intro h0
      have h1 : (m : k) = 0 := by
        have := congrArg (Polynomial.eval 0) h0
        simpa using this
      exact hm (Nat.cast_eq_zero.mp h1)
    have hf0 : Multiplicative.toAdd f = 0 := (mul_eq_zero.mp hadd).resolve_left hm0
    exact hf (Multiplicative.toAdd.injective (by simpa using hf0))
  · exact Infinite.of_injective (fun p : Polynomial k => φ (Multiplicative.ofAdd p))
      (hφ_inj.comp Multiplicative.ofAdd.injective)
  · let α : CremonaGroup k d := shearAut i0 i1 h01
    let β : CremonaGroup k d := shearAut i1 i0 h01.symm
    have hα_coord0 : α (coordGen k i0) = coordGen k i0 * coordGen k i1 := by
      simp [α, shearAut, liftToFrac_coordGen]
    have hα_coord1 : α (coordGen k i1) = coordGen k i1 := by
      simp [α, shearAut, liftToFrac_coordGen, h01.symm]
    have hβ_coord0 : β (coordGen k i0) = coordGen k i0 := by
      simp [β, shearAut, liftToFrac_coordGen, h01]
    have hβ_coord1 : β (coordGen k i1) = coordGen k i1 * coordGen k i0 := by
      simp [β, shearAut, liftToFrac_coordGen]
    have hα_pow : ∀ m : ℕ, (α ^ m) (coordGen k i0) = coordGen k i0 * coordGen k i1 ^ m := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        rw [pow_succ', AlgEquiv.mul_apply, ih, map_mul, map_pow, hα_coord0, hα_coord1]
        ring
    refine ⟨α, β, ?_, ?_⟩
    · intro m hm h1
      have h0 : (α ^ m) (coordGen k i0) = coordGen k i0 := by rw [h1]; rfl
      rw [hα_pow m] at h0
      have hX1 : coordGen k i1 ^ m = 1 :=
        mul_left_cancel₀ (coordGen_ne_zero i0) (by rw [h0, mul_one])
      have hpoly : (MvPolynomial.X i1 : MvPolynomial (Fin d) k) ^ m = 1 :=
        IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
          (by simpa [coordGen] using hX1)
      have hdeg := congrArg MvPolynomial.totalDegree hpoly
      simp [MvPolynomial.totalDegree_X_pow] at hdeg
      exact hm hdeg
    · intro hcomm
      have h0 := congrArg (fun σ : CremonaGroup k d => σ (coordGen k i0)) hcomm
      simp only [AlgEquiv.mul_apply, hβ_coord0, hα_coord0, map_mul, hβ_coord1] at h0
      have hX0 : coordGen k i0 = 1 := by
        have h1 : coordGen k i0 * coordGen k i1 * 1 = coordGen k i0 * coordGen k i1 * coordGen k i0 := by
          calc coordGen k i0 * coordGen k i1 * 1 = coordGen k i0 * coordGen k i1 := mul_one _
            _ = coordGen k i0 * (coordGen k i1 * coordGen k i0) := h0
            _ = coordGen k i0 * coordGen k i1 * coordGen k i0 := by ring
        exact (mul_left_cancel₀ (mul_ne_zero (coordGen_ne_zero i0) (coordGen_ne_zero i1)) h1).symm
      have hpoly : (MvPolynomial.X i0 : MvPolynomial (Fin d) k) = 1 :=
        IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k))
          (by simpa [coordGen] using hX0)
      have hdeg := congrArg MvPolynomial.totalDegree hpoly
      simp at hdeg

-- Part 3: Cardinality separation.
private theorem part3 (k : Type*) [Field k] (d : ℕ) :
    (Countable k → Countable (CremonaGroup k d)) ∧
    (1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι) ∧
    (1 ≤ d → ¬ Countable k → ¬ Countable (CremonaGroup k d)) := by
  have hinj_k : 1 ≤ d → ∃ ι : k → CremonaGroup k d, Function.Injective ι := by
    intro hd
    let i0 : Fin d := ⟨0, by omega⟩
    let transPoly : k → (MvPolynomial (Fin d) k ≃ₐ[k] MvPolynomial (Fin d) k) := fun c =>
      let fwd : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
        MvPolynomial.aeval (fun i : Fin d => if i = i0 then MvPolynomial.X i0 + MvPolynomial.C c else MvPolynomial.X i)
      let bwd : MvPolynomial (Fin d) k →ₐ[k] MvPolynomial (Fin d) k :=
        MvPolynomial.aeval (fun i : Fin d => if i = i0 then MvPolynomial.X i0 - MvPolynomial.C c else MvPolynomial.X i)
      AlgEquiv.ofAlgHom fwd bwd
        (MvPolynomial.algHom_ext fun i => by by_cases hi : i = i0 <;> simp [fwd, bwd, hi])
        (MvPolynomial.algHom_ext fun i => by by_cases hi : i = i0 <;> simp [fwd, bwd, hi])
    refine ⟨fun c => liftPolyEquiv (transPoly c), fun c₁ c₂ h => ?_⟩
    have h0 := congrArg (fun σ : CremonaGroup k d => σ (coordGen k i0)) h
    simp only [liftPolyEquiv_coordGen, transPoly, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
      ↓reduceIte] at h0
    have hpoly : MvPolynomial.X i0 + MvPolynomial.C c₁ = MvPolynomial.X i0 + MvPolynomial.C c₂ :=
      IsFractionRing.injective (MvPolynomial (Fin d) k) (FractionRing (MvPolynomial (Fin d) k)) h0
    exact MvPolynomial.C_injective (Fin d) k (add_left_cancel hpoly)
  refine ⟨?_, hinj_k, ?_⟩
  · intro hk
    haveI : Countable k := hk
    haveI : Countable (MvPolynomial (Fin d) k) := by
      have hinj : Function.Injective (fun p : MvPolynomial (Fin d) k =>
          (⟨p.support, fun m => MvPolynomial.coeff m p, fun _ => MvPolynomial.mem_support_iff⟩ :
            (Fin d →₀ ℕ) →₀ k)) := by
        intro p q h
        ext m
        exact congrFun (congrArg DFunLike.coe h) m
      exact hinj.countable
    haveI : Countable (FractionRing (MvPolynomial (Fin d) k)) := by
      let surj : MvPolynomial (Fin d) k × nonZeroDivisors (MvPolynomial (Fin d) k) →
          FractionRing (MvPolynomial (Fin d) k) :=
        fun p => IsLocalization.mk' (FractionRing (MvPolynomial (Fin d) k)) p.1 p.2
      have hsurj : Function.Surjective surj := fun x => by
        obtain ⟨⟨a, b⟩, rfl⟩ := IsLocalization.mk'_surjective (nonZeroDivisors (MvPolynomial (Fin d) k)) x
        exact ⟨(a, b), rfl⟩
      exact hsurj.countable
    have h_emb : Function.Injective
        (fun σ : CremonaGroup k d => fun i : Fin d => σ (coordGen k i)) :=
      fun σ τ h => cremona_ext (congrFun h)
    exact h_emb.countable
  · intro hd hnc hc
    obtain ⟨ι, hι⟩ := hinj_k hd
    exact hnc hι.countable

theorem main_proof : type_of% @OMA.S_mo_279254.main :=
  ⟨part1, part2, part3⟩

end MO279254Proof

theorem OMA.solution : type_of% @OMA.S_mo_279254.main := MO279254Proof.main_proof

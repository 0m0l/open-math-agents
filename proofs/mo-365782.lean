import OMAStatements.S_mo_365782
import Mathlib.FieldTheory.KummerPolynomial
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Algebra.Polynomial.Derivation
import Mathlib.Algebra.CharP.Reduced

open Polynomial OMA.S_mo_365782
namespace KHelper
variable {p : ℕ} [hp : Fact p.Prime] {k : Type*} [Field k] [CharP k p]

open IntermediateField in
lemma detect (x : k) (hx : x ∉ (frobenius k p).fieldRange) :
    KaehlerDifferential.D ℤ k x ≠ 0 := by
  obtain ⟨F, hF, hxF, hmax⟩ := zorn_le_nonempty₀ {E : Subfield k | x ∉ E}
    (fun c hc hch E hE => by
      refine ⟨sSup c, ?_, fun _ => le_sSup⟩
      intro h
      obtain ⟨G, hG, hxG⟩ := (Subfield.mem_sSup_of_directedOn ⟨E, hE⟩ hch.directedOn).mp h
      exact hc hG hxG) _ hx
  change x ∉ F at hxF
  have powF (y : k) : y ^ p ∈ F := hF ⟨y, rfl⟩
  have hm (y : k) (hy : y ∉ F) :
      X ^ p - C (⟨y ^ p, powF y⟩ : F) = minpoly F y := by
    refine minpoly.eq_of_irreducible_of_monic
      (X_pow_sub_C_irreducible_of_prime hp.out ?_) ?_ (monic_X_pow_sub_C _ hp.out.ne_zero)
    · intro b hb
      have e : (b : k) ^ p = y ^ p := congrArg Subtype.val hb
      exact hy ((frobenius_inj k p e : (b : k) = y) ▸ b.property)
    · simp
      exact sub_self _
  have integ (y : k) : IsIntegral F y :=
    ⟨X ^ p - C (⟨y ^ p, powF y⟩ : F), monic_X_pow_sub_C _ hp.out.ne_zero, by simp; exact sub_self _⟩
  have rank (y : k) (hy : y ∉ F) : Module.finrank F F⟮y⟯ = p := by
    rw [adjoin.finrank (integ y), ← hm y hy, natDegree_X_pow_sub_C]
  have sur : Function.Surjective (aeval (R := F) x) := by
    intro y
    have mem : y ∈ F⟮x⟯ := by
      by_cases hy : y ∈ F
      · exact F⟮x⟯.algebraMap_mem ⟨y, hy⟩
      have hxy : x ∈ F⟮y⟯ := by
        by_contra hn
        have hle : F⟮y⟯.toSubfield ≤ F :=
          hmax (show F⟮y⟯.toSubfield ∈ {E : Subfield k | x ∉ E} from hn)
            (fun z hz => F⟮y⟯.algebraMap_mem ⟨z, hz⟩)
        exact hy (hle (mem_adjoin_simple_self F y))
      let := adjoin.finiteDimensional (integ y)
      have e : F⟮x⟯ = F⟮y⟯ := IntermediateField.eq_of_le_of_finrank_eq
        (adjoin_simple_le_iff.mpr hxy) ((rank x hxF).trans (rank y hy).symm)
      rw [e]
      exact mem_adjoin_simple_self F y
    change y ∈ F⟮x⟯.toSubalgebra at mem
    rw [adjoin_simple_toSubalgebra_of_isAlgebraic (integ x).isAlgebraic,
      Algebra.adjoin_singleton_eq_range_aeval] at mem
    exact mem
  have hd : ∀ f : F[X], aeval x f = 0 → aeval x (derivative' f) = 0 := by
    intro f hf
    obtain ⟨g, rfl⟩ := minpoly.dvd F x hf
    have dz : derivative (minpoly F x) = 0 := by
      rw [← hm x hxF]
      have z : (p : F) = 0 := by
        apply F.subtype.injective
        simp
      simp [derivative_X_pow, z]
    simp [derivative'_apply, dz, minpoly.aeval]
  let d := Derivation.liftOfSurjective (f := aeval (R := F) x) sur (d := derivative') hd
  have dx : d x = 1 := by
    have e := Derivation.liftOfSurjective_apply (f := aeval (R := F) x) sur
      (d := derivative') hd X
    simpa [d, derivative'_apply] using e
  intro h
  have e := (d.restrictScalars ℤ).liftKaehlerDifferential_comp_D x
  rw [h, map_zero] at e
  exact zero_ne_one (e.trans dx)

lemma rootpow (n : ℕ) (a : kˣ) :
    AdjoinRoot.root (kummerPoly k n a) ^ n =
      algebraMap k (AdjoinRoot (kummerPoly k n a)) (a : k) :=
  root_X_pow_sub_C_pow n (a : k)

lemma scale (n : ℕ) (a b c : kˣ) (h : c ^ n * b = a) :
    ∃ f : AdjoinRoot (kummerPoly k n a) →ₐ[k] AdjoinRoot (kummerPoly k n b),
      f (AdjoinRoot.root (kummerPoly k n a)) =
        (c : k) • AdjoinRoot.root (kummerPoly k n b) := by
  refine ⟨AdjoinRoot.liftAlgHom _ (Algebra.ofId k _) _ ?_, AdjoinRoot.liftAlgHom_root ..⟩
  change aeval ((c : k) • AdjoinRoot.root (kummerPoly k n b)) (kummerPoly k n a) = 0
  unfold kummerPoly
  rw [map_sub, map_pow, aeval_X, aeval_C, Algebra.smul_def, mul_pow,
    root_X_pow_sub_C_pow, ← AdjoinRoot.algebraMap_eq, ← map_pow, ← map_mul]
  have e : (c : k) ^ n * (b : k) = (a : k) := congrArg Units.val h
  rw [e, sub_self]

lemma torsor (n : ℕ) (hn : n ≠ 0) (a b : kˣ) :
    (∃ (e : AdjoinRoot (kummerPoly k n a) ≃ₐ[k] AdjoinRoot (kummerPoly k n b)) (c : kˣ),
      e (AdjoinRoot.root (kummerPoly k n a)) =
        (c : k) • AdjoinRoot.root (kummerPoly k n b)) ↔
    a * b⁻¹ ∈ (powPGroupHom k n).range := by
  constructor
  · rintro ⟨e, c, he⟩
    refine ⟨c, show c ^ n = a * b⁻¹ from eq_mul_inv_iff_mul_eq.mpr ?_⟩
    have H := congrArg (fun z => z ^ n) he
    change e _ ^ n = _ ^ n at H
    rw [← map_pow, rootpow, e.commutes, Algebra.smul_def, mul_pow, rootpow,
      ← map_pow, ← map_mul] at H
    have hd : (kummerPoly k n b).degree ≠ 0 := by
      rw [kummerPoly, degree_X_pow_sub_C (Nat.pos_of_ne_zero hn)]
      exact_mod_cast hn
    exact Units.ext (AdjoinRoot.of.injective_of_degree_ne_zero hd H.symm)
  · rintro ⟨c, hc⟩
    have h : c ^ n * b = a := eq_mul_inv_iff_mul_eq.mp hc
    obtain ⟨f, hf⟩ := scale n a b c h
    obtain ⟨g, hg⟩ := scale n b a c⁻¹ (by rw [inv_pow, ← h, inv_mul_cancel_left])
    refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_, c, hf⟩
    · apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, hg, map_smul, hf, Units.val_inv_eq_inv_val,
        inv_smul_smul₀ c.ne_zero, AlgHom.id_apply]
    · apply AdjoinRoot.algHom_ext
      simp only [AlgHom.comp_apply, hf, map_smul, hg, Units.val_inv_eq_inv_val,
        smul_inv_smul₀ c.ne_zero, AlgHom.id_apply]

lemma dual (k : Type*) [Field k] (n : ℕ) [CharP k n] :
    ∃ f : Multiplicative k →* (DualNumber k)ˣ,
      Function.Injective f ∧ ∀ c : Multiplicative k, f c ^ n = 1 := by
  let t : k → DualNumber k := fun c => ⟨1, c⟩
  have tm (c d : k) : t c * t d = t (c + d) := by
    apply TrivSqZeroExt.ext
    · exact one_mul (1 : k)
    · change (1 : k) • d + (1 : kᵐᵒᵖ) • c = c + d
      simp [add_comm]
  let g : k → (DualNumber k)ˣ := fun c =>
    ⟨t c, t (-c), by rw [tm, add_neg_cancel]; rfl, by rw [tm, neg_add_cancel]; rfl⟩
  let f : Multiplicative k →* (DualNumber k)ˣ :=
    { toFun := fun c => g c.toAdd
      map_one' := by
        apply Units.ext
        exact TrivSqZeroExt.ext rfl rfl
      map_mul' := by
        intro c d
        apply Units.ext
        exact (tm c.toAdd d.toAdd).symm }
  refine ⟨f, fun c d h => ?_, fun c => ?_⟩
  · exact Multiplicative.toAdd.injective
      (congrArg (fun u : (DualNumber k)ˣ => u.val.snd) h)
  · rw [← map_pow]
    have e : c ^ n = 1 := by
      apply Multiplicative.toAdd.injective
      simp [nsmul_eq_mul]
    rw [e, map_one]

lemma range_iff (n : ℕ) (hn : n ≠ 0) (a : kˣ) :
    a ∈ (powPGroupHom k n).range ↔ ∃ b : k, b ^ n = (a : k) := by
  constructor
  · rintro ⟨b, hb⟩
    exact ⟨b, congrArg Units.val hb⟩
  · rintro ⟨b, hb⟩
    have h : b ≠ 0 := by
      intro e
      rw [e, zero_pow hn] at hb
      exact a.ne_zero hb.symm
    exact ⟨Units.mk0 b h, Units.ext hb⟩

lemma logmul (u v : kˣ) : dlog k (u * v) = dlog k u + dlog k v := by
  simp only [dlog, Units.val_mul, Derivation.leibniz, smul_add, smul_smul]
  simp [mul_inv_rev, mul_comm, u.ne_zero, v.ne_zero, add_comm]

omit hp in
lemma logpow (u : kˣ) : dlog k (u ^ p) = 0 := by
  rw [dlog, Units.val_pow_eq_pow_val, Derivation.leibniz_pow,
    ← Nat.cast_smul_eq_nsmul k, CharP.cast_eq_zero k p, zero_smul, smul_zero]

end KHelper

open KHelper

theorem OMA.solution : type_of% @OMA.S_mo_365782.main := by
  intro p hp k _ _
  have hn := hp.out.ne_zero
  refine ⟨?_, ?_, dual k p, ?_, ?_, torsor p hn, ?_, ?_,
    ⟨?_, logmul, logpow, ?_⟩, ?_⟩
  · intro R _ _ _ u hu
    apply Units.ext
    apply frobenius_inj R p
    rw [Units.val_one, map_one]
    exact congrArg Units.val hu
  · intro u v h
    exact Units.ext (frobenius_inj k p (congrArg Units.val h))
  · intro a
    refine ⟨?_, rootpow p a⟩
    have h : kummerPoly k p a ≠ 0 := (monic_X_pow_sub_C _ hn).ne_zero
    rw [(AdjoinRoot.powerBasis h).finrank, AdjoinRoot.powerBasis_dim,
      kummerPoly, natDegree_X_pow_sub_C]
  · intro a
    rw [kummerPoly, X_pow_sub_C_irreducible_iff_of_prime hp.out,
      range_iff p hn, not_exists]
  · intro q
    induction q using QuotientGroup.induction_on with
    | _ u =>
      rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
  · constructor
    · intro h x
      by_cases hx : x = 0
      · exact ⟨0, by rw [map_zero, hx]⟩
      exact (range_iff p hn (Units.mk0 x hx)).mp (by rw [h]; trivial)
    · intro h
      exact top_unique fun a _ => (range_iff p hn a).mpr (h a)
  · simp [dlog]
  · intro u
    constructor
    · intro h
      apply (range_iff p hn u).mpr
      by_contra hn'
      exact detect (p := p) (u : k) hn' ((smul_eq_zero.mp h).resolve_left
        (inv_ne_zero u.ne_zero))
    · rintro ⟨w, rfl⟩
      exact logpow w
  · intro u v
    refine ⟨ExteriorAlgebra.ι_sq_zero _, eq_neg_of_add_eq_zero_left
      (ExteriorAlgebra.ι_add_mul_swap _ _), by rw [logpow, map_zero], ?_⟩
    intro huv
    have hv : (v : k) = 1 - (u : k) := eq_sub_of_add_eq' huv
    simp only [dlog, hv, map_sub, Derivation.map_one_eq_zero, zero_sub, map_smul,
      map_neg, smul_mul_assoc, mul_smul_comm, mul_neg, ExteriorAlgebra.ι_sq_zero,
      neg_zero, smul_zero]

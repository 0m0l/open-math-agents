import OMAStatements.S_mo_384696
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Flat.TorsionFree
import Mathlib.RingTheory.Smooth.Flat
import Mathlib.RingTheory.Trace.Basic
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Disproof of mo-384696 (Isocrystals on simply connected varieties)

We refute the statement using `p = 2`, `k = AlgebraicClosure (ZMod 2)`, and the projective line
`X = P^1_k = projSpace k 1`:

1. `P^1_k` is projective, smooth, and integral over `k`, and is etale simply connected: every
   nonempty connected finite etale cover yields finite etale free `k[X]`-algebras over the two
   standard charts with unit trace discriminants, hence unit transition determinant, and a
   Smith-normal-form dimension count plus constant characteristic polynomials and connected
   idempotent descent force rank `1`.
2. Every crystalline thickening `U -> T` is a universal homeomorphism on underlying spaces, so
   the image of `U cap U_0` is a functorial Zariski-locally principal open `W_S` of `T`, and the
   pushforward `E(S) = j_{W_S,*} O_{W_S}` is quasi-coherent with Beck-Chevalley isomorphism
   transition maps, defining a quasi-coherent crystal `E` on `(P^1_k / W(k))_crys`.
3. `E` is not isomorphic in `QCrys(P^1_k / W(k))_Q` to any constant crystal pulled back from a
   `W(k)`-module `M`: given inverse morphisms up to `N > 0`, evaluating on the canonical
   divided-power thickening `U_1 -> Spec (W(k) / (2^(v_2(N) + 1)))[X]` produces a
   polynomial-linear map from the localization away from `X` to `(W_n[X]) tensor_{W(k)} M`,
   which vanishes at `1` by unbounded `X`-divisibility, forcing `N = 0` in `W_n`, contradiction.
-/

noncomputable section

open AlgebraicGeometry CategoryTheory Matrix Polynomial OMA.S_mo_384696
open scoped BigOperators

section LinearAlgebra

private lemma mem_bot_of_aeval_eq_zero {k : Type} [Field k] [IsAlgClosed k] {A : Type} [CommRing A]
    [Algebra k A] [IsReduced A] (hidem : ∀ e : A, e * e = e → e = 0 ∨ e = 1) {z : A}
    (p : k[X]) (hp0 : p ≠ 0) (hpz : Polynomial.aeval z p = 0) :
    ∃ c : k, z = algebraMap k A c := by
  induction hdeg : p.natDegree using Nat.strong_induction_on generalizing p with
  | h n ih =>
    by_cases hn : n = 0
    · rw [Polynomial.eq_C_of_natDegree_eq_zero (hdeg.trans hn)] at hp0 hpz
      rw [aeval_C] at hpz
      have hc : p.coeff 0 ≠ 0 := fun h => hp0 (by rw [h, map_zero])
      have h1 : (1 : A) = 0 := by
        have := congr_arg (algebraMap k A (p.coeff 0)⁻¹ * ·) hpz
        rwa [mul_zero, ← map_mul, inv_mul_cancel₀ hc, map_one] at this
      exact ⟨0, by rw [← mul_one z, ← mul_one (algebraMap k A 0), h1, mul_zero, mul_zero]⟩
    · have hp_deg_ne : p.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hp0, hdeg]
        exact fun h => hn (WithBot.coe_injective h)
      obtain ⟨c, hc⟩ := IsAlgClosed.exists_root p hp_deg_ne
      let m := p.rootMultiplicity c
      have hm_pos : 0 < m := (rootMultiplicity_pos hp0).mpr hc
      obtain ⟨q, hq_eq, hq_ndvd⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp0 c
      have hq0 : q ≠ 0 := fun h => hp0 (by rw [hq_eq, h, mul_zero])
      have hmul_zero : (z - algebraMap k A c) ^ m * aeval z q = 0 := by
        have h := hpz
        rw [hq_eq, map_mul, map_pow, map_sub, aeval_X, aeval_C] at h
        exact h
      by_cases hqdeg : q.natDegree = 0
      · rw [Polynomial.eq_C_of_natDegree_eq_zero hqdeg] at hmul_zero hq0
        rw [aeval_C] at hmul_zero
        have hqc : q.coeff 0 ≠ 0 := fun h => hq0 (by rw [h, map_zero])
        have hpow : (z - algebraMap k A c) ^ m = 0 := by
          have h2 := congr_arg (· * algebraMap k A (q.coeff 0)⁻¹) hmul_zero
          rwa [zero_mul, mul_assoc, ← map_mul, mul_inv_cancel₀ hqc, map_one, mul_one] at h2
        exact ⟨c, sub_eq_zero.mp (IsNilpotent.eq_zero ⟨m, hpow⟩)⟩
      · have hcop : IsCoprime ((X - C c) ^ m) q :=
          ((Polynomial.irreducible_X_sub_C c).coprime_iff_not_dvd.mpr hq_ndvd).pow_left
        obtain ⟨u, v, huv⟩ := hcop
        set a : A := (z - algebraMap k A c) ^ m
        set b : A := aeval z q
        have huavb : aeval z u * a + aeval z v * b = 1 := by
          have h := congr_arg (aeval z) huv
          rwa [map_add, map_mul, map_mul, map_one, map_pow, map_sub, aeval_X, aeval_C] at h
        have he_idem : (aeval z u * a) * (aeval z u * a) = aeval z u * a := by
          have h1 : (aeval z u * a) * (1 - aeval z u * a) = 0 := by
            have h1e : 1 - aeval z u * a = aeval z v * b := (eq_sub_of_add_eq' huavb).symm
            rw [h1e]
            calc (aeval z u * a) * (aeval z v * b)
                = (aeval z u * aeval z v) * (a * b) := by ring
              _ = 0 := by rw [hmul_zero, mul_zero]
          exact eq_of_sub_eq_zero (by rw [← neg_eq_zero]; convert h1 using 1; ring)
        have hdeg_sum : n = m + q.natDegree := by
          rw [← hdeg, hq_eq, natDegree_mul (pow_ne_zero _ (X_sub_C_ne_zero c)) hq0,
            natDegree_pow, natDegree_X_sub_C, mul_one]
        rcases hidem (aeval z u * a) he_idem with he0 | he1
        · have ha0 : a = 0 := by
            have hvb : aeval z v * b = 1 := by linear_combination huavb - he0
            calc a = a * 1 := (mul_one a).symm
              _ = a * (aeval z v * b) := by rw [hvb]
              _ = aeval z v * (a * b) := by ring
              _ = 0 := by rw [hmul_zero, mul_zero]
          exact ⟨c, sub_eq_zero.mp (IsNilpotent.eq_zero ⟨m, ha0⟩)⟩
        · have hb0 : b = 0 := by
            have hvb : aeval z v * b = 0 := by linear_combination huavb - he1
            calc b = 1 * b := (one_mul b).symm
              _ = (aeval z u * a + aeval z v * b) * b := by rw [huavb]
              _ = aeval z u * (a * b) + (aeval z v * b) * b := by ring
              _ = 0 := by rw [hmul_zero, hvb, mul_zero, zero_mul, add_zero]
          exact ih q.natDegree (by omega) q hq0 hb0 rfl

private lemma finrank_quotient_mulVecLin {k : Type} [Field k] {d : ℕ}
    (P : Matrix (Fin d) (Fin d) k[X]) (hdet : P.det ≠ 0) :
    Module.finrank k ((Fin d → k[X]) ⧸ LinearMap.range P.mulVecLin) = P.det.natDegree := by
  let b : Module.Basis (Fin d) k[X] (Fin d → k[X]) := Pi.basisFun k[X] (Fin d)
  let N : Submodule k[X] (Fin d → k[X]) := LinearMap.range P.mulVecLin
  have hinj : Function.Injective P.mulVecLin := by
    intro u v huv
    have h0 : P.mulVec (u - v) = 0 := by
      simpa [Matrix.mulVecLin_apply, Matrix.mulVec_sub, sub_eq_zero] using huv
    have h1 := congr_arg P.adjugate.mulVec h0
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    funext i
    exact sub_eq_zero.mp ((mul_eq_zero.mp (congr_fun h1 i)).resolve_left hdet)
  let eN : (Fin d → k[X]) ≃ₗ[k[X]] N := LinearEquiv.ofInjective P.mulVecLin hinj
  have hrank : Module.finrank k[X] N = Module.finrank k[X] (Fin d → k[X]) :=
    eN.symm.finrank_eq
  let bTop := Submodule.smithNormalFormTopBasis b hrank
  let bBot := Submodule.smithNormalFormBotBasis b hrank
  let a := Submodule.smithNormalFormCoeffs b hrank
  have hdef : ∀ i, (bBot i : Fin d → k[X]) = a i • bTop i :=
    Submodule.smithNormalFormBotBasis_def b hrank
  have ha0 : ∀ i, a i ≠ 0 := Submodule.smithNormalFormCoeffs_ne_zero b hrank
  let bBot' : Module.Basis (Fin d) k[X] N := b.map eN
  have hmat_diag : LinearMap.toMatrix bBot bTop N.subtype = Matrix.diagonal a := by
    ext i j : 2
    rw [LinearMap.toMatrix_apply, Submodule.coe_subtype, hdef j, map_smul,
      Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Matrix.diagonal_apply]
    by_cases h : j = i
    · subst h; simp
    · rw [Finsupp.single_eq_of_ne (Ne.symm h), if_neg (Ne.symm h)]
  have hP_eq : P = LinearMap.toMatrix b b (N.subtype.comp eN.toLinearMap) := by
    ext i j : 1
    change P i j = (P.mulVec (Pi.single j 1)) i
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  have hmul :
      LinearMap.toMatrix bBot' bTop N.subtype =
        (LinearMap.toMatrix b bTop LinearMap.id) * P := by
    rw [hP_eq, ← LinearMap.toMatrix_comp, LinearMap.id_comp]
    ext i j : 2
    simp [bBot', LinearMap.toMatrix_apply]
  have hmul2 :
      LinearMap.toMatrix bBot' bTop N.subtype =
        (LinearMap.toMatrix bBot bTop N.subtype) *
          (LinearMap.toMatrix bBot' bBot LinearMap.id) := by
    rw [← LinearMap.toMatrix_comp, LinearMap.comp_id]
  have hdet_prod : Associated (∏ i, a i) P.det := by
    have h2 : IsUnit (bBot.toMatrix bBot').det :=
      isUnit_iff_exists_inv.mpr ⟨(bBot'.toMatrix bBot).det, by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩
    have h1' : IsUnit (bTop.toMatrix b).det :=
      isUnit_iff_exists_inv.mpr ⟨(b.toMatrix bTop).det, by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩
    have heq : (∏ i, a i) * (bBot.toMatrix bBot').det =
        (bTop.toMatrix b).det * P.det := by
      have := congr_arg Matrix.det (hmul2.symm.trans hmul)
      rwa [hmat_diag, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
        LinearMap.toMatrix_id_eq_basis_toMatrix bBot' bBot,
        LinearMap.toMatrix_id_eq_basis_toMatrix b bTop] at this
    exact ⟨h2.unit * h1'.unit⁻¹, by
      simp only [Units.val_mul]
      calc (∏ i, a i) * (↑h2.unit * ↑h1'.unit⁻¹)
          = ((∏ i, a i) * (bBot.toMatrix bBot').det) * ↑h1'.unit⁻¹ := by
              rw [IsUnit.unit_spec, mul_assoc]
        _ = ((bTop.toMatrix b).det * P.det) * ↑h1'.unit⁻¹ := by rw [heq]
        _ = P.det * (↑h1'.unit * ↑h1'.unit⁻¹) := by rw [IsUnit.unit_spec]; ring
        _ = P.det := by simp⟩
  have hdeg_eq : (∑ i : Fin d, (a i).natDegree) = P.det.natDegree := by
    rw [← Polynomial.natDegree_prod _ _ (fun i _ => ha0 i)]
    obtain ⟨u, hu⟩ := hdet_prod
    rw [← hu, Polynomial.natDegree_mul (Finset.prod_ne_zero_iff.mpr fun i _ => ha0 i) u.ne_zero,
      Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_eq_zero_of_isUnit u.isUnit)]; rfl
  let φ : (Fin d → k[X]) →ₗ[k[X]] (∀ i : Fin d, k[X] ⧸ Ideal.span {a i}) :=
    { toFun := fun v i => Ideal.Quotient.mk (Ideal.span {a i}) (bTop.repr v i)
      map_add' := fun u v => by ext i; simp [map_add]
      map_smul' := fun r v => by ext i; simp [map_smul]; rfl }
  have hker : LinearMap.ker φ = N := by
    ext v
    simp only [LinearMap.mem_ker, φ, LinearMap.coe_mk, AddHom.coe_mk, funext_iff,
      Pi.zero_apply, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    constructor
    · intro hv
      choose c hc using hv
      have hv_eq : v = ∑ i : Fin d, c i • (bBot i : Fin d → k[X]) := by
        conv_lhs => rw [← bTop.sum_repr v]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hdef i, hc i, mul_comm, mul_smul]
      rw [hv_eq]
      exact Submodule.sum_mem N fun i _ => Submodule.smul_mem N _ (bBot i).2
    · intro hv
      let w : N := ⟨v, hv⟩
      change ∀ i, a i ∣ bTop.repr (w : Fin d → k[X]) i
      intro i
      rw [← bBot.sum_repr w]
      simp only [AddSubmonoidClass.coe_finsetSum, SetLike.val_smul, hdef, map_sum, map_smul,
        Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, Module.Basis.repr_self]
      refine Finset.dvd_sum fun j _ => ?_
      by_cases hij : j = i
      · subst hij; simp
      · rw [Finsupp.single_eq_of_ne' hij, mul_zero, mul_zero]; exact dvd_zero (a i)
  have hsurj : Function.Surjective φ := by
    intro y
    choose r hr using fun i => Ideal.Quotient.mk_surjective (y i)
    refine ⟨∑ j : Fin d, r j • bTop j, funext fun i => ?_⟩
    change Ideal.Quotient.mk _ ((bTop.repr (∑ j : Fin d, r j • bTop j)) i) = y i
    rw [map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
    · simp [Module.Basis.repr_self, hr i]
    · intro j _ hji; simp [Module.Basis.repr_self, Finsupp.single_eq_of_ne' hji]
    · intro h; exact absurd (Finset.mem_univ i) h
  let eQk : ((Fin d → k[X]) ⧸ N) ≃ₗ[k] (∀ i : Fin d, k[X] ⧸ Ideal.span {a i}) :=
    (Submodule.quotEquivOfEq N (LinearMap.ker φ) hker.symm ≪≫ₗ
      φ.quotKerEquivOfSurjective hsurj).restrictScalars k
  have : ∀ i : Fin d, Module.Finite k (k[X] ⧸ Ideal.span {a i}) := fun i =>
    (AdjoinRoot.powerBasis (ha0 i)).finite
  rw [eQk.finrank_eq, Module.finrank_pi_fintype]
  exact (Finset.sum_congr rfl fun i _ => (AdjoinRoot.powerBasis (ha0 i)).finrank).trans hdeg_eq

private lemma traceMatrix_change_basis {R B : Type} [CommRing R] [CommRing B] [Algebra R B] {d : ℕ}
    (e₁ e₂ : Module.Basis (Fin d) R B) :
    Algebra.traceMatrix R e₂ =
      (e₁.toMatrix e₂).transpose * Algebra.traceMatrix R e₁ * e₁.toMatrix e₂ := by
  ext i j
  simp only [Algebra.traceMatrix_apply, Algebra.traceForm_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Module.Basis.toMatrix_apply]
  conv_lhs => rw [← e₁.sum_repr (e₂ i), ← e₁.sum_repr (e₂ j)]
  simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul,
    smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring

private lemma isUnit_det_traceMatrix_of_etale {k : Type} [Field k] [IsAlgClosed k] {d : ℕ}
    {B : Type} [CommRing B] [Algebra k[X] B] [Algebra.Etale k[X] B]
    (e : Module.Basis (Fin d) k[X] B) :
    IsUnit (Algebra.traceMatrix k[X] e).det := by
  classical
  set δ : k[X] := (Algebra.traceMatrix k[X] e).det
  by_contra hnu
  obtain ⟨c, hc⟩ : ∃ c : k, Polynomial.eval c δ = 0 := by
    by_cases h0 : δ = 0
    · exact ⟨0, by simp [h0]⟩
    · have hne : δ.degree ≠ 0 := by
        intro hdeg
        rw [Polynomial.eq_C_of_natDegree_eq_zero (Polynomial.natDegree_eq_of_degree_eq_some hdeg)]
          at h0 hnu
        exact hnu (Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun h => h0 (by simp [h])))
      exact IsAlgClosed.exists_root δ hne
  let algEv : Algebra k[X] k := (Polynomial.evalRingHom c).toAlgebra
  let _ := algEv
  have halg : ∀ p : k[X], algebraMap k[X] k p = p.eval c := fun _ => rfl
  let Bc := TensorProduct k[X] k B
  have : Algebra.Etale k Bc := inferInstance
  let ec : Module.Basis (Fin d) k Bc := e.baseChange k
  have : Module.Finite k Bc := Module.Finite.of_basis ec
  have hdet_bc : (Algebra.traceMatrix k ec).det = Polynomial.eval c δ := by
    rw [← halg, RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace ec,
      Algebra.trace_eq_matrix_trace e, Matrix.trace, Matrix.diag,
      Algebra.leftMulMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : ec i * ec j * ec r =
        ∑ s : Fin d, (algebraMap k[X] k (e.repr (e i * e j * e r) s)) • ec s := by
      have hbc : ∀ t, ec t = (1 : k) ⊗ₜ[k[X]] e t := fun t => Module.Basis.baseChange_apply k e t
      rw [hbc i, hbc j, hbc r, Algebra.TensorProduct.tmul_mul_tmul,
        Algebra.TensorProduct.tmul_mul_tmul, mul_one, mul_one]
      conv_lhs => rw [← e.sum_repr (e i * e j * e r), TensorProduct.tmul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [hbc s, TensorProduct.tmul_smul, algebraMap_smul]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (ec.repr (ec i * ec j * ec r)) r = algebraMap k[X] k ((e.repr (e i * e j * e r)) r)
    rw [hmul, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro s _ hsr
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hsr,
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  let eqv := Algebra.FormallyEtale.equivPiOfIsSepClosed (K := k) (A := Bc)
  have hfinPi : Module.Finite k (PrimeSpectrum Bc → k) := Module.Finite.equiv eqv.toLinearEquiv
  have : Finite (PrimeSpectrum Bc) := by
    obtain ⟨S, hS⟩ := hfinPi.fg_top
    by_contra hinf
    have : Infinite (PrimeSpectrum Bc) := not_finite_iff_infinite.mp hinf
    let emb : Fin (S.card + 1) ↪ PrimeSpectrum Bc :=
      Fin.valEmbedding.trans (Infinite.natEmbedding (PrimeSpectrum Bc))
    let projS : (PrimeSpectrum Bc → k) →ₗ[k] (Fin (S.card + 1) → k) :=
      { toFun := fun f i => f (emb i)
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hsurjS : Function.Surjective projS := fun g =>
      ⟨fun q => if h : ∃ i, emb i = q then g h.choose else 0,
        funext fun i => by
          have hex : ∃ j, emb j = emb i := ⟨i, rfl⟩
          simp only [projS, LinearMap.coe_mk, AddHom.coe_mk, dif_pos hex,
            emb.injective hex.choose_spec]⟩
    have hle1 : S.card + 1 ≤ Module.finrank k (Fin (S.card + 1) → k) := by
      rw [Module.finrank_pi]; simp
    have hle2 : Module.finrank k (Fin (S.card + 1) → k) ≤
        Module.finrank k (PrimeSpectrum Bc → k) :=
      LinearMap.finrank_le_finrank_of_surjective hsurjS
    have hle3 : Module.finrank k (PrimeSpectrum Bc → k) ≤ S.card := by
      rw [← finrank_top k (PrimeSpectrum Bc → k), ← hS]
      exact (finrank_span_le_card (S : Set (PrimeSpectrum Bc → k))).trans (by simp)
    omega
  obtain ⟨_ft⟩ := nonempty_fintype (PrimeSpectrum Bc)
  let eStd : Module.Basis (PrimeSpectrum Bc) k Bc :=
    (Pi.basisFun k (PrimeSpectrum Bc)).map eqv.symm.toLinearEquiv
  have hcard : Fintype.card (PrimeSpectrum Bc) = d := by
    have h1 := Module.finrank_eq_card_basis eStd
    have h2 := Module.finrank_eq_card_basis ec
    simpa using h1.symm.trans h2
  let idxEq : PrimeSpectrum Bc ≃ Fin d :=
    (Fintype.equivFin (PrimeSpectrum Bc)).trans (finCongr hcard)
  let eStd' : Module.Basis (Fin d) k Bc := eStd.reindex idxEq
  have hmul_std : ∀ i j r : Fin d,
      eStd' i * eStd' j * eStd' r = if i = j ∧ j = r then eStd' r else 0 := by
    intro i j r
    apply eqv.injective
    ext s
    have heqv : ∀ t : Fin d, eqv (eStd' t) = Pi.single (idxEq.symm t) 1 :=
      fun t => by simp [eStd', eStd]
    have hsingle : ∀ t : Fin d,
        (Pi.single (idxEq.symm t) (1 : k) : PrimeSpectrum Bc → k) s =
          if s = idxEq.symm t then 1 else 0 :=
      fun t => Pi.single_apply (idxEq.symm t) (1 : k) s
    by_cases hijr : i = j ∧ j = r
    · rcases hijr with ⟨rfl, rfl⟩
      rw [if_pos ⟨rfl, rfl⟩, map_mul, map_mul, heqv, Pi.mul_apply, Pi.mul_apply, hsingle]
      by_cases hsi : s = idxEq.symm i <;> simp [hsi]
    · rw [if_neg hijr, map_mul, map_mul, map_zero, heqv, heqv, heqv,
        Pi.mul_apply, Pi.mul_apply, Pi.zero_apply, hsingle, hsingle, hsingle]
      by_cases hsi : s = idxEq.symm i
      · rw [if_pos hsi, one_mul]
        by_cases hsj : s = idxEq.symm j
        · rw [if_pos hsj, one_mul, if_neg fun hsr => hijr
            ⟨idxEq.symm.injective (hsi.symm.trans hsj),
              idxEq.symm.injective (hsj.symm.trans hsr)⟩]
        · rw [if_neg hsj, zero_mul]
      · rw [if_neg hsi, zero_mul, zero_mul]
  have hstd'_unit : IsUnit (Algebra.traceMatrix k eStd').det := by
    have hmat : Algebra.traceMatrix k eStd' = 1 := by
      ext i j
      rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply,
        Algebra.trace_eq_matrix_trace eStd', Matrix.one_apply, Matrix.trace]
      have hdiag : ∀ r : Fin d,
          (Algebra.leftMulMatrix eStd' (eStd' i * eStd' j)).diag r =
            if i = j ∧ j = r then 1 else 0 := fun r => by
        rw [Matrix.diag_apply, Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
        change (eStd'.repr (eStd' i * eStd' j * eStd' r)) r = _
        rw [hmul_std i j r]
        by_cases h : i = j ∧ j = r
        · rw [if_pos h, if_pos h, Module.Basis.repr_self, Finsupp.single_eq_same]
        · rw [if_neg h, if_neg h, map_zero, Finsupp.zero_apply]
      generalize (Algebra.leftMulMatrix eStd' (eStd' i * eStd' j)).diag = f at hdiag ⊢
      by_cases hij : i = j
      · subst hij
        rw [if_pos rfl, Finset.sum_eq_single i]
        · exact (hdiag i).trans (if_pos ⟨rfl, rfl⟩)
        · intro r _ hri; exact (hdiag r).trans (if_neg fun h => hri h.2.symm)
        · intro h; exact absurd (Finset.mem_univ i) h
      · rw [if_neg hij]
        exact Finset.sum_eq_zero fun r _ => (hdiag r).trans (if_neg fun h => hij h.1)
    rw [hmat, Matrix.det_one]
    exact isUnit_one
  have hec_unit : IsUnit (Algebra.traceMatrix k ec).det := by
    rw [traceMatrix_change_basis eStd' ec, Matrix.det_mul, Matrix.det_mul,
      Matrix.det_transpose]
    have hu : IsUnit (eStd'.toMatrix ec).det :=
      isUnit_iff_exists_inv.mpr ⟨(ec.toMatrix eStd').det, by
        rw [← Matrix.det_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.det_one]⟩
    exact (hu.mul hstd'_unit).mul hu
  rw [hdet_bc, hc] at hec_unit
  exact not_isUnit_zero hec_unit

private lemma mem_field_units_of_sq_mem {k : Type} [Field k] {u : Localization.Away (X : k[X])}
    {c : k} (hc : c ≠ 0) (hu : u ^ 2 = algebraMap k[X] _ (C c)) :
    ∃ a : k, a ≠ 0 ∧ u = algebraMap k[X] _ (C a) := by
  obtain ⟨f, s, rfl⟩ :=
    IsLocalization.exists_mk'_eq (Submonoid.powers (X : k[X])) u
  obtain ⟨n, hsn⟩ := s.2
  have h2 : f ^ 2 = C c * X ^ (2 * n) := by
    have h1 := congr_arg (· * algebraMap k[X] (Localization.Away (X : k[X])) ((s : k[X]) ^ 2)) hu
    have hlhs : IsLocalization.mk' (Localization.Away (X : k[X])) f s ^ 2 *
        algebraMap k[X] _ ((s : k[X]) ^ 2) = algebraMap k[X] _ (f ^ 2) := by
      rw [map_pow, ← mul_pow, IsLocalization.mk'_spec, map_pow]
    rw [hlhs, ← map_mul, ← hsn, ← pow_mul, mul_comm n 2] at h1
    exact IsLocalization.injective (Localization.Away (X : k[X]))
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero)) h1
  have hf0 : f ≠ 0 := fun h => by
    rw [h, zero_pow two_ne_zero] at h2
    exact mul_ne_zero (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero) h2.symm
  have hdvd : X ^ n ∣ f := by
    classical
    by_contra hnd
    have hlt : ∃ i < n, f.coeff i ≠ 0 := by
      by_contra hall
      refine hnd ⟨∑ j ∈ Finset.range (f.natDegree + 1 - n), C (f.coeff (n + j)) * X ^ j, ?_⟩
      ext m
      rw [coeff_X_pow_mul', finsetSum_coeff]
      by_cases hmn : n ≤ m
      · rw [if_pos hmn]
        by_cases hmd : m - n < f.natDegree + 1 - n
        · rw [Finset.sum_eq_single (m - n)]
          · simp [Nat.add_sub_of_le hmn]
          · intro j _ hj; simp [coeff_C_mul, coeff_X_pow, Ne.symm hj]
          · intro h; exact absurd (Finset.mem_range.mpr hmd) h
        · rw [Finset.sum_eq_zero fun j hj => by
            have hne : m - n ≠ j := fun e => hmd (e ▸ Finset.mem_range.mp hj)
            simp [coeff_C_mul, coeff_X_pow, hne]]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      · rw [if_neg hmn]
        exact Classical.not_not.mp fun hne => hall ⟨m, Nat.lt_of_not_le hmn, hne⟩
    have hm := Nat.find_spec hlt
    set i := Nat.find hlt
    have hmin : ∀ j < i, f.coeff j = 0 := fun j hj =>
      Classical.not_not.mp fun hne => Nat.find_min hlt hj ⟨lt_trans hj hm.1, hne⟩
    have hc2i := congr_arg (fun P : k[X] => P.coeff (2 * i)) h2
    rw [coeff_C_mul, coeff_X_pow, if_neg (by have := hm.1; omega), mul_zero, sq,
      Polynomial.coeff_mul, Finset.sum_eq_single (i, i)] at hc2i
    · exact mul_ne_zero hm.2 hm.2 hc2i
    · rintro ⟨a, b⟩ hab hne
      rw [Finset.mem_antidiagonal] at hab
      by_cases hai : a < i
      · rw [hmin a hai, zero_mul]
      · have hbi : b < i := by
          have : a ≠ i ∨ b ≠ i := not_and_or.mp fun h => hne (Prod.ext h.1 h.2)
          omega
        rw [hmin b hbi, mul_zero]
    · intro h; exact absurd (Finset.mem_antidiagonal.mpr (two_mul i).symm) h
  obtain ⟨q, rfl⟩ := hdvd
  have hq0 : q ≠ 0 := right_ne_zero_of_mul hf0
  have hqdeg : q.natDegree = 0 := by
    have hdeg := congr_arg Polynomial.natDegree h2
    rw [natDegree_pow, natDegree_mul (pow_ne_zero _ X_ne_zero) hq0,
      natDegree_mul (C_ne_zero.mpr hc) (pow_ne_zero _ X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow, natDegree_X_pow] at hdeg
    omega
  rw [eq_C_of_natDegree_eq_zero hqdeg] at hq0 ⊢
  refine ⟨q.coeff 0, fun h => hq0 (by simp [h]), ?_⟩
  rw [IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, ← hsn, mul_comm]

private lemma X_pow_mul_invPolyHom {k : Type} [Field k] (p : k[X]) :
    algebraMap k[X] (Localization.Away (X : k[X])) X ^ p.natDegree *
      Polynomial.aeval
        (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X])) p =
      algebraMap k[X] (Localization.Away (X : k[X])) p.reverse := by
  let L := Localization.Away (X : k[X])
  have hp_eq : p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i :=
    p.as_sum_range_C_mul_X_pow
  have hrev : p.reverse =
      ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ revAt p.natDegree i := by
    rw [Polynomial.reverse]
    conv_lhs => arg 2; rw [hp_eq]
    have hsum : ∀ S : Finset ℕ, Polynomial.reflect p.natDegree
        (∑ i ∈ S, C (p.coeff i) * X ^ i) =
        ∑ i ∈ S, C (p.coeff i) * X ^ revAt p.natDegree i := fun S => by
      classical
      refine Finset.induction_on S (by simp) fun a S ha ih => ?_
      rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add,
        Polynomial.reflect_C_mul_X_pow, ih]
    exact hsum _
  conv_lhs => arg 2; arg 2; rw [hp_eq]
  rw [hrev, map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  have hsplit : p.natDegree = (p.natDegree - i) + i := (Nat.sub_add_cancel hle).symm
  rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, revAt_le hle,
    ← mul_assoc, mul_comm (algebraMap k[X] L X ^ p.natDegree), mul_assoc]
  have hpow : algebraMap k[X] L X ^ p.natDegree *
      IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ i =
      algebraMap k[X] L X ^ (p.natDegree - i) := by
    conv_lhs => rw [hsplit, pow_add, mul_assoc, ← mul_pow,
      IsLocalization.Away.mul_invSelf (S := L) (X : k[X]), one_pow, mul_one]
  rw [hpow, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]

private def invPolyHom (k : Type) [Field k] : k[X] →ₐ[k] Localization.Away (X : k[X]) :=
  Polynomial.aeval (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X]))

private lemma eq_C_of_algebraMap_eq_invPolyHom {k : Type} [Field k] {p q : k[X]}
    (h : algebraMap k[X] (Localization.Away (X : k[X])) p = invPolyHom k q) :
    p = C (p.coeff 0) := by
  let L := Localization.Away (X : k[X])
  have hmul : algebraMap k[X] L (X ^ q.natDegree * p) =
      algebraMap k[X] L q.reverse := by
    rw [map_mul, map_pow, h]; exact X_pow_mul_invPolyHom q
  have heq : X ^ q.natDegree * p = q.reverse :=
    IsLocalization.injective L
      (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero)) hmul
  by_cases hp0 : p = 0
  · simp [hp0]
  · have hdeg := congr_arg Polynomial.natDegree heq
    rw [natDegree_mul (pow_ne_zero _ X_ne_zero) hp0, natDegree_X_pow] at hdeg
    have hrev : q.reverse.natDegree ≤ q.natDegree := Polynomial.reverse_natDegree_le q
    exact eq_C_of_natDegree_eq_zero (by omega)

private lemma rank_le_one_of_matrix_sections {k : Type} [Field k] {d M : ℕ} (hd_pos : 0 < d)
    (P : Matrix (Fin d) (Fin d) k[X]) (hP_det_ne : P.det ≠ 0) (hP_deg : P.det.natDegree = d * M)
    (Φ : (Fin d → k[X]) →ₗ[k] k)
    (hΦ_inj : ∀ (f : Fin d × Fin (M + 1) → k) (u : Fin d → k[X]),
      P.mulVec u = (fun i => ∑ r : Fin (M + 1), C (f (i, r)) * X ^ (r : ℕ)) →
        Φ u = 0 → u = 0) :
    d ≤ 1 := by
  let eW : (Fin d × Fin (M + 1) → k) →ₗ[k] (Fin d → k[X]) :=
    { toFun := fun f i => ∑ r : Fin (M + 1), C (f (i, r)) * X ^ (r : ℕ)
      map_add' := fun f g => by ext i; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c f => by
        ext i; simp [Polynomial.smul_eq_C_mul, Finset.mul_sum, mul_assoc] }
  have heW_inj : Function.Injective eW := by
    intro f g hfg
    ext ⟨i, r⟩
    have h1 := congr_arg (fun p : k[X] => p.coeff r) (congr_fun hfg i)
    simp only [eW, LinearMap.coe_mk, AddHom.coe_mk, finsetSum_coeff, coeff_C_mul, coeff_X_pow,
      mul_ite, mul_one, mul_zero] at h1
    have hr : ∀ h : Fin d × Fin (M + 1) → k,
        (∑ s : Fin (M + 1), if (r : ℕ) = (s : ℕ) then h (i, s) else 0) = h (i, r) := fun h => by
      rw [Finset.sum_eq_single r, if_pos rfl]
      · intro s _ hne; exact if_neg fun e => hne (Fin.ext e.symm)
      · intro hm; exact absurd (Finset.mem_univ r) hm
    exact (hr f).symm.trans (h1.trans (hr g))
  let N : Submodule k[X] (Fin d → k[X]) := LinearMap.range P.mulVecLin
  let proj : (Fin d × Fin (M + 1) → k) →ₗ[k] ((Fin d → k[X]) ⧸ N) :=
    (N.mkQ.restrictScalars k).comp eW
  have hfinQ : Module.finrank k ((Fin d → k[X]) ⧸ N) = d * M :=
    (finrank_quotient_mulVecLin P hP_det_ne).trans hP_deg
  have hrange_le : Module.finrank k (LinearMap.range proj) ≤ d * M := by
    by_cases hM : M = 0
    · have hfin0 : Module.finrank k ((Fin d → k[X]) ⧸ N) = 0 := by rw [hfinQ, hM, mul_zero]
      have hP_unit : IsUnit P.det := by
        have hdeg0 : P.det.natDegree = 0 := by rw [hP_deg, hM, mul_zero]
        rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0] at hP_det_ne ⊢
        exact Polynomial.isUnit_C.mpr (IsUnit.mk0 _ fun h => hP_det_ne (by simp [h]))
      have hN_top : N = ⊤ := eq_top_iff.mpr fun v _ =>
        ⟨((↑hP_unit.unit⁻¹ : k[X]) • P.adjugate).mulVec v, by
          change P.mulVec _ = v
          simp [Matrix.mulVec_mulVec, Matrix.mul_adjugate, smul_smul]⟩
      have : Subsingleton ((Fin d → k[X]) ⧸ N) := by rw [hN_top]; infer_instance
      rw [Module.finrank_eq_zero_of_subsingleton]; exact Nat.zero_le _
    · have hpos : 0 < Module.finrank k ((Fin d → k[X]) ⧸ N) := by
        rw [hfinQ]; exact Nat.mul_pos hd_pos (Nat.pos_of_ne_zero hM)
      have : Module.Finite k ((Fin d → k[X]) ⧸ N) := Module.finite_of_finrank_pos hpos
      exact (Submodule.finrank_le (LinearMap.range proj)).trans hfinQ.le
  have hker_ge : d ≤ Module.finrank k (LinearMap.ker proj) := by
    have hrr := LinearMap.finrank_range_add_finrank_ker proj
    rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
      mul_add, mul_one] at hrr
    omega
  have hP_inj : Function.Injective P.mulVec := by
    intro u v huv
    have h1 := congr_arg P.adjugate.mulVec (show P.mulVec (u - v) = 0 by
      rw [Matrix.mulVec_sub, huv, sub_self])
    rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
      Matrix.mulVec_zero] at h1
    exact funext fun i =>
      sub_eq_zero.mp ((mul_eq_zero.mp (congr_fun h1 i)).resolve_left hP_det_ne)
  have hex : ∀ f : LinearMap.ker proj, ∃ u : Fin d → k[X], P.mulVec u = eW f.1 := fun f =>
    (Submodule.Quotient.mk_eq_zero N).mp f.2
  let ψ : LinearMap.ker proj →ₗ[k] k :=
    { toFun := fun f => Φ (hex f).choose
      map_add' := fun f₁ f₂ => by
        rw [← map_add]; congr 1
        exact hP_inj (by
          rw [Matrix.mulVec_add, (hex f₁).choose_spec, (hex f₂).choose_spec,
            (hex (f₁ + f₂)).choose_spec, Submodule.coe_add, map_add])
      map_smul' := fun c f => by
        change Φ (hex (c • f)).choose = c * Φ (hex f).choose
        rw [← smul_eq_mul, ← map_smul]; congr 1
        exact hP_inj (funext fun i => by
          rw [(hex (c • f)).choose_spec]
          change eW (c • f.1) i = (P.mulVec (c • (hex f).choose)) i
          have hfi := congr_fun (hex f).choose_spec i
          rw [map_smul, Pi.smul_apply, Polynomial.smul_eq_C_mul, ← hfi]
          simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, Polynomial.smul_eq_C_mul,
            Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => (mul_left_comm _ _ _).symm) }
  have hψ_inj : Function.Injective ψ := by
    intro f₁ f₂ heq
    set f := f₁ - f₂
    have hu0 : (hex f).choose = 0 :=
      hΦ_inj f.1 (hex f).choose (hex f).choose_spec (by
        change ψ f = 0; rw [map_sub, heq, sub_self])
    exact sub_eq_zero.mp (Subtype.ext (heW_inj (by
      rw [← (hex f).choose_spec, hu0, Matrix.mulVec_zero, Submodule.coe_zero, map_zero])))
  exact hker_ge.trans
    ((LinearMap.finrank_le_finrank_of_injective hψ_inj).trans (Module.finrank_self k).le)

private lemma bijective_of_glued_finite_etale {k : Type} [Field k] [IsAlgClosed k]
    (B₀ B₁ B₀₁ : Type) [CommRing B₀] [CommRing B₁] [CommRing B₀₁]
    [Algebra k[X] B₀] [Algebra k[X] B₁] [Algebra (Localization.Away (X : k[X])) B₀₁]
    [Module.Finite k[X] B₀] [Module.Finite k[X] B₁]
    [Algebra.Etale k[X] B₀] [Algebra.Etale k[X] B₁]
    [Nontrivial B₀]
    (ρ₀ : B₀ →+* B₀₁) (ρ₁ : B₁ →+* B₀₁)
    (hρ₀ : ∀ p : k[X], ρ₀ (algebraMap k[X] B₀ p) =
      algebraMap (Localization.Away (X : k[X])) B₀₁ (algebraMap k[X] _ p))
    (hρ₁ : ∀ q : k[X], ρ₁ (algebraMap k[X] B₁ q) =
      algebraMap (Localization.Away (X : k[X])) B₀₁ (invPolyHom k q))
    (heq₀ : @IsLocalization.Away B₀ _ (algebraMap k[X] B₀ X) B₀₁ _ ρ₀.toAlgebra)
    (heq₁ : @IsLocalization.Away B₁ _ (algebraMap k[X] B₁ X) B₀₁ _ ρ₁.toAlgebra)
    (hidem : ∀ e : B₀₁, e ∈ Set.range ρ₀ → e ∈ Set.range ρ₁ → e * e = e → e = 0 ∨ e = 1) :
    Function.Bijective (algebraMap k[X] B₀) ∧ Function.Bijective (algebraMap k[X] B₁) := by
  classical
  let L := Localization.Away (X : k[X])
  have : Module.Free k[X] B₀ := Module.free_of_finite_type_torsion_free'
  have : Module.Free k[X] B₁ := Module.free_of_finite_type_torsion_free'
  set d := Module.finrank k[X] B₀
  set d₁ := Module.finrank k[X] B₁
  let e₀ : Module.Basis (Fin d) k[X] B₀ := Module.finBasis k[X] B₀
  let e₁ : Module.Basis (Fin d₁) k[X] B₁ := Module.finBasis k[X] B₁
  have hd_pos : 0 < d := Module.finrank_pos
  have mkBasisL : ∀ {m : ℕ} (B : Type) [CommRing B] [Algebra k[X] B]
      (e : Module.Basis (Fin m) k[X] B) (ρ : B →+* B₀₁) (φ : k[X] →+* L)
      (hρ : ∀ p : k[X], ρ (algebraMap k[X] B p) = algebraMap L B₀₁ (φ p))
      (hloc : @IsLocalization.Away B _ (algebraMap k[X] B X) B₀₁ _ ρ.toAlgebra)
      (hsurjL : ∀ z : L, ∃ (p : k[X]) (n : ℕ), z * φ (X ^ n) = φ p)
      (hXunit : IsUnit (φ X)),
      ∃ eL : Module.Basis (Fin m) L B₀₁, ∀ i, eL i = ρ (e i) := by
    intro m B _ _ e ρ φ hρ hloc hsurjL hXunit
    let _ := ρ.toAlgebra
    have hli : LinearIndependent L (fun i : Fin m => ρ (e i)) := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      choose p n hpn using fun i => hsurjL (g i)
      let N : ℕ := Finset.univ.sup n
      have hmul : ∑ i : Fin m, (g i * φ (X ^ N)) • ρ (e i) = 0 := by
        have h1 : φ (X ^ N) • (∑ i : Fin m, g i • ρ (e i)) = 0 := by rw [hg, smul_zero]
        rw [Finset.smul_sum] at h1
        simpa [smul_smul, mul_comm] using h1
      have hcoeff : ∀ i, g i * φ (X ^ N) = φ (p i * X ^ (N - n i)) := by
        intro i
        have hsplit : N = n i + (N - n i) :=
          (Nat.add_sub_of_le (Finset.le_sup (Finset.mem_univ i))).symm
        calc g i * φ (X ^ N) = (g i * φ (X ^ n i)) * φ (X ^ (N - n i)) := by
              conv_lhs => rw [hsplit, pow_add, map_mul, ← mul_assoc]
          _ = φ (p i) * φ (X ^ (N - n i)) := by rw [hpn i]
          _ = φ (p i * X ^ (N - n i)) := (map_mul φ _ _).symm
      have hsumB : ρ (∑ i : Fin m, (p i * X ^ (N - n i)) • e i) = 0 := by
        rw [map_sum]
        convert hmul using 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hcoeff i, Algebra.smul_def, Algebra.smul_def, map_mul, hρ]
      obtain ⟨t, hr⟩ := (@IsLocalization.map_eq_zero_iff B _
        (Submonoid.powers (algebraMap k[X] B X)) B₀₁ _ ρ.toAlgebra hloc _).mp hsumB
      obtain ⟨r, htr⟩ := t.2
      change (t : B) * (∑ i : Fin m, (p i * X ^ (N - n i)) • e i) = 0 at hr
      change (algebraMap k[X] B X) ^ r = (t : B) at htr
      rw [← htr, ← map_pow, ← Algebra.smul_def, Finset.smul_sum] at hr
      simp_rw [← mul_smul] at hr
      have hzero := Fintype.linearIndependent_iff.mp e.linearIndependent _ hr
      intro i
      have hpi : p i = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp (hzero i)).resolve_left
          (pow_ne_zero r X_ne_zero))).resolve_right (pow_ne_zero _ X_ne_zero)
      have hgi : g i * (φ X) ^ n i = 0 := by
        simpa [hpi, map_pow] using hpn i
      exact ((hXunit.pow (n i)).mul_left_eq_zero).mp hgi
    have hspan : Submodule.span L (Set.range fun i : Fin m => ρ (e i)) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      obtain ⟨b, s, rfl⟩ :=
        @IsLocalization.exists_mk'_eq B _ (Submonoid.powers (algebraMap k[X] B X)) B₀₁ _
          ρ.toAlgebra hloc z
      obtain ⟨r, hsr⟩ := s.2
      change (algebraMap k[X] B X) ^ r = (s : B) at hsr
      let uX : Lˣ := hXunit.unit
      have hz : @IsLocalization.mk' B _ (Submonoid.powers (algebraMap k[X] B X)) B₀₁ _
          ρ.toAlgebra hloc b s = ((↑(uX⁻¹) : L) ^ r) • ρ b := by
        rw [@IsLocalization.mk'_eq_iff_eq_mul B _ _ B₀₁ _ ρ.toAlgebra hloc]
        change ρ b = ((↑(uX⁻¹) : L) ^ r • ρ b) * ρ s
        rw [← hsr, ← map_pow, hρ, map_pow, Algebra.smul_def]
        have hcan : (↑uX⁻¹ : L) ^ r * φ X ^ r = 1 := by
          rw [← mul_pow, show (↑uX⁻¹ : L) * φ X = 1 by simp [uX], one_pow]
        symm
        calc (algebraMap L B₀₁ ((↑uX⁻¹ : L) ^ r) * ρ b) * algebraMap L B₀₁ (φ X ^ r)
            = algebraMap L B₀₁ ((↑uX⁻¹ : L) ^ r * φ X ^ r) * ρ b := by rw [map_mul]; ring
          _ = ρ b := by rw [hcan, map_one, one_mul]
      rw [hz]
      refine Submodule.smul_mem _ _ ?_
      rw [← e.sum_repr b, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    exact ⟨Module.Basis.mk hli hspan.ge, fun i => Module.Basis.mk_apply hli hspan.ge i⟩
  have hXunit₀ : IsUnit (algebraMap k[X] L X) := IsLocalization.Away.algebraMap_isUnit X
  have hXunit₁ : IsUnit ((invPolyHom k).toRingHom X) := by
    have : (invPolyHom k).toRingHom X = IsLocalization.Away.invSelf (S := L) X :=
      aeval_X _
    rw [this]
    exact isUnit_iff_exists_inv.mpr ⟨algebraMap k[X] L X, by
      rw [mul_comm]; exact IsLocalization.Away.mul_invSelf X⟩
  have hsurj₀ : ∀ z : L, ∃ (p : k[X]) (n : ℕ),
      z * algebraMap k[X] L (X ^ n) = algebraMap k[X] L p := by
    intro z
    obtain ⟨p, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (X : k[X])) z
    obtain ⟨n, hsn⟩ := s.2
    change (X : k[X]) ^ n = (s : k[X]) at hsn
    exact ⟨p, n, by rw [hsn]; exact IsLocalization.mk'_spec L p s⟩
  have hinj₀ : Function.Injective (algebraMap k[X] L) :=
    IsLocalization.injective L (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))
  have _ : Nontrivial L := ⟨⟨1, 0, fun h => one_ne_zero (hinj₀ (by
    rw [map_one, map_zero]; exact h))⟩⟩
  have hsurj₁ : ∀ z : L, ∃ (q : k[X]) (n : ℕ),
      z * (invPolyHom k) (X ^ n) = invPolyHom k q := by
    intro z
    obtain ⟨p, n, hpn⟩ := hsurj₀ z
    refine ⟨X ^ n * p.reverse, p.natDegree, ?_⟩
    rw [map_mul, map_pow, invPolyHom, aeval_X]
    have hmulX : algebraMap k[X] L X ^ n *
        IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ n = 1 := by
      rw [← mul_pow, IsLocalization.Away.mul_invSelf (X : k[X]), one_pow]
    apply mul_left_cancel₀ (pow_ne_zero n hXunit₀.ne_zero)
    have h1 : algebraMap k[X] L X ^ n * (z * invPolyHom k (X ^ p.natDegree)) =
        algebraMap k[X] L p * invPolyHom k (X ^ p.natDegree) := by
      rw [← mul_assoc, mul_comm _ z, ← map_pow, hpn]
    have h2 : algebraMap k[X] L p * invPolyHom k (X ^ p.natDegree) =
        invPolyHom k p.reverse := by
      apply mul_left_cancel₀ (pow_ne_zero p.natDegree hXunit₀.ne_zero)
      have hXinv : algebraMap k[X] L X ^ p.natDegree * invPolyHom k (X ^ p.natDegree) = 1 := by
        rw [map_pow, invPolyHom, aeval_X, ← mul_pow, IsLocalization.Away.mul_invSelf X, one_pow]
      have hl : algebraMap k[X] L X ^ p.natDegree *
          (algebraMap k[X] L p * invPolyHom k (X ^ p.natDegree)) = algebraMap k[X] L p := by
        rw [mul_left_comm, hXinv, mul_one]
      rw [hl]
      have hp_eq : p = ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ i :=
        p.as_sum_range_C_mul_X_pow
      have hprev : p.reverse =
          ∑ i ∈ Finset.range (p.natDegree + 1), C (p.coeff i) * X ^ revAt p.natDegree i := by
        rw [Polynomial.reverse]
        conv_lhs => arg 2; rw [hp_eq]
        have hsum : ∀ S : Finset ℕ, Polynomial.reflect p.natDegree
            (∑ i ∈ S, C (p.coeff i) * X ^ i) =
            ∑ i ∈ S, C (p.coeff i) * X ^ revAt p.natDegree i := fun S => by
          refine Finset.induction_on S (by simp) fun a S ha ih => ?_
          rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.reflect_add,
            Polynomial.reflect_C_mul_X_pow, ih]
        exact hsum _
      conv_lhs => arg 2; rw [hp_eq]
      rw [hprev, map_sum, map_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hle : i ≤ p.natDegree := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
      have hsplit : p.natDegree = i + (p.natDegree - i) := (Nat.add_sub_of_le hle).symm
      have hinv_term : invPolyHom k (C (p.coeff i) * X ^ revAt p.natDegree i) =
          algebraMap k[X] L (C (p.coeff i)) *
            IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ (p.natDegree - i) := by
        rw [invPolyHom, map_mul, aeval_C, aeval_X_pow, revAt_le hle,
          show algebraMap k L (p.coeff i) = algebraMap k[X] L (C (p.coeff i)) by
            rw [Polynomial.C_eq_algebraMap]; rfl]
      rw [hinv_term, map_mul, map_pow, ← mul_assoc,
        mul_comm (algebraMap k[X] L X ^ p.natDegree), mul_assoc]
      have hpow : algebraMap k[X] L X ^ p.natDegree *
          IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ (p.natDegree - i) =
          algebraMap k[X] L X ^ i := by
        conv_lhs => arg 1; rw [hsplit]
        rw [pow_add, mul_assoc, ← mul_pow, IsLocalization.Away.mul_invSelf (X : k[X]),
          one_pow, mul_one]
      rw [hpow]
    have h12 : algebraMap k[X] L X ^ n *
        (z * IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ p.natDegree) =
        invPolyHom k p.reverse := by
      have hxpow : invPolyHom k (X ^ p.natDegree) =
          IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ p.natDegree := by
        rw [map_pow, invPolyHom, aeval_X]
      rw [← hxpow, h1, h2]
    rw [h12, map_pow, aeval_X, ← mul_assoc, hmulX, one_mul]; rfl
  have hinj₁ : Function.Injective (invPolyHom k) := by
    intro q₁ q₂ hq
    have h0 : invPolyHom k (q₁ - q₂) = 0 := by rw [map_sub, hq, sub_eq_zero]
    set q := q₁ - q₂
    suffices q = 0 from sub_eq_zero.mp this
    have hrev : algebraMap k[X] L q.reverse = 0 := by
      rw [← X_pow_mul_invPolyHom q]; change _ * invPolyHom k q = 0; rw [h0, mul_zero]
    exact Polynomial.reverse_eq_zero.mp (hinj₀ (by rwa [map_zero]))
  have hL_nt : Nontrivial L := inferInstance
  obtain ⟨eL₀, heL₀⟩ := mkBasisL B₀ e₀ ρ₀ (algebraMap k[X] L) hρ₀ heq₀ hsurj₀ hXunit₀
  obtain ⟨eL₁', heL₁'⟩ := mkBasisL B₁ e₁ ρ₁ (invPolyHom k).toRingHom hρ₁ heq₁ hsurj₁ hXunit₁
  have hd_eq : d₁ = d := by
    have _ : StrongRankCondition L := @commRing_strongRankCondition L _ hL_nt
    exact Fintype.card_fin d₁ ▸ Fintype.card_fin d ▸
      Fintype.card_congr (Module.Basis.indexEquiv eL₁' eL₀)
  let e₁' : Module.Basis (Fin d) k[X] B₁ := e₁.reindex (finCongr hd_eq)
  let eL₁ : Module.Basis (Fin d) L B₀₁ := eL₁'.reindex (finCongr hd_eq)
  have heL₁ : ∀ i, eL₁ i = ρ₁ (e₁' i) := fun i => by
    simp [eL₁, e₁', heL₁']
  have htr_eq : ∀ (B : Type) [CommRing B] [Algebra k[X] B]
      (e : Module.Basis (Fin d) k[X] B) (eL : Module.Basis (Fin d) L B₀₁)
      (ρ : B →+* B₀₁) (φ : k[X] →+* L)
      (hρ : ∀ p : k[X], ρ (algebraMap k[X] B p) = algebraMap L B₀₁ (φ p))
      (heL : ∀ i, eL i = ρ (e i)),
      (Algebra.traceMatrix L eL).det = φ (Algebra.traceMatrix k[X] e).det := by
    intro B _ _ e eL ρ φ hρ heL
    rw [RingHom.map_det]
    congr 1
    ext i j
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, Algebra.traceMatrix_apply,
      Algebra.traceForm_apply, Algebra.trace_eq_matrix_trace e,
      Algebra.trace_eq_matrix_trace eL, Matrix.trace, Matrix.diag,
      Algebra.leftMulMatrix_apply, map_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hmul : eL i * eL j * eL r =
        ∑ s : Fin d, φ (e.repr (e i * e j * e r) s) • eL s := by
      rw [heL i, heL j, heL r, ← map_mul, ← map_mul]
      conv_lhs => rw [← e.sum_repr (e i * e j * e r), map_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def, heL s]
    rw [LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
    change (eL.repr (eL i * eL j * eL r)) r = φ ((e.repr (e i * e j * e r)) r)
    rw [hmul, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single r]
    · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
        smul_eq_mul, mul_one]
    · intro s _ hsr
      rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hsr,
        smul_zero]
    · intro h; exact absurd (Finset.mem_univ r) h
  have hu₀ : IsUnit (Algebra.traceMatrix k[X] e₀).det := isUnit_det_traceMatrix_of_etale e₀
  have hu₁ : IsUnit (Algebra.traceMatrix k[X] e₁').det := isUnit_det_traceMatrix_of_etale e₁'
  obtain ⟨c₀, hc₀, hdet₀⟩ : ∃ c₀ : k, c₀ ≠ 0 ∧ (Algebra.traceMatrix k[X] e₀).det = C c₀ := by
    have hp := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_eq_zero_of_isUnit hu₀))
    exact ⟨_, fun h => hu₀.ne_zero (by rw [hp, h, map_zero]), hp⟩
  obtain ⟨c₁, hc₁, hdet₁⟩ : ∃ c₁ : k, c₁ ≠ 0 ∧ (Algebra.traceMatrix k[X] e₁').det = C c₁ := by
    have hp := Polynomial.eq_C_of_natDegree_eq_zero
      (Polynomial.natDegree_eq_of_degree_eq_some (Polynomial.degree_eq_zero_of_isUnit hu₁))
    exact ⟨_, fun h => hu₁.ne_zero (by rw [hp, h, map_zero]), hp⟩
  let H : Matrix (Fin d) (Fin d) L := eL₁.toMatrix eL₀
  have hH_sq : H.det ^ 2 = algebraMap k[X] L (C (c₀ * c₁⁻¹)) := by
    have hrel := congr_arg Matrix.det (traceMatrix_change_basis eL₁ eL₀)
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
      htr_eq B₀ e₀ eL₀ ρ₀ (algebraMap k[X] L) hρ₀ heL₀,
      htr_eq B₁ e₁' eL₁ ρ₁ (invPolyHom k).toRingHom hρ₁ heL₁,
      hdet₀, hdet₁] at hrel
    have hinvC : (invPolyHom k).toRingHom (C c₁) = algebraMap k[X] L (C c₁) := by
      change aeval _ (C c₁) = _; rw [aeval_C, Polynomial.C_eq_algebraMap]; rfl
    rw [hinvC] at hrel
    have h1 := congr_arg (· * algebraMap k[X] L (C c₁⁻¹)) hrel
    have h2 : H.det * algebraMap k[X] L (C c₁) * H.det * algebraMap k[X] L (C c₁⁻¹) =
        H.det ^ 2 := by
      have hc1 : algebraMap k[X] L (C c₁) * algebraMap k[X] L (C c₁⁻¹) = 1 := by
        rw [← map_mul, ← map_mul, mul_inv_cancel₀ hc₁, map_one, map_one]
      calc H.det * algebraMap k[X] L (C c₁) * H.det * algebraMap k[X] L (C c₁⁻¹)
          = H.det ^ 2 * (algebraMap k[X] L (C c₁) * algebraMap k[X] L (C c₁⁻¹)) := by ring
        _ = H.det ^ 2 := by rw [hc1, mul_one]
    rw [h2, ← map_mul, ← map_mul] at h1
    exact h1.symm
  obtain ⟨cH, hcH, hdetH⟩ := mem_field_units_of_sq_mem (mul_ne_zero hc₀ (inv_ne_zero hc₁)) hH_sq
  choose Pij nij hPij using fun (i j : Fin d) => hsurj₀ (H i j)
  let M : ℕ := (Finset.univ : Finset (Fin d × Fin d)).sup (fun p => nij p.1 p.2)
  let P : Matrix (Fin d) (Fin d) k[X] := fun i j => Pij i j * X ^ (M - nij i j)
  have hP_entry : ∀ i j, algebraMap k[X] L (P i j) = H i j * algebraMap k[X] L (X ^ M) := by
    intro i j
    have hle : nij i j ≤ M :=
      Finset.le_sup (f := fun p : Fin d × Fin d => nij p.1 p.2) (Finset.mem_univ (i, j))
    have hsplit : M = nij i j + (M - nij i j) := (Nat.add_sub_of_le hle).symm
    calc algebraMap k[X] L (P i j)
        = algebraMap k[X] L (Pij i j) * algebraMap k[X] L (X ^ (M - nij i j)) := map_mul _ _ _
      _ = (H i j * algebraMap k[X] L (X ^ nij i j)) *
            algebraMap k[X] L (X ^ (M - nij i j)) := by rw [hPij i j]
      _ = H i j * algebraMap k[X] L (X ^ M) := by
            conv_rhs => rw [hsplit, pow_add, map_mul, ← mul_assoc]
  have hP_det : P.det = C cH * X ^ (d * M) := by
    apply hinj₀
    rw [RingHom.map_det]
    have hmat : (algebraMap k[X] L).mapMatrix P = algebraMap k[X] L (X ^ M) • H := by
      ext i j; simp [hP_entry i j, smul_eq_mul, mul_comm]
    rw [hmat, Matrix.det_smul, Fintype.card_fin, hdetH, map_mul, map_pow, map_pow, ← pow_mul,
      mul_comm, mul_comm M d]
  have hP_det_ne : P.det ≠ 0 := by
    rw [hP_det]; exact mul_ne_zero (C_ne_zero.mpr hcH) (pow_ne_zero _ X_ne_zero)
  have hP_deg : P.det.natDegree = d * M := by
    rw [hP_det, natDegree_mul (C_ne_zero.mpr hcH) (pow_ne_zero _ X_ne_zero),
      natDegree_C, zero_add, natDegree_X_pow]
  have hred : IsReduced B₀₁ := by
    let K := FractionRing k[X]
    have hBK_red : IsReduced (TensorProduct k[X] K B₀) := by
      let Kbar := AlgebraicClosure K
      have hKbar_et : Algebra.FormallyEtale Kbar
          (TensorProduct K Kbar (TensorProduct k[X] K B₀)) := inferInstance
      let eqv := Algebra.FormallyEtale.equivPiOfIsSepClosed
        (K := Kbar) (A := TensorProduct K Kbar (TensorProduct k[X] K B₀))
      refine ⟨fun x ⟨n, hn⟩ => ?_⟩
      have htmul_pow : ∀ m : ℕ, ((1 : Kbar) ⊗ₜ[K] x) ^ m = (1 : Kbar) ⊗ₜ[K] (x ^ m) := by
        intro m; induction m with
        | zero => rfl
        | succ s ihs => rw [pow_succ, pow_succ, ihs, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h0 : (1 : Kbar) ⊗ₜ[K] x = 0 := eqv.injective (by
        rw [map_zero]; ext p
        have hpow : (eqv ((1 : Kbar) ⊗ₜ[K] x) p) ^ n = 0 := by
          rw [← Pi.pow_apply, ← map_pow, htmul_pow n, hn, TensorProduct.tmul_zero,
            map_zero, Pi.zero_apply]
        exact IsNilpotent.eq_zero ⟨n, hpow⟩)
      let eK := e₀.baseChange K
      let eKb := eK.baseChange Kbar
      have heq : ∑ i : Fin d, (algebraMap K Kbar (eK.repr x i)) • eKb i = 0 := by
        rw [← eK.sum_repr x, TensorProduct.tmul_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [show eKb i = (1 : Kbar) ⊗ₜ[K] eK i from Module.Basis.baseChange_apply Kbar eK i,
          TensorProduct.tmul_smul, algebraMap_smul]
      have hcoeff := Fintype.linearIndependent_iff.mp eKb.linearIndependent _ heq
      exact eK.ext_elem fun i => by
        rw [map_zero, Finsupp.zero_apply]
        exact (algebraMap K Kbar).injective (by rw [map_zero]; exact hcoeff i)
    have hB₀_red : IsReduced B₀ := by
      refine ⟨fun b ⟨n, hbn⟩ => ?_⟩
      have htmul_pow : ∀ m : ℕ, ((1 : K) ⊗ₜ[k[X]] b) ^ m = (1 : K) ⊗ₜ[k[X]] (b ^ m) := by
        intro m; induction m with
        | zero => rw [pow_zero, pow_zero]; rfl
        | succ s ihs => rw [pow_succ, pow_succ, ihs, Algebra.TensorProduct.tmul_mul_tmul, one_mul]
      have h0 : (1 : K) ⊗ₜ[k[X]] b = 0 :=
        IsNilpotent.eq_zero ⟨n, by rw [htmul_pow n, hbn, TensorProduct.tmul_zero]⟩
      have heq : ∑ i : Fin d, (algebraMap k[X] K (e₀.repr b i)) • (e₀.baseChange K i) = 0 := by
        rw [← e₀.sum_repr b, TensorProduct.tmul_sum] at h0
        rw [← h0]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Module.Basis.baseChange_apply, TensorProduct.tmul_smul, algebraMap_smul]
      have hcoeff := Fintype.linearIndependent_iff.mp (e₀.baseChange K).linearIndependent _ heq
      exact e₀.ext_elem fun i => by
        rw [map_zero, Finsupp.zero_apply]
        exact IsFractionRing.injective k[X] K (by rw [map_zero]; exact hcoeff i)
    refine ⟨fun z ⟨n, hzn⟩ => ?_⟩
    let _ := ρ₀.toAlgebra
    obtain ⟨b, s, rfl⟩ :=
      @IsLocalization.exists_mk'_eq B₀ _ (Submonoid.powers (algebraMap k[X] B₀ X)) B₀₁ _
        ρ₀.toAlgebra heq₀ z
    have hbn0 : ρ₀ (b ^ n) = 0 := by
      have h1 := congr_arg (· * ρ₀ ((s : B₀) ^ n)) hzn
      have hl : (@IsLocalization.mk' B₀ _ (Submonoid.powers (algebraMap k[X] B₀ X)) B₀₁ _
          ρ₀.toAlgebra heq₀ b s) ^ n * ρ₀ ((s : B₀) ^ n) = ρ₀ (b ^ n) := by
        rw [map_pow, ← mul_pow,
          show (@IsLocalization.mk' B₀ _ (Submonoid.powers (algebraMap k[X] B₀ X)) B₀₁ _
            ρ₀.toAlgebra heq₀ b s) * ρ₀ s = ρ₀ b from
            @IsLocalization.mk'_spec B₀ _ _ B₀₁ _ ρ₀.toAlgebra heq₀ b s, map_pow]
      rwa [zero_mul, hl] at h1
    obtain ⟨t, ht⟩ := (@IsLocalization.map_eq_zero_iff B₀ _
      (Submonoid.powers (algebraMap k[X] B₀ X)) B₀₁ _ ρ₀.toAlgebra heq₀ (b ^ n)).mp hbn0
    change (t : B₀) * b ^ n = 0 at ht
    have htb0 : (t : B₀) * b = 0 :=
      IsNilpotent.eq_zero ⟨n + 1, by
        calc ((t : B₀) * b) ^ (n + 1) = (t : B₀) ^ n * b * ((t : B₀) * b ^ n) := by ring
          _ = 0 := by rw [ht, mul_zero]⟩
    have h0 : ρ₀ b = 0 :=
      (@IsLocalization.map_eq_zero_iff B₀ _ (Submonoid.powers (algebraMap k[X] B₀ X)) B₀₁ _
        ρ₀.toAlgebra heq₀ b).mpr ⟨t, htb0⟩
    exact (@IsLocalization.mk'_eq_iff_eq_mul B₀ _ _ B₀₁ _ ρ₀.toAlgebra heq₀).mpr
      (by change ρ₀ b = 0 * ρ₀ s; rw [zero_mul, h0])
  let algkB₀₁ : Algebra k B₀₁ :=
    ((algebraMap L B₀₁).comp ((algebraMap k[X] L).comp Polynomial.C)).toAlgebra
  let _ := algkB₀₁
  have halgk : ∀ c : k, algebraMap k B₀₁ c = algebraMap L B₀₁ (algebraMap k[X] L (C c)) :=
    fun _ => rfl
  have hinter_eq_k : ∀ z : B₀₁, z ∈ Set.range ρ₀ → z ∈ Set.range ρ₁ →
      ∃ c : k, z = algebraMap k B₀₁ c := by
    rintro z ⟨b₀, rfl⟩ ⟨b₁, hb₁⟩
    let f₀ : (k[X])[X] := LinearMap.charpoly (Algebra.lmul k[X] B₀ b₀)
    let f₁ : (k[X])[X] := LinearMap.charpoly (Algebra.lmul k[X] B₁ b₁)
    have hcp : ∀ (B : Type) [CommRing B] [Algebra k[X] B] [Module.Free k[X] B]
        [Module.Finite k[X] B]
        (e : Module.Basis (Fin d) k[X] B) (eL : Module.Basis (Fin d) L B₀₁)
        (ρ : B →+* B₀₁) (φ : k[X] →+* L)
        (hρ : ∀ p : k[X], ρ (algebraMap k[X] B p) = algebraMap L B₀₁ (φ p))
        (heL : ∀ i, eL i = ρ (e i)) (b : B),
        (LinearMap.charpoly (Algebra.lmul k[X] B b)).map φ =
          (LinearMap.toMatrix eL eL (Algebra.lmul L B₀₁ (ρ b))).charpoly := by
      intro B _ _ _ _ e eL ρ φ hρ heL b
      rw [← LinearMap.charpoly_toMatrix (Algebra.lmul k[X] B b) e, ← Matrix.charpoly_map]
      congr 1
      ext i j
      rw [Matrix.map_apply, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply]
      change φ ((e.repr (b * e j)) i) = (eL.repr (ρ b * eL j)) i
      have hmul : ρ b * eL j = ∑ s : Fin d, φ (e.repr (b * e j) s) • eL s := by
        rw [heL j, ← map_mul]
        conv_lhs => rw [← e.sum_repr (b * e j), map_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Algebra.smul_def, map_mul, hρ, ← Algebra.smul_def, heL s]
      rw [hmul, map_sum, Finsupp.finsetSum_apply, Finset.sum_eq_single i]
      · rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_same,
          smul_eq_mul, mul_one]
      · intro s _ hsi
        rw [map_smul, Module.Basis.repr_self, Finsupp.smul_apply, Finsupp.single_eq_of_ne' hsi,
          smul_zero]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hmap_eq : f₀.map (algebraMap k[X] L) = f₁.map (invPolyHom k).toRingHom := by
      have : Module.Free L B₀₁ := Module.Free.of_basis eL₀
      have : Module.Finite L B₀₁ := Module.Finite.of_basis eL₀
      rw [hcp B₀ e₀ eL₀ ρ₀ (algebraMap k[X] L) hρ₀ heL₀ b₀,
        hcp B₁ e₁' eL₁ ρ₁ (invPolyHom k).toRingHom hρ₁ heL₁ b₁,
        LinearMap.charpoly_toMatrix, LinearMap.charpoly_toMatrix, hb₁]
    have hf₀_coeff : ∀ i, f₀.coeff i = C ((f₀.coeff i).coeff 0) := fun i => by
      have := congr_arg (fun g : L[X] => g.coeff i) hmap_eq
      simp only [Polynomial.coeff_map] at this
      exact eq_C_of_algebraMap_eq_invPolyHom this
    let fk : k[X] := f₀.map (Polynomial.evalRingHom 0)
    have hfk_map : fk.map Polynomial.C = f₀ := by
      ext i : 1
      rw [Polynomial.coeff_map, Polynomial.coeff_map, Polynomial.coe_evalRingHom,
        ← Polynomial.coeff_zero_eq_eval_zero]
      exact (hf₀_coeff i).symm
    have hfk_monic : fk.Monic := (LinearMap.charpoly_monic _).map (Polynomial.evalRingHom 0)
    have hfk_zero : Polynomial.aeval (ρ₀ b₀) fk = 0 := by
      have hch : Polynomial.aeval b₀ f₀ = 0 := by
        have h0 := congr_arg (fun φ : B₀ →ₗ[k[X]] B₀ => φ 1)
          (LinearMap.aeval_self_charpoly (Algebra.lmul k[X] B₀ b₀))
        change (Polynomial.aeval (Algebra.lmul k[X] B₀ b₀) f₀) 1 = 0 at h0
        have hev : ∀ g : (k[X])[X], (Polynomial.aeval (Algebra.lmul k[X] B₀ b₀) g) 1 =
            Polynomial.aeval b₀ g := fun g => by
          refine Polynomial.induction_on' g
            (fun g₁ g₂ h₁ h₂ => by rw [map_add, map_add, LinearMap.add_apply, h₁, h₂])
            fun m p => ?_
          rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C,
            aeval_X_pow, aeval_X_pow, Module.End.mul_apply]
          have hpow : ((Algebra.lmul k[X] B₀ b₀) ^ m) 1 = b₀ ^ m := by
            induction m with
            | zero => rw [pow_zero, pow_zero]; rfl
            | succ r ihr =>
              rw [pow_succ', pow_succ', Module.End.mul_apply, ihr]; rfl
          rw [hpow]; exact Algebra.smul_def p (b₀ ^ m)
        rwa [← hev f₀]
      have h0 := congr_arg ρ₀ hch
      rw [map_zero, ← hfk_map] at h0
      have hev2 : ∀ g : k[X], ρ₀ (Polynomial.aeval b₀ (g.map Polynomial.C)) =
          Polynomial.aeval (ρ₀ b₀) g := fun g => by
        refine Polynomial.induction_on' g
          (fun g₁ g₂ h₁ h₂ => by
            rw [Polynomial.map_add, map_add, map_add, map_add, h₁, h₂])
          fun m c => ?_
        rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.map_mul, Polynomial.map_C,
          Polynomial.map_pow, Polynomial.map_X, map_mul, aeval_C, aeval_X_pow, map_mul,
          map_pow, hρ₀, ← halgk, map_mul, aeval_C, aeval_X_pow]
      rwa [← hev2 fk]
    let A : Subalgebra k B₀₁ :=
      { carrier := Set.range ρ₀ ∩ Set.range ρ₁
        mul_mem' := by rintro _ _ ⟨⟨x₀, rfl⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨y₀, rfl⟩, ⟨y₁, hy₁⟩⟩; exact
          ⟨⟨x₀ * y₀, map_mul _ _ _⟩, ⟨x₁ * y₁, by rw [map_mul, hx₁, hy₁]⟩⟩
        one_mem' := ⟨⟨1, map_one _⟩, ⟨1, map_one _⟩⟩
        add_mem' := by rintro _ _ ⟨⟨x₀, rfl⟩, ⟨x₁, hx₁⟩⟩ ⟨⟨y₀, rfl⟩, ⟨y₁, hy₁⟩⟩; exact
          ⟨⟨x₀ + y₀, map_add _ _ _⟩, ⟨x₁ + y₁, by rw [map_add, hx₁, hy₁]⟩⟩
        zero_mem' := ⟨⟨0, map_zero _⟩, ⟨0, map_zero _⟩⟩
        algebraMap_mem' := fun c => ⟨⟨algebraMap k[X] B₀ (C c), hρ₀ (C c)⟩,
          ⟨algebraMap k[X] B₁ (C c), by
            rw [hρ₁, halgk]; congr 1
            change aeval _ (C c) = _; rw [aeval_C, Polynomial.C_eq_algebraMap]; rfl⟩⟩ }
    let zA : A := ⟨ρ₀ b₀, ⟨b₀, rfl⟩, ⟨b₁, hb₁⟩⟩
    have hzA : Polynomial.aeval zA fk = 0 := Subtype.ext (by
      have hsub : ∀ g : k[X], (Polynomial.aeval zA g : A).1 = Polynomial.aeval zA.1 g := fun g =>
        Polynomial.induction_on' g
          (fun g₁ g₂ h₁ h₂ => by rw [map_add, map_add, AddMemClass.coe_add, h₁, h₂])
          fun m c => by
            rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_mul, aeval_C, aeval_C,
              aeval_X_pow, aeval_X_pow]; rfl
      exact (hsub fk).trans hfk_zero)
    have : IsReduced A :=
      ⟨fun x ⟨n, hxn⟩ => Subtype.ext (hred.eq_zero x.1 ⟨n, congr_arg Subtype.val hxn⟩)⟩
    have hA_idem : ∀ e : A, e * e = e → e = 0 ∨ e = 1 := fun e he => by
      rcases hidem e.1 e.2.1 e.2.2 (congr_arg Subtype.val he) with h | h
      · exact Or.inl (Subtype.ext h)
      · exact Or.inr (Subtype.ext h)
    obtain ⟨c, hc⟩ := @mem_bot_of_aeval_eq_zero k _ _ A _ _ this hA_idem zA
      fk hfk_monic.ne_zero hzA
    exact ⟨c, congr_arg Subtype.val hc⟩
  have hd_le : d ≤ 1 := by
    have hB₀₁_nt : Nontrivial B₀₁ := ⟨⟨eL₀ ⟨0, hd_pos⟩, 0, eL₀.ne_zero _⟩⟩
    let oneSub : Submodule k B₀₁ := Submodule.span k {(1 : B₀₁)}
    have hone_ne : (1 : B₀₁) ≠ 0 := one_ne_zero
    let v1 : oneSub := ⟨1, Submodule.subset_span rfl⟩
    let bOne : Module.Basis Unit k oneSub :=
      Module.Basis.mk (v := fun _ : Unit => v1)
        (linearIndependent_unique_iff.mpr fun h => hone_ne (congr_arg Subtype.val h))
        (fun ⟨x, hx⟩ _ => by
          obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hx
          exact Submodule.smul_mem _ c
            (Submodule.subset_span (Set.mem_range.mpr ⟨(), rfl⟩)))
    let fOne : oneSub →ₗ[k] k := bOne.constr k (fun _ : Unit => (1 : k))
    obtain ⟨ret, hret⟩ := fOne.exists_extend
    have hret_alg : ∀ c : k, ret (algebraMap k B₀₁ c) = c := fun c => by
      have h1 : ret 1 = 1 := by
        have h2 : ret v1.1 = fOne (bOne ()) := by
          rw [Module.Basis.mk_apply]; exact LinearMap.congr_fun hret v1
        exact h2.trans (by simp [fOne])
      rw [Algebra.algebraMap_eq_smul_one, map_smul, h1, smul_eq_mul, mul_one]
    let Φ : (Fin d → k[X]) →ₗ[k] k :=
      { toFun := fun u => ret (ρ₀ (∑ j : Fin d, u j • e₀ j))
        map_add' := fun u v => by
          rw [← map_add, ← map_add]; congr 2
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ => add_smul _ _ _
        map_smul' := fun c u => by
          change ret (ρ₀ (∑ j : Fin d, (c • u) j • e₀ j)) = c • ret _
          rw [← map_smul]; congr 1
          rw [Algebra.smul_def c (ρ₀ _), map_sum, map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Pi.smul_apply, Polynomial.smul_eq_C_mul, Algebra.smul_def, Algebra.smul_def,
            map_mul, map_mul, map_mul, map_mul, hρ₀, hρ₀, halgk, mul_assoc] }
    refine rank_le_one_of_matrix_sections hd_pos P hP_det_ne hP_deg Φ fun f u hu hΦ0 => ?_
    let q : Fin d → k[X] := fun i =>
      ∑ r : Fin (M + 1), C (f (i, r)) * X ^ (M - (r : ℕ))
    have hq_inv : ∀ i, invPolyHom k (q i) = (H.mulVec (fun j => algebraMap k[X] L (u j))) i := by
      intro i
      apply mul_right_cancel₀ (pow_ne_zero M hXunit₀.ne_zero)
      rw [← map_pow]
      have hlhs : invPolyHom k (q i) * algebraMap k[X] L (X ^ M) =
          algebraMap k[X] L (∑ r : Fin (M + 1), C (f (i, r)) * X ^ (r : ℕ)) := by
        simp only [q, map_sum, Finset.sum_mul, invPolyHom]
        refine Finset.sum_congr rfl fun r _ => ?_
        have hle : (r : ℕ) ≤ M := Nat.lt_succ_iff.mp r.2
        have hsplit : M = (M - (r : ℕ)) + (r : ℕ) := (Nat.sub_add_cancel hle).symm
        rw [map_mul, aeval_C, aeval_X_pow, map_mul, map_pow, map_pow, mul_assoc]
        have hpow1 : IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ (M - (r : ℕ)) *
            algebraMap k[X] L X ^ M = algebraMap k[X] L X ^ (r : ℕ) := by
          have hM : algebraMap k[X] L X ^ M =
              algebraMap k[X] L X ^ (M - (r : ℕ)) * algebraMap k[X] L X ^ (r : ℕ) := by
            rw [← pow_add, ← hsplit]
          rw [hM, ← mul_assoc, ← mul_pow, mul_comm _ (algebraMap k[X] L X),
            IsLocalization.Away.mul_invSelf (S := L) (X : k[X]), one_pow, one_mul]
        rw [hpow1, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      have hrhs : (H.mulVec (fun j => algebraMap k[X] L (u j))) i * algebraMap k[X] L (X ^ M) =
          algebraMap k[X] L ((P.mulVec u) i) := by
        simp only [Matrix.mulVec, dotProduct, Finset.sum_mul, map_sum, map_mul, hP_entry]
        exact Finset.sum_congr rfl fun j _ => mul_right_comm _ _ _
      rw [hlhs, hrhs, congr_fun hu i]
    have hmem₁ : ρ₀ (∑ j : Fin d, u j • e₀ j) ∈ Set.range ρ₁ := by
      refine ⟨∑ i : Fin d, q i • e₁' i, ?_⟩
      simp only [map_sum, Algebra.smul_def, map_mul, hρ₀, hρ₁, ← heL₀, ← heL₁]
      simp_rw [← Algebra.smul_def, hq_inv]
      have hbasis : ∀ j, eL₀ j = ∑ i : Fin d, H i j • eL₁ i := fun j =>
        (eL₁.sum_toMatrix_smul_self eL₀ j).symm
      simp_rw [hbasis, Finset.smul_sum, Matrix.mulVec, dotProduct, Finset.sum_smul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, mul_comm]
    obtain ⟨c, hc⟩ := hinter_eq_k _ ⟨_, rfl⟩ hmem₁
    have hc0 : c = 0 := by
      have : ret (ρ₀ (∑ j : Fin d, u j • e₀ j)) = 0 := hΦ0
      rwa [hc, hret_alg] at this
    have hL0 : ∑ j : Fin d, algebraMap k[X] L (u j) • eL₀ j = 0 := by
      have h0 : ρ₀ (∑ j : Fin d, u j • e₀ j) = 0 := by rw [hc, hc0, map_zero]
      rw [← h0, map_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Algebra.smul_def, Algebra.smul_def, map_mul, hρ₀, heL₀]
    exact funext fun j => hinj₀ (by
      rw [Pi.zero_apply, map_zero]
      exact Fintype.linearIndependent_iff.mp eL₀.linearIndependent _ hL0 j)
  have hd1 : d = 1 := le_antisymm hd_le hd_pos
  have hbij_of_rank1 : ∀ (B : Type) [CommRing B] [Algebra k[X] B]
      (e : Module.Basis (Fin 1) k[X] B), Function.Bijective (algebraMap k[X] B) := by
    intro B _ _ e
    let v : B := e 0
    have hgen : ∀ b : B, ∃ r : k[X], b = r • v := fun b =>
      ⟨e.repr b 0, by conv_lhs => rw [← e.sum_repr b]; simp [v]⟩
    obtain ⟨r, hr⟩ := hgen 1
    obtain ⟨s, hs⟩ := hgen (v * v)
    have hrs : r * s = 1 := by
      have hv : (1 : k[X]) • v = (r * s) • v := by
        calc (1 : k[X]) • v = 1 * v := by simp
          _ = (r • v) * v := by rw [← hr]
          _ = r • (v * v) := smul_mul_assoc r v v
          _ = r • (s • v) := by rw [hs]
          _ = (r * s) • v := (mul_smul r s v).symm
      have := congr_arg (fun x => e.repr x 0) hv
      simpa [v, Module.Basis.repr_self] using this.symm
    refine ⟨fun p₁ p₂ hp => ?_, fun b => ?_⟩
    · have : (p₁ * r) • v = (p₂ * r) • v := by
        have h1 : algebraMap k[X] B p₁ = (p₁ * r) • v := by
          rw [Algebra.algebraMap_eq_smul_one, hr, mul_smul]
        have h2 : algebraMap k[X] B p₂ = (p₂ * r) • v := by
          rw [Algebra.algebraMap_eq_smul_one, hr, mul_smul]
        rw [← h1, ← h2, hp]
      have hpr : p₁ * r = p₂ * r := by
        have := congr_arg (fun x => e.repr x 0) this
        simpa [v, Module.Basis.repr_self] using this
      calc p₁ = p₁ * (r * s) := by rw [hrs, mul_one]
        _ = (p₁ * r) * s := (mul_assoc _ _ _).symm
        _ = (p₂ * r) * s := by rw [hpr]
        _ = p₂ := by rw [mul_assoc, hrs, mul_one]
    · obtain ⟨t, ht⟩ := hgen b
      refine ⟨t * s, ?_⟩
      rw [Algebra.algebraMap_eq_smul_one, hr, ← mul_smul, mul_assoc, mul_comm s r, hrs, mul_one,
        ← ht]
  exact ⟨hbij_of_rank1 B₀ (e₀.reindex (finCongr hd1)),
    hbij_of_rank1 B₁ (e₁'.reindex (finCongr hd1))⟩

end LinearAlgebra

private def p1ChartEquiv (k : Type) [Field k] (i : Fin 2) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) ≃+* k[X] := by
  let ga := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  letI := ga
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let algAway : Algebra k (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) :=
    ((algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))).comp
      (algebraMap k (𝒜 0))).toAlgebra
  letI := algAway
  let j : Fin 2 := 1 - i
  have hij : j ≠ i := by fin_cases i <;> simp [j]
  have hxi : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k i
  have hxj : (MvPolynomial.X j : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k j
  let t : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨MvPolynomial.X j, hxj⟩, ⟨MvPolynomial.X i, hxi⟩, ⟨1, pow_one _⟩⟩
  let bwd : k[X] →ₐ[k] HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) := Polynomial.aeval t
  let ev : MvPolynomial (Fin 2) k →ₐ[k] k[X] :=
    MvPolynomial.aeval (fun s : Fin 2 => if s = i then (1 : k[X]) else X)
  have hev_unit : IsUnit (ev.toRingHom (MvPolynomial.X i)) := by simp [ev]
  let fwdLoc : Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k) →+* k[X] :=
    IsLocalization.Away.lift (MvPolynomial.X i) hev_unit
  let valHom : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) →+*
      Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k) :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  have halg0_val : ∀ c : k,
      ((algebraMap k (𝒜 0) c : 𝒜 0) : MvPolynomial (Fin 2) k) = MvPolynomial.C c := fun c => by
    rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
      show ((1 : 𝒜 0) : MvPolynomial (Fin 2) k) = 1 from rfl, Algebra.smul_def, mul_one]; rfl
  have halg_val : ∀ x0 : 𝒜 0, HomogeneousLocalization.val
      (HomogeneousLocalization.fromZeroRingHom 𝒜
        (Submonoid.powers (MvPolynomial.X i)) x0) =
      algebraMap (MvPolynomial (Fin 2) k) _ (x0 : MvPolynomial (Fin 2) k) := fun x0 => by
    rw [← Localization.mk_one_eq_algebraMap]; exact rfl
  let fwd : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) →+* k[X] :=
    fwdLoc.comp valHom
  have hfwd_apply : ∀ z, fwd z = fwdLoc z.val := fun _ => rfl
  have hfwd_C : ∀ c : k, fwd (HomogeneousLocalization.fromZeroRingHom 𝒜
      (Submonoid.powers (MvPolynomial.X i)) (algebraMap k (𝒜 0) c)) = C c := fun c => by
    rw [hfwd_apply, halg_val, halg0_val, IsLocalization.Away.lift_eq]
    simp [ev, Polynomial.C_eq_algebraMap]
  have hfb : ∀ p : k[X], fwd (bwd p) = p := by
    have hfalg : fwd.comp bwd.toRingHom = RingHom.id k[X] := by
      apply Polynomial.ringHom_ext'
      · ext c : 1
        simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
        have hbc : bwd (C c) =
            HomogeneousLocalization.fromZeroRingHom 𝒜
              (Submonoid.powers (MvPolynomial.X i)) (algebraMap k (𝒜 0) c) := by
          rw [Polynomial.C_eq_algebraMap]; exact bwd.commutes c
        rw [hbc, hfwd_C]
      · simp only [RingHom.comp_apply, RingHom.id_apply, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
          bwd, aeval_X, hfwd_apply]
        let Loc := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)
        let d1 : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin 2) k) :=
          ⟨MvPolynomial.X i, ⟨1, pow_one _⟩⟩
        have h1 : fwdLoc t.val * fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc
            (MvPolynomial.X i)) =
            fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc (MvPolynomial.X j)) := by
          rw [← map_mul, show t.val = Localization.mk (MvPolynomial.X j) d1 from rfl,
            Localization.mk_eq_mk', IsLocalization.mk'_spec]
        rw [IsLocalization.Away.lift_eq (x := MvPolynomial.X i) hev_unit,
          IsLocalization.Away.lift_eq (x := MvPolynomial.X i) hev_unit] at h1
        simpa [ev, hij] using h1
    exact RingHom.congr_fun hfalg
  have hbf : ∀ z : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i), bwd (fwd z) = z := by
    intro z
    obtain ⟨⟨m, ⟨a, ha⟩, ⟨b, hb⟩, ⟨m', (hbm : MvPolynomial.X i ^ m' = b)⟩⟩, rfl⟩ :=
      HomogeneousLocalization.mk_surjective z
    subst hbm
    have hpow_mem : (MvPolynomial.X i : MvPolynomial (Fin 2) k) ^ m' ∈ 𝒜 m' := by
      simpa using SetLike.pow_mem_graded m' hxi
    have hdm : m' = m := (DirectSum.degree_eq_of_mem_mem 𝒜 hb hpow_mem
      (pow_ne_zero m' (MvPolynomial.X_ne_zero i))).symm
    subst hdm
    let dm : Submonoid.powers (MvPolynomial.X i : MvPolynomial (Fin 2) k) :=
      ⟨MvPolynomial.X i ^ m', ⟨m', rfl⟩⟩
    have hfz : fwd (HomogeneousLocalization.mk ⟨m', ⟨a, ha⟩, ⟨_, hb⟩, ⟨m', rfl⟩⟩) = ev a := by
      rw [hfwd_apply]
      let Loc := Localization.Away (MvPolynomial.X i : MvPolynomial (Fin 2) k)
      have h1 : fwdLoc (Localization.mk a dm) *
          fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc (dm : MvPolynomial (Fin 2) k)) =
          fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc a) := by
        rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec]
      rw [IsLocalization.Away.lift_eq (x := MvPolynomial.X i) hev_unit,
        IsLocalization.Away.lift_eq (x := MvPolynomial.X i) hev_unit] at h1
      simpa [dm, ev] using h1
    rw [hfz]
    have ha_sum : a = ∑ s ∈ a.support, MvPolynomial.monomial s (a.coeff s) :=
      MvPolynomial.support_sum_monomial_coeff a |>.symm
    have hdeg_s : ∀ s ∈ a.support, s i + s j = m' := by
      intro s hs
      have htot : ∑ r : Fin 2, s r = m' := by
        simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using
          ha (MvPolynomial.mem_support_iff.mp hs)
      fin_cases i <;> simpa [j, Fin.sum_univ_two, add_comm] using htot
    have hterm : ∀ s ∈ a.support,
        HomogeneousLocalization.val (bwd (ev (MvPolynomial.monomial s (a.coeff s)))) =
          Localization.mk (MvPolynomial.monomial s (a.coeff s)) dm := by
      intro s hs
      have hds := hdeg_s s hs
      have hmon : MvPolynomial.monomial s (a.coeff s) =
          MvPolynomial.C (a.coeff s) * MvPolynomial.X i ^ s i * MvPolynomial.X j ^ s j := by
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        fin_cases i <;> simp [j, Fin.prod_univ_two] <;> ring
      have hev_m : ev (MvPolynomial.monomial s (a.coeff s)) = C (a.coeff s) * X ^ s j := by
        rw [hmon]; simp [ev, hij, Polynomial.C_eq_algebraMap]
      rw [hev_m, map_mul, map_pow, show bwd (C (a.coeff s)) =
          HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) (a.coeff s)) by
        rw [Polynomial.C_eq_algebraMap, AlgHom.commutes]; rfl, show bwd X = t by simp [bwd],
        HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow, halg_val, halg0_val,
        HomogeneousLocalization.val_mk, Localization.mk_pow, ← Localization.mk_one_eq_algebraMap,
        Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      refine ⟨1, ?_⟩
      simp only [dm, OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow, hmon, ← hds, pow_add]
      ring
    apply HomogeneousLocalization.val_injective
    have hmk_sum : ∀ (S : Finset (Fin 2 →₀ ℕ)) (f : (Fin 2 →₀ ℕ) → MvPolynomial (Fin 2) k),
        Localization.mk (∑ s ∈ S, f s) dm = ∑ s ∈ S, Localization.mk (f s) dm := by
      intro S f
      induction S using Finset.cons_induction with
      | empty => simp [Localization.mk_zero]
      | cons x S hx ih => rw [Finset.sum_cons, Finset.sum_cons, ← ih, Localization.add_mk_self]
    conv_lhs => rw [ha_sum, map_sum, map_sum]
    rw [show HomogeneousLocalization.val
        (∑ s ∈ a.support, bwd (ev (MvPolynomial.monomial s (a.coeff s)))) =
        ∑ s ∈ a.support,
          HomogeneousLocalization.val (bwd (ev (MvPolynomial.monomial s (a.coeff s)))) from
      map_sum valHom _ _, HomogeneousLocalization.val_mk]
    change _ = Localization.mk a dm
    conv_rhs => rw [ha_sum]
    rw [hmk_sum]
    exact Finset.sum_congr rfl fun s hs => hterm s hs
  exact RingEquiv.ofRingHom fwd bwd.toRingHom (RingHom.ext hfb) (RingHom.ext hbf)

private lemma p1ChartEquiv_algebraMap (k : Type) [Field k] (i : Fin 2) (c : k) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    p1ChartEquiv k i (algebraMap (𝒜 0) _ (algebraMap k (𝒜 0) c)) = C c := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let algAway : Algebra k (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) :=
    ((algebraMap (𝒜 0) (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))).comp
      (algebraMap k (𝒜 0))).toAlgebra
  apply (p1ChartEquiv k i).symm.injective
  rw [RingEquiv.symm_apply_apply]
  let t : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i) :=
    HomogeneousLocalization.mk
      ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X k (1 - i)⟩,
        ⟨MvPolynomial.X i, MvPolynomial.isHomogeneous_X k i⟩, ⟨1, pow_one _⟩⟩
  change _ =
    (@Polynomial.aeval k (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) _ _ algAway t) (C c)
  rw [Polynomial.C_eq_algebraMap]
  exact ((@Polynomial.aeval k _ _ _ algAway t).commutes c).symm

private lemma p1ChartEquiv_symm_X (k : Type) [Field k] (i : Fin 2) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    (p1ChartEquiv k i).symm X = HomogeneousLocalization.mk (𝒜 := 𝒜)
      (x := Submonoid.powers (MvPolynomial.X i))
      ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X k (1 - i)⟩,
        ⟨MvPolynomial.X i ^ 1, by rw [pow_one]; exact MvPolynomial.isHomogeneous_X k i⟩,
        ⟨1, rfl⟩⟩ := by
  apply HomogeneousLocalization.val_injective
  simp [p1ChartEquiv, HomogeneousLocalization.val_mk]

private def p1OverlapEquiv (k : Type) [Field k] :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1) ≃+*
      Localization.Away (X : k[X]) := by
  let ga := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  letI := ga
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let L := Localization.Away (X : k[X])
  let W := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 1
  let h0 : k[X] →+* W :=
    (HomogeneousLocalization.awayMapₐ 𝒜 hx1 rfl).toRingHom.comp (p1ChartEquiv k 0).symm.toRingHom
  let h1 : k[X] →+* W :=
    (HomogeneousLocalization.awayMapₐ 𝒜 hx0 (mul_comm _ _)).toRingHom.comp
      (p1ChartEquiv k 1).symm.toRingHom
  have hh0_C : ∀ c : k, h0 (C c) = algebraMap (𝒜 0) W (algebraMap k (𝒜 0) c) := fun c => by
    change HomogeneousLocalization.awayMapₐ 𝒜 hx1 rfl ((p1ChartEquiv k 0).symm (C c)) = _
    rw [← p1ChartEquiv_algebraMap k 0 c, RingEquiv.symm_apply_apply]
    exact (HomogeneousLocalization.awayMapₐ 𝒜 hx1 rfl).commutes _
  have hmul01 : h0 X * h1 X = 1 := by
    apply HomogeneousLocalization.val_injective
    change HomogeneousLocalization.val
      (HomogeneousLocalization.awayMap 𝒜 hx1 rfl ((p1ChartEquiv k 0).symm X) *
        HomogeneousLocalization.awayMap 𝒜 hx0 (mul_comm _ _) ((p1ChartEquiv k 1).symm X)) = _
    rw [p1ChartEquiv_symm_X, p1ChartEquiv_symm_X, HomogeneousLocalization.val_mul,
      HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
      HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
      Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by
      simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one, sub_zero, sub_self]
      ring⟩
  have h0unit : IsUnit (h0 X) := isUnit_iff_exists_inv.mpr ⟨h1 X, hmul01⟩
  let bwd : L →+* W := IsLocalization.Away.lift (X : k[X]) h0unit
  let ev : MvPolynomial (Fin 2) k →ₐ[k] L :=
    MvPolynomial.aeval (fun s : Fin 2 => if s = 0 then (1 : L) else algebraMap k[X] L X)
  have hev_unit : IsUnit (ev.toRingHom (MvPolynomial.X 0 * MvPolynomial.X 1)) := by
    simpa [ev] using IsLocalization.Away.algebraMap_isUnit (S := L) (X : k[X])
  let fwdLoc : Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) →+*
      L := IsLocalization.Away.lift _ hev_unit
  let valW : W →+*
      Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) :=
    { toFun := HomogeneousLocalization.val
      map_one' := HomogeneousLocalization.val_one
      map_mul' := fun _ _ => HomogeneousLocalization.val_mul _ _
      map_zero' := HomogeneousLocalization.val_zero
      map_add' := fun _ _ => HomogeneousLocalization.val_add _ _ }
  let fwd : W →+* L := fwdLoc.comp valW
  have hfb : ∀ z : L, fwd (bwd z) = z := by
    have hfw : ∀ w : W, fwd w = fwdLoc w.val := fun _ => rfl
    have hcomp : (fwd.comp bwd).comp (algebraMap k[X] L) = algebraMap k[X] L := by
      apply Polynomial.ringHom_ext'
      · ext c : 1
        simp only [RingHom.comp_apply]
        rw [hfw, IsLocalization.Away.lift_eq (x := (X : k[X])) h0unit (C c), hh0_C]
        change fwdLoc (HomogeneousLocalization.val
          (HomogeneousLocalization.fromZeroRingHom 𝒜 _ (algebraMap k (𝒜 0) c))) = _
        have h0c : ((algebraMap k (𝒜 0) c : 𝒜 0) : MvPolynomial (Fin 2) k) =
            MvPolynomial.C c := by
          rw [Algebra.algebraMap_eq_smul_one, SetLike.val_smul,
            show ((1 : 𝒜 0) : MvPolynomial (Fin 2) k) = 1 from rfl,
            Algebra.smul_def, mul_one]; rfl
        have hv : ∀ x0 : 𝒜 0, HomogeneousLocalization.val
            (HomogeneousLocalization.fromZeroRingHom 𝒜
              (Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1)) x0) =
            algebraMap (MvPolynomial (Fin 2) k) _ (x0 : MvPolynomial (Fin 2) k) := fun x0 => by
          rw [← Localization.mk_one_eq_algebraMap]; rfl
        rw [hv, h0c, IsLocalization.Away.lift_eq]
        simp [ev, Polynomial.C_eq_algebraMap, ← IsScalarTower.algebraMap_apply]
      · rw [RingHom.comp_apply, RingHom.comp_apply, hfw,
          IsLocalization.Away.lift_eq (x := (X : k[X])) h0unit X]
        let d01 : Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) :=
          ⟨MvPolynomial.X 0 * MvPolynomial.X 1, ⟨1, pow_one _⟩⟩
        have hval : HomogeneousLocalization.val (h0 X) =
            Localization.mk (MvPolynomial.X 1 ^ 2) d01 := by
          change HomogeneousLocalization.val
            (HomogeneousLocalization.awayMap 𝒜 hx1 rfl ((p1ChartEquiv k 0).symm X)) = _
          rw [p1ChartEquiv_symm_X, HomogeneousLocalization.val_awayMap_mk,
            Localization.mk_eq_mk_iff, Localization.r_iff_exists]
          exact ⟨1, by simp [d01]; ring⟩
        rw [hval]
        apply hev_unit.mul_left_injective
        let Loc01 :=
          Localization.Away (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)
        change fwdLoc (Localization.mk (MvPolynomial.X 1 ^ 2) d01) *
            ev.toRingHom (MvPolynomial.X 0 * MvPolynomial.X 1) =
          algebraMap k[X] L X * ev.toRingHom (MvPolynomial.X 0 * MvPolynomial.X 1)
        have h1 : fwdLoc (Localization.mk (MvPolynomial.X 1 ^ 2) d01) *
            fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc01 (d01 : MvPolynomial (Fin 2) k)) =
            fwdLoc (algebraMap (MvPolynomial (Fin 2) k) Loc01 (MvPolynomial.X 1 ^ 2)) := by
          rw [← map_mul, Localization.mk_eq_mk', IsLocalization.mk'_spec]
        rw [IsLocalization.Away.lift_eq (x := MvPolynomial.X 0 * MvPolynomial.X 1) hev_unit,
          IsLocalization.Away.lift_eq (x := MvPolynomial.X 0 * MvPolynomial.X 1) hev_unit] at h1
        change _ = ev.toRingHom (MvPolynomial.X 1 ^ 2) at h1
        rw [h1]; simp [ev, sq]
    have h2 := IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
      (hcomp.trans (RingHom.id_comp (algebraMap k[X] L)).symm)
    exact fun z => RingHom.congr_fun h2 z
  have hbf : ∀ w : W, bwd (fwd w) = w := by
    intro w
    obtain ⟨⟨d, ⟨a, ha⟩, ⟨b, hb⟩, ⟨m, (hbm : (MvPolynomial.X 0 * MvPolynomial.X 1) ^ m = b)⟩⟩,
      rfl⟩ := HomogeneousLocalization.mk_surjective w
    subst hbm
    have hpm : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ^ m ∈ 𝒜 (2 * m) := by
      simpa [mul_comm] using SetLike.pow_mem_graded m (SetLike.mul_mem_graded hx0 hx1)
    have hd : d = 2 * m := DirectSum.degree_eq_of_mem_mem 𝒜 hb hpm
      (pow_ne_zero m (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)))
    subst hd
    let z0 : HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0) :=
      HomogeneousLocalization.mk ⟨2 * m, ⟨a, ha⟩,
        ⟨MvPolynomial.X 0 ^ (2 * m), by simpa using SetLike.pow_mem_graded (2 * m) hx0⟩,
        ⟨2 * m, rfl⟩⟩
    have hw_eq : HomogeneousLocalization.mk (𝒜 := 𝒜)
        (x := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1))
        ⟨2 * m, ⟨a, ha⟩, ⟨_, hb⟩, ⟨m, rfl⟩⟩ =
        HomogeneousLocalization.awayMap 𝒜 hx1 rfl z0 * h1 X ^ m := by
      apply HomogeneousLocalization.val_injective
      change _ = HomogeneousLocalization.val
        (HomogeneousLocalization.awayMap 𝒜 hx1 rfl z0 *
          (HomogeneousLocalization.awayMap 𝒜 hx0 (mul_comm _ _) ((p1ChartEquiv k 1).symm X)) ^ m)
      rw [p1ChartEquiv_symm_X, HomogeneousLocalization.val_mul, HomogeneousLocalization.val_pow,
        HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
        HomogeneousLocalization.val_mk, Localization.mk_pow, Localization.mk_mul,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by simp [pow_mul, mul_pow]; ring⟩
    have hbwd_h0 : ∀ p : k[X], bwd (algebraMap k[X] L p) = h0 p :=
      IsLocalization.Away.lift_eq (x := (X : k[X])) h0unit
    have hbwd_inv : bwd (IsLocalization.Away.invSelf (S := L) (X : k[X])) = h1 X := by
      apply h0unit.mul_right_injective
      change h0 X * bwd _ = h0 X * h1 X
      rw [hmul01, ← hbwd_h0 X, ← map_mul, IsLocalization.Away.mul_invSelf, map_one]
    have hw_bwd : HomogeneousLocalization.mk (𝒜 := 𝒜)
        (x := Submonoid.powers (MvPolynomial.X 0 * MvPolynomial.X 1))
        ⟨2 * m, ⟨a, ha⟩, ⟨_, hb⟩, ⟨m, rfl⟩⟩ =
        bwd (algebraMap k[X] L (p1ChartEquiv k 0 z0) *
          IsLocalization.Away.invSelf (S := L) (X : k[X]) ^ m) := by
      rw [map_mul, map_pow, hbwd_h0, hbwd_inv, hw_eq]
      change _ = HomogeneousLocalization.awayMap 𝒜 hx1 rfl
        ((p1ChartEquiv k 0).symm (p1ChartEquiv k 0 z0)) * _
      rw [RingEquiv.symm_apply_apply]
    rw [hw_bwd, hfb]
  exact RingEquiv.ofRingHom fwd bwd (RingHom.ext hfb) (RingHom.ext hbf)

private lemma p1OverlapEquiv_awayMap_zero (k : Type) [Field k] (p : k[X]) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    p1OverlapEquiv k (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 1) rfl
      ((p1ChartEquiv k 0).symm p)) =
      algebraMap k[X] (Localization.Away (X : k[X])) p := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  apply (p1OverlapEquiv k).symm.injective
  rw [RingEquiv.symm_apply_apply]
  have h1 : ∀ q : k[X], (p1OverlapEquiv k).symm (algebraMap k[X] (Localization.Away (X : k[X])) q) =
      HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 1) rfl
        ((p1ChartEquiv k 0).symm q) := fun q => by
    let W := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
    have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 0
    have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 1
    let h0 : k[X] →+* W :=
      (HomogeneousLocalization.awayMapₐ 𝒜 hx1 rfl).toRingHom.comp
        (p1ChartEquiv k 0).symm.toRingHom
    have h0u : IsUnit (h0 X) := by
      refine isUnit_iff_exists_inv.mpr
        ⟨HomogeneousLocalization.awayMap 𝒜 hx0 (mul_comm _ _) ((p1ChartEquiv k 1).symm X), ?_⟩
      apply HomogeneousLocalization.val_injective
      change HomogeneousLocalization.val
        (HomogeneousLocalization.awayMap 𝒜 hx1 rfl ((p1ChartEquiv k 0).symm X) *
          HomogeneousLocalization.awayMap 𝒜 hx0 (mul_comm _ _) ((p1ChartEquiv k 1).symm X)) = _
      rw [p1ChartEquiv_symm_X, p1ChartEquiv_symm_X, HomogeneousLocalization.val_mul,
        HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
        HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
        Localization.mk_eq_mk_iff, Localization.r_iff_exists]
      exact ⟨1, by
        simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one, sub_zero, sub_self]
        ring⟩
    exact IsLocalization.Away.lift_eq (S := Localization.Away (X : k[X])) (g := h0)
      (x := (X : k[X])) h0u q
  exact (h1 p).symm

private lemma p1OverlapEquiv_awayMap_one (k : Type) [Field k] (q : k[X]) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    p1OverlapEquiv k (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 0)
      (mul_comm _ _) ((p1ChartEquiv k 1).symm q)) =
      Polynomial.aeval
        (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X])) q := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let L := Localization.Away (X : k[X])
  let lhs : k[X] →ₐ[k] L :=
    { toRingHom := (p1OverlapEquiv k).toRingHom.comp
        ((HomogeneousLocalization.awayMapₐ 𝒜 (MvPolynomial.isHomogeneous_X k 0)
          (mul_comm _ _)).toRingHom.comp (p1ChartEquiv k 1).symm.toRingHom)
      commutes' := fun c => by
        change p1OverlapEquiv k
          (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 0) (mul_comm _ _)
            ((p1ChartEquiv k 1).symm (C c))) = algebraMap k L c
        rw [← p1ChartEquiv_algebraMap k 1 c, RingEquiv.symm_apply_apply]
        have heq : HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 0)
            (mul_comm _ _) (algebraMap (𝒜 0) _ (algebraMap k (𝒜 0) c)) =
            HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 1) rfl
              ((p1ChartEquiv k 0).symm (C c)) := by
          rw [← p1ChartEquiv_algebraMap k 0 c, RingEquiv.symm_apply_apply]
          exact ((HomogeneousLocalization.awayMapₐ 𝒜 (MvPolynomial.isHomogeneous_X k 0)
            (mul_comm _ _)).commutes _).trans
            ((HomogeneousLocalization.awayMapₐ 𝒜 (MvPolynomial.isHomogeneous_X k 1)
              rfl).commutes _).symm
        rw [heq, p1OverlapEquiv_awayMap_zero, Polynomial.C_eq_algebraMap]; rfl }
  change lhs q = _
  refine AlgHom.congr_fun (Polynomial.algHom_ext ?_) q
  rw [aeval_X]
  apply (IsLocalization.Away.algebraMap_isUnit (S := L) (X : k[X])).mul_right_injective
  change algebraMap k[X] L X * lhs X = algebraMap k[X] L X * IsLocalization.Away.invSelf X
  rw [IsLocalization.Away.mul_invSelf, ← p1OverlapEquiv_awayMap_zero k X]
  change p1OverlapEquiv k _ * p1OverlapEquiv k _ = 1
  rw [← map_mul, ← map_one (p1OverlapEquiv k)]
  congr 1
  apply HomogeneousLocalization.val_injective
  have hx0 : (MvPolynomial.X 0 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 0
  have hx1 : (MvPolynomial.X 1 : MvPolynomial (Fin 2) k) ∈ 𝒜 1 := MvPolynomial.isHomogeneous_X k 1
  change HomogeneousLocalization.val
    (HomogeneousLocalization.awayMap 𝒜 hx1 rfl ((p1ChartEquiv k 0).symm X) *
      HomogeneousLocalization.awayMap 𝒜 hx0 (mul_comm _ _) ((p1ChartEquiv k 1).symm X)) =
    HomogeneousLocalization.val 1
  rw [p1ChartEquiv_symm_X, p1ChartEquiv_symm_X, HomogeneousLocalization.val_mul,
    HomogeneousLocalization.val_awayMap_mk, HomogeneousLocalization.val_awayMap_mk,
    HomogeneousLocalization.val_one, Localization.mk_mul, ← Localization.mk_one,
    Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by
    simp only [OneMemClass.coe_one, one_mul, Submonoid.coe_mul, pow_one, sub_zero, sub_self]
    ring⟩

private lemma p1_basicOpen_sup_eq_top (k : Type) [Field k] :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    Proj.basicOpen 𝒜 (MvPolynomial.X 0) ⊔ Proj.basicOpen 𝒜 (MvPolynomial.X 1) = ⊤ := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  have hsup : (⨆ i : Fin 2, Proj.basicOpen 𝒜 (MvPolynomial.X i)) = ⊤ :=
    Proj.iSup_basicOpen_eq_top' 𝒜 (fun i : Fin 2 => (MvPolynomial.X i : MvPolynomial (Fin 2) k))
      (fun i => ⟨1, MvPolynomial.isHomogeneous_X k i⟩)
      (top_le_iff.mp fun P _ => by
        rw [P.as_sum]
        refine Subalgebra.sum_mem _ fun s _ => ?_
        rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
        refine Subalgebra.mul_mem _ ?_ (Subalgebra.prod_mem _ fun i _ =>
          Subalgebra.pow_mem _ (Algebra.subset_adjoin (Set.mem_range_self i)) _)
        exact Subalgebra.algebraMap_mem _ (algebraMap k (𝒜 0) (P.coeff s)))
  change Proj.basicOpen 𝒜 (MvPolynomial.X 0) ⊔ Proj.basicOpen 𝒜 (MvPolynomial.X 1) = ⊤
  rw [← hsup]
  let f : Fin 2 → (Proj 𝒜).Opens := fun i => Proj.basicOpen 𝒜 (MvPolynomial.X i)
  refine le_antisymm (sup_le (le_iSup f 0) (le_iSup f 1)) (iSup_le fun i => ?_)
  fin_cases i
  · exact le_sup_left
  · exact le_sup_right

section WittGamma

private def factCoprimePart (p m : ℕ) : ℕ :=
  m.factorial / p ^ padicValNat p m.factorial

private lemma factCoprimePart_mul_pow (p m : ℕ) :
    factCoprimePart p m * p ^ padicValNat p m.factorial = m.factorial :=
  Nat.div_mul_cancel pow_padicValNat_dvd

private lemma not_dvd_div_pow_padicValNat (p : ℕ) [Fact p.Prime] {n : ℕ} (hn : n ≠ 0) :
    ¬ p ∣ n / p ^ padicValNat p n := by
  rintro ⟨t, ht⟩
  refine pow_succ_padicValNat_not_dvd (p := p) hn ⟨t, ?_⟩
  calc n = n / p ^ padicValNat p n * p ^ padicValNat p n :=
        (Nat.div_mul_cancel pow_padicValNat_dvd).symm
    _ = p * t * p ^ padicValNat p n := by rw [ht]
    _ = p ^ (padicValNat p n + 1) * t := by rw [pow_succ]; ring

private lemma not_dvd_factCoprimePart (p : ℕ) [Fact p.Prime] (m : ℕ) :
    ¬ p ∣ factCoprimePart p m :=
  not_dvd_div_pow_padicValNat p (Nat.factorial_ne_zero m)

private lemma isUnit_natCast_witt (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    {u : ℕ} (hu : ¬ p ∣ u) : IsUnit (u : WittVector p k) := by
  apply WittVector.isUnit_of_coeff_zero_ne_zero
  change WittVector.constantCoeff (u : WittVector p k) ≠ 0
  rw [map_natCast]
  exact fun h => hu ((CharP.cast_eq_zero_iff k p u).mp h)

private lemma padicValNat_factorial_lt (p : ℕ) [hp : Fact p.Prime] (m : ℕ) (hm : m ≠ 0) :
    padicValNat p m.factorial < m := by
  have : Fact (1 < p) := ⟨hp.out.one_lt⟩
  let J := Nat.log p m
  rw [padicValNat_factorial (b := J + 1) (Nat.lt_succ_self J)]
  have hrec : ∀ K : ℕ, (p - 1) * ∑ i ∈ Finset.Ico 1 (K + 1), m / p ^ i + m / p ^ K ≤ m := by
    intro K
    induction K with
    | zero => simp
    | succ t iht =>
      rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le t)), mul_add]
      have hstep : p * (m / p ^ (t + 1)) ≤ m / p ^ t := by
        rw [pow_succ, ← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le (m / p ^ t) p
      have hsub : (p - 1) * (m / p ^ (t + 1)) + m / p ^ (t + 1) = p * (m / p ^ (t + 1)) := by
        rw [← add_one_mul, Nat.sub_add_cancel hp.out.one_lt.le]
      linarith
  have hJ_pos : 1 ≤ m / p ^ J :=
    Nat.div_pos (Nat.pow_log_le_self p hm) (Nat.pow_pos hp.out.pos)
  have h1 : (p - 1) * ∑ i ∈ Finset.Ico 1 (J + 1), m / p ^ i < m := by
    have := hrec J; omega
  have h2 : m ≤ (p - 1) * m := Nat.le_mul_of_pos_left m (Nat.sub_pos_of_lt hp.out.one_lt)
  exact Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h1 h2)

variable (p : ℕ) [hp : Fact p.Prime] (k : Type) [Field k] [CharP k p]

private def wittGamma (m : ℕ) : WittVector p k :=
  (↑((isUnit_natCast_witt p k (not_dvd_factCoprimePart p m)).unit⁻¹) : WittVector p k) *
    (p : WittVector p k) ^ (m - padicValNat p m.factorial)

private lemma factCoprimePart_mul_wittGamma (m : ℕ) :
    (factCoprimePart p m : WittVector p k) * wittGamma p k m =
      (p : WittVector p k) ^ (m - padicValNat p m.factorial) := by
  unfold wittGamma
  rw [← mul_assoc, IsUnit.mul_val_inv, one_mul]

private lemma factorial_mul_wittGamma (m : ℕ) :
    (m.factorial : WittVector p k) * wittGamma p k m = (p : WittVector p k) ^ m := by
  have hle : padicValNat p m.factorial ≤ m := by
    by_cases hm : m = 0
    · subst hm; simp
    · exact (padicValNat_factorial_lt p m hm).le
  rw [← factCoprimePart_mul_pow p m, Nat.cast_mul, Nat.cast_pow,
    mul_comm (factCoprimePart p m : WittVector p k), mul_assoc,
    factCoprimePart_mul_wittGamma, ← pow_add, Nat.add_sub_cancel' hle]

private lemma natCast_witt_ne_zero {n : ℕ} (hn : n ≠ 0) : (n : WittVector p k) ≠ 0 := by
  have hp0 : (p : WittVector p k) ≠ 0 := (WittVector.irreducible p).ne_zero
  let v := padicValNat p n
  have hfact : n / p ^ v * p ^ v = n := Nat.div_mul_cancel pow_padicValNat_dvd
  have hndvd : ¬ p ∣ n / p ^ v := not_dvd_div_pow_padicValNat p hn
  conv_lhs => rw [← hfact]
  rw [Nat.cast_mul, Nat.cast_pow]
  exact mul_ne_zero (isUnit_natCast_witt p k hndvd).ne_zero (pow_ne_zero v hp0)

private lemma wittGamma_zero : wittGamma p k 0 = 1 := by
  apply mul_left_cancel₀ (natCast_witt_ne_zero p k (Nat.factorial_ne_zero 0))
  rw [factorial_mul_wittGamma, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one]

private lemma wittGamma_one : wittGamma p k 1 = (p : WittVector p k) := by
  apply mul_left_cancel₀ (natCast_witt_ne_zero p k (Nat.factorial_ne_zero 1))
  rw [factorial_mul_wittGamma, pow_one, Nat.factorial_one, Nat.cast_one, one_mul]

private def wittDelta (m : ℕ) : WittVector p k :=
  (↑((isUnit_natCast_witt p k (not_dvd_factCoprimePart p m)).unit⁻¹) : WittVector p k) *
    (p : WittVector p k) ^ (m - padicValNat p m.factorial - 1)

private lemma wittGamma_eq_p_mul_wittDelta {m : ℕ} (hm : m ≠ 0) :
    wittGamma p k m = (p : WittVector p k) * wittDelta p k m := by
  have hlt := padicValNat_factorial_lt p m hm
  have hsplit : m - padicValNat p m.factorial = (m - padicValNat p m.factorial - 1) + 1 := by omega
  unfold wittGamma wittDelta
  conv_lhs => rw [hsplit, pow_succ]
  ring

private lemma wittGamma_mul (i j : ℕ) :
    wittGamma p k i * wittGamma p k j =
      ((i + j).choose i : WittVector p k) * wittGamma p k (i + j) := by
  apply mul_left_cancel₀ (natCast_witt_ne_zero p k
    (mul_ne_zero (Nat.factorial_ne_zero i) (Nat.factorial_ne_zero j)))
  have hch : (i + j).choose i * (i.factorial * j.factorial) = (i + j).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right i j)
    rwa [Nat.add_sub_cancel_left, mul_assoc] at h
  calc ((i.factorial * j.factorial : ℕ) : WittVector p k) * (wittGamma p k i * wittGamma p k j)
      = ((i.factorial : WittVector p k) * wittGamma p k i) *
          ((j.factorial : WittVector p k) * wittGamma p k j) := by push_cast; ring
    _ = (p : WittVector p k) ^ (i + j) := by
          rw [factorial_mul_wittGamma, factorial_mul_wittGamma, pow_add]
    _ = ((i + j).factorial : WittVector p k) * wittGamma p k (i + j) :=
          (factorial_mul_wittGamma p k (i + j)).symm
    _ = ((i.factorial * j.factorial : ℕ) : WittVector p k) *
          (((i + j).choose i : WittVector p k) * wittGamma p k (i + j)) := by
          rw [← hch]; push_cast; ring

private lemma wittGamma_comp {m r : ℕ} (hr : r ≠ 0) :
    wittGamma p k m * (wittDelta p k r) ^ m =
      (Nat.uniformBell m r : WittVector p k) * wittGamma p k (m * r) := by
  have hne : m.factorial * r.factorial ^ m ≠ 0 :=
    mul_ne_zero (Nat.factorial_ne_zero m) (pow_ne_zero m (Nat.factorial_ne_zero r))
  have hp_ne : (p : WittVector p k) ^ m ≠ 0 :=
    pow_ne_zero m (WittVector.irreducible p).ne_zero
  apply mul_left_cancel₀ hp_ne
  apply mul_left_cancel₀ (natCast_witt_ne_zero p k hne)
  have hbell : Nat.uniformBell m r * (m.factorial * r.factorial ^ m) = (m * r).factorial := by
    have h := Nat.uniformBell_mul_eq m hr
    linarith
  have hdelta : (p : WittVector p k) * ((r.factorial : WittVector p k) * wittDelta p k r) =
      (p : WittVector p k) ^ r := by
    rw [← mul_left_comm, ← wittGamma_eq_p_mul_wittDelta p k hr, factorial_mul_wittGamma]
  calc ((m.factorial * r.factorial ^ m : ℕ) : WittVector p k) *
        ((p : WittVector p k) ^ m * (wittGamma p k m * wittDelta p k r ^ m))
      = ((m.factorial : WittVector p k) * wittGamma p k m) *
          ((p : WittVector p k) * ((r.factorial : WittVector p k) * wittDelta p k r)) ^ m := by
          push_cast; ring
    _ = (p : WittVector p k) ^ m * (p : WittVector p k) ^ (m * r) := by
          rw [factorial_mul_wittGamma, hdelta, ← pow_mul, mul_comm r m]
    _ = (p : WittVector p k) ^ m *
          (((m * r).factorial : WittVector p k) * wittGamma p k (m * r)) := by
          rw [factorial_mul_wittGamma]
    _ = ((m.factorial * r.factorial ^ m : ℕ) : WittVector p k) *
          ((p : WittVector p k) ^ m *
            ((Nat.uniformBell m r : WittVector p k) * wittGamma p k (m * r))) := by
          rw [← hbell]; push_cast; ring

private def dividedPowersOfFlatTrunc (lvl : ℕ) {A : Type} [CommRing A] [Algebra (WittVector p k) A]
    (hpn : (p : A) ^ (lvl + 1) = 0)
    (hann : ∀ a : A, (p : A) * a = 0 → (p : A) ^ lvl ∣ a) :
    { dp : DividedPowers (Ideal.span {(p : A)}) //
      ∀ (m : ℕ) (a : A), dp.dpow m ((p : A) * a) =
        algebraMap (WittVector p k) A (wittGamma p k m) * a ^ m } := by
  classical
  have hwd : ∀ (m : ℕ) (a b : A), m ≠ 0 → (p : A) * a = (p : A) * b →
      algebraMap (WittVector p k) A (wittGamma p k m) * a ^ m =
        algebraMap (WittVector p k) A (wittGamma p k m) * b ^ m := by
    intro m a b hm hab
    obtain ⟨c, hc⟩ := hann (b - a) (by rw [mul_sub, hab, sub_self])
    rw [eq_add_of_sub_eq' hc, add_pow, Finset.mul_sum, Finset.sum_eq_single m]
    · simp
    · intro i hi hne
      have hlt : i < m := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hne
      have hle : lvl + 1 ≤ 1 + lvl * (m - i) := by
        have := Nat.mul_le_mul_left lvl (show 1 ≤ m - i by omega); omega
      have hzero : (p : A) * ((p : A) ^ lvl) ^ (m - i) = 0 := by
        rw [← pow_mul, show (p : A) * (p : A) ^ (lvl * (m - i)) =
          (p : A) ^ (1 + lvl * (m - i)) by rw [pow_add, pow_one],
          ← Nat.add_sub_of_le hle, pow_add, hpn, zero_mul]
      rw [wittGamma_eq_p_mul_wittDelta p k hm, map_mul, map_natCast, mul_pow]
      calc ((p : A) * algebraMap (WittVector p k) A (wittDelta p k m)) *
            (a ^ i * (((p : A) ^ lvl) ^ (m - i) * c ^ (m - i)) * (m.choose i : A))
          = ((p : A) * ((p : A) ^ lvl) ^ (m - i)) *
              (algebraMap (WittVector p k) A (wittDelta p k m) *
                a ^ i * c ^ (m - i) * (m.choose i : A)) := by ring
        _ = 0 := by rw [hzero, zero_mul]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m)) h
  let dp : ℕ → A → A := fun m x =>
    if hx : x ∈ Ideal.span {(p : A)} then
      if m = 0 then 1
      else algebraMap (WittVector p k) A (wittGamma p k m) *
        (Ideal.mem_span_singleton.mp hx).choose ^ m
    else 0
  have hdp_eq : ∀ (m : ℕ) (a : A),
      dp m ((p : A) * a) = algebraMap (WittVector p k) A (wittGamma p k m) * a ^ m := by
    intro m a
    have hx : (p : A) * a ∈ Ideal.span {(p : A)} := Ideal.mem_span_singleton.mpr ⟨a, rfl⟩
    by_cases hm : m = 0
    · subst hm; simp [dp, hx, wittGamma_zero]
    · simp only [dp, dif_pos hx, if_neg hm]
      exact hwd m _ a hm (Ideal.mem_span_singleton.mp hx).choose_spec.symm
  refine ⟨
    { dpow := dp
      dpow_null := fun hx => dif_neg hx
      dpow_zero := fun hx => by simp [dp, hx]
      dpow_one := fun hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [hdp_eq, wittGamma_one, map_natCast, pow_one]
      dpow_mem := fun {m x} hm hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [hdp_eq, wittGamma_eq_p_mul_wittDelta p k hm, map_mul, map_natCast, mul_assoc]
        exact Ideal.mem_span_singleton.mpr ⟨_, rfl⟩
      dpow_add := fun {m x y} hx hy => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hy
        rw [← mul_add, hdp_eq, add_pow, Finset.mul_sum,
          Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hle : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [hdp_eq, hdp_eq]
        have hgm := congr_arg (algebraMap (WittVector p k) A) (wittGamma_mul p k i (m - i))
        rw [Nat.add_sub_of_le hle, map_mul, map_mul, map_natCast] at hgm
        calc algebraMap (WittVector p k) A (wittGamma p k m) *
              (a ^ i * b ^ (m - i) * (m.choose i : A))
            = ((m.choose i : A) * algebraMap (WittVector p k) A (wittGamma p k m)) *
                (a ^ i * b ^ (m - i)) := by ring
          _ = (algebraMap (WittVector p k) A (wittGamma p k i) *
                algebraMap (WittVector p k) A (wittGamma p k (m - i))) *
                (a ^ i * b ^ (m - i)) := by rw [← hgm]
          _ = _ := by ring
      dpow_mul := fun {m c x} hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [mul_left_comm, hdp_eq, hdp_eq, mul_pow]; ring
      mul_dpow := fun {m r x} hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [hdp_eq, hdp_eq, hdp_eq]
        have hgm := congr_arg (algebraMap (WittVector p k) A) (wittGamma_mul p k m r)
        rw [map_mul, map_mul, map_natCast] at hgm
        rw [show (algebraMap (WittVector p k) A (wittGamma p k m) * a ^ m) *
            (algebraMap (WittVector p k) A (wittGamma p k r) * a ^ r) =
            (algebraMap (WittVector p k) A (wittGamma p k m) *
              algebraMap (WittVector p k) A (wittGamma p k r)) * a ^ (m + r) by
            rw [pow_add]; ring, hgm]; ring
      dpow_comp := fun {m r x} hr hx => by
        obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx
        rw [hdp_eq, wittGamma_eq_p_mul_wittDelta p k hr, map_mul, map_natCast, mul_assoc,
          hdp_eq, hdp_eq, mul_pow]
        have hgc := congr_arg (algebraMap (WittVector p k) A) (wittGamma_comp p k hr (m := m))
        rw [map_mul, map_mul, map_pow, map_natCast] at hgc
        rw [show algebraMap (WittVector p k) A (wittGamma p k m) *
            (algebraMap (WittVector p k) A (wittDelta p k r) ^ m * (a ^ r) ^ m) =
            (algebraMap (WittVector p k) A (wittGamma p k m) *
              algebraMap (WittVector p k) A (wittDelta p k r) ^ m) * a ^ (m * r) by
            rw [← pow_mul, mul_comm r m]; ring, hgc]; ring }, hdp_eq⟩

private lemma natCast_wittTrunc_ne_zero {N : ℕ} (hN : N ≠ 0) :
    (N : WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ (padicValNat p N + 1)}) ≠ 0 := by
  set lvl := padicValNat p N
  intro h0
  change Ideal.Quotient.mk _ (N : WittVector p k) = 0 at h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h0
  obtain ⟨w, hw⟩ := h0
  have hfact : N / p ^ lvl * p ^ lvl = N := Nat.div_mul_cancel pow_padicValNat_dvd
  have hndvd : ¬ p ∣ N / p ^ lvl := not_dvd_div_pow_padicValNat p hN
  have hu : IsUnit ((N / p ^ lvl : ℕ) : WittVector p k) := isUnit_natCast_witt p k hndvd
  have hp0 : (p : WittVector p k) ^ lvl ≠ 0 :=
    pow_ne_zero lvl (WittVector.irreducible p).ne_zero
  have heq : ((N / p ^ lvl : ℕ) : WittVector p k) = (p : WittVector p k) * w := by
    apply mul_right_cancel₀ hp0
    calc ((N / p ^ lvl : ℕ) : WittVector p k) * (p : WittVector p k) ^ lvl
        = ((N / p ^ lvl * p ^ lvl : ℕ) : WittVector p k) := by rw [Nat.cast_mul, Nat.cast_pow]
      _ = (N : WittVector p k) := by rw [hfact]
      _ = (p : WittVector p k) ^ (lvl + 1) * w := hw
      _ = ((p : WittVector p k) * w) * (p : WittVector p k) ^ lvl := by rw [pow_succ]; ring
  exact (WittVector.irreducible p).not_isUnit (isUnit_of_dvd_unit ⟨w, heq⟩ hu)

end WittGamma

section PullbackTilde

end PullbackTilde

private def pullbackSpecTildeIso {R S : CommRingCat.{0}} (φ : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map φ) ≅
      ModuleCat.extendScalars φ.hom ⋙ tilde.functor S :=
  (((tilde.adjunction (R := R)).comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map φ))).leftAdjointUniq
    (((ModuleCat.extendRestrictScalarsAdj φ.hom).comp (tilde.adjunction (R := S))).ofNatIsoRight
      (Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso φ).symm
        (TopCat.Sheaf.forget _ _ ⋙ (CategoryTheory.evaluation _ _).obj (.op ⊤)))))

private abbrev structMod (X : Scheme.{0}) : X.Modules :=
  SheafOfModules.unit.{0} X.ringCatSheaf

private def mkModHom {X : Scheme.{0}} (M N : X.Modules)
    (app : ∀ U : X.Opens, Γ(M, U) →+ Γ(N, U))
    (hsmul : ∀ (U : X.Opens) (r : Γ(X, U)) (m : Γ(M, U)), app U (r • m) = r • app U m)
    (hnat : ∀ {U V : X.Opens} (h : V ≤ U) (m : Γ(M, U)),
      app V ((M.presheaf.map (homOfLE h).op).hom m) =
        (N.presheaf.map (homOfLE h).op).hom (app U m)) :
    M ⟶ N :=
  { val :=
      { app := fun U =>
          ModuleCat.ofHom (R := X.ringCatSheaf.obj.obj U) (X := M.val.obj U) (Y := N.val.obj U)
            { toFun := fun m => app U.unop m
              map_add' := fun x y => (app U.unop).map_add x y
              map_smul' := fun r m => hsmul U.unop r m }
        naturality := fun {U V} i => by
          ext m
          change app V.unop ((M.presheaf.map i).hom m) =
            (N.presheaf.map i).hom (app U.unop m)
          have hi : i = (homOfLE (leOfHom i.unop)).op := rfl
          rw [hi]
          exact hnat (leOfHom i.unop) m } }

private lemma mkModHom_app {X : Scheme.{0}} (M N : X.Modules) (app hsmul hnat)
    (U : X.Opens) (m : Γ(M, U)) :
    (mkModHom M N app hsmul hnat).app U m = app U m := rfl

private def structPushMap {X Y : Scheme.{0}} (f : X ⟶ Y) :
    structMod Y ⟶ (Scheme.Modules.pushforward f).obj (structMod X) :=
  mkModHom _ _
    (fun U =>
      { toFun := fun r => (f.app U).hom r
        map_zero' := map_zero (f.app U).hom
        map_add' := map_add (f.app U).hom })
    (fun U r m => map_mul (f.app U).hom r m)
    (fun {_ _} h m => congr_arg (fun φ => φ.hom m) (f.naturality (homOfLE h).op))

private def structPushIso {X Y : Scheme.{0}} (e : X ≅ Y) :
    structMod Y ≅ (Scheme.Modules.pushforward e.hom).obj (structMod X) where
  hom := structPushMap e.hom
  inv := (Scheme.Modules.pushforward e.hom).map (structPushMap e.inv) ≫
    (Scheme.Modules.pushforwardComp e.inv e.hom).inv.app (structMod Y) ≫
    (Scheme.Modules.pushforwardCongr e.inv_hom_id).hom.app (structMod Y) ≫
    (Scheme.Modules.pushforwardId Y).hom.app (structMod Y)
  hom_inv_id := by
    apply Scheme.Modules.hom_ext; intro U; ext r
    rcases e with ⟨f, g, hfg, hgf⟩
    have hcomp := congr_arg (fun φ => φ.hom r) (Scheme.Hom.comp_app g f U).symm
    change (Y.presheaf.map _).hom ((g.app (f ⁻¹ᵁ U)).hom ((f.app U).hom r)) = r
    change (g.app (f ⁻¹ᵁ U)).hom ((f.app U).hom r) = ((g ≫ f).app U).hom r at hcomp
    rw [hcomp, Scheme.Hom.congr_app hgf U, Scheme.Hom.id_app]
    exact congr_arg (fun φ => φ.hom r)
      ((Y.presheaf.map_comp _ _).symm.trans (Y.presheaf.map_id (.op U)))
  inv_hom_id := by
    apply Scheme.Modules.hom_ext; intro U; ext r
    rcases e with ⟨f, g, hfg, hgf⟩
    change (f.app U).hom ((Y.presheaf.map _).hom ((g.app (f ⁻¹ᵁ U)).hom r)) = r
    have hle : U ≤ g ⁻¹ᵁ (f ⁻¹ᵁ U) := fun x hx => by
      change (g ≫ f).base x ∈ U; rwa [hgf]
    have h1 : (g.app (f ⁻¹ᵁ U) ≫ Y.presheaf.map (homOfLE hle).op) ≫ f.app U =
        𝟙 Γ(X, f ⁻¹ᵁ U) := by
      rw [Scheme.Hom.app_eq_appLE g, Scheme.Hom.appLE_map,
        Scheme.Hom.app_eq_appLE f, Scheme.Hom.appLE_comp_appLE]
      have hfg_app : (f ≫ g).appLE (f ⁻¹ᵁ U) (f ⁻¹ᵁ U) (fun x hx => by
          change (f ≫ g).base x ∈ f ⁻¹ᵁ U; rwa [hfg]) = 𝟙 _ := by
        have : ∀ (k : X ⟶ X) (_ : k = 𝟙 X) (e), k.appLE (f ⁻¹ᵁ U) (f ⁻¹ᵁ U) e = 𝟙 _ := by
          intro k hk e; subst hk
          rw [Scheme.Hom.appLE, Scheme.Hom.id_app]
          exact (Category.id_comp _).trans (X.presheaf.map_id _)
        exact this (f ≫ g) hfg _
      exact hfg_app
    exact congr_arg (fun φ => φ.hom r) h1

private def sqPushMap {T₁ T₂ S₁ S₂ : Scheme.{0}} (f : T₁ ⟶ T₂) (j₂ : S₂ ⟶ T₂) (j₁ : S₁ ⟶ T₁)
    (fW : S₁ ⟶ S₂) (hsq : fW ≫ j₂ = j₁ ≫ f) :
    (Scheme.Modules.pushforward j₂).obj (structMod S₂) ⟶
      (Scheme.Modules.pushforward f).obj ((Scheme.Modules.pushforward j₁).obj (structMod S₁)) :=
  mkModHom _ _
    (fun U =>
      let φ := (fW.appLE (j₂ ⁻¹ᵁ U) (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) (fun x (hx : (j₁ ≫ f).base x ∈ U) =>
        show (fW ≫ j₂).base x ∈ U by rw [hsq]; exact hx)).hom
      { toFun := fun m => φ m
        map_zero' := map_zero φ
        map_add' := map_add φ })
    (fun U r m => by
      let m' : Γ(S₂, j₂ ⁻¹ᵁ U) := m
      let φ := fW.appLE (j₂ ⁻¹ᵁ U) (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) (fun x (hx : (j₁ ≫ f).base x ∈ U) =>
        show (fW ≫ j₂).base x ∈ U by rw [hsq]; exact hx)
      change φ.hom ((j₂.app U).hom r * m') =
        (j₁.app (f ⁻¹ᵁ U)).hom ((f.app U).hom r) * φ.hom m'
      rw [map_mul]
      congr 1
      have hcomp : j₂.app U ≫ φ = f.app U ≫ j₁.app (f ⁻¹ᵁ U) := by
        have hl : j₂.app U ≫ φ = (fW ≫ j₂).appLE U (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U))
            (fun x (hx : (j₁ ≫ f).base x ∈ U) => by change (fW ≫ j₂).base x ∈ U; rwa [hsq]) := by
          rw [Scheme.Hom.app_eq_appLE j₂]; exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
        have hr : f.app U ≫ j₁.app (f ⁻¹ᵁ U) =
            (j₁ ≫ f).appLE U (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) (fun _ hx => hx) := by
          rw [← Scheme.Hom.comp_app, Scheme.Hom.app_eq_appLE]; rfl
        have hcg : ∀ (k₁ k₂ : S₁ ⟶ T₂) (_ : k₁ = k₂) (e₁ e₂),
            k₁.appLE U (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) e₁ = k₂.appLE U (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U)) e₂ := by
          intro k₁ k₂ hk _ _; subst hk; rfl
        exact hl.trans ((hcg _ _ hsq _ _).trans hr.symm)
      exact congr_arg (fun ψ => ψ.hom r) hcomp)
    (fun {U V} h m => by
      let m' : Γ(S₂, j₂ ⁻¹ᵁ U) := m
      have heq : S₂.presheaf.map (homOfLE (fun _ (hx : _ ∈ j₂ ⁻¹ᵁ V) => h hx)).op ≫
          fW.appLE (j₂ ⁻¹ᵁ V) (j₁ ⁻¹ᵁ (f ⁻¹ᵁ V))
            (fun x (hx : (j₁ ≫ f).base x ∈ V) => by change (fW ≫ j₂).base x ∈ V; rwa [hsq]) =
          fW.appLE (j₂ ⁻¹ᵁ U) (j₁ ⁻¹ᵁ (f ⁻¹ᵁ U))
            (fun x (hx : (j₁ ≫ f).base x ∈ U) => by change (fW ≫ j₂).base x ∈ U; rwa [hsq]) ≫
          S₁.presheaf.map (homOfLE (fun _ (hx : _ ∈ j₁ ⁻¹ᵁ (f ⁻¹ᵁ V)) => h hx)).op :=
        (fW.map_appLE _ _).trans (fW.appLE_map _ _).symm
      exact congr_arg (fun ψ => ψ.hom m') heq)

private def bcMap {T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₂) (W₂ : T₂.Opens) (W₁ : T₁.Opens)
    (hW : W₁ = f ⁻¹ᵁ W₂) :
    (Scheme.Modules.pullback f).obj ((Scheme.Modules.pushforward W₂.ι).obj (structMod W₂)) ⟶
      (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁) :=
  ((Scheme.Modules.pullbackPushforwardAdjunction f).homEquiv _ _).symm
    (sqPushMap f W₂.ι W₁.ι (T₁.homOfLE hW.le ≫ f ∣_ W₂) (by simp))

private lemma adj_comp_unit_map {C₁ C₂ C₃ : Type 1} [Category.{0} C₁] [Category.{0} C₂]
    [Category.{0} C₃] {L₁ : C₂ ⥤ C₁} {R₁ : C₁ ⥤ C₂} {L₂ : C₃ ⥤ C₂} {R₂ : C₂ ⥤ C₃}
    (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) {X₃ : C₃} {X₂ : C₂} {X₁ : C₁}
    (u : L₂.obj X₃ ⟶ X₂) (v : L₁.obj X₂ ⟶ X₁) :
    (a₂.comp a₁).unit.app X₃ ≫ (R₁ ⋙ R₂).map (L₁.map u ≫ v) =
      (a₂.homEquiv X₃ X₂) u ≫ R₂.map ((a₁.homEquiv X₂ X₁) v) := by
  simp only [Adjunction.comp_unit_app, Adjunction.homEquiv_unit, Functor.comp_map,
    Functor.map_comp, Category.assoc]
  congr 1
  have h1 : a₁.unit.app (L₂.obj X₃) ≫ (R₁.map (L₁.map u) ≫ R₁.map v) =
      u ≫ a₁.unit.app X₂ ≫ R₁.map v := by
    rw [← Category.assoc, a₁.unit_naturality u, Category.assoc]
  rw [← R₂.map_comp (R₁.map (L₁.map u)), ← R₂.map_comp, h1, R₂.map_comp, R₂.map_comp]

private lemma adj_unit_map_comp {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {L : C ⥤ D} {R : D ⥤ C} (ad : L ⊣ R) {X₁ X₂ : C} {Y : D}
    (u : X₁ ⟶ X₂) (v : L.obj X₂ ⟶ Y) :
    ad.unit.app X₁ ≫ R.map (L.map u ≫ v) = u ≫ ad.unit.app X₂ ≫ R.map v := by
  rw [Functor.map_comp, ← Category.assoc, ad.unit_naturality u, Category.assoc]

private lemma adj_unit_map_symm {C D : Type 1} [Category.{0} C] [Category.{0} D]
    {L : C ⥤ D} {R : D ⥤ C} (ad : L ⊣ R) {X₁ X₂ : C} {Y : D}
    (u : X₁ ⟶ X₂) (v : X₂ ⟶ R.obj Y) :
    ad.unit.app X₁ ≫ R.map (L.map u ≫ (ad.homEquiv X₂ Y).symm v) = u ≫ v := by
  rw [Functor.map_comp, ← Category.assoc, ad.unit_naturality u, Category.assoc]
  exact congr_arg (u ≫ ·) ((ad.homEquiv X₂ Y).apply_symm_apply v)

private lemma bcMap_id {T : Scheme.{0}} (f : T ⟶ T) (W : T.Opens) (hf : f = 𝟙 T)
    (hW : W = f ⁻¹ᵁ W) :
    bcMap f W W hW =
      (Scheme.Modules.pullbackCongr hf).hom.app _ ≫
        (Scheme.Modules.pullbackId T).hom.app _ := by
  subst hf
  let M := (Scheme.Modules.pushforward W.ι).obj (structMod W)
  let adj := Scheme.Modules.pullbackPushforwardAdjunction (𝟙 T)
  apply (adj.homEquiv M M).injective
  have h1 : (adj.homEquiv M M)
      ((Scheme.Modules.pullbackCongr (rfl : 𝟙 T = 𝟙 T)).hom.app M ≫
        (Scheme.Modules.pullbackId T).hom.app M) =
      (Scheme.Modules.pushforwardId T).inv.app M := by
    have hc := congr_app (Scheme.Modules.conjugateEquiv_pullbackId_hom T) M
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp, Adjunction.homEquiv_unit]
    rw [← hc, conjugateEquiv_apply_app]
    simp [adj]
  rw [h1, bcMap, Equiv.apply_symm_apply]
  apply Scheme.Modules.hom_ext; intro U; ext r
  have hcapp : ∀ {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (h : f₁ = f₂) (U : Y.Opens) (V : X.Opens)
      (e₁ e₂), f₁.appLE U V e₁ = f₂.appLE U V e₂ := by
    intro X Y f₁ f₂ h _ _ _ _; subst h; rfl
  have hid : T.homOfLE hW.le ≫ (𝟙 T) ∣_ W = 𝟙 W.toScheme := by
    rw [← cancel_mono W.ι, Category.assoc, morphismRestrict_ι, ← Category.assoc,
      Scheme.homOfLE_ι, Category.comp_id, Category.id_comp]
  let r' : Γ(W, W.ι ⁻¹ᵁ U) := r
  have hid_app : (T.homOfLE hW.le ≫ (𝟙 T) ∣_ W).appLE (W.ι ⁻¹ᵁ U) (W.ι ⁻¹ᵁ ((𝟙 T) ⁻¹ᵁ U))
      (fun x (hx : (W.ι ≫ 𝟙 T).base x ∈ U) => by
        change ((T.homOfLE hW.le ≫ (𝟙 T) ∣_ W) ≫ W.ι).base x ∈ U; rwa [hid, Category.id_comp]) =
      𝟙 Γ(W, W.ι ⁻¹ᵁ U) := by
    have hstep := hcapp hid (W.ι ⁻¹ᵁ U) (W.ι ⁻¹ᵁ U)
      (fun x (hx : (W.ι ≫ 𝟙 T).base x ∈ U) => by
        change ((T.homOfLE hW.le ≫ (𝟙 T) ∣_ W) ≫ W.ι).base x ∈ U; rwa [hid, Category.id_comp])
      (fun _ hx => hx)
    exact hstep.trans (by
      change Scheme.Hom.app (𝟙 W.toScheme) (W.ι ⁻¹ᵁ U) ≫ W.toScheme.presheaf.map _ = _
      rw [Scheme.Hom.id_app]
      exact (Category.id_comp _).trans (W.toScheme.presheaf.map_id _))
  exact congr_arg (fun ψ => ψ.hom r') hid_app

private lemma bcMap_comp {T₁ T₂ T₃ : Scheme.{0}} (f : T₁ ⟶ T₂) (g : T₂ ⟶ T₃) (θ : T₁ ⟶ T₃)
    (hθ : θ = f ≫ g) (W₃ : T₃.Opens) (W₂ : T₂.Opens) (W₁ : T₁.Opens)
    (hW₂ : W₂ = g ⁻¹ᵁ W₃) (hW₁ : W₁ = f ⁻¹ᵁ W₂) (hWθ : W₁ = θ ⁻¹ᵁ W₃) :
    bcMap θ W₃ W₁ hWθ =
      (Scheme.Modules.pullbackCongr hθ).hom.app _ ≫
        (Scheme.Modules.pullbackComp f g).inv.app _ ≫
        (Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫
        bcMap f W₂ W₁ hW₁ := by
  subst hθ
  let M₃ := (Scheme.Modules.pushforward W₃.ι).obj (structMod W₃)
  let M₂ := (Scheme.Modules.pushforward W₂.ι).obj (structMod W₂)
  let M₁ := (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁)
  let adjf := Scheme.Modules.pullbackPushforwardAdjunction f
  let adjg := Scheme.Modules.pullbackPushforwardAdjunction g
  let adjfg := Scheme.Modules.pullbackPushforwardAdjunction (f ≫ g)
  apply (adjfg.homEquiv M₃ M₁).injective
  have hrhs : (adjfg.homEquiv M₃ M₁)
      ((Scheme.Modules.pullbackCongr (rfl : f ≫ g = f ≫ g)).hom.app M₃ ≫
        (Scheme.Modules.pullbackComp f g).inv.app M₃ ≫
        (Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁) =
      (adjg.homEquiv M₃ M₂) (bcMap g W₃ W₂ hW₂) ≫
        (Scheme.Modules.pushforward g).map ((adjf.homEquiv M₂ M₁) (bcMap f W₂ W₁ hW₁)) ≫
        (Scheme.Modules.pushforwardComp f g).hom.app M₁ := by
    simp only [Scheme.Modules.pullbackCongr, eqToIso_refl, Iso.refl_hom, NatTrans.id_app,
      Category.id_comp, Adjunction.homEquiv_unit]
    have hunit : adjfg.unit.app M₃ ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullbackComp f g).inv.app M₃) =
        (adjg.comp adjf).unit.app M₃ ≫
          (Scheme.Modules.pushforwardComp f g).hom.app
            ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj M₃) := by
      have h1 := unit_conjugateEquiv (adjg.comp adjf) adjfg
        (Scheme.Modules.pullbackComp f g).inv M₃
      rw [Scheme.Modules.conjugateEquiv_pullbackComp_inv f g] at h1
      exact h1.symm
    have hnat1 : (Scheme.Modules.pushforwardComp f g).hom.app
          ((Scheme.Modules.pullback g ⋙ Scheme.Modules.pullback f).obj M₃) ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁) =
        (Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).map
          ((Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁) ≫
          (Scheme.Modules.pushforwardComp f g).hom.app M₁ :=
      ((Scheme.Modules.pushforwardComp f g).hom.naturality
        ((Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁)).symm
    have hstep1 : adjfg.unit.app M₃ ≫
        (Scheme.Modules.pushforward (f ≫ g)).map
          ((Scheme.Modules.pullbackComp f g).inv.app M₃ ≫
            ((Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁)) =
        (adjg.comp adjf).unit.app M₃ ≫
          ((Scheme.Modules.pushforward f ⋙ Scheme.Modules.pushforward g).map
              ((Scheme.Modules.pullback f).map (bcMap g W₃ W₂ hW₂) ≫ bcMap f W₂ W₁ hW₁) ≫
            (Scheme.Modules.pushforwardComp f g).hom.app M₁) := by
      rw [Functor.map_comp, ← Category.assoc, hunit, Category.assoc, hnat1]
    have hstep2 := adj_comp_unit_map adjf adjg (bcMap g W₃ W₂ hW₂) (bcMap f W₂ W₁ hW₁)
    rw [hstep1, ← Category.assoc, hstep2, Adjunction.homEquiv_unit, Adjunction.homEquiv_unit,
      Category.assoc]
  rw [hrhs]
  have hbcg := ((adjg.homEquiv M₃ M₂).apply_symm_apply
    (sqPushMap g W₃.ι W₂.ι (T₂.homOfLE hW₂.le ≫ g ∣_ W₃) (by simp)))
  have hbcf := ((adjf.homEquiv M₂ M₁).apply_symm_apply
    (sqPushMap f W₂.ι W₁.ι (T₁.homOfLE hW₁.le ≫ f ∣_ W₂) (by simp)))
  rw [show (adjg.homEquiv M₃ M₂) (bcMap g W₃ W₂ hW₂) = _ from hbcg,
    show (adjf.homEquiv M₂ M₁) (bcMap f W₂ W₁ hW₁) = _ from hbcf,
    bcMap, Equiv.apply_symm_apply]
  apply Scheme.Modules.hom_ext; intro U; ext r
  have hfg : (T₁.homOfLE hW₁.le ≫ f ∣_ W₂) ≫ (T₂.homOfLE hW₂.le ≫ g ∣_ W₃) =
      T₁.homOfLE hWθ.le ≫ (f ≫ g) ∣_ W₃ := by
    rw [← cancel_mono W₃.ι]
    simp only [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
    rw [← Category.assoc (f ∣_ W₂), morphismRestrict_ι, Category.assoc, Scheme.homOfLE_ι_assoc]
  have hcapp : ∀ {X Y : Scheme.{0}} {f₁ f₂ : X ⟶ Y} (_ : f₁ = f₂) (U : Y.Opens) (V : X.Opens)
      (e₁ e₂), f₁.appLE U V e₁ = f₂.appLE U V e₂ := by
    intro X Y f₁ f₂ h _ _ _ _; subst h; rfl
  let r' : Γ(W₃, W₃.ι ⁻¹ᵁ U) := r
  have heq := (Scheme.Hom.appLE_comp_appLE
    (T₁.homOfLE hW₁.le ≫ f ∣_ W₂) (T₂.homOfLE hW₂.le ≫ g ∣_ W₃)
    (W₃.ι ⁻¹ᵁ U) (W₂.ι ⁻¹ᵁ (g ⁻¹ᵁ U)) (W₁.ι ⁻¹ᵁ (f ⁻¹ᵁ (g ⁻¹ᵁ U)))
    (fun x (hx : (W₂.ι ≫ g).base x ∈ U) => by
      change ((T₂.homOfLE hW₂.le ≫ g ∣_ W₃) ≫ W₃.ι).base x ∈ U
      rwa [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc])
    (fun x (hx : (W₁.ι ≫ f).base x ∈ g ⁻¹ᵁ U) => by
      change ((T₁.homOfLE hW₁.le ≫ f ∣_ W₂) ≫ W₂.ι).base x ∈ g ⁻¹ᵁ U
      rwa [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc])).trans
    (hcapp hfg (W₃.ι ⁻¹ᵁ U) (W₁.ι ⁻¹ᵁ ((f ≫ g) ⁻¹ᵁ U)) _
      (fun x (hx : (W₁.ι ≫ (f ≫ g)).base x ∈ U) => by
        change ((T₁.homOfLE hWθ.le ≫ (f ≫ g) ∣_ W₃) ≫ W₃.ι).base x ∈ U
        rwa [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]))
  exact congr_arg (fun ψ => ψ.hom r') heq.symm

private lemma isIso_bcMap_of_isOpenImmersion {S T : Scheme.{0}} (i : S ⟶ T) [IsOpenImmersion i]
    (W : T.Opens) (W' : S.Opens) (hW : W' = i ⁻¹ᵁ W) :
    IsIso (bcMap i W W' hW) := by
  let M := (Scheme.Modules.pushforward W.ι).obj (structMod W)
  let N := (Scheme.Modules.pushforward W'.ι).obj (structMod W')
  let e : (Scheme.Modules.restrictFunctor i).obj M ≅ (Scheme.Modules.pullback i).obj M :=
    (Scheme.Modules.restrictFunctorIsoPullback i).app M
  suffices h : IsIso (e.hom ≫ bcMap i W W' hW) by
    have : bcMap i W W' hW = e.inv ≫ (e.hom ≫ bcMap i W W' hW) := by simp
    rw [this]; infer_instance
  rw [Scheme.Modules.Hom.isIso_iff_isIso_app]
  intro U
  have heq : e.hom ≫ bcMap i W W' hW =
      ((Scheme.Modules.restrictAdjunction i).homEquiv M N).symm
        (sqPushMap i W.ι W'.ι (S.homOfLE hW.le ≫ i ∣_ W) (by simp)) := by
    apply ((Scheme.Modules.restrictAdjunction i).homEquiv M N).injective
    rw [Equiv.apply_symm_apply]
    have hcomp : ((Scheme.Modules.restrictAdjunction i).homEquiv M N) (e.hom ≫ bcMap i W W' hW) =
        ((Scheme.Modules.pullbackPushforwardAdjunction i).homEquiv M N) (bcMap i W W' hW) := by
      simp [e, Scheme.Modules.restrictFunctorIsoPullback, Adjunction.homEquiv_unit]
    rw [hcomp, bcMap, Equiv.apply_symm_apply]
  rw [heq]
  let iW : W'.toScheme ⟶ W.toScheme := S.homOfLE hW.le ≫ i ∣_ W
  have : IsOpenImmersion iW := inferInstance
  have hiW_sq : iW ≫ W.ι = W'.ι ≫ i := by
    rw [Category.assoc, morphismRestrict_ι, Scheme.homOfLE_ι_assoc]
  have himg : iW ''ᵁ (W'.ι ⁻¹ᵁ U) = W.ι ⁻¹ᵁ (i ''ᵁ U) := by
    ext ⟨x, hxW⟩
    constructor
    · rintro ⟨⟨y, hyW'⟩, hyU, hyx⟩
      have h1 : (iW ≫ W.ι).base ⟨y, hyW'⟩ = x := congr_arg Subtype.val hyx
      rw [hiW_sq] at h1
      exact ⟨y, hyU, h1⟩
    · rintro ⟨y, hyU, rfl⟩
      have hyW' : y ∈ W' := by rw [hW]; exact hxW
      refine ⟨⟨y, hyW'⟩, hyU, Subtype.ext ?_⟩
      change (iW ≫ W.ι).base ⟨y, hyW'⟩ = i.base y
      rw [hiW_sq]; rfl
  let fIso : Γ(W, W.ι ⁻¹ᵁ (i ''ᵁ U)) ≅ Γ(W', W'.ι ⁻¹ᵁ U) :=
    W.toScheme.presheaf.mapIso (eqToIso himg).op ≪≫ iW.appIso (W'.ι ⁻¹ᵁ U)
  let sq : M ⟶ (Scheme.Modules.pushforward i).obj N := sqPushMap i W.ι W'.ι iW hiW_sq
  have happ : ∀ r : Γ((Scheme.Modules.restrictFunctor i).obj M, U),
      (((Scheme.Modules.restrictAdjunction i).homEquiv M N).symm sq).app U r =
        fIso.hom.hom (((M.restrictAppIso i U).hom).hom r) := by
    intro r
    rw [Adjunction.homEquiv_counit, Scheme.Modules.Hom.comp_app]
    have hmap : (((Scheme.Modules.restrictFunctor i).map sq).app U) r =
        (((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).inv.hom
          (sq.app (i ''ᵁ U) ((M.restrictAppIso i U).hom.hom r)) := rfl
    change (((Scheme.Modules.restrictAdjunction i).counit.app N).app U)
      ((((Scheme.Modules.restrictFunctor i).map sq).app U) r) = _
    rw [hmap, Scheme.Modules.restrictAdjunction_counit_app_app]
    have hcancel := ConcreteCategory.congr_hom
      (((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).inv_hom_id
      (sq.app (i ''ᵁ U) ((M.restrictAppIso i U).hom.hom r))
    change (N.presheaf.map _).hom
      ((((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).hom.hom
        ((((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).inv.hom _)) = _
    change (((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).hom.hom
      ((((Scheme.Modules.pushforward i).obj N).restrictAppIso i U).inv.hom _) = _ at hcancel
    rw [hcancel]
    let x0 : Γ(W, W.ι ⁻¹ᵁ (i ''ᵁ U)) := (M.restrictAppIso i U).hom.hom r
    have hfiso : fIso.hom = iW.appLE (W.ι ⁻¹ᵁ (i ''ᵁ U)) (W'.ι ⁻¹ᵁ U)
        (by intro z hz; rw [← himg]; exact ⟨z, hz, rfl⟩) := by
      change W.toScheme.presheaf.map (eqToHom himg).op ≫ (iW.appIso (W'.ι ⁻¹ᵁ U)).hom = _
      rw [Scheme.Hom.appIso_hom', show eqToHom himg = homOfLE himg.le from rfl,
        Scheme.Hom.map_appLE]
    rw [hfiso]
    have hle1 : W'.ι ⁻¹ᵁ (i ⁻¹ᵁ (i ''ᵁ U)) ≤ iW ⁻¹ᵁ (W.ι ⁻¹ᵁ (i ''ᵁ U)) :=
      fun z (hz : (W'.ι ≫ i).base z ∈ i ''ᵁ U) =>
        show (iW ≫ W.ι).base z ∈ i ''ᵁ U by rwa [hiW_sq]
    have hle2 : W'.ι ⁻¹ᵁ U ≤ W'.ι ⁻¹ᵁ (i ⁻¹ᵁ (i ''ᵁ U)) :=
      fun z (hz : z.1 ∈ U) => (⟨z.1, hz, rfl⟩ : i.base z.1 ∈ i ''ᵁ U)
    exact congr_arg (fun ψ => ψ.hom x0) (iW.appLE_map hle1 (homOfLE hle2).op)
  let gInv : Γ(N, U) ⟶ Γ((Scheme.Modules.restrictFunctor i).obj M, U) :=
    AddCommGrpCat.ofHom
      { toFun := fun s => fIso.inv.hom s
        map_zero' := map_zero fIso.inv.hom
        map_add' := map_add fIso.inv.hom } ≫ (M.restrictAppIso i U).inv
  refine ⟨⟨gInv, ?_, ?_⟩⟩
  · ext r
    change (M.restrictAppIso i U).inv.hom (fIso.inv.hom
      ((((Scheme.Modules.restrictAdjunction i).homEquiv M N).symm sq).app U r)) = r
    rw [happ]
    have h0 := congr_arg (fun ψ => ψ.hom ((M.restrictAppIso i U).hom.hom r)) fIso.hom_inv_id
    change fIso.inv.hom (fIso.hom.hom _) = _ at h0
    rw [h0]
    exact ConcreteCategory.congr_hom (M.restrictAppIso i U).hom_inv_id r
  · ext s
    let s' : Γ(W', W'.ι ⁻¹ᵁ U) := s
    change (((Scheme.Modules.restrictAdjunction i).homEquiv M N).symm sq).app U
      ((M.restrictAppIso i U).inv.hom (fIso.inv.hom s')) = s'
    rw [happ]
    have h1 := ConcreteCategory.congr_hom (M.restrictAppIso i U).inv_hom_id (fIso.inv.hom s')
    rw [show (M.restrictAppIso i U).hom.hom ((M.restrictAppIso i U).inv.hom (fIso.inv.hom s')) =
      fIso.inv.hom s' from h1]
    exact congr_arg (fun ψ => ψ.hom s') fIso.inv_hom_id

private lemma isIso_fromTildeΓ_specBasicOpenPush (A : CommRingCat.{0}) (a : A) :
    let U : (Spec A).Opens := PrimeSpectrum.basicOpen a
    IsIso ((Scheme.Modules.pushforward U.ι).obj (structMod U)).fromTildeΓ := by
  intro U
  have hUeq : (Spec A).basicOpen ((Scheme.ΓSpecIso A).inv.hom a) = U :=
    basicOpen_eq_of_affine a
  have hU : IsAffineOpen U :=
    hUeq ▸ (isAffineOpen_top (Spec A)).basicOpen ((Scheme.ΓSpecIso A).inv.hom a)
  let Rloc : CommRingCat.{0} := Γ(Spec A, U)
  let φ : A ⟶ Rloc := (Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op
  have hφ : Spec.map φ = hU.isoSpec.inv ≫ U.ι := by
    rw [hU.isoSpec_inv_ι]
    have h1 : (Spec Rloc).toSpecΓ ≫ Spec.map ((Scheme.ΓSpecIso A).inv ≫ hU.fromSpec.appTop) =
        hU.fromSpec := by
      rw [Spec.map_comp, ← Category.assoc, ← Scheme.toSpecΓ_naturality hU.fromSpec,
        Category.assoc, toSpecΓ_SpecMap_ΓSpecIso_inv A, Category.comp_id]
    have h2 : (Spec Rloc).toSpecΓ ≫ Spec.map (Scheme.ΓSpecIso Rloc).inv = 𝟙 (Spec Rloc) :=
      toSpecΓ_SpecMap_ΓSpecIso_inv Rloc
    have h3 : Spec.map ((Scheme.ΓSpecIso A).inv ≫ hU.fromSpec.appTop ≫
        (Scheme.ΓSpecIso Rloc).hom) = hU.fromSpec := by
      have h2' : (Spec Rloc).toSpecΓ = Spec.map (Scheme.ΓSpecIso Rloc).hom := by
        rw [← Category.id_comp (Spec.map (Scheme.ΓSpecIso Rloc).hom), ← h2, Category.assoc,
          ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.comp_id]
      rw [h2', ← Spec.map_comp, Category.assoc] at h1
      exact h1
    have happ : hU.fromSpec.appTop ≫ (Scheme.ΓSpecIso Rloc).hom =
        (Spec A).presheaf.map (homOfLE le_top).op := by
      change hU.fromSpec.app ⊤ ≫ (Scheme.ΓSpecIso Rloc).hom = _
      rw [IsAffineOpen.fromSpec_app_of_le hU ⊤ (le_top : U ≤ ⊤)]
      have htail : (Spec Rloc).presheaf.map
          (homOfLE (fun _ _ => trivial : hU.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op ≫
          (Scheme.ΓSpecIso Rloc).hom = (Scheme.ΓSpecIso Rloc).hom := by
        change (Spec Rloc).presheaf.map (𝟙 (.op ⊤)) ≫ _ = _
        rw [(Spec Rloc).presheaf.map_id, Category.id_comp]
      have htail : (Spec Rloc).presheaf.map
          (homOfLE (le_top : hU.fromSpec ⁻¹ᵁ ⊤ ≤ ⊤)).op = 𝟙 Γ(Spec Rloc, ⊤) :=
        (Spec Rloc).presheaf.map_id (.op ⊤)
      exact congr_arg (· ≫ (Scheme.ΓSpecIso Rloc).hom)
        (congr_arg ((Spec A).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op ≫ ·)
          (congr_arg ((Scheme.ΓSpecIso Rloc).inv ≫ ·) htail)) |>.trans
        (by simp only [Category.comp_id, Category.assoc, Iso.inv_hom_id])
    rw [← h3, show φ = (Scheme.ΓSpecIso A).inv ≫ hU.fromSpec.appTop ≫ (Scheme.ΓSpecIso Rloc).hom
      by rw [happ]]
  let M : (Spec A).Modules := (Scheme.Modules.pushforward U.ι).obj (structMod U)
  let M' : (Spec A).Modules :=
    (Scheme.Modules.pushforward (Spec.map φ)).obj (structMod (Spec Rloc))
  have hM' : IsIso M'.fromTildeΓ :=
    isIso_fromTildeΓ_pushforward (R := A) (S := Rloc) (φ := φ) (structMod (Spec Rloc))
  let eM : M' ≅ M :=
    (Scheme.Modules.pushforwardCongr hφ).app (structMod (Spec Rloc)) ≪≫
      (Scheme.Modules.pushforwardComp hU.isoSpec.inv U.ι).app (structMod (Spec Rloc)) ≪≫
      (Scheme.Modules.pushforward U.ι).mapIso (structPushIso hU.isoSpec.symm).symm
  have hqc' : M'.IsQuasicoherent := (isQuasicoherent_iff_isIso_fromTildeΓ M').mpr hM'
  have hqc : M.IsQuasicoherent :=
    ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _) eM hqc'
  exact (isQuasicoherent_iff_isIso_fromTildeΓ M).mp hqc

private lemma isLocalizationAway_of_equiv {R S T : Type} [CommRing R] [CommRing S] [CommRing T]
    (r : R) (f : R →+* S) (g : R →+* T) (e : S ≃+* T) (he : ∀ x, e (f x) = g x)
    (hS : @IsLocalization.Away R _ r S _ f.toAlgebra) :
    @IsLocalization.Away R _ r T _ g.toAlgebra := by
  let _ := f.toAlgebra
  let _ := g.toAlgebra
  exact
    { map_units := fun s => by
        change IsUnit (g s); rw [← he s]
        exact (@IsLocalization.map_units R _ (Submonoid.powers r) S _ f.toAlgebra hS s).map
          e.toRingHom
      surj := fun z => by
        obtain ⟨p, hp⟩ :=
          @IsLocalization.surj R _ (Submonoid.powers r) S _ f.toAlgebra hS (e.symm z)
        refine ⟨p, e.symm.injective ?_⟩
        change e.symm (z * g p.2) = e.symm (g p.1)
        rw [map_mul, ← he p.2, ← he p.1, RingEquiv.symm_apply_apply, RingEquiv.symm_apply_apply]
        exact hp
      exists_of_eq := fun {x y} hxy =>
        @IsLocalization.exists_of_eq R _ (Submonoid.powers r) S _ f.toAlgebra hS x y
          (e.injective (by change e (f x) = e (f y); rw [he x, he y]; exact hxy)) }

private lemma isLocalizationAway_of_baseEquiv {R R' S : Type}
    [CommRing R] [CommRing R'] [CommRing S]
    (r : R) (e : R ≃+* R') [Algebra R' S] [hS : IsLocalization.Away (e r) S] :
    @IsLocalization.Away R _ r S _ ((algebraMap R' S).comp e.toRingHom).toAlgebra := by
  let f : R →+* S := (algebraMap R' S).comp e.toRingHom
  let _ := f.toAlgebra
  exact
    { map_units := fun s => by
        obtain ⟨n, hsn⟩ := s.2
        change r ^ n = (s : R) at hsn
        change IsUnit (algebraMap R' S (e s))
        rw [← hsn, map_pow, map_pow]
        exact (IsLocalization.map_units S
          (⟨e r, ⟨1, pow_one _⟩⟩ : Submonoid.powers (e r))).pow n
      surj := fun z => by
        obtain ⟨p, hp⟩ := IsLocalization.surj (M := Submonoid.powers (e r)) z
        obtain ⟨n, hsn⟩ := p.2.2
        change e r ^ n = (p.2 : R') at hsn
        refine ⟨(e.symm p.1, ⟨r ^ n, ⟨n, rfl⟩⟩), ?_⟩
        change z * algebraMap R' S (e (r ^ n)) = algebraMap R' S (e (e.symm p.1))
        rwa [map_pow, hsn, RingEquiv.apply_symm_apply]
      exists_of_eq := fun {x y} hxy => by
        obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers (e r))
          (x := e x) (y := e y) hxy
        obtain ⟨n, hsn⟩ := s.2
        change e r ^ n = (s : R') at hsn
        refine ⟨⟨r ^ n, ⟨n, rfl⟩⟩, e.injective ?_⟩
        change (s : R') * e x = (s : R') * e y at hs
        rwa [map_mul, map_mul, map_pow, hsn] }

private lemma specBasicOpen_isLocalization (R : CommRingCat.{0}) (r : R) (V : (Spec R).Opens)
    (hV : V = ⊤) :
    let UR : (Spec R).Opens := PrimeSpectrum.basicOpen r
    @IsLocalization.Away R _ r Γ(UR, UR.ι ⁻¹ᵁ V) _
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op ≫
        UR.ι.app V).hom.toAlgebra := by
  intro UR
  subst hV
  let e0 : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  let D0 : (Spec R).Opens := (Spec R).basicOpen (e0 r)
  have _ : IsLocalization.Away (e0 r) Γ(Spec R, D0) :=
    (isAffineOpen_top (Spec R)).isLocalization_basicOpen (e0 r)
  have h1 := isLocalizationAway_of_baseEquiv (S := Γ(Spec R, D0)) r e0
  have hUR_img : UR.ι ''ᵁ (UR.ι ⁻¹ᵁ ⊤) = D0 := by
    rw [show D0 = UR from basicOpen_eq_of_affine r]; ext x
    exact ⟨fun ⟨y, _, hy⟩ => hy ▸ y.2, fun hx => ⟨⟨x, hx⟩, trivial, rfl⟩⟩
  let eR : Γ(Spec R, D0) ≃+* Γ(UR, UR.ι ⁻¹ᵁ ⊤) :=
    (((Spec R).presheaf.mapIso (eqToIso hUR_img).op) ≪≫
      UR.ι.appIso (UR.ι ⁻¹ᵁ ⊤)).commRingCatIsoToRingEquiv
  refine isLocalizationAway_of_equiv r _ _ eR (fun s => ?_) h1
  have hmap1 : (Spec R).presheaf.map (eqToHom hUR_img).op ≫ (UR.ι.appIso (UR.ι ⁻¹ᵁ ⊤)).hom =
      UR.ι.appLE D0 (UR.ι ⁻¹ᵁ ⊤) (fun z hz => by rw [← hUR_img]; exact ⟨z, hz, rfl⟩) := by
    rw [Scheme.Hom.appIso_hom', show eqToHom hUR_img = homOfLE hUR_img.le from rfl,
      Scheme.Hom.map_appLE]
  have hmap2 : (Spec R).presheaf.map (homOfLE (le_top : D0 ≤ ⊤)).op ≫
      ((Spec R).presheaf.map (eqToHom hUR_img).op ≫ (UR.ι.appIso (UR.ι ⁻¹ᵁ ⊤)).hom) =
      (Spec R).presheaf.map (homOfLE le_top).op ≫ UR.ι.app ⊤ := by
    rw [hmap1, Scheme.Hom.map_appLE, Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE]
  exact congr_arg (fun ψ => ((Scheme.ΓSpecIso R).inv ≫ ψ).hom s) hmap2

private lemma bijective_baseChange_localizationAway {A B : Type} [CommRing A] [CommRing B]
    [Algebra A B] (a : A) {La Lb : Type} [CommRing La] [Algebra A La]
    [IsLocalization.Away a La] [CommRing Lb] [Algebra B Lb]
    [IsLocalization.Away (algebraMap A B a) Lb]
    (ψ : La →+* Lb) (hψ : ψ.comp (algebraMap A La) = (algebraMap B Lb).comp (algebraMap A B))
    (fwd : TensorProduct A B La → Lb)
    (hfwd_add : ∀ x y, fwd (x + y) = fwd x + fwd y)
    (hfwd_zero : fwd 0 = 0)
    (hfwd_tmul : ∀ (b : B) (y : La), fwd (b ⊗ₜ[A] y) = algebraMap B Lb b * ψ y) :
    Function.Bijective fwd := by
  let α : A →+* B := algebraMap A B
  let toT : B →+* TensorProduct A B La := Algebra.TensorProduct.includeLeftRingHom
  have hunit : IsUnit (toT (α a)) := by
    have heq : toT (α a) = (1 : B) ⊗ₜ[A] algebraMap A La a := by
      change α a ⊗ₜ[A] (1 : La) = 1 ⊗ₜ[A] algebraMap A La a
      rw [show α a = a • (1 : B) by rw [Algebra.smul_def, mul_one],
        TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    rw [heq]
    exact isUnit_iff_exists_inv.mpr ⟨1 ⊗ₜ[A] IsLocalization.Away.invSelf (S := La) a, by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one,
        IsLocalization.Away.mul_invSelf (S := La) a]; rfl⟩
  let invFun : Lb →+* TensorProduct A B La := IsLocalization.Away.lift (α a) hunit
  have hleft : ∀ z : TensorProduct A B La, invFun (fwd z) = z := by
    intro z
    refine TensorProduct.induction_on z (by rw [hfwd_zero, map_zero]) (fun b y => ?_)
      (fun x y hx hy => by rw [hfwd_add, map_add, hx, hy])
    obtain ⟨r, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers a) y
    obtain ⟨n, hsn⟩ := s.2
    change a ^ n = (s : A) at hsn
    have hψmk : ψ (IsLocalization.mk' La r s) * algebraMap B Lb (α a) ^ n =
        algebraMap B Lb (α r) := by
      have h1 : algebraMap B Lb (α a) ^ n = ψ (algebraMap A La s) := by
        rw [← map_pow, ← map_pow, hsn]
        exact (RingHom.congr_fun hψ s).symm
      rw [h1, ← map_mul, IsLocalization.mk'_spec La r s]
      exact RingHom.congr_fun hψ r
    have hinv_mk : invFun (ψ (IsLocalization.mk' La r s)) =
        (1 : B) ⊗ₜ[A] IsLocalization.mk' La r s := by
      apply (hunit.pow n).mul_left_injective
      have hlift_pow : toT (α a) ^ n = invFun (algebraMap B Lb (α a) ^ n) := by
        rw [← map_pow toT, ← map_pow (algebraMap B Lb),
          IsLocalization.Away.lift_eq (x := α a) hunit (α a ^ n)]
      have hre : invFun (ψ (IsLocalization.mk' La r s)) * toT (α a) ^ n =
          toT (α r) := by
        rw [hlift_pow, ← map_mul, hψmk, IsLocalization.Away.lift_eq (x := α a) hunit (α r)]
      have heq0 : ∀ u : A, toT (α u) = (1 : B) ⊗ₜ[A] algebraMap A La u := fun u => by
        change α u ⊗ₜ[A] (1 : La) = _
        rw [show α u = u • (1 : B) by rw [Algebra.smul_def, mul_one],
          TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
      have hre2 : ((1 : B) ⊗ₜ[A] IsLocalization.mk' La r s) * toT (α a) ^ n = toT (α r) := by
        rw [← map_pow, ← map_pow, hsn, heq0 s, heq0 r, Algebra.TensorProduct.tmul_mul_tmul,
          mul_one, IsLocalization.mk'_spec La r s]
      exact hre.trans hre2.symm
    rw [hfwd_tmul, map_mul, IsLocalization.Away.lift_eq (x := α a) hunit b, hinv_mk]
    change (b ⊗ₜ[A] (1 : La)) * (1 ⊗ₜ[A] _) = _
    rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
  have hright : ∀ w : Lb, fwd (invFun w) = w := by
    intro w
    obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers (α a)) w
    obtain ⟨n, hsn⟩ := s.2
    change (α a) ^ n = (s : B) at hsn
    apply ((IsLocalization.Away.algebraMap_isUnit (S := Lb) (α a)).pow n).mul_left_injective
    have hspec : IsLocalization.mk' Lb b s * algebraMap B Lb (α a) ^ n = algebraMap B Lb b := by
      rw [← map_pow, hsn]; exact IsLocalization.mk'_spec Lb b s
    have hfwd_mul : ∀ z : TensorProduct A B La,
        fwd (z * toT (α a) ^ n) = fwd z * algebraMap B Lb (α a) ^ n := by
      intro z
      refine TensorProduct.induction_on z (by rw [zero_mul, hfwd_zero, zero_mul]) (fun c y => ?_)
        (fun x y hx hy => by rw [add_mul, hfwd_add, hfwd_add, hx, hy, add_mul])
      have hpow : toT (α a) ^ n = (α a ^ n) ⊗ₜ[A] (1 : La) := by
        rw [← map_pow]; rfl
      rw [hpow, Algebra.TensorProduct.tmul_mul_tmul, mul_one, hfwd_tmul, hfwd_tmul, map_mul,
        map_pow]
      ring
    change fwd (invFun (IsLocalization.mk' Lb b s)) * algebraMap B Lb (α a) ^ n =
      IsLocalization.mk' Lb b s * algebraMap B Lb (α a) ^ n
    have hlift_pow : toT (α a) ^ n = invFun (algebraMap B Lb (α a) ^ n) := by
      rw [← map_pow toT, ← map_pow (algebraMap B Lb),
        IsLocalization.Away.lift_eq (x := α a) hunit (α a ^ n)]
    rw [hspec, ← hfwd_mul, hlift_pow, ← map_mul, hspec,
      IsLocalization.Away.lift_eq (x := α a) hunit b]
    change fwd (b ⊗ₜ[A] 1) = _
    rw [hfwd_tmul, map_one, mul_one]
  exact Function.bijective_iff_has_inverse.mpr ⟨invFun, hleft, hright⟩

private lemma isIso_bcMap_spec {A B : CommRingCat.{0}} (α : A ⟶ B) (a : A) :
    IsIso (bcMap (Spec.map α) (PrimeSpectrum.basicOpen a : (Spec A).Opens)
      (PrimeSpectrum.basicOpen (α.hom a) : (Spec B).Opens)
      (PrimeSpectrum.comap_basicOpen α.hom a).symm) := by
  let UA : (Spec A).Opens := PrimeSpectrum.basicOpen a
  let UB : (Spec B).Opens := PrimeSpectrum.basicOpen (α.hom a)
  let MA : (Spec A).Modules := (Scheme.Modules.pushforward UA.ι).obj (structMod UA)
  let MB : (Spec B).Modules := (Scheme.Modules.pushforward UB.ι).obj (structMod UB)
  have hMA : IsIso MA.fromTildeΓ := isIso_fromTildeΓ_specBasicOpenPush A a
  have hMB : IsIso MB.fromTildeΓ := isIso_fromTildeΓ_specBasicOpenPush B (α.hom a)
  let srcIso : tilde ((ModuleCat.extendScalars α.hom).obj (moduleSpecΓFunctor.obj MA)) ≅
      (Scheme.Modules.pullback (Spec.map α)).obj MA :=
    ((pullbackSpecTildeIso α).symm.app (moduleSpecΓFunctor.obj MA)) ≪≫
      (Scheme.Modules.pullback (Spec.map α)).mapIso (@asIso _ _ _ _ MA.fromTildeΓ hMA)
  let tgtIso : MB ≅ tilde (moduleSpecΓFunctor.obj MB) := (@asIso _ _ _ _ MB.fromTildeΓ hMB).symm
  let θ := srcIso.hom ≫ bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm ≫
    tgtIso.hom
  suffices IsIso θ by
    have heq : bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm =
        srcIso.inv ≫ θ ≫ tgtIso.inv := by simp [θ]
    rw [heq]; infer_instance
  let β := tilde.fullyFaithfulFunctor.preimage θ
  have hθ : θ = (tilde.functor B).map β := (tilde.fullyFaithfulFunctor.map_preimage θ).symm
  rw [hθ]
  suffices hbij : Function.Bijective β.hom by
    have hβiso : IsIso β := (ConcreteCategory.isIso_iff_bijective β).mpr hbij
    exact Functor.map_isIso (tilde.functor B) β
  let fU : UB.toScheme ⟶ UA.toScheme :=
    (Spec B).homOfLE (PrimeSpectrum.comap_basicOpen α.hom a).symm.le ≫ (Spec.map α) ∣_ UA
  have hfU_sq : fU ≫ UA.ι = UB.ι ≫ Spec.map α := by
    have hle : UB ≤ (Spec.map α) ⁻¹ᵁ UA := (PrimeSpectrum.comap_basicOpen α.hom a).symm.le
    calc ((Spec B).homOfLE hle ≫ (Spec.map α) ∣_ UA) ≫ UA.ι
        = (Spec B).homOfLE hle ≫ ((Spec.map α) ∣_ UA ≫ UA.ι) := Category.assoc _ _ _
      _ = (Spec B).homOfLE hle ≫ (((Spec.map α) ⁻¹ᵁ UA).ι ≫ Spec.map α) := by
            rw [morphismRestrict_ι]
      _ = ((Spec B).homOfLE hle ≫ ((Spec.map α) ⁻¹ᵁ UA).ι) ≫ Spec.map α :=
            (Category.assoc _ _ _).symm
      _ = UB.ι ≫ Spec.map α := by rw [Scheme.homOfLE_ι]
  let ψ : Γ(UA, UA.ι ⁻¹ᵁ ⊤) →+* Γ(UB, UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) :=
    (fU.appLE (UA.ι ⁻¹ᵁ ⊤) (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) (fun _ _ => trivial)).hom
  let fA : A →+* Γ(UA, UA.ι ⁻¹ᵁ ⊤) :=
    ((Scheme.ΓSpecIso A).inv ≫ (Spec A).presheaf.map (homOfLE le_top).op ≫ UA.ι.app ⊤).hom
  let fB : B →+* Γ(UB, UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) :=
    ((Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE le_top).op ≫
      UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤)).hom
  let algAB : Algebra A B := α.hom.toAlgebra
  let tmulAB (b : B) (y : moduleSpecΓFunctor.obj MA) :
      (ModuleCat.extendScalars α.hom).obj (moduleSpecΓFunctor.obj MA) :=
    @TensorProduct.tmul A _ B (moduleSpecΓFunctor.obj MA) _ _ algAB.toModule _ b y
  have hβ_tmul : ∀ (b : B) (y : moduleSpecΓFunctor.obj MA),
      β.hom (tmulAB b y) = fB b * ψ y := by
    intro b y
    have hlin : β.hom (tmulAB b y) = b • β.hom (tmulAB 1 y) := by
      rw [← map_smul]; congr 1
      change tmulAB b y = tmulAB (b * 1) y; rw [mul_one]
    have h1 : β.hom (tmulAB 1 y) = (sqPushMap (Spec.map α) UA.ι UB.ι fU hfU_sq).app ⊤ y := by
      let adjL := (tilde.adjunction (R := A)).comp
        (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map α))
      let adjR := ((ModuleCat.extendRestrictScalarsAdj α.hom).comp
        (tilde.adjunction (R := B))).ofNatIsoRight
        (Functor.isoWhiskerRight (pushforwardCompModulesSpecToSheafIso α).symm
          (TopCat.Sheaf.forget _ _ ⋙ (CategoryTheory.evaluation _ _).obj (.op ⊤)))
      have heq_adj : (adjR.homEquiv (moduleSpecΓFunctor.obj MA) MB)
          ((tilde.functor B).map β ≫ tgtIso.inv) =
          (adjL.homEquiv (moduleSpecΓFunctor.obj MA) MB)
            ((Scheme.Modules.pullback (Spec.map α)).map MA.fromTildeΓ ≫
              bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm) := by
        have h1' : (tilde.functor B).map β ≫ tgtIso.inv =
            (adjR.leftAdjointUniq adjL).hom.app (moduleSpecΓFunctor.obj MA) ≫
              (Scheme.Modules.pullback (Spec.map α)).map MA.fromTildeΓ ≫
              bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm := by
          have hcancel : tgtIso.hom ≫ tgtIso.inv = 𝟙 _ := tgtIso.hom_inv_id
          rw [← hθ]
          change (srcIso.hom ≫ bcMap _ _ _ _ ≫ tgtIso.hom) ≫ tgtIso.inv = _
          rw [Category.assoc, Category.assoc, hcancel, Category.comp_id]
          rfl
        rw [h1', Adjunction.homEquiv_unit, Functor.map_comp, ← Category.assoc,
          Adjunction.unit_leftAdjointUniq_hom_app adjR adjL (moduleSpecΓFunctor.obj MA)]
        rfl
      have hval := ConcreteCategory.congr_hom heq_adj y
      have hlhs : ((adjR.homEquiv (moduleSpecΓFunctor.obj MA) MB)
          ((tilde.functor B).map β ≫ tgtIso.inv)).hom y = β.hom (tmulAB 1 y) := by
        have htb : (tilde.adjunction (R := B)).homEquiv _ MB
            ((tilde.functor B).map β ≫ MB.fromTildeΓ) =
            β ≫ (tilde.adjunction (R := B)).unit.app (moduleSpecΓFunctor.obj MB) ≫
              moduleSpecΓFunctor.map MB.fromTildeΓ :=
          adj_unit_map_comp (tilde.adjunction (R := B)) β MB.fromTildeΓ
        have htri : (tilde.adjunction (R := B)).unit.app (moduleSpecΓFunctor.obj MB) ≫
            moduleSpecΓFunctor.map MB.fromTildeΓ = 𝟙 _ :=
          (tilde.adjunction (R := B)).right_triangle_components MB
        exact ConcreteCategory.congr_hom
          (htb.trans (by rw [htri]; exact Category.comp_id β)) (tmulAB 1 y)
      have hrhs : ((adjL.homEquiv (moduleSpecΓFunctor.obj MA) MB)
          ((Scheme.Modules.pullback (Spec.map α)).map MA.fromTildeΓ ≫
            bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm)).hom y =
          (sqPushMap (Spec.map α) UA.ι UB.ι fU hfU_sq).app ⊤ y := by
        let sq0 := sqPushMap (Spec.map α) UA.ι UB.ι fU hfU_sq
        have h2 : (adjL.homEquiv (moduleSpecΓFunctor.obj MA) MB)
            ((Scheme.Modules.pullback (Spec.map α)).map MA.fromTildeΓ ≫
              bcMap (Spec.map α) UA UB (PrimeSpectrum.comap_basicOpen α.hom a).symm) =
            moduleSpecΓFunctor.map sq0 := by
          have hgen : ∀ {C₁ C₂ C₃ : Type 1} [Category.{0} C₁] [Category.{0} C₂]
              [Category.{0} C₃] {L₁ : C₁ ⥤ C₂} {R₁ : C₂ ⥤ C₁} {L₂ : C₂ ⥤ C₃} {R₂ : C₃ ⥤ C₂}
              (a₁ : L₁ ⊣ R₁) (a₂ : L₂ ⊣ R₂) {X : C₂} {Y : C₃} (v : X ⟶ R₂.obj Y),
              ((a₁.comp a₂).homEquiv (R₁.obj X) Y)
                (L₂.map (a₁.counit.app X) ≫ (a₂.homEquiv X Y).symm v) = R₁.map v := by
            intro C₁ C₂ C₃ _ _ _ L₁ R₁ L₂ R₂ a₁ a₂ X Y v
            have hinner : (a₂.homEquiv (L₁.obj (R₁.obj X)) Y)
                (L₂.map (a₁.counit.app X) ≫ (a₂.homEquiv X Y).symm v) =
                a₁.counit.app X ≫ v := by
              rw [Adjunction.homEquiv_unit]
              exact adj_unit_map_symm a₂ (a₁.counit.app X) v
            simp only [Adjunction.comp_homEquiv, Equiv.trans_apply]
            rw [hinner, Adjunction.homEquiv_unit, R₁.map_comp, ← Category.assoc,
              a₁.right_triangle_components, Category.id_comp]
          exact hgen (tilde.adjunction (R := A))
            (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map α)) sq0
        rw [h2]; rfl
      exact hlhs.symm.trans (hval.trans hrhs)
    rw [hlin, h1]
    rfl
  have hψ : ψ.comp fA = fB.comp α.hom := by
    ext r
    change ((Scheme.ΓSpecIso A).inv ≫ ((Spec A).presheaf.map (homOfLE le_top).op ≫
      UA.ι.app ⊤ ≫ fU.appLE _ _ _)).hom r =
      (α ≫ (Scheme.ΓSpecIso B).inv ≫ (Spec B).presheaf.map (homOfLE le_top).op ≫
        UB.ι.app _).hom r
    have h1 : UA.ι.app ⊤ ≫
        fU.appLE (UA.ι ⁻¹ᵁ ⊤) (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) (fun _ _ => trivial) =
        (Spec.map α).app ⊤ ≫ UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤) := by
      have hl : UA.ι.app ⊤ ≫
          fU.appLE (UA.ι ⁻¹ᵁ ⊤) (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) (fun _ _ => trivial) =
          (fU ≫ UA.ι).appLE ⊤ (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) (fun _ _ => trivial) := by
        rw [Scheme.Hom.app_eq_appLE UA.ι]; exact Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _
      have hr : (Spec.map α).app ⊤ ≫ UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤) =
          (UB.ι ≫ Spec.map α).appLE ⊤ (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) (fun _ _ => trivial) := by
        rw [← Scheme.Hom.comp_app, Scheme.Hom.app_eq_appLE]; rfl
      have hcg : ∀ (k₁ k₂ : UB.toScheme ⟶ Spec A) (_ : k₁ = k₂) (e₁ e₂),
          k₁.appLE ⊤ (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) e₁ =
            k₂.appLE ⊤ (UB.ι ⁻¹ᵁ ((Spec.map α) ⁻¹ᵁ ⊤)) e₂ := by
        intro k₁ k₂ hk _ _; subst hk; rfl
      exact hl.trans ((hcg _ _ hfU_sq _ _).trans hr.symm)
    have h2 : (Spec A).presheaf.map (homOfLE (le_top : (⊤ : (Spec A).Opens) ≤ ⊤)).op = 𝟙 _ :=
      (Spec A).presheaf.map_id _
    have h3 : (Spec B).presheaf.map
        (homOfLE (le_top : ((Spec.map α) ⁻¹ᵁ ⊤) ≤ ⊤)).op ≫ UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤) =
        UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤) := by
      change (Spec B).presheaf.map (𝟙 (.op ⊤)) ≫ _ = _
      rw [(Spec B).presheaf.map_id]
      exact Category.id_comp _
    have hnat : (Scheme.ΓSpecIso A).inv ≫ (Spec.map α).appTop =
        α ≫ (Scheme.ΓSpecIso B).inv := by
      rw [← cancel_mono (Scheme.ΓSpecIso B).hom, Category.assoc, Category.assoc, Iso.inv_hom_id,
        Category.comp_id, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
    rw [h1, h2, Category.id_comp, h3]
    exact congr_arg (fun ψ => (ψ ≫ UB.ι.app ((Spec.map α) ⁻¹ᵁ ⊤)).hom r) hnat
  exact @bijective_baseChange_localizationAway A B _ _ algAB a _ _ _ fA.toAlgebra
    (specBasicOpen_isLocalization A a ⊤ rfl) _ fB.toAlgebra
    (specBasicOpen_isLocalization B (α.hom a) ((Spec.map α) ⁻¹ᵁ ⊤) rfl)
    ψ hψ β.hom (map_add β.hom) (map_zero β.hom) hβ_tmul

private def HasLocallyBasicOpen {T : Scheme.{0}} (W : T.Opens) : Prop :=
  ∀ t : T, ∃ (V : T.Opens), t ∈ V ∧ IsAffineOpen V ∧ ∃ a : Γ(T, V), V ⊓ W = T.basicOpen a

private lemma isQuasicoherent_of_hasLocallyBasicOpen {T : Scheme.{0}} (W : T.Opens)
    (hW : HasLocallyBasicOpen W) :
    SheafOfModules.IsQuasicoherent ((Scheme.Modules.pushforward W.ι).obj (structMod W)) := by
  let M : T.Modules := (Scheme.Modules.pushforward W.ι).obj (structMod W)
  choose V htV hVaff a ha using hW
  have presIso : ∀ {X : Scheme.{0}} {N₁ N₂ : SheafOfModules.{0} X.ringCatSheaf} (e : N₁ ≅ N₂),
      SheafOfModules.Presentation N₁ → SheafOfModules.Presentation N₂ :=
    fun e P => SheafOfModules.Presentation.ofIsIso e.hom P
  have mapOverQc : ∀ (U : T.Opens) {N : SheafOfModules.{0} U.toScheme.ringCatSheaf}
      (P : SheafOfModules.Presentation N)
      (G : SheafOfModules.{0} U.toScheme.ringCatSheaf ⥤
        SheafOfModules.{0} (T.ringCatSheaf.over U))
      [Limits.PreservesColimitsOfSize.{0, 0} G]
      (η : SheafOfModules.unit _ ≅ G.obj (SheafOfModules.unit _)),
      SheafOfModules.IsQuasicoherent (G.obj N) :=
    fun _ {_} P G _ η => (SheafOfModules.Presentation.map P G η).isQuasicoherent
  have hqc_over : ∀ t : T, SheafOfModules.IsQuasicoherent (M.over (V t)) := by
    intro t
    let it : Spec Γ(T, V t) ⟶ T := (hVaff t).fromSpec
    have hpre : it ⁻¹ᵁ W = PrimeSpectrum.basicOpen (a t) := by
      have h1 : it ⁻¹ᵁ (V t ⊓ W) = it ⁻¹ᵁ W := by
        ext x
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        change x ∈ it ⁻¹ᵁ V t
        have : it.base x ∈ it.opensRange := ⟨x, rfl⟩
        rwa [(hVaff t).opensRange_fromSpec] at this
      rw [← h1, ha t, IsAffineOpen.fromSpec_preimage_basicOpen]
    let Ut : (Spec Γ(T, V t)).Opens := PrimeSpectrum.basicOpen (a t)
    have hbc_iso : IsIso (bcMap it W Ut hpre.symm) :=
      isIso_bcMap_of_isOpenImmersion it W Ut hpre.symm
    let Nt : (Spec Γ(T, V t)).Modules := (Scheme.Modules.pushforward Ut.ι).obj (structMod Ut)
    let eIt : Nt ≅ (Scheme.Modules.pullback it).obj M :=
      (@asIso _ _ _ _ (bcMap it W Ut hpre.symm) hbc_iso).symm
    have hit_eq : (hVaff t).isoSpec.hom ≫ it = (V t).ι := by
      change (hVaff t).isoSpec.hom ≫ (hVaff t).fromSpec = (V t).ι
      rw [← (hVaff t).isoSpec_inv_ι, Iso.hom_inv_id_assoc]
    let F := (Scheme.Modules.overEquiv (V t)).inverse
    have hFcolim : Limits.PreservesColimitsOfSize.{0, 0} F :=
      Adjunction.leftAdjoint_preservesColimits (Scheme.Modules.overEquiv (V t)).symm.toAdjunction
    let hFO : SheafOfModules.unit _ ≅ F.obj (structMod (V t)) :=
      (Scheme.Modules.overEquiv (V t)).unitIso.app (SheafOfModules.unit _) ≪≫
        F.mapIso ((Scheme.Modules.overFunctorEquiv (V t)).app (structMod T) ≪≫
          Scheme.Modules.restrictUnitIso (V t).ι)
    let eOver : F.obj ((Scheme.Modules.restrictFunctor (V t).ι).obj M) ≅ M.over (V t) :=
      F.mapIso ((Scheme.Modules.overFunctorEquiv (V t)).app M).symm ≪≫
        ((Scheme.Modules.overEquiv (V t)).unitIso.app (M.over (V t))).symm
    have hFq : SheafOfModules.IsQuasicoherent
        (F.obj ((Scheme.Modules.restrictFunctor (V t).ι).obj M)) := by
      let eNt : tilde (moduleSpecΓFunctor.obj Nt) ≅ Nt :=
        @asIso _ _ _ _ Nt.fromTildeΓ (isIso_fromTildeΓ_specBasicOpenPush Γ(T, V t) (a t))
      let kerSub : Submodule Γ(T, V t)
          (↑(Set.univ : Set (moduleSpecΓFunctor.obj Nt)) →₀ Γ(T, V t)) :=
        LinearMap.ker (Finsupp.linearCombination Γ(T, V t) Subtype.val)
      let Pt0 : (tilde (moduleSpecΓFunctor.obj Nt)).Presentation :=
        presentationTilde (moduleSpecΓFunctor.obj Nt) Set.univ (by rw [Submodule.span_univ])
          (kerSub : Set _) (Submodule.span_eq kerSub)
      let eItR : tilde (moduleSpecΓFunctor.obj Nt) ≅
          (Scheme.Modules.restrictFunctor it).obj M :=
        eNt ≪≫ eIt ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback it).app M).symm
      let Pit : ((Scheme.Modules.restrictFunctor it).obj M).Presentation := presIso eItR Pt0
      let eRes : (Scheme.Modules.restrictFunctor (hVaff t).isoSpec.hom).obj
          ((Scheme.Modules.restrictFunctor it).obj M) ≅
          (Scheme.Modules.restrictFunctor (V t).ι).obj M :=
        ((Scheme.Modules.restrictFunctorComp (hVaff t).isoSpec.hom it).app M).symm ≪≫
          (Scheme.Modules.restrictFunctorCongr hit_eq).app M
      let PV : ((Scheme.Modules.restrictFunctor (V t).ι).obj M).Presentation :=
        presIso eRes (Scheme.Modules.presentationRestrict (hVaff t).isoSpec.hom Pit)
      exact @mapOverQc (V t) _ PV F hFcolim hFO
    exact ObjectProperty.prop_of_iso (SheafOfModules.isQuasicoherent _) eOver hFq
  have hcov : (Opens.grothendieckTopology T).CoversTop V :=
    (Opens.coversTop_iff (U := V)).mpr
      (top_le_iff.mp fun t _ => TopologicalSpace.Opens.mem_iSup.mpr ⟨t, htV t⟩)
  exact (SheafOfModules.QuasicoherentData.bind M V hcov
    fun t => (hqc_over t).nonempty_quasicoherentData.some).isQuasicoherent

private lemma isIso_bcMap_of_hasLocallyBasicOpen {T₁ T₂ : Scheme.{0}} (f : T₁ ⟶ T₂)
    (W₂ : T₂.Opens) (W₁ : T₁.Opens) (hW : W₁ = f ⁻¹ᵁ W₂) (hloc : HasLocallyBasicOpen W₂) :
    IsIso (bcMap f W₂ W₁ hW) := by
  let ψ := bcMap f W₂ W₁ hW
  let src := (Scheme.Modules.pullback f).obj
    ((Scheme.Modules.pushforward W₂.ι).obj (structMod W₂))
  let tgt := (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁)
  suffices IsIso ((Scheme.Modules.toPresheaf T₁).map ψ) from
    isIso_of_reflects_iso ψ (Scheme.Modules.toPresheaf T₁)
  let ψsh : (⟨src.presheaf, src.isSheaf⟩ : TopCat.Sheaf Ab T₁) ⟶
      ⟨tgt.presheaf, tgt.isSheaf⟩ := { hom := (Scheme.Modules.toPresheaf T₁).map ψ }
  have hstalk_all : ∀ x : T₁, IsIso ((TopCat.Presheaf.stalkFunctor Ab x).map ψsh.hom) := by
    intro x
    obtain ⟨V₂, hxV₂, hV₂, a, ha⟩ := hloc (f.base x)
    obtain ⟨V₁, hV₁, hxV₁, hV₁_le⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp T₁.isBasis_affineOpens)
        (show x ∈ f ⁻¹ᵁ V₂ from hxV₂)
    let i₂ : Spec Γ(T₂, V₂) ⟶ T₂ := hV₂.fromSpec
    have hV₁' : IsAffineOpen V₁ := hV₁
    let i₁ : Spec Γ(T₁, V₁) ⟶ T₁ := hV₁'.fromSpec
    let α : Γ(T₂, V₂) ⟶ Γ(T₁, V₁) := f.appLE V₂ V₁ hV₁_le
    have hcomm : i₁ ≫ f = Spec.map α ≫ i₂ :=
      (IsAffineOpen.SpecMap_appLE_fromSpec f hV₂ hV₁ hV₁_le).symm
    have hpre₂ : i₂ ⁻¹ᵁ W₂ = PrimeSpectrum.basicOpen a := by
      have h1 : i₂ ⁻¹ᵁ (V₂ ⊓ W₂) = i₂ ⁻¹ᵁ W₂ := by
        ext z
        refine ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
        have : i₂.base z ∈ i₂.opensRange := ⟨z, rfl⟩
        rwa [hV₂.opensRange_fromSpec] at this
      rw [← h1, ha, IsAffineOpen.fromSpec_preimage_basicOpen]
    let UA : (Spec Γ(T₂, V₂)).Opens := PrimeSpectrum.basicOpen a
    let UB : (Spec Γ(T₁, V₁)).Opens := PrimeSpectrum.basicOpen (α.hom a)
    have hα_pre : (Spec.map α) ⁻¹ᵁ UA = UB := PrimeSpectrum.comap_basicOpen α.hom a
    have hpre₁ : i₁ ⁻¹ᵁ W₁ = UB := by
      rw [hW, ← Scheme.Hom.comp_preimage, hcomm, Scheme.Hom.comp_preimage,
        show i₂ ⁻¹ᵁ W₂ = UA from hpre₂, hα_pre]
    have hpre12 : UB = (i₁ ≫ f) ⁻¹ᵁ W₂ := by
      rw [Scheme.Hom.comp_preimage, ← hW, hpre₁]
    have hbc₁ := bcMap_comp i₁ f (i₁ ≫ f) rfl W₂ W₁ UB hW hpre₁.symm hpre12
    have hbc₂ := bcMap_comp (Spec.map α) i₂ (i₁ ≫ f) hcomm W₂ UA UB hpre₂.symm hα_pre.symm hpre12
    have : IsIso (bcMap i₂ W₂ UA hpre₂.symm) := isIso_bcMap_of_isOpenImmersion i₂ W₂ UA hpre₂.symm
    have : IsIso (bcMap (Spec.map α) UA UB hα_pre.symm) := isIso_bcMap_spec α a
    have : IsIso (bcMap (i₁ ≫ f) W₂ UB hpre12) := by rw [hbc₂]; infer_instance
    have : IsIso (bcMap i₁ W₁ UB hpre₁.symm) := isIso_bcMap_of_isOpenImmersion i₁ W₁ UB hpre₁.symm
    have : IsIso ((Scheme.Modules.pullback i₁).map ψ) := by
      have heq : (Scheme.Modules.pullback i₁).map ψ =
          (Scheme.Modules.pullbackComp i₁ f).hom.app _ ≫
            (Scheme.Modules.pullbackCongr (rfl : i₁ ≫ f = i₁ ≫ f)).inv.app _ ≫
            bcMap (i₁ ≫ f) W₂ UB hpre12 ≫
            inv (bcMap i₁ W₁ UB hpre₁.symm) := by
        rw [hbc₁]; simp [ψ]
      rw [heq]; infer_instance
    have : IsIso ((Scheme.Modules.restrictFunctor i₁).map ψ) := by
      have heq : (Scheme.Modules.restrictFunctor i₁).map ψ =
          ((Scheme.Modules.restrictFunctorIsoPullback i₁).app _).hom ≫
            (Scheme.Modules.pullback i₁).map ψ ≫
            ((Scheme.Modules.restrictFunctorIsoPullback i₁).app _).inv := by
        simp
      rw [heq]; infer_instance
    obtain ⟨z, rfl⟩ : x ∈ Set.range i₁.base := by
      change x ∈ i₁.opensRange; rwa [hV₁.opensRange_fromSpec]
    have hstalk := (Scheme.Modules.restrictStalkNatIso i₁ z).hom.naturality ψ
    have hcomp_iso : IsIso (((Scheme.Modules.restrictStalkNatIso i₁ z).hom.app src) ≫
        (Scheme.Modules.toPresheaf T₁ ⋙ TopCat.Presheaf.stalkFunctor Ab (i₁.base z)).map ψ) := by
      rw [← hstalk]
      exact @IsIso.comp_isIso _ _ _ _ _ _ _
        (Functor.map_isIso (Scheme.Modules.toPresheaf _ ⋙ TopCat.Presheaf.stalkFunctor Ab z)
          ((Scheme.Modules.restrictFunctor i₁).map ψ)) inferInstance
    exact @IsIso.of_isIso_comp_left _ _ _ _ _
      ((Scheme.Modules.restrictStalkNatIso i₁ z).hom.app src)
      ((TopCat.Presheaf.stalkFunctor Ab (i₁.base z)).map ((Scheme.Modules.toPresheaf T₁).map ψ))
      inferInstance hcomp_iso
  obtain ⟨invψ, h1, h2⟩ := (TopCat.Presheaf.isIso_of_stalkFunctor_map_iso ψsh).out
  exact ⟨⟨invψ.hom, congr_arg (fun φ => φ.hom) h1, congr_arg (fun φ => φ.hom) h2⟩⟩

private lemma natCast_eq_zero_of_away_retract {W Wn M L : Type}
    [CommRing W] [CommRing Wn] [Algebra W Wn]
    [AddCommGroup M] [Module W M] [CommRing L] [Algebra Wn[X] L]
    [IsLocalization.Away (X : Wn[X]) L]
    (φ : L →+ TensorProduct W Wn[X] M)
    (hφ_smul : ∀ (P : Wn[X]) (y : L), φ (algebraMap Wn[X] L P * y) = P • φ y)
    (N : ℕ) (hretract : φ 1 = 0 → (N : L) = 0) :
    (N : Wn) = 0 := by
  let coeffL (j : ℕ) : Wn[X] →ₗ[W] Wn :=
    { toFun := fun P => P.coeff j
      map_add' := fun P Q => coeff_add P Q j
      map_smul' := fun w P => coeff_smul w P j }
  let c (j : ℕ) : TensorProduct W Wn[X] M →ₗ[W] TensorProduct W Wn M :=
    TensorProduct.map (coeffL j) LinearMap.id
  have hc_vanish : ∀ (j : ℕ) (z : TensorProduct W Wn[X] M),
      c j ((X : Wn[X]) ^ (j + 1) • z) = 0 := by
    intro j z
    refine TensorProduct.induction_on z (by rw [smul_zero, map_zero]) (fun P m => ?_)
      (fun x y hx hy => by rw [smul_add, map_add, hx, hy, add_zero])
    change (X ^ (j + 1) * P).coeff j ⊗ₜ[W] m = 0
    rw [coeff_X_pow_mul', if_neg (Nat.not_le_of_gt (Nat.lt_succ_self j)), TensorProduct.zero_tmul]
  let monoL (j : ℕ) : Wn →ₗ[W] Wn[X] :=
    { toFun := fun a => Polynomial.monomial j a
      map_add' := fun a b => map_add (Polynomial.monomial j) a b
      map_smul' := fun w a => by simp }
  let ins (j : ℕ) : TensorProduct W Wn M →ₗ[W] TensorProduct W Wn[X] M :=
    TensorProduct.map (monoL j) LinearMap.id
  have hbound : ∀ z : TensorProduct W Wn[X] M, ∃ B : ℕ,
      z = ∑ j ∈ Finset.range B, ins j (c j z) := by
    intro z
    refine TensorProduct.induction_on z ⟨0, by simp⟩ (fun P m => ?_) ?_
    · refine ⟨P.natDegree + 1, ?_⟩
      have hP : P = ∑ j ∈ Finset.range (P.natDegree + 1), Polynomial.monomial j (P.coeff j) := by
        simpa [Polynomial.C_mul_X_pow_eq_monomial] using P.as_sum_range
      conv_lhs => rw [hP]
      rw [TensorProduct.sum_tmul]
      rfl
    · rintro x y ⟨Bx, hBx⟩ ⟨By, hBy⟩
      refine ⟨max Bx By, ?_⟩
      have hext : ∀ (u : TensorProduct W Wn[X] M) (B K : ℕ), B ≤ K →
          u = ∑ j ∈ Finset.range B, ins j (c j u) →
          u = ∑ j ∈ Finset.range K, ins j (c j u) := by
        intro u B K hBK hu
        have hzero : ∀ j : ℕ, B ≤ j → c j u = 0 := by
          intro j hj
          rw [hu, map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hij : i ≠ j := Nat.ne_of_lt (lt_of_lt_of_le (Finset.mem_range.mp hi) hj)
          have hcomp : c j ∘ₗ ins i = 0 :=
            TensorProduct.ext' fun a m => by
              change (Polynomial.monomial i a).coeff j ⊗ₜ[W] m = 0
              rw [coeff_monomial, if_neg hij, TensorProduct.zero_tmul]
          exact LinearMap.congr_fun hcomp (c i u)
        conv_lhs => rw [hu]
        exact Finset.sum_subset (Finset.range_mono hBK) fun j _ hnj => by
          rw [hzero j (Nat.le_of_not_lt (Finset.mem_range.not.mp hnj)), map_zero]
      have hx' := hext x Bx (max Bx By) (le_max_left _ _) hBx
      have hy' := hext y By (max Bx By) (le_max_right _ _) hBy
      conv_lhs => rw [hx', hy']
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by rw [map_add, map_add]
  have hφ1 : φ 1 = 0 := by
    obtain ⟨B, hB⟩ := hbound (φ 1)
    rw [hB]
    refine Finset.sum_eq_zero fun j _ => ?_
    have h1 : (1 : L) = algebraMap Wn[X] L (X ^ (j + 1)) *
        IsLocalization.Away.invSelf (S := L) (X : Wn[X]) ^ (j + 1) := by
      rw [map_pow, ← mul_pow, IsLocalization.Away.mul_invSelf, one_pow]
    have hcj : c j (φ 1) = 0 := by
      conv_lhs => rw [h1, hφ_smul]
      exact hc_vanish j _
    rw [hcj, map_zero]
  have hNL : algebraMap Wn[X] L (C (N : Wn)) = 0 := by
    rw [map_natCast, map_natCast]; exact hretract hφ1
  obtain ⟨⟨_, r, rfl⟩, hr⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (X : Wn[X])) L (C (N : Wn))).mp hNL
  have hcoeff : (X ^ r * C (N : Wn)).coeff r = (0 : Wn[X]).coeff r :=
    congr_arg (fun P : Wn[X] => P.coeff r) hr
  simpa [coeff_X_pow_mul'] using hcoeff

private abbrev WittTrunc (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (lvl : ℕ) : Type :=
  WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ (lvl + 1)}

private def wittTruncToField (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] (lvl : ℕ) :
    WittTrunc p k lvl →+* k :=
  Ideal.Quotient.lift _ (WittVector.constantCoeff (p := p) (R := k)) fun w hw => by
    obtain ⟨u, rfl⟩ := Ideal.mem_span_singleton.mp hw
    have hp0 : WittVector.constantCoeff (p : WittVector p k) = 0 := by
      rw [map_natCast]; exact CharP.cast_eq_zero k p
    rw [pow_succ, map_mul, map_mul, hp0, mul_zero, zero_mul]

private lemma wittTrunc_ker_and_ann (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (lvl : ℕ) :
    (∀ x : WittTrunc p k lvl, wittTruncToField p k lvl x = 0 →
      ∃ y : WittTrunc p k lvl, x = (p : WittTrunc p k lvl) * y) ∧
    (∀ x : WittTrunc p k lvl, (p : WittTrunc p k lvl) * x = 0 →
      (p : WittTrunc p k lvl) ^ lvl ∣ x) := by
  constructor
  · intro x hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    change WittVector.constantCoeff w = 0 at hx
    by_cases hw0 : w = 0
    · exact ⟨0, by simp [hw0]⟩
    · obtain ⟨m, u, hu0, rfl⟩ := WittVector.exists_eq_pow_p_mul w hw0
      cases m with
      | zero => exact absurd (by simpa using hx) hu0
      | succ r =>
        refine ⟨Ideal.Quotient.mk _ ((p : WittVector p k) ^ r * u), ?_⟩
        have hsp : (p : WittVector p k) ^ (r + 1) * u = p * ((p : WittVector p k) ^ r * u) := by
          rw [pow_succ', mul_assoc]
        rw [hsp, map_mul, map_natCast]
  · intro x hx
    obtain ⟨w, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_natCast (Ideal.Quotient.mk _), ← map_mul, Ideal.Quotient.eq_zero_iff_mem,
      Ideal.mem_span_singleton] at hx
    obtain ⟨v, hv⟩ := hx
    have hp0 : (p : WittVector p k) ≠ 0 := (WittVector.irreducible p).ne_zero
    have hw : w = (p : WittVector p k) ^ lvl * v :=
      mul_left_cancel₀ hp0 (by rw [hv, pow_succ']; ring)
    exact ⟨Ideal.Quotient.mk _ v, by rw [hw, map_mul, map_pow, map_natCast]⟩

private lemma wittTruncPoly_loc_props (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (lvl : ℕ) (g : (WittTrunc p k lvl)[X])
    {Lg : Type} [CommRing Lg] [Algebra (WittTrunc p k lvl)[X] Lg] [IsLocalization.Away g Lg]
    {Lk : Type} [CommRing Lk] [Algebra k[X] Lk]
    [hLk : IsLocalization.Away (Polynomial.map (wittTruncToField p k lvl) g) Lk]
    (πg : Lg →+* Lk)
    (hπg : πg.comp (algebraMap _ Lg) =
      (algebraMap k[X] Lk).comp (Polynomial.mapRingHom (wittTruncToField p k lvl))) :
    (p : Lg) ^ (lvl + 1) = 0 ∧
    (∀ a : Lg, (p : Lg) * a = 0 → (p : Lg) ^ lvl ∣ a) ∧
    RingHom.ker πg = Ideal.span {(p : Lg)} := by
  let Wn := WittTrunc p k lvl
  let Rn := Wn[X]
  let modP : Rn →+* k[X] := Polynomial.mapRingHom (wittTruncToField p k lvl)
  obtain ⟨hkerW, hannW⟩ := wittTrunc_ker_and_ann p k lvl
  refine ⟨?_, ?_, ?_⟩
  · have h0 : (p : Wn) ^ (lvl + 1) = 0 := by
      change Ideal.Quotient.mk _ ((p : WittVector p k) ^ (lvl + 1)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    rw [← map_natCast ((algebraMap Rn Lg).comp Polynomial.C), ← map_pow, h0, map_zero]
  · intro a ha
    obtain ⟨P, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) a
    have hmul : algebraMap Rn Lg ((p : Rn) * P) = 0 := by
      have h1 := congr_arg (· * algebraMap Rn Lg s) ha
      rw [zero_mul, mul_assoc, IsLocalization.mk'_spec, ← map_natCast (algebraMap Rn Lg),
        ← map_mul] at h1
      exact h1
    obtain ⟨t, hr⟩ := (IsLocalization.map_eq_zero_iff (Submonoid.powers g) Lg _).mp hmul
    change (t : Rn) * ((p : Rn) * P) = 0 at hr
    have hQ : ∃ Q : Rn, (t : Rn) * P = (p : Rn) ^ lvl * Q := by
      have hcoeff : ∀ i, ∃ c : Wn, ((t : Rn) * P).coeff i = (p : Wn) ^ lvl * c := fun i => by
        have hi : ((p : Rn) * ((t : Rn) * P)).coeff i = 0 := by
          rw [mul_left_comm, hr, coeff_zero]
        rw [← Polynomial.C_eq_natCast, coeff_C_mul] at hi
        exact hannW _ hi
      choose c hc using hcoeff
      refine ⟨∑ i ∈ ((t : Rn) * P).support, Polynomial.monomial i (c i), ?_⟩
      ext i
      rw [← Polynomial.C_eq_natCast, ← map_pow, coeff_C_mul, finsetSum_coeff]
      simp only [coeff_monomial]
      by_cases hi : ((t : Rn) * P).coeff i = 0
      · simp [hi]
      · simp [hc i]
    obtain ⟨Q, hQ⟩ := hQ
    have hus : IsUnit (algebraMap Rn Lg (t * s : Submonoid.powers g)) :=
      IsLocalization.map_units Lg (t * s)
    refine ⟨IsLocalization.mk' Lg Q (t * s), ?_⟩
    apply hus.mul_left_injective
    have hlhs : IsLocalization.mk' Lg P s * algebraMap Rn Lg (t * s : Submonoid.powers g) =
        algebraMap Rn Lg ((t : Rn) * P) := by
      rw [Submonoid.coe_mul, map_mul, mul_comm (algebraMap Rn Lg t), ← mul_assoc,
        IsLocalization.mk'_spec, ← map_mul, mul_comm]
    have hrhs : (p : Lg) ^ lvl * IsLocalization.mk' Lg Q (t * s) *
        algebraMap Rn Lg (t * s : Submonoid.powers g) =
        algebraMap Rn Lg ((p : Rn) ^ lvl * Q) := by
      rw [mul_assoc, IsLocalization.mk'_spec, map_mul, map_pow, map_natCast]
    exact hlhs.trans ((congr_arg (algebraMap Rn Lg) hQ).trans hrhs.symm)
  · apply le_antisymm
    · intro a ha
      rw [RingHom.mem_ker] at ha
      obtain ⟨P, s, rfl⟩ := IsLocalization.exists_mk'_eq (Submonoid.powers g) a
      have hP0 : algebraMap k[X] Lk (modP P) = 0 := by
        have h1 := congr_arg (· * πg (algebraMap Rn Lg s)) ha
        rw [zero_mul, ← map_mul, IsLocalization.mk'_spec, ← RingHom.comp_apply, hπg,
          RingHom.comp_apply] at h1
        exact h1
      have hLk' : IsLocalization.Away (modP g) Lk := hLk
      obtain ⟨t', hr⟩ :=
        (IsLocalization.map_eq_zero_iff (Submonoid.powers (modP g)) Lk (modP P)).mp hP0
      obtain ⟨r, htr'⟩ := t'.2
      have hr' : modP (g ^ r * P) = 0 := by
        change (t' : k[X]) * modP P = 0 at hr
        change modP g ^ r = (t' : k[X]) at htr'
        rw [map_mul, map_pow]; rwa [htr']
      have hQ : ∃ Q : Rn, g ^ r * P = (p : Rn) * Q := by
        have hcoeff : ∀ i, ∃ c : Wn, (g ^ r * P).coeff i = (p : Wn) * c := fun i =>
          hkerW _ (by
            have hi := congr_arg (fun F : k[X] => F.coeff i) hr'
            rwa [coeff_zero, show modP (g ^ r * P) =
              Polynomial.map (wittTruncToField p k lvl) (g ^ r * P) from rfl, coeff_map] at hi)
        choose c hc using hcoeff
        refine ⟨∑ i ∈ (g ^ r * P).support, Polynomial.monomial i (c i), ?_⟩
        ext i
        rw [← Polynomial.C_eq_natCast, coeff_C_mul, finsetSum_coeff]
        simp only [coeff_monomial]
        by_cases hi : (g ^ r * P).coeff i = 0
        · simp [hi]
        · simp [hc i]
      obtain ⟨Q, hQ⟩ := hQ
      let t : Submonoid.powers g := ⟨g ^ r, ⟨r, rfl⟩⟩
      refine Ideal.mem_span_singleton.mpr ⟨IsLocalization.mk' Lg Q (t * s), ?_⟩
      apply (IsLocalization.map_units Lg (t * s)).mul_left_injective
      have hlhs : IsLocalization.mk' Lg P s * algebraMap Rn Lg (t * s : Submonoid.powers g) =
          algebraMap Rn Lg (g ^ r * P) := by
        rw [Submonoid.coe_mul, map_mul, mul_comm (algebraMap Rn Lg t), ← mul_assoc,
          IsLocalization.mk'_spec, ← map_mul, mul_comm]
      change IsLocalization.mk' Lg P s * _ = ((p : Lg) * IsLocalization.mk' Lg Q (t * s)) * _
      rw [hlhs, mul_assoc, IsLocalization.mk'_spec, hQ, map_mul, map_natCast]
    · rw [Ideal.span_singleton_le_iff_mem, RingHom.mem_ker,
        ← map_natCast (algebraMap Rn Lg), ← RingHom.comp_apply, hπg, RingHom.comp_apply,
        ← Polynomial.C_eq_natCast]
      have hp0 : modP (C (p : Wn)) = 0 := by
        change Polynomial.map (wittTruncToField p k lvl) (C (p : Wn)) = 0
        rw [Polynomial.map_C, map_natCast, CharP.cast_eq_zero, map_zero]
      rw [hp0, map_zero]

private def glueDividedPowersAux {T : Scheme.{0}} (I : ∀ V : T.Opens, Ideal Γ(T, V))
    (hI_map : ∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂) {x : Γ(T, V₂)},
      x ∈ I V₂ → (T.presheaf.map (homOfLE h).op).hom x ∈ I V₁)
    (hI_local : ∀ (V : T.Opens) (x : Γ(T, V)) {ι' : Type} (W : ι' → T.Opens)
      (hW : ∀ a, W a ≤ V), iSup W = V →
      (∀ a, (T.presheaf.map (homOfLE (hW a)).op).hom x ∈ I (W a)) → x ∈ I V)
    {ι : Type} (B : ι → T.Opens) (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (dpB : ∀ i : ι, DividedPowers (I (B i)))
    (hdpB : ∀ {i j : ι} (h : B i ≤ B j) (m : ℕ) {x : Γ(T, B j)}, x ∈ I (B j) →
      (dpB i).dpow m ((T.presheaf.map (homOfLE h).op).hom x) =
        (T.presheaf.map (homOfLE h).op).hom ((dpB j).dpow m x))
    (V : T.Opens) :
    { dp : DividedPowers (I V) //
      ∀ {i : ι} (hi : B i ≤ V) (m : ℕ) {x : Γ(T, V)}, x ∈ I V →
        (T.presheaf.map (homOfLE hi).op).hom (dp.dpow m x) =
          (dpB i).dpow m ((T.presheaf.map (homOfLE hi).op).hom x) } := by
  classical
  let idx := { i : ι // B i ≤ V }
  let U : idx → T.Opens := fun s => B s.1
  have hsup : iSup U = V := by
    apply le_antisymm (iSup_le fun s => s.2)
    intro t ht
    obtain ⟨_, ⟨i, rfl⟩, hti, hiV⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) ht
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hiV⟩, hti⟩
  have hglue : ∀ (m : ℕ) {x : Γ(T, V)} (_ : x ∈ I V),
      ∃! y : Γ(T, V), ∀ s : idx,
        (T.presheaf.map (homOfLE s.2).op).hom y =
          (dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x) := by
    intro m x hx
    have hcompat : ∀ s₁ s₂ : idx,
        (T.presheaf.map (homOfLE (inf_le_left : U s₁ ⊓ U s₂ ≤ U s₁)).op)
          ((dpB s₁.1).dpow m ((T.presheaf.map (homOfLE s₁.2).op).hom x)) =
        (T.presheaf.map (homOfLE (inf_le_right : U s₁ ⊓ U s₂ ≤ U s₂)).op)
          ((dpB s₂.1).dpow m ((T.presheaf.map (homOfLE s₂.2).op).hom x)) := by
      intro s₁ s₂
      apply TopCat.Sheaf.eq_of_locally_eq' T.sheaf
        (fun s : { k : ι // B k ≤ U s₁ ⊓ U s₂ } => B s.1) (U s₁ ⊓ U s₂) (fun s => homOfLE s.2)
      · intro t ht
        obtain ⟨_, ⟨k, rfl⟩, htk, hk_le⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) ht
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨k, hk_le⟩, htk⟩
      · rintro ⟨k, hk_le⟩
        have hres : ∀ (s : idx) (hle : U s₁ ⊓ U s₂ ≤ U s),
            (T.presheaf.map (homOfLE hk_le).op).hom
              ((T.presheaf.map (homOfLE hle).op).hom
                ((dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x))) =
            (dpB k).dpow m ((T.presheaf.map (homOfLE (hk_le.trans (hle.trans s.2))).op).hom x) := by
          intro s hle
          have hc1 : (T.presheaf.map (homOfLE hk_le).op).hom
              ((T.presheaf.map (homOfLE hle).op).hom
                ((dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x))) =
              (T.presheaf.map (homOfLE (hk_le.trans hle)).op).hom
                ((dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x)) := by
            rw [← CommRingCat.comp_apply, ← T.presheaf.map_comp]; rfl
          have hc2 : (T.presheaf.map (homOfLE (hk_le.trans hle)).op).hom
              ((T.presheaf.map (homOfLE s.2).op).hom x) =
              (T.presheaf.map (homOfLE (hk_le.trans (hle.trans s.2))).op).hom x := by
            rw [← CommRingCat.comp_apply, ← T.presheaf.map_comp]; rfl
          rw [hc1, ← hdpB (hk_le.trans hle) m (hI_map s.2 hx), hc2]
        exact (hres s₁ inf_le_left).trans (hres s₂ inf_le_right).symm
    exact T.sheaf.existsUnique_gluing' U V (fun s => homOfLE s.2) hsup.ge
      (fun s => (dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x)) hcompat
  let dp : ℕ → Γ(T, V) → Γ(T, V) := fun m x =>
    if hx : x ∈ I V then (hglue m hx).exists.choose else 0
  have hres : ∀ (m : ℕ) {x : Γ(T, V)} (hx : x ∈ I V) (s : idx),
      (T.presheaf.map (homOfLE s.2).op).hom (dp m x) =
        (dpB s.1).dpow m ((T.presheaf.map (homOfLE s.2).op).hom x) := by
    intro m x hx s
    simp only [dp, dif_pos hx]
    exact (hglue m hx).exists.choose_spec s
  have hextV : ∀ u v : Γ(T, V),
      (∀ s : idx, (T.presheaf.map (homOfLE s.2).op).hom u =
        (T.presheaf.map (homOfLE s.2).op).hom v) → u = v := fun u v huv =>
    TopCat.Sheaf.eq_of_locally_eq' T.sheaf U V (fun s => homOfLE s.2) hsup.ge u v huv
  refine ⟨
    { dpow := dp
      dpow_null := fun hx => dif_neg hx
      dpow_zero := fun hx => hextV _ _ fun s => by
        rw [hres 0 hx s, map_one, (dpB s.1).dpow_zero (hI_map s.2 hx)]
      dpow_one := fun hx => hextV _ _ fun s => by
        rw [hres 1 hx s, (dpB s.1).dpow_one (hI_map s.2 hx)]
      dpow_mem := fun {m x} hm hx =>
        hI_local V (dp m x) U (fun s => s.2) hsup fun s => by
          rw [hres m hx s]; exact (dpB s.1).dpow_mem hm (hI_map s.2 hx)
      dpow_add := fun {m x y} hx hy => hextV _ _ fun s => by
        rw [hres m (Ideal.add_mem _ hx hy) s, map_add,
          (dpB s.1).dpow_add (hI_map s.2 hx) (hI_map s.2 hy), map_sum]
        exact Finset.sum_congr rfl fun k _ => by
          rw [map_mul, hres k.1 hx s, hres k.2 hy s]
      dpow_mul := fun {m a x} hx => hextV _ _ fun s => by
        rw [hres m (Ideal.mul_mem_left _ a hx) s, map_mul, map_mul, map_pow,
          (dpB s.1).dpow_mul (hI_map s.2 hx), hres m hx s]
      mul_dpow := fun {m k x} hx => hextV _ _ fun s => by
        rw [map_mul, map_mul, map_natCast, hres m hx s, hres k hx s,
          (dpB s.1).mul_dpow (hI_map s.2 hx), hres (m + k) hx s]
      dpow_comp := fun {m k x} hk hx => by
        have hmem : dp k x ∈ I V :=
          hI_local V (dp k x) U (fun s => s.2) hsup fun s => by
            rw [hres k hx s]; exact (dpB s.1).dpow_mem hk (hI_map s.2 hx)
        exact hextV _ _ fun s => by
          rw [hres m hmem s, hres k hx s, (dpB s.1).dpow_comp hk (hI_map s.2 hx),
            map_mul, map_natCast, hres (m * k) hx s] },
    fun {_} hi m {_} hx => hres m hx ⟨_, hi⟩⟩

private lemma glueDividedPowers_res {T : Scheme.{0}} (I : ∀ V : T.Opens, Ideal Γ(T, V))
    (hI_map : ∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂) {x : Γ(T, V₂)},
      x ∈ I V₂ → (T.presheaf.map (homOfLE h).op).hom x ∈ I V₁)
    (hI_local : ∀ (V : T.Opens) (x : Γ(T, V)) {ι' : Type} (W : ι' → T.Opens)
      (hW : ∀ a, W a ≤ V), iSup W = V →
      (∀ a, (T.presheaf.map (homOfLE (hW a)).op).hom x ∈ I (W a)) → x ∈ I V)
    {ι : Type} (B : ι → T.Opens) (hB : TopologicalSpace.Opens.IsBasis (Set.range B))
    (dpB : ∀ i : ι, DividedPowers (I (B i)))
    (hdpB : ∀ {i j : ι} (h : B i ≤ B j) (m : ℕ) {x : Γ(T, B j)}, x ∈ I (B j) →
      (dpB i).dpow m ((T.presheaf.map (homOfLE h).op).hom x) =
        (T.presheaf.map (homOfLE h).op).hom ((dpB j).dpow m x))
    {V' V : T.Opens} (h : V' ≤ V) (m : ℕ) {x : Γ(T, V)} (hx : x ∈ I V) :
    (glueDividedPowersAux I hI_map hI_local B hB dpB hdpB V').1.dpow m
        ((T.presheaf.map (homOfLE h).op).hom x) =
      (T.presheaf.map (homOfLE h).op).hom
        ((glueDividedPowersAux I hI_map hI_local B hB dpB hdpB V).1.dpow m x) := by
  refine TopCat.Sheaf.eq_of_locally_eq' T.sheaf
    (fun s : { i : ι // B i ≤ V' } => B s.1) V' (fun s => homOfLE s.2)
    (fun t ht => by
      obtain ⟨_, ⟨i, rfl⟩, hti, hiV'⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) ht
      exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i, hiV'⟩, hti⟩) _ _
    fun s => ?_
  have h1 := (glueDividedPowersAux I hI_map hI_local B hB dpB hdpB V').2 s.2 m (hI_map h hx)
  have h2 := (glueDividedPowersAux I hI_map hI_local B hB dpB hdpB V).2 (s.2.trans h) m hx
  change (T.presheaf.map (homOfLE s.2).op).hom _ =
    (T.presheaf.map (homOfLE s.2).op).hom ((T.presheaf.map (homOfLE h).op).hom _)
  rw [h1, ← CommRingCat.comp_apply, ← T.presheaf.map_comp, ← CommRingCat.comp_apply,
    ← T.presheaf.map_comp]
  exact h2.symm

private abbrev p1Open (k : Type) [Field k] (i : Fin 2) : (projSpace k 1).Opens :=
  letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i)

private lemma p1_charts_iSup (k : Type) [Field k]
    (hsup : p1Open k 0 ⊔ p1Open k 1 = ⊤) :
    (⨆ i : Fin 2, p1Open k i) = ⊤ :=
  top_le_iff.mp (hsup ▸ sup_le (le_iSup (p1Open k) 0) (le_iSup (p1Open k) 1))

private lemma p1_projective_smooth_integral (k : Type) [Field k]
    (eChart : ∀ i : Fin 2,
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i) ≃+* k[X])
    (heChart_alg : ∀ (i : Fin 2) (c : k),
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      eChart i (algebraMap (𝒜 0) _ (algebraMap k (𝒜 0) c)) = C c)
    (eOv :
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.X 0 * MvPolynomial.X 1) ≃+* Localization.Away (X : k[X]))
    (hsup : p1Open k 0 ⊔ p1Open k 1 = ⊤) :
    IsProjectiveOver (projSpaceToSpec k 1) ∧
    Smooth (projSpaceToSpec k 1) ∧
    IsIntegral (projSpace k 1) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let X1 : Scheme.{0} := projSpace k 1
  let π1 : X1 ⟶ Spec (.of k) := projSpaceToSpec k 1
  have hcov : (⨆ i : Fin 2, p1Open k i) = ⊤ := p1_charts_iSup k hsup
  have hpoly_smooth : RingHom.Smooth (Polynomial.C : k →+* k[X]) := by
    have hsm : Algebra.Smooth k k[X] :=
      ⟨Algebra.FormallySmooth.of_equiv (MvPolynomial.uniqueAlgEquiv.{0, 0} k PUnit), inferInstance⟩
    exact RingHom.smooth_algebraMap.mpr hsm
  let hchartIso : ∀ i : Fin 2, (p1Open k i).toScheme ≅ Spec (.of k[X]) := fun i =>
    Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos ≪≫
      Scheme.Spec.mapIso (eChart i).toCommRingCatIso.symm.op
  refine ⟨⟨1, 𝟙 X1, inferInstance, Category.id_comp _⟩, ?_, ?_⟩
  · have haway_π : ∀ i : Fin 2,
        Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos ≫ π1 =
          Spec.map (CommRingCat.ofHom ((eChart i).symm.toRingHom.comp Polynomial.C)) := fun i => by
      have h0 : Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos ≫
          Proj.toSpecZero 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) _)) :=
        Proj.awayι_toSpecZero 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
      calc Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos ≫ π1
          = (Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos ≫
              Proj.toSpecZero 𝒜) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))) :=
                (Category.assoc _ _ _).symm
        _ = Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)) ≫
              CommRingCat.ofHom (algebraMap (𝒜 0) _)) := by rw [h0, ← Spec.map_comp]
        _ = Spec.map (CommRingCat.ofHom ((eChart i).symm.toRingHom.comp Polynomial.C)) := by
              congr 1; ext1; apply RingHom.ext; intro c
              exact (eChart i).injective (by
                change eChart i (algebraMap (𝒜 0) _ (algebraMap k (𝒜 0) c)) =
                  eChart i ((eChart i).symm (C c))
                rw [RingEquiv.apply_symm_apply, heChart_alg i c])
    have hU_aff : ∀ i : Fin 2, IsAffineOpen (p1Open k i) := fun i => by
      let ιi : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) ⟶ X1 :=
      Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
      have _ : IsOpenImmersion ιi :=
        IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i)
          (MvPolynomial.isHomogeneous_X k i) Nat.one_pos).inv
          (Proj.basicOpen 𝒜 (MvPolynomial.X i)).ι
      rw [show p1Open k i = ιi.opensRange from (Proj.opensRange_awayι 𝒜 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X k i) Nat.one_pos).symm]
      exact isAffineOpen_opensRange ιi
    refine (HasRingHomProperty.iff_of_iSup_eq_top (P := @Smooth)
      (fun i : Fin 2 => ⟨p1Open k i, hU_aff i⟩) hcov).mpr fun i => ?_
    let ιi : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) ⟶ X1 :=
      Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
    have _ : IsOpenImmersion ιi :=
      IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X k i) Nat.one_pos).inv
        (Proj.basicOpen 𝒜 (MvPolynomial.X i)).ι
    have himg : ιi ''ᵁ ⊤ = p1Open k i := by
      rw [Scheme.Hom.image_top_eq_opensRange]
      exact Proj.opensRange_awayι 𝒜 (MvPolynomial.X i)
        (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
    let αi := CommRingCat.ofHom ((eChart i).symm.toRingHom.comp (Polynomial.C : k →+* k[X]))
    have hsm_α : RingHom.Smooth αi.hom :=
      RingHom.Smooth.respectsIso.1 (Polynomial.C : k →+* k[X]) (eChart i).symm hpoly_smooth
    have hsm_top : RingHom.Smooth (Spec.map αi).appTop.hom :=
      HasRingHomProperty.appTop @Smooth (Spec.map αi)
        ((HasRingHomProperty.Spec_iff (P := @Smooth)).mpr hsm_α)
    let eTgt : Γ(X1, p1Open k i) ≅ Γ(Spec (.of (HomogeneousLocalization.Away 𝒜
        (MvPolynomial.X i))), ⊤) :=
      X1.presheaf.mapIso (eqToIso himg).op ≪≫ ιi.appIso ⊤
    have hcomp_app : π1.appLE ⊤ (p1Open k i) le_top ≫ eTgt.hom = (Spec.map αi).appTop := by
      have h1 : eTgt.hom = ιi.appLE (p1Open k i) ⊤
          (fun z _ => by change ιi.base z ∈ p1Open k i; rw [← himg]; exact ⟨z, trivial, rfl⟩) := by
        change X1.presheaf.map (eqToHom himg).op ≫ (ιi.appIso ⊤).hom = _
        rw [Scheme.Hom.appIso_hom', show eqToHom himg = homOfLE himg.le from rfl,
          Scheme.Hom.map_appLE]
      rw [h1]
      refine (Scheme.Hom.appLE_comp_appLE ιi π1 ⊤ (p1Open k i) ⊤ le_top _).trans ?_
      have hc : ∀ (k₁ k₂ : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) ⟶
          Spec (.of k)) (_ : k₁ = k₂) (e₁ e₂), k₁.appLE ⊤ ⊤ e₁ = k₂.appLE ⊤ ⊤ e₂ := by
        intro k₁ k₂ hk _ _; subst hk; rfl
      exact (hc _ _ (haway_π i) _ _).trans (Scheme.Hom.app_eq_appLE (Spec.map αi)).symm
    have heq_app : π1.appLE ⊤ (p1Open k i) le_top = (Spec.map αi).appTop ≫ eTgt.inv := by
      rw [← hcomp_app, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    rw [heq_app]
    exact RingHom.Smooth.respectsIso.1 (Spec.map αi).appTop.hom
      eTgt.symm.commRingCatIsoToRingEquiv hsm_top
  · have hintChart : ∀ i : Fin 2, IsIntegral (p1Open k i).toScheme := fun i => by
      have : IsIntegral (Spec (.of k[X])) := (affine_isIntegral_iff (.of k[X])).mpr inferInstance
      have hirrC : IrreducibleSpace (p1Open k i).toScheme :=
        (Homeomorph.irreducibleSpace_iff
          (TopCat.homeoOfIso (Scheme.forgetToTop.mapIso (hchartIso i)))).mpr
          (inferInstanceAs (IrreducibleSpace (Spec (.of k[X]))))
      exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr
        ⟨hirrC, isReduced_of_isOpenImmersion (hchartIso i).hom⟩
    have hU_irred : ∀ i : Fin 2, IsIrreducible (p1Open k i : Set X1) := fun i => by
      have : IsIntegral (p1Open k i).toScheme := hintChart i
      have : IrreducibleSpace (p1Open k i).toScheme := inferInstance
      have himg : IsIrreducible ((p1Open k i).ι.base '' Set.univ) :=
        (IrreducibleSpace.isIrreducible_univ (p1Open k i).toScheme).image (p1Open k i).ι.base
          (p1Open k i).ι.base.hom.continuous.continuousOn
      rwa [Set.image_univ, show Set.range (p1Open k i).ι.base = (p1Open k i : Set X1)
        from Subtype.range_coe] at himg
    have hov_ne : ((p1Open k 0 : Set X1) ∩ (p1Open k 1 : Set X1)).Nonempty := by
      have hinj : Function.Injective (algebraMap k[X] (Localization.Away (X : k[X]))) :=
        IsLocalization.injective _
          (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero X_ne_zero))
      have : Nontrivial (Localization.Away (X : k[X])) :=
        ⟨⟨1, 0, fun h => one_ne_zero (hinj (by simpa using h))⟩⟩
      have : Nonempty (PrimeSpectrum (Localization.Away (X : k[X]))) := inferInstance
      obtain ⟨q⟩ := this
      let f01 : Spec (.of (HomogeneousLocalization.Away 𝒜
          (MvPolynomial.X 0 * MvPolynomial.X 1))) ⟶ X1 :=
        Proj.awayι 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
          (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k 0)
            (MvPolynomial.isHomogeneous_X k 1)) (by omega)
      let x := f01.base ((Spec.map (CommRingCat.ofHom eOv.toRingHom)).base q)
      have hx01 : x ∈ Proj.basicOpen 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1) := by
        rw [← Proj.opensRange_awayι 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
          (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k 0)
            (MvPolynomial.isHomogeneous_X k 1)) (by omega)]
        exact ⟨_, rfl⟩
      rw [Proj.basicOpen_mul] at hx01
      exact ⟨x, hx01⟩
    have hirr : IrreducibleSpace X1 :=
      { isPreirreducible_univ := fun W₁ W₂ hW₁ hW₂ hne₁ hne₂ => by
          have hmeet0 : ∀ {W : Set X1}, IsOpen W → (Set.univ ∩ W).Nonempty →
              ((p1Open k 0 : Set X1) ∩ W).Nonempty := by
            intro W hW ⟨y, _, hyW⟩
            have hy : y ∈ p1Open k 0 ⊔ p1Open k 1 := by rw [hsup]; trivial
            rcases hy with hy0 | hy1
            · exact ⟨y, hy0, hyW⟩
            · obtain ⟨z, hz1, hz0, hzW⟩ := (hU_irred 1).2 _ _ (p1Open k 0).isOpen hW
                ⟨hov_ne.choose, hov_ne.choose_spec.2, hov_ne.choose_spec.1⟩ ⟨y, hy1, hyW⟩
              exact ⟨z, hz0, hzW⟩
          obtain ⟨z, _, hz1, hz2⟩ := (hU_irred 0).2 _ _ hW₁ hW₂
            (hmeet0 hW₁ hne₁) (hmeet0 hW₂ hne₂)
          exact ⟨z, trivial, hz1, hz2⟩
        toNonempty := ⟨hov_ne.choose⟩ }
    have hred : IsReduced X1 := by
      have hst_all : ∀ x : X1, _root_.IsReduced (X1.presheaf.stalk x) := fun x => by
        have hx : x ∈ p1Open k 0 ⊔ p1Open k 1 := by rw [hsup]; trivial
        have hst : ∀ i : Fin 2, x ∈ p1Open k i → _root_.IsReduced (X1.presheaf.stalk x) :=
          fun i hxi => by
            have _ : IsIntegral (p1Open k i).toScheme := hintChart i
            have _ : IsReduced (p1Open k i).toScheme := inferInstance
            have _ : _root_.IsReduced ((p1Open k i).toScheme.presheaf.stalk ⟨x, hxi⟩) :=
              AlgebraicGeometry.isReduced_stalk_of_isReduced (p1Open k i).toScheme ⟨x, hxi⟩
            let eSt := (p1Open k i).stalkIso ⟨x, hxi⟩
            exact isReduced_of_injective eSt.inv.hom
              (ConcreteCategory.bijective_of_isIso eSt.inv).1
        exact hx.elim (hst 0) (hst 1)
      exact @isReduced_of_isReduced_stalk X1 hst_all
    exact (isIntegral_iff_irreducibleSpace_and_isReduced _).mpr ⟨hirr, hred⟩

private lemma away_isLocalizationElem_X (k : Type) [Field k] (i : Fin 2) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
    HomogeneousLocalization.Away.isLocalizationElem (𝒜 := 𝒜)
      (MvPolynomial.isHomogeneous_X k i) (MvPolynomial.isHomogeneous_X k (1 - i)) =
    HomogeneousLocalization.mk (𝒜 := 𝒜) (x := Submonoid.powers (MvPolynomial.X i))
      ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X k (1 - i)⟩,
        ⟨MvPolynomial.X i ^ 1, by rw [pow_one]; exact MvPolynomial.isHomogeneous_X k i⟩,
        ⟨1, rfl⟩⟩ := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  apply HomogeneousLocalization.val_injective
  simp [HomogeneousLocalization.val_mk, HomogeneousLocalization.Away.isLocalizationElem,
    HomogeneousLocalization.Away.mk, pow_one]

private lemma p1_awayι_isOpenImmersion (k : Type) [Field k]
    {f : MvPolynomial (Fin 2) k} {d : ℕ}
    (hf : f ∈ MvPolynomial.homogeneousSubmodule (Fin 2) k d) (hd : 0 < d) :
    letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
    IsOpenImmersion (Proj.awayι (MvPolynomial.homogeneousSubmodule (Fin 2) k) f hf hd) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  exact IsOpenImmersion.comp (Proj.basicOpenIsoSpec 𝒜 f hf hd).inv (Proj.basicOpen 𝒜 f).ι

private lemma p1_chart_basicOpen_X (k : Type) [Field k] (i : Fin 2)
    (eChart :
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i) ≃+* k[X])
    (heChart_X :
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      eChart.symm X = HomogeneousLocalization.mk (𝒜 := 𝒜)
        (x := Submonoid.powers (MvPolynomial.X i))
        ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X k (1 - i)⟩,
          ⟨MvPolynomial.X i ^ 1, by rw [pow_one]; exact MvPolynomial.isHomogeneous_X k i⟩,
          ⟨1, rfl⟩⟩)
    (s : Γ(projSpace k 1, p1Open k i))
    (hs :
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      let ι : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) ⟶ projSpace k 1 :=
        Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
      haveI : IsOpenImmersion ι :=
        p1_awayι_isOpenImmersion k (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
      s = ((Scheme.ΓSpecIso (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)))).inv ≫
        (ι.appIso ⊤).inv ≫ (projSpace k 1).presheaf.map (eqToHom (by
          rw [Scheme.Hom.image_top_eq_opensRange]
          exact (Proj.opensRange_awayι 𝒜 (MvPolynomial.X i)
            (MvPolynomial.isHomogeneous_X k i) Nat.one_pos).symm)).op).hom (eChart.symm X)) :
    (projSpace k 1).basicOpen s = p1Open k 0 ⊓ p1Open k 1 := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let A := HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)
  let X1 : Scheme.{0} := projSpace k 1
  let ι : Spec (.of A) ⟶ X1 :=
    Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have _ : IsOpenImmersion ι :=
    p1_awayι_isOpenImmersion k (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have hrange : ι.opensRange = p1Open k i :=
    Proj.opensRange_awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have hitop : ι ⁻¹ᵁ p1Open k i = ⊤ := top_le_iff.mp fun z _ => by rw [← hrange]; exact ⟨z, rfl⟩
  have hpre : ι ⁻¹ᵁ X1.basicOpen s = ι ⁻¹ᵁ (p1Open k 0 ⊓ p1Open k 1) := by
    have hl : ι ⁻¹ᵁ X1.basicOpen s = PrimeSpectrum.basicOpen (eChart.symm X) := by
      rw [Scheme.preimage_basicOpen]
      have h1 : X1.presheaf.map (eqToHom (by
          rw [Scheme.Hom.image_top_eq_opensRange, hrange] : p1Open k i = ι ''ᵁ ⊤)).op ≫
          ι.app (p1Open k i) =
          (ι.appIso ⊤).hom ≫ (Spec (.of A)).presheaf.map (homOfLE (fun _ _ => trivial)).op := by
        rw [Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE,
          Scheme.Hom.appLE_map]
      have happ : (ι.app (p1Open k i)).hom s =
          ((Spec (.of A)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ p1Open k i ≤ ⊤)).op).hom
            ((Scheme.ΓSpecIso (.of A)).inv.hom (eChart.symm X)) := by
        rw [hs]
        have h0 := congr_arg (fun ψ => ((Scheme.ΓSpecIso (.of A)).inv ≫
          (ι.appIso ⊤).inv ≫ ψ).hom (eChart.symm X)) h1
        have hcan : (ι.appIso ⊤).inv ≫ ((ι.appIso ⊤).hom ≫
            (Spec (.of A)).presheaf.map (homOfLE (fun _ _ => trivial)).op) =
            (Spec (.of A)).presheaf.map (homOfLE (le_top : ι ⁻¹ᵁ p1Open k i ≤ ⊤)).op :=
          Iso.inv_hom_id_assoc _ _
        rwa [hcan] at h0
      rw [happ, Scheme.basicOpen_res, hitop, top_inf_eq, basicOpen_eq_of_affine]
    have hr : ι ⁻¹ᵁ (p1Open k 0 ⊓ p1Open k 1) = PrimeSpectrum.basicOpen (eChart.symm X) := by
      rw [heChart_X, ← away_isLocalizationElem_X k i]
      change ι ⁻¹ᵁ p1Open k 0 ⊓ ι ⁻¹ᵁ p1Open k 1 = _
      fin_cases i
      · change ι ⁻¹ᵁ p1Open k 0 = ⊤ at hitop
        rw [hitop, top_inf_eq]
        exact Proj.awayι_preimage_basicOpen 𝒜 (MvPolynomial.isHomogeneous_X k 0)
          Nat.one_pos (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos
      · change ι ⁻¹ᵁ p1Open k 1 = ⊤ at hitop
        rw [hitop, inf_top_eq]
        exact Proj.awayι_preimage_basicOpen 𝒜 (MvPolynomial.isHomogeneous_X k 1)
          Nat.one_pos (MvPolynomial.isHomogeneous_X k 0) Nat.one_pos
    exact hl.trans hr.symm
  have hle_r : p1Open k 0 ⊓ p1Open k 1 ≤ p1Open k i := by
    fin_cases i; exacts [inf_le_left, inf_le_right]
  ext z
  by_cases hz : z ∈ p1Open k i
  · rw [← hrange] at hz; obtain ⟨q, rfl⟩ := hz; exact SetLike.ext_iff.mp hpre q
  · exact ⟨fun h => absurd (X1.basicOpen_le s h) hz, fun h => absurd (hle_r h) hz⟩

private lemma idempotent_eq_zero_or_one_of_connected {Y : Scheme.{0}} [ConnectedSpace Y]
    (V : Fin 2 → Y.Opens) (V01 : Y.Opens) (hV01 : V 0 ⊓ V 1 = V01)
    (hVaff : ∀ i : Fin 2, IsAffineOpen (V i)) (hcov : V 0 ⊔ V 1 = ⊤)
    (hle : ∀ i : Fin 2, V01 ≤ V i)
    (hinj : ∀ i : Fin 2, Function.Injective (Y.presheaf.map (homOfLE (hle i)).op).hom)
    (e : Γ(Y, V01))
    (he0 : e ∈ Set.range (Y.presheaf.map (homOfLE (hle 0)).op).hom)
    (he1 : e ∈ Set.range (Y.presheaf.map (homOfLE (hle 1)).op).hom)
    (hid : e * e = e) : e = 0 ∨ e = 1 := by
  let ρ (i : Fin 2) : Γ(Y, V i) →+* Γ(Y, V01) := (Y.presheaf.map (homOfLE (hle i)).op).hom
  rcases he0 with ⟨e0, rfl⟩
  rcases he1 with ⟨e1, he1⟩
  have he0' : e0 * e0 = e0 := hinj 0 (by rw [map_mul]; exact hid)
  have he1' : e1 * e1 = e1 := hinj 1 (by rw [map_mul, he1]; exact hid)
  let sec : ∀ i : Fin 2, Γ(Y, V i) := fun
    | ⟨0, _⟩ => e0
    | ⟨1, _⟩ => e1
  have hresV : ∀ (a : Fin 2) {W : Y.Opens} (h : W = V01) (hleW : W ≤ V a) (x : Γ(Y, V a)),
      (Y.presheaf.map (homOfLE hleW).op).hom x =
        (Y.presheaf.map (eqToHom h).op).hom (ρ a x) := fun a {_} h hleW x => by
    have hm : Y.presheaf.map (homOfLE hleW).op =
        Y.presheaf.map (homOfLE (hle a)).op ≫ Y.presheaf.map (eqToHom h).op := by
      rw [← Y.presheaf.map_comp]; rfl
    exact congr_arg (fun ψ => ψ.hom x) hm
  have hcompat : ∀ i j : Fin 2,
      Y.presheaf.map (homOfLE (inf_le_left : V i ⊓ V j ≤ V i)).op (sec i) =
      Y.presheaf.map (homOfLE (inf_le_right : V i ⊓ V j ≤ V j)).op (sec j) := by
    intro i j
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hresV 0 hV01 inf_le_left e0).trans
        ((congr_arg _ he1.symm).trans (hresV 1 hV01 inf_le_right e1).symm)
    · have h10 : V 1 ⊓ V 0 = V01 := (inf_comm (V 1) (V 0)).trans hV01
      exact (hresV 1 h10 inf_le_left e1).trans
        ((congr_arg _ he1).trans (hresV 0 h10 inf_le_right e0).symm)
    · rfl
  have hY_iSup : (⊤ : Y.Opens) ≤ ⨆ i : Fin 2, V i := by
    rw [← hcov]; exact sup_le (le_iSup V 0) (le_iSup V 1)
  obtain ⟨eg0, heg, _⟩ := Y.sheaf.existsUnique_gluing' V ⊤ (fun _ => homOfLE le_top)
    hY_iSup sec hcompat
  let eg : Γ(Y, ⊤) := eg0
  let resTop (i : Fin 2) : Γ(Y, ⊤) →+* Γ(Y, V i) :=
    (Y.presheaf.map (homOfLE (le_top : V i ≤ ⊤)).op).hom
  have heg0 : resTop 0 eg = e0 := heg 0
  have heg1 : resTop 1 eg = e1 := heg 1
  have heg_idem : eg * eg = eg :=
    TopCat.Sheaf.eq_of_locally_eq' Y.sheaf V ⊤ (fun _ => homOfLE le_top) hY_iSup (eg * eg) eg
      fun i => by
        fin_cases i
        · exact (map_mul (resTop 0) eg eg).trans (by rw [heg0, he0', ← heg0]; rfl)
        · exact (map_mul (resTop 1) eg eg).trans (by rw [heg1, he1', ← heg1]; rfl)
  have hpre_top : ∀ (i : Fin 2) (u : Γ(Y, ⊤)),
      (hVaff i).fromSpec ⁻¹ᵁ Y.basicOpen u = PrimeSpectrum.basicOpen (resTop i u) :=
    fun i u => by
      have hres_bo : Y.basicOpen (resTop i u) = V i ⊓ Y.basicOpen u :=
        Scheme.basicOpen_res Y u (homOfLE (le_top : V i ≤ ⊤)).op
      have h1 : (hVaff i).fromSpec ⁻¹ᵁ Y.basicOpen u =
          (hVaff i).fromSpec ⁻¹ᵁ Y.basicOpen (resTop i u) := by
        ext p
        have hiff := SetLike.ext_iff.mp hres_bo ((hVaff i).fromSpec.base p)
        refine ⟨fun h => hiff.mpr ⟨?_, h⟩, fun h => (hiff.mp h).2⟩
        exact (SetLike.ext_iff.mp (hVaff i).opensRange_fromSpec
          ((hVaff i).fromSpec.base p)).mp ⟨p, rfl⟩
      exact h1.trans (IsAffineOpen.fromSpec_preimage_basicOpen (hVaff i) (resTop i u))
  let D1 : Set Y := (Y.basicOpen eg : Set Y)
  let D2 : Set Y := (Y.basicOpen (1 - eg) : Set Y)
  have hcovD : Set.univ ⊆ D1 ∪ D2 := by
    intro y _
    have hy : y ∈ V 0 ⊔ V 1 := by rw [hcov]; trivial
    have hmem : ∀ i : Fin 2, y ∈ V i → y ∈ D1 ∪ D2 := fun i hyi => by
      rw [← (hVaff i).opensRange_fromSpec] at hyi
      obtain ⟨p, rfl⟩ := hyi
      by_cases hp : resTop i eg ∈ p.asIdeal
      · refine Or.inr ((SetLike.ext_iff.mp (hpre_top i (1 - eg)) p).mpr fun h1 => ?_)
        have h1' : 1 - resTop i eg ∈ p.asIdeal := by
          have hs : resTop i (1 - eg) = 1 - resTop i eg :=
            (map_sub (resTop i) 1 eg).trans (by rw [map_one (resTop i)])
          rwa [← hs]
        exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
          (by simpa using p.asIdeal.add_mem hp h1') isUnit_one)
      · exact Or.inl ((SetLike.ext_iff.mp (hpre_top i eg) p).mpr hp)
    exact hy.elim (hmem 0) (hmem 1)
  have hdisjD : ∀ z : Y, ¬(z ∈ D1 ∧ z ∈ D2) := fun z ⟨h1, h2⟩ => by
    have h12 : z ∈ Y.basicOpen (eg * (1 - eg)) := (Y.basicOpen_mul eg (1 - eg)).symm ▸ ⟨h1, h2⟩
    have hzeq : eg * (1 - eg) = 0 := by rw [mul_sub, mul_one, heg_idem, sub_self]
    have hbot : Y.basicOpen (eg * (1 - eg)) = ⊥ := by rw [hzeq]; exact Y.basicOpen_zero ⊤
    have hmem_bot : z ∈ (⊥ : Y.Opens) := hbot ▸ h12
    exact hmem_bot
  have idem_zero : ∀ {a : Γ(Y, V 0)}, a * a = a → PrimeSpectrum.basicOpen a = ⊥ → a = 0 := by
    intro a ha hbo
    have hnil : a ∈ nilradical Γ(Y, V 0) := by
      rw [nilradical_eq_sInf, Ideal.mem_sInf]
      intro I hI; by_contra hni; exact (SetLike.ext_iff.mp hbo ⟨I, hI⟩).mp hni
    obtain ⟨n, hn⟩ := hnil
    have hpow : ∀ m : ℕ, a ^ (m + 1) = a := fun m => by
      induction m with
      | zero => exact pow_one a
      | succ r ihr => rw [pow_succ, ihr, ha]
    cases n with
    | zero => rw [pow_zero] at hn; rw [← mul_one a, hn, mul_zero]
    | succ r => rw [← hpow r, hn]
  by_cases hD1 : D1.Nonempty
  · right
    have hD2 : D2 = ∅ := by
      by_contra hne
      obtain ⟨y1, hy1⟩ := hD1
      obtain ⟨y2, hy2⟩ := Set.nonempty_iff_ne_empty.mpr hne
      obtain ⟨z, _, hz⟩ := isPreconnected_univ D1 D2 (Y.basicOpen eg).isOpen
        (Y.basicOpen (1 - eg)).isOpen hcovD ⟨y1, trivial, hy1⟩ ⟨y2, trivial, hy2⟩
      exact hdisjD z hz
    have h1e0 : 1 - e0 = 0 := idem_zero
      (by calc (1 - e0) * (1 - e0) = 1 - 2 * e0 + e0 * e0 := by ring
            _ = 1 - e0 := by rw [he0']; ring)
      (by
        have heq1 : 1 - e0 = resTop 0 (1 - eg) :=
          ((map_sub (resTop 0) 1 eg).trans (by rw [map_one (resTop 0), heg0])).symm
        rw [heq1, ← hpre_top 0 (1 - eg)]
        ext p
        exact ⟨fun h => (Set.eq_empty_iff_forall_notMem.mp hD2) _ h, False.elim⟩)
    rw [(sub_eq_zero.mp h1e0).symm, map_one]
  · left
    have hD1' : D1 = ∅ := Set.not_nonempty_iff_eq_empty.mp hD1
    have he0_0 : e0 = 0 := idem_zero he0' (by
      rw [show PrimeSpectrum.basicOpen e0 = PrimeSpectrum.basicOpen (resTop 0 eg) from
        congr_arg PrimeSpectrum.basicOpen heg0.symm, ← hpre_top 0 eg]
      ext p
      exact ⟨fun h => (Set.eq_empty_iff_forall_notMem.mp hD1') _ h, False.elim⟩)
    rw [he0_0, map_zero]

private lemma openImmersion_res_specMap {X1 : Scheme.{0}} {Af Ax : Type} [CommRing Af] [CommRing Ax]
    (α : CommRingCat.of Af ⟶ CommRingCat.of Ax) (Uf Ux : X1.Opens)
    (ιf : Spec (.of Af) ⟶ X1) [IsOpenImmersion ιf] (hιf_img : ιf ''ᵁ ⊤ = Uf)
    (ιx : Spec (.of Ax) ⟶ X1) [IsOpenImmersion ιx] (hιx_img : ιx ''ᵁ ⊤ = Ux)
    (hcomm : Spec.map α ≫ ιf = ιx) (hle : Ux ≤ Uf) (r : Af) :
    (X1.presheaf.map (homOfLE hle).op).hom
      (((Scheme.ΓSpecIso (.of Af)).inv ≫
        (ιf.appIso ⊤).inv ≫ X1.presheaf.map (eqToHom hιf_img.symm).op).hom r) =
    ((Scheme.ΓSpecIso (.of Ax)).inv ≫
      (ιx.appIso ⊤).inv ≫ X1.presheaf.map (eqToHom hιx_img.symm).op).hom (α.hom r) := by
  apply (ConcreteCategory.bijective_of_isIso
    (X1.presheaf.map (eqToHom hιx_img).op ≫ (ιx.appIso ⊤).hom)).1
  have hrhs : (X1.presheaf.map (eqToHom hιx_img).op ≫ (ιx.appIso ⊤).hom).hom
      (((Scheme.ΓSpecIso (.of Ax)).inv ≫
        (ιx.appIso ⊤).inv ≫ X1.presheaf.map (eqToHom hιx_img.symm).op).hom (α.hom r)) =
      (Scheme.ΓSpecIso (.of Ax)).inv.hom (α.hom r) := by
    have hcan : X1.presheaf.map (eqToHom hιx_img.symm).op ≫
        X1.presheaf.map (eqToHom hιx_img).op = 𝟙 _ := by
      rw [← X1.presheaf.map_comp, ← op_comp, eqToHom_trans, eqToHom_refl, op_id,
        X1.presheaf.map_id]
    exact congr_arg (fun ψ => ψ.hom (α.hom r))
      (show (Scheme.ΓSpecIso (.of Ax)).inv ≫ (ιx.appIso ⊤).inv ≫
        (X1.presheaf.map (eqToHom hιx_img.symm).op ≫ X1.presheaf.map (eqToHom hιx_img).op) ≫
        (ιx.appIso ⊤).hom = (Scheme.ΓSpecIso (.of Ax)).inv by
        rw [hcan, Category.id_comp, Iso.inv_hom_id, Category.comp_id])
  have hnat : (Scheme.ΓSpecIso (.of Ax)).inv.hom (α.hom r) =
      ((Spec.map α).app ⊤).hom ((Scheme.ΓSpecIso (.of Af)).inv.hom r) :=
    congr_arg (fun ψ => ψ.hom r)
      (show α ≫ (Scheme.ΓSpecIso (.of Ax)).inv =
        (Scheme.ΓSpecIso (.of Af)).inv ≫ (Spec.map α).appTop by
        rw [← cancel_mono (Scheme.ΓSpecIso (.of Ax)).hom, Category.assoc, Category.assoc,
          Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc])
  have hlhs : (X1.presheaf.map (eqToHom hιx_img).op ≫ (ιx.appIso ⊤).hom).hom
      ((X1.presheaf.map (homOfLE hle).op).hom
        (((Scheme.ΓSpecIso (.of Af)).inv ≫
          (ιf.appIso ⊤).inv ≫ X1.presheaf.map (eqToHom hιf_img.symm).op).hom r)) =
      ((Spec.map α).app ⊤).hom ((Scheme.ΓSpecIso (.of Af)).inv.hom r) := by
    have hmap : X1.presheaf.map (eqToHom hιf_img.symm).op ≫
        X1.presheaf.map (homOfLE hle).op ≫
        X1.presheaf.map (eqToHom hιx_img).op ≫ (ιx.appIso ⊤).hom =
        (ιf.appIso ⊤).hom ≫ (Spec.map α).app ⊤ := by
      rw [Scheme.Hom.appIso_hom', Scheme.Hom.appIso_hom', Scheme.Hom.app_eq_appLE,
        show eqToHom hιx_img = homOfLE hιx_img.le from rfl,
        show eqToHom hιf_img.symm = homOfLE hιf_img.symm.le from rfl,
        Scheme.Hom.map_appLE, Scheme.Hom.map_appLE, Scheme.Hom.map_appLE,
        Scheme.Hom.appLE_comp_appLE]
      have hc : ∀ (k₁ k₂ : Spec (.of Ax) ⟶ X1) (_ : k₁ = k₂) (e₁ e₂),
          k₁.appLE (ιf ''ᵁ ⊤) ⊤ e₁ = k₂.appLE (ιf ''ᵁ ⊤) ⊤ e₂ := by
        intro k₁ k₂ hk _ _; subst hk; rfl
      exact hc ιx (Spec.map α ≫ ιf) hcomm.symm _ _
    exact congr_arg (fun ψ => ψ.hom r)
      (show (Scheme.ΓSpecIso (.of Af)).inv ≫ (ιf.appIso ⊤).inv ≫
        (X1.presheaf.map (eqToHom hιf_img.symm).op ≫ X1.presheaf.map (homOfLE hle).op ≫
          X1.presheaf.map (eqToHom hιx_img).op ≫ (ιx.appIso ⊤).hom) =
        (Scheme.ΓSpecIso (.of Af)).inv ≫ (Spec.map α).app ⊤ by
        have hcan : (ιf.appIso ⊤).inv ≫ ((ιf.appIso ⊤).hom ≫ (Spec.map α).app ⊤) =
            (Spec.map α).app ⊤ := Iso.inv_hom_id_assoc _ _
        exact congr_arg ((Scheme.ΓSpecIso (.of Af)).inv ≫ ·)
          ((congr_arg ((ιf.appIso ⊤).inv ≫ ·) hmap).trans hcan))
  exact hlhs.trans (hnat.symm.trans hrhs.symm)

private lemma isLocalization_of_basicOpen_eq {Y : Scheme.{0}} {V W : Y.Opens} (hV : IsAffineOpen V)
    (hle : W ≤ V) (s : Γ(Y, V)) (hbo : Y.basicOpen s = W) :
    @IsLocalization.Away Γ(Y, V) _ s Γ(Y, W) _ (Y.presheaf.map (homOfLE hle).op).hom.toAlgebra := by
  have h0 : IsLocalization.Away s Γ(Y, Y.basicOpen s) := hV.isLocalization_basicOpen s
  let eB : Γ(Y, Y.basicOpen s) ≃+* Γ(Y, W) :=
    (Y.presheaf.mapIso (eqToIso hbo.symm).op).commRingCatIsoToRingEquiv
  let ρ : Γ(Y, V) →+* Γ(Y, W) := (Y.presheaf.map (homOfLE hle).op).hom
  have hcomp : ∀ b : Γ(Y, V), eB (algebraMap Γ(Y, V) Γ(Y, Y.basicOpen s) b) = ρ b := fun b => by
    change (Y.presheaf.map (homOfLE (Y.basicOpen_le s)).op ≫
      Y.presheaf.map (eqToHom hbo.symm).op).hom b = _
    rw [← Y.presheaf.map_comp]; rfl
  let _ := ρ.toAlgebra
  exact
    { map_units := fun t => by
        change IsUnit (ρ t); rw [← hcomp t]
        exact (IsLocalization.map_units Γ(Y, Y.basicOpen s) t).map eB.toRingHom
      surj := fun z => by
        obtain ⟨q, hq⟩ := IsLocalization.surj (M := Submonoid.powers s) (eB.symm z)
        refine ⟨q, eB.symm.injective ?_⟩
        change eB.symm (z * ρ q.2) = eB.symm (ρ q.1)
        rw [map_mul, ← hcomp q.2, ← hcomp q.1, RingEquiv.symm_apply_apply,
          RingEquiv.symm_apply_apply]; exact hq
      exists_of_eq := fun {x y} hxy =>
        IsLocalization.exists_of_eq (M := Submonoid.powers s) (eB.injective (by
          rw [hcomp x, hcomp y]; exact hxy)) }

private lemma p1_isEtaleSimplyConnected (k : Type) [Field k] [IsAlgClosed k]
    (eChart : ∀ i : Fin 2,
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) k) (MvPolynomial.X i) ≃+* k[X])
    (heChart_X : ∀ i : Fin 2,
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      (eChart i).symm X = HomogeneousLocalization.mk (𝒜 := 𝒜)
        (x := Submonoid.powers (MvPolynomial.X i))
        ⟨1, ⟨MvPolynomial.X (1 - i), MvPolynomial.isHomogeneous_X k (1 - i)⟩,
          ⟨MvPolynomial.X i ^ 1, by rw [pow_one]; exact MvPolynomial.isHomogeneous_X k i⟩,
          ⟨1, rfl⟩⟩)
    (eOv :
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      HomogeneousLocalization.Away
        (MvPolynomial.homogeneousSubmodule (Fin 2) k)
        (MvPolynomial.X 0 * MvPolynomial.X 1) ≃+* Localization.Away (X : k[X]))
    (heOv0 : ∀ p : k[X],
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      eOv (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 1) rfl
        ((eChart 0).symm p)) = algebraMap k[X] (Localization.Away (X : k[X])) p)
    (heOv1 : ∀ q : k[X],
      letI := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
      let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
      eOv (HomogeneousLocalization.awayMap 𝒜 (MvPolynomial.isHomogeneous_X k 0)
        (mul_comm _ _) ((eChart 1).symm q)) =
        Polynomial.aeval
          (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X])) q)
    (hsup : p1Open k 0 ⊔ p1Open k 1 = ⊤)
    (halgCore : ∀ (B₀ B₁ B₀₁ : Type) [CommRing B₀] [CommRing B₁] [CommRing B₀₁]
      [Algebra k[X] B₀] [Algebra k[X] B₁] [Algebra (Localization.Away (X : k[X])) B₀₁]
      [Module.Finite k[X] B₀] [Module.Finite k[X] B₁]
      [Algebra.Etale k[X] B₀] [Algebra.Etale k[X] B₁] [Nontrivial B₀]
      (ρ₀ : B₀ →+* B₀₁) (ρ₁ : B₁ →+* B₀₁),
      (∀ p : k[X], ρ₀ (algebraMap k[X] B₀ p) =
        algebraMap (Localization.Away (X : k[X])) B₀₁ (algebraMap k[X] _ p)) →
      (∀ q : k[X], ρ₁ (algebraMap k[X] B₁ q) =
        algebraMap (Localization.Away (X : k[X])) B₀₁
          (Polynomial.aeval
            (IsLocalization.Away.invSelf (S := Localization.Away (X : k[X])) (X : k[X])) q)) →
      @IsLocalization.Away B₀ _ (algebraMap k[X] B₀ X) B₀₁ _ ρ₀.toAlgebra →
      @IsLocalization.Away B₁ _ (algebraMap k[X] B₁ X) B₀₁ _ ρ₁.toAlgebra →
      (∀ e : B₀₁, e ∈ Set.range ρ₀ → e ∈ Set.range ρ₁ → e * e = e → e = 0 ∨ e = 1) →
      Function.Bijective (algebraMap k[X] B₀) ∧ Function.Bijective (algebraMap k[X] B₁)) :
    IsEtaleSimplyConnected (projSpace k 1) := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let X1 : Scheme.{0} := projSpace k 1
  let L := Localization.Away (X : k[X])
  intro Y g hfin het hne hconn
  have hcov : (⨆ i : Fin 2, p1Open k i) = ⊤ := p1_charts_iSup k hsup
  let U : Fin 2 → X1.Opens := p1Open k
  let U01 : X1.Opens := Proj.basicOpen 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
  have hU01_eq : U01 = U 0 ⊓ U 1 := Proj.basicOpen_mul 𝒜 _ _
  have hU01_le : ∀ i : Fin 2, U01 ≤ U i := fun i => by
    rw [hU01_eq]; fin_cases i
    · exact inf_le_left
    · exact inf_le_right
  let ιChart (i : Fin 2) : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i))) ⟶ X1 :=
    Proj.awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have hι_open : ∀ i : Fin 2, IsOpenImmersion (ιChart i) := fun i =>
    p1_awayι_isOpenImmersion k (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have hU_range : ∀ i : Fin 2, (ιChart i).opensRange = U i := fun i =>
    Proj.opensRange_awayι 𝒜 (MvPolynomial.X i) (MvPolynomial.isHomogeneous_X k i) Nat.one_pos
  have hU_aff : ∀ i : Fin 2, IsAffineOpen (U i) := fun i => by
    rw [← hU_range i]; exact isAffineOpen_opensRange (ιChart i)
  let ι01 : Spec (.of (HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X 0 * MvPolynomial.X 1))) ⟶ X1 :=
    Proj.awayι 𝒜 (MvPolynomial.X 0 * MvPolynomial.X 1)
      (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k 0)
        (MvPolynomial.isHomogeneous_X k 1)) (by omega)
  have hι01_open : IsOpenImmersion ι01 :=
    p1_awayι_isOpenImmersion k
      (SetLike.mul_mem_graded (MvPolynomial.isHomogeneous_X k 0)
        (MvPolynomial.isHomogeneous_X k 1)) (by omega)
  let isoΓ (i : Fin 2) : CommRingCat.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X i)) ≅
      Γ(X1, U i) :=
    (Scheme.ΓSpecIso _).symm ≪≫ ((ιChart i).appIso ⊤).symm ≪≫
      X1.presheaf.mapIso (eqToIso (by rw [Scheme.Hom.image_top_eq_opensRange, hU_range i])).op
  let φU (i : Fin 2) : k[X] ≃+* Γ(X1, U i) :=
    (eChart i).symm.trans (isoΓ i).commRingCatIsoToRingEquiv
  have hU01_range : ι01.opensRange = U01 := Proj.opensRange_awayι 𝒜 _ _ _
  let isoΓ01 : CommRingCat.of (HomogeneousLocalization.Away 𝒜
      (MvPolynomial.X 0 * MvPolynomial.X 1)) ≅ Γ(X1, U01) :=
    (Scheme.ΓSpecIso _).symm ≪≫ (ι01.appIso ⊤).symm ≪≫
      X1.presheaf.mapIso (eqToIso (by rw [Scheme.Hom.image_top_eq_opensRange, hU01_range])).op
  let φ01 : L ≃+* Γ(X1, U01) := eOv.symm.trans isoΓ01.commRingCatIsoToRingEquiv
  have hres0 : ∀ p : k[X],
      (X1.presheaf.map (homOfLE (hU01_le 0)).op).hom (φU 0 p) =
        φ01 (algebraMap k[X] L p) := fun p => by
    rw [← heOv0 p]
    change _ = isoΓ01.hom.hom (eOv.symm (eOv _))
    rw [RingEquiv.symm_apply_apply]
    exact openImmersion_res_specMap
      (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜
        (MvPolynomial.isHomogeneous_X k 1) rfl))
      (U 0) U01 (ιChart 0)
      (by rw [Scheme.Hom.image_top_eq_opensRange, hU_range 0]) ι01
      (by rw [Scheme.Hom.image_top_eq_opensRange, hU01_range])
      (Proj.SpecMap_awayMap_awayι 𝒜 _ _ _ rfl) (hU01_le 0) ((eChart 0).symm p)
  have hres1 : ∀ q : k[X],
      (X1.presheaf.map (homOfLE (hU01_le 1)).op).hom (φU 1 q) =
        φ01 (Polynomial.aeval (IsLocalization.Away.invSelf (S := L) (X : k[X])) q) := fun q => by
    rw [← heOv1 q]
    change _ = isoΓ01.hom.hom (eOv.symm (eOv _))
    rw [RingEquiv.symm_apply_apply]
    exact openImmersion_res_specMap
      (CommRingCat.ofHom (HomogeneousLocalization.awayMap 𝒜
        (MvPolynomial.isHomogeneous_X k 0) (mul_comm _ _)))
      (U 1) U01 (ιChart 1)
      (by rw [Scheme.Hom.image_top_eq_opensRange, hU_range 1]) ι01
      (by rw [Scheme.Hom.image_top_eq_opensRange, hU01_range])
      (Proj.SpecMap_awayMap_awayι 𝒜 _ _ _ (mul_comm _ _)) (hU01_le 1) ((eChart 1).symm q)
  have hbasic_U : ∀ i : Fin 2, X1.basicOpen (φU i X) = U01 := fun i =>
    (p1_chart_basicOpen_X k i (eChart i) (heChart_X i) (φU i X) rfl).trans hU01_eq.symm
  let Y_U (i : Fin 2) : Y.Opens := g ⁻¹ᵁ U i
  let Y01 : Y.Opens := g ⁻¹ᵁ U01
  have hY_aff : ∀ i : Fin 2, IsAffineOpen (Y_U i) := fun i => (hU_aff i).preimage g
  let B (i : Fin 2) : Type := Γ(Y, Y_U i)
  let B01 : Type := Γ(Y, Y01)
  let fB (i : Fin 2) : k[X] →+* B i := (g.app (U i)).hom.comp (φU i).toRingHom
  let fB01 : L →+* B01 := (g.app U01).hom.comp φ01.toRingHom
  let algB (i : Fin 2) : Algebra k[X] (B i) := (fB i).toAlgebra
  let algB01 : Algebra L B01 := fB01.toAlgebra
  have hfinB : ∀ i : Fin 2, @Module.Finite k[X] (B i) _ _ (algB i).toModule := fun i => by
    have hspec : IsFinite (Spec.map (g.appLE (U i) (Y_U i) le_rfl)) := by
      have heq := IsAffineOpen.SpecMap_appLE_fromSpec g (hU_aff i) (hY_aff i) le_rfl
      have hfac : Spec.map (g.appLE (U i) (Y_U i) le_rfl) =
          (hY_aff i).isoSpec.inv ≫ (g ∣_ U i) ≫ (hU_aff i).isoSpec.hom := by
        rw [← cancel_mono (hU_aff i).fromSpec, heq]
        change _ = (hY_aff i).isoSpec.inv ≫ (g ∣_ U i) ≫ ((hU_aff i).isoSpec.hom ≫
          (hU_aff i).fromSpec)
        rw [← IsAffineOpen.isoSpec_inv_ι (hU_aff i), Iso.hom_inv_id_assoc, morphismRestrict_ι,
          ← Category.assoc, IsAffineOpen.isoSpec_inv_ι]
      rw [hfac]; infer_instance
    have hf0 : RingHom.Finite (g.app (U i)).hom := by
      rw [Scheme.Hom.app_eq_appLE]
      exact (IsFinite.SpecMap_iff (g.appLE (U i) (Y_U i) le_rfl)).mp hspec
    exact RingHom.Finite.comp hf0 (RingHom.Finite.of_surjective _ (φU i).surjective)
  have hetB : ∀ i : Fin 2, @Algebra.Etale k[X] (B i) _ _ (algB i) := fun i => by
    have he0 : RingHom.Etale (g.app (U i)).hom := by
      rw [Scheme.Hom.app_eq_appLE]
      exact @HasRingHomProperty.appLE @Etale RingHom.Etale inferInstance _ _ g het
        ⟨U i, hU_aff i⟩ ⟨Y_U i, hY_aff i⟩ le_rfl
    let _ : Algebra k[X] Γ(X1, U i) := (φU i).toRingHom.toAlgebra
    let _ : Algebra Γ(X1, U i) (B i) := (g.app (U i)).hom.toAlgebra
    let _ : Algebra k[X] (B i) := algB i
    have _ : IsScalarTower k[X] Γ(X1, U i) (B i) := IsScalarTower.of_algebraMap_eq' rfl
    let φAlg : k[X] ≃ₐ[k[X]] Γ(X1, U i) :=
      { φU i with commutes' := fun _ => rfl }
    have _ : Algebra.Etale k[X] Γ(X1, U i) := Algebra.Etale.of_equiv φAlg
    have _ : Algebra.Etale Γ(X1, U i) (B i) := he0
    exact Algebra.Etale.comp k[X] Γ(X1, U i) (B i)
  let ρ (i : Fin 2) : B i →+* B01 :=
    (Y.presheaf.map (homOfLE (fun _ hx => hU01_le i hx : Y01 ≤ Y_U i)).op).hom
  have hρ0 : ∀ p : k[X], ρ 0 (fB 0 p) = fB01 (algebraMap k[X] L p) := fun p => by
    have hnat := congr_arg (fun ψ => ψ.hom (φU 0 p)) (g.naturality (homOfLE (hU01_le 0)).op)
    exact hnat.symm.trans (congr_arg (g.app U01).hom (hres0 p))
  have hρ1 : ∀ q : k[X], ρ 1 (fB 1 q) =
      fB01 (Polynomial.aeval (IsLocalization.Away.invSelf (S := L) (X : k[X])) q) := fun q => by
    have hnat := congr_arg (fun ψ => ψ.hom (φU 1 q)) (g.naturality (homOfLE (hU01_le 1)).op)
    exact hnat.symm.trans (congr_arg (g.app U01).hom (hres1 q))
  have hlocB : ∀ i : Fin 2, @IsLocalization.Away (B i) _ (fB i X) B01 _ (ρ i).toAlgebra :=
    fun i => isLocalization_of_basicOpen_eq (hY_aff i) (fun _ hx => hU01_le i hx) (fB i X)
      (by change Y.basicOpen ((g.app (U i)).hom (φU i X)) = g ⁻¹ᵁ U01
          rw [← Scheme.preimage_basicOpen, hbasic_U i])
  have hρ_inj : ∀ i : Fin 2, Function.Injective (ρ i) := fun i => by
    let _ : Algebra k[X] (B i) := algB i
    have _ : Algebra.Etale k[X] (B i) := hetB i
    have htf : Module.IsTorsionFree k[X] (B i) := inferInstance
    intro a b hab
    have h0 : ρ i (a - b) = 0 := by rw [map_sub, hab, sub_self]
    obtain ⟨s, hs⟩ := (@IsLocalization.map_eq_zero_iff (B i) _ (Submonoid.powers (fB i X))
      B01 _ (ρ i).toAlgebra (hlocB i) (a - b)).mp h0
    obtain ⟨r, hsr⟩ := s.2
    have hsmul : (X : k[X]) ^ r • (a - b) = 0 := by
      change fB i (X ^ r) * (a - b) = 0
      change (s : B i) * (a - b) = 0 at hs
      change fB i X ^ r = (s : B i) at hsr
      rwa [map_pow, hsr]
    exact sub_eq_zero.mp (smul_eq_zero.mp hsmul |>.resolve_left (pow_ne_zero r X_ne_zero))
  have hY_cov : Y_U 0 ⊔ Y_U 1 = ⊤ :=
    top_le_iff.mp fun y _ => by
      have : g.base y ∈ U 0 ⊔ U 1 := by rw [hsup]; trivial
      exact this
  have hnt0 : Nontrivial (B 0) := by
    by_contra hnot
    rw [not_nontrivial_iff_subsingleton] at hnot
    have h01 : (1 : B01) = 0 := by
      rw [← map_one (ρ 0), ← map_zero (ρ 0)]; exact congr_arg (ρ 0) (Subsingleton.elim 1 0)
    have h1 : (1 : B 1) = 0 := hρ_inj 1 (by rw [map_one, map_zero]; exact h01)
    obtain ⟨y⟩ := hne
    have hy : y ∈ Y_U 0 ⊔ Y_U 1 := by rw [hY_cov]; trivial
    rcases hy with hy0 | hy1
    · have : Subsingleton (PrimeSpectrum (B 0)) := by
        constructor; intro p; exact False.elim (p.isPrime.ne_top
          (Ideal.eq_top_of_isUnit_mem _ (by rw [Subsingleton.elim (1 : B 0) 0]; exact p.1.zero_mem)
            isUnit_one))
      rw [← (hY_aff 0).opensRange_fromSpec] at hy0
      obtain ⟨p, _⟩ := hy0
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (by rw [Subsingleton.elim (1 : B 0) 0]; exact p.1.zero_mem) isUnit_one)
    · rw [← (hY_aff 1).opensRange_fromSpec] at hy1
      obtain ⟨p, _⟩ := hy1
      exact p.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _
        (by rw [h1]; exact p.1.zero_mem) isUnit_one)
  have hidem : ∀ e : B01, e ∈ Set.range (ρ 0) → e ∈ Set.range (ρ 1) →
      e * e = e → e = 0 ∨ e = 1 :=
    idempotent_eq_zero_or_one_of_connected Y_U Y01
      (by change g ⁻¹ᵁ (U 0 ⊓ U 1) = g ⁻¹ᵁ U01; rw [hU01_eq]) hY_aff hY_cov
      (fun i _ hx => hU01_le i hx) hρ_inj
  obtain ⟨hbij0, hbij1⟩ := @halgCore (B 0) (B 1) B01 _ _ _ (algB 0) (algB 1) algB01
    (hfinB 0) (hfinB 1) (hetB 0) (hetB 1) hnt0 (ρ 0) (ρ 1) hρ0 hρ1 (hlocB 0) (hlocB 1) hidem
  have hbij_i : ∀ i : Fin 2, Function.Bijective (g.appLE (U i) (Y_U i) le_rfl).hom := fun i => by
    have hbi : Function.Bijective (fB i) := by fin_cases i; exacts [hbij0, hbij1]
    have hfeq : (g.appLE (U i) (Y_U i) le_rfl).hom = (fB i).comp (φU i).symm.toRingHom := by
      ext x
      have happ : (g.appLE (U i) (Y_U i) le_rfl).hom x = (g.app (U i)).hom x := by
        rw [Scheme.Hom.app_eq_appLE]
      rw [happ]; change _ = (g.app (U i)).hom (φU i ((φU i).symm x))
      rw [RingEquiv.apply_symm_apply]
    rw [hfeq]; exact hbi.comp (φU i).symm.bijective
  refine (IsZariskiLocalAtTarget.iff_of_iSup_eq_top (P := MorphismProperty.isomorphisms Scheme)
    U hcov).mpr fun i => ?_
  change IsIso (g ∣_ U i)
  have happ_iso : IsIso (g.appLE (U i) (Y_U i) le_rfl) :=
    (ConcreteCategory.isIso_iff_bijective _).mpr (hbij_i i)
  have hfac : g ∣_ U i =
      (hY_aff i).isoSpec.hom ≫ Spec.map (g.appLE (U i) (Y_U i) le_rfl) ≫
        (hU_aff i).isoSpec.inv := by
    rw [← cancel_mono (U i).ι]
    simp only [Category.assoc, morphismRestrict_ι, IsAffineOpen.isoSpec_inv_ι]
    rw [IsAffineOpen.SpecMap_appLE_fromSpec g (hU_aff i) (hY_aff i) le_rfl,
      ← Category.assoc, ← IsAffineOpen.isoSpec_inv_ι, Iso.hom_inv_id_assoc]
  rw [hfac]; infer_instance

private lemma crysEmb_surjective {p : ℕ} [hp : Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {X : Scheme.{0}} {π : X ⟶ Spec (.of k)} (S : CrysObj p π) :
    Function.Surjective S.emb.base := by
  have hci : IsClosedImmersion S.emb := S.isClosedImmersion_emb
  intro t
  by_contra hnt
  obtain ⟨V₁, ht₁, ⟨n, hpn⟩⟩ := S.isLocallyNilpotent_p t
  let V₂ : S.T.Opens :=
    ⟨(Set.range S.emb.base)ᶜ, S.emb.isClosedEmbedding.isClosed_range.isOpen_compl⟩
  have ht₁₂ : t ∈ V₁ ⊓ V₂ := ⟨ht₁, hnt⟩
  obtain ⟨V, hVaff, htV, hVle⟩ :=
    (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.T.isBasis_affineOpens) ht₁₂
  have hV_aff : IsAffineOpen V := hVaff
  have hpnV : (p : Γ(S.T, V)) ^ n = 0 := by
    rw [← map_natCast (S.T.presheaf.map (homOfLE (hVle.trans inf_le_left)).op).hom,
      ← map_pow, hpn, map_zero]
  have hpre_bot : S.emb ⁻¹ᵁ V = ⊥ := by
    ext u
    exact ⟨fun hu => (hVle hu).2 ⟨u, rfl⟩, False.elim⟩
  have h1_ker : (1 : Γ(S.T, V)) ∈ RingHom.ker (S.emb.app V).hom := by
    have : Subsingleton Γ(S.U, S.emb ⁻¹ᵁ V) := by rw [hpre_bot]; infer_instance
    exact Subsingleton.elim _ _
  let dp := S.dpow V
  let I := RingHom.ker (S.emb.app V).hom
  have hxp : ∀ x ∈ I, ∃ y ∈ I, x ^ p = (p : Γ(S.T, V)) * y := by
    intro x hx
    have hfact : ∀ m : ℕ, (m.factorial : Γ(S.T, V)) * dp.dpow m x = x ^ m := fun m => by
      induction m with
      | zero => simp [dp.dpow_zero hx]
      | succ r ihr =>
        have h1 := dp.mul_dpow (m := 1) (n := r) hx
        rw [dp.dpow_one hx, show 1 + r = r + 1 from Nat.add_comm 1 r,
          Nat.choose_one_right] at h1
        calc ((r + 1).factorial : Γ(S.T, V)) * dp.dpow (r + 1) x
            = (r.factorial : Γ(S.T, V)) * (((r + 1 : ℕ) : Γ(S.T, V)) * dp.dpow (r + 1) x) := by
                rw [Nat.factorial_succ, Nat.cast_mul]; ring
          _ = x * ((r.factorial : Γ(S.T, V)) * dp.dpow r x) := by rw [← h1]; ring
          _ = x ^ (r + 1) := by rw [ihr, pow_succ']
    have hpf := hfact p
    obtain ⟨r, hr⟩ : ∃ r, p = r + 1 := ⟨p - 1, (Nat.sub_add_cancel hp.1.pos).symm⟩
    have hfp : p.factorial = p * r.factorial := by rw [hr, Nat.factorial_succ, ← hr]
    refine ⟨(r.factorial : Γ(S.T, V)) * dp.dpow p x,
      I.mul_mem_left _ (dp.dpow_mem hp.1.ne_zero hx), ?_⟩
    rw [← hpf, hfp, Nat.cast_mul, mul_assoc]
  have hiter : ∀ m : ℕ, ∃ y ∈ I, (1 : Γ(S.T, V)) = (p : Γ(S.T, V)) ^ m * y := fun m => by
    induction m with
    | zero => exact ⟨1, h1_ker, by simp⟩
    | succ m ihm =>
      obtain ⟨y, hy, h1y⟩ := ihm
      obtain ⟨z, hz, hyz⟩ := hxp y hy
      refine ⟨(p : Γ(S.T, V)) ^ (m * (p - 1)) * z, I.mul_mem_left _ hz, ?_⟩
      have h1p := congr_arg (· ^ p) h1y
      have hexp : m * p + 1 = m + 1 + m * (p - 1) := by
        have := hp.1.pos
        calc m * p + 1 = m * ((p - 1) + 1) + 1 := by rw [Nat.sub_add_cancel this]
          _ = m + 1 + m * (p - 1) := by ring
      rw [one_pow, mul_pow, hyz, ← pow_mul] at h1p
      calc (1 : Γ(S.T, V)) = (p : Γ(S.T, V)) ^ (m * p + 1) * z := by
            rw [h1p, pow_succ]; ring
        _ = (p : Γ(S.T, V)) ^ (m + 1) * ((p : Γ(S.T, V)) ^ (m * (p - 1)) * z) := by
            rw [hexp, pow_add, mul_assoc]
  obtain ⟨y, _, h10⟩ := hiter n
  rw [hpnV, zero_mul] at h10
  rw [← hV_aff.opensRange_fromSpec] at htV
  obtain ⟨q, _⟩ := htV
  exact q.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem _ (by rw [h10]; exact q.1.zero_mem) isUnit_one)

private def crysOpen {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (S : CrysObj p (projSpaceToSpec k 1)) : S.T.Opens :=
  { carrier := S.emb.base '' ((S.U.ι ⁻¹ᵁ p1Open k 0 : S.U.toScheme.Opens) : Set S.U.toScheme)
    is_open' := by
      have _ : IsClosedImmersion S.emb := S.isClosedImmersion_emb
      have hcl := S.emb.isClosedEmbedding
      have hsurj := crysEmb_surjective S
      let W := (S.U.ι ⁻¹ᵁ p1Open k 0 : S.U.toScheme.Opens)
      have hcompl : (S.emb.base '' (W : Set S.U.toScheme))ᶜ =
          S.emb.base '' (W : Set S.U.toScheme)ᶜ := by
        ext t; constructor
        · intro ht
          obtain ⟨u, rfl⟩ := hsurj t
          exact ⟨u, fun hu => ht ⟨u, hu, rfl⟩, rfl⟩
        · rintro ⟨u, hu, rfl⟩ ⟨u', hu', heq⟩
          exact hu (hcl.injective heq ▸ hu')
      rw [← isClosed_compl_iff, hcompl]
      exact hcl.isClosedMap _ W.isOpen.isClosed_compl }

private lemma crysOpen_preimage {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    {S₁ S₂ : CrysObj p (projSpaceToSpec k 1)} (φ : CrysHom S₁ S₂) :
    crysOpen S₁ = φ.mor ⁻¹ᵁ crysOpen S₂ := by
  have _ : IsClosedImmersion S₁.emb := S₁.isClosedImmersion_emb
  have _ : IsClosedImmersion S₂.emb := S₂.isClosedImmersion_emb
  have hsurj₁ := crysEmb_surjective S₁
  have hinj₁ := S₁.emb.isClosedEmbedding.injective
  have hinj₂ := S₂.emb.isClosedEmbedding.injective
  have hcomm : ∀ u : S₁.U, φ.mor.base (S₁.emb.base u) =
      S₂.emb.base (((projSpace k 1).homOfLE φ.le_U).base u) := fun u => by
    change (S₁.emb ≫ φ.mor).base u = ((projSpace k 1).homOfLE φ.le_U ≫ S₂.emb).base u
    rw [φ.emb_mor]
  have hval : ∀ u : S₁.U, (((projSpace k 1).homOfLE φ.le_U).base u).1 = u.1 := fun u => by
    change (((projSpace k 1).homOfLE φ.le_U ≫ S₂.U.ι).base u) = u.1
    rw [Scheme.homOfLE_ι]; rfl
  ext t
  obtain ⟨u, rfl⟩ := hsurj₁ t
  constructor
  · rintro ⟨u', hu', heq⟩
    have huu : u' = u := hinj₁ heq
    rw [huu] at hu'
    change φ.mor.base (S₁.emb.base u) ∈ S₂.emb.base '' _
    rw [hcomm u]
    refine ⟨_, ?_, rfl⟩
    change (((projSpace k 1).homOfLE φ.le_U ≫ S₂.U.ι).base u) ∈ p1Open k 0
    rw [Scheme.homOfLE_ι]; exact hu'
  · intro ht
    change φ.mor.base (S₁.emb.base u) ∈ S₂.emb.base '' _ at ht
    rw [hcomm u] at ht
    obtain ⟨v, hv, hveq⟩ := ht
    have hv' := hinj₂ hveq
    refine ⟨u, ?_, rfl⟩
    change u.1 ∈ p1Open k 0
    rw [← hval u, ← hv']; exact hv

private lemma crysOpen_hasLocallyBasicOpen {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p]
    (hsup : p1Open k 0 ⊔ p1Open k 1 = ⊤)
    (s₁ : Γ(projSpace k 1, p1Open k 1))
    (hs₁ : (projSpace k 1).basicOpen s₁ = p1Open k 0 ⊓ p1Open k 1)
    (S : CrysObj p (projSpaceToSpec k 1)) :
    ∀ t : S.T, ∃ V : S.T.Opens, t ∈ V ∧ IsAffineOpen V ∧
      ∃ a : Γ(S.T, V), V ⊓ crysOpen S = S.T.basicOpen a := by
  have _ : IsClosedImmersion S.emb := S.isClosedImmersion_emb
  have hsurj := crysEmb_surjective S
  have hinj := S.emb.isClosedEmbedding.injective
  intro t
  obtain ⟨u, rfl⟩ := hsurj t
  by_cases hu0 : u.1 ∈ p1Open k 0
  · obtain ⟨V, hVaff, htV, hVle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.T.isBasis_affineOpens)
        (show S.emb.base u ∈ crysOpen S from ⟨u, hu0, rfl⟩)
    refine ⟨V, htV, hVaff, 1, ?_⟩
    rw [inf_eq_left.mpr hVle, Scheme.basicOpen_of_isUnit _ isUnit_one]
  · have hu1 : u.1 ∈ p1Open k 1 := by
      have : u.1 ∈ p1Open k 0 ⊔ p1Open k 1 := by rw [hsup]; trivial
      exact this.resolve_left hu0
    let W1 : S.T.Opens :=
      { carrier := S.emb.base '' ((S.U.ι ⁻¹ᵁ p1Open k 1 : S.U.toScheme.Opens) : Set _)
        is_open' := by
          have hcompl : (S.emb.base ''
              ((S.U.ι ⁻¹ᵁ p1Open k 1 : S.U.toScheme.Opens) : Set _))ᶜ =
              S.emb.base '' ((S.U.ι ⁻¹ᵁ p1Open k 1 : S.U.toScheme.Opens) : Set _)ᶜ := by
            ext z; constructor
            · intro hz; obtain ⟨v, rfl⟩ := hsurj z; exact ⟨v, fun hv => hz ⟨v, hv, rfl⟩, rfl⟩
            · rintro ⟨v, hv, rfl⟩ ⟨v', hv', heq⟩; exact hv (hinj heq ▸ hv')
          rw [← isClosed_compl_iff, hcompl]
          exact S.emb.isClosedEmbedding.isClosedMap _
            (S.U.ι ⁻¹ᵁ p1Open k 1).isOpen.isClosed_compl }
    obtain ⟨V, hVaff, htV, hVle⟩ :=
      (TopologicalSpace.Opens.isBasis_iff_nbhd.mp S.T.isBasis_affineOpens)
        (show S.emb.base u ∈ W1 from ⟨u, hu1, rfl⟩)
    have hpre_le : S.emb ⁻¹ᵁ V ≤ S.U.ι ⁻¹ᵁ p1Open k 1 := fun v hv => by
      obtain ⟨v', hv', heq⟩ := hVle hv
      exact hinj heq ▸ hv'
    let sV : Γ(S.U, S.emb ⁻¹ᵁ V) :=
      (S.U.toScheme.presheaf.map (homOfLE hpre_le).op).hom ((S.U.ι.app (p1Open k 1)).hom s₁)
    obtain ⟨a, ha⟩ := Scheme.Hom.app_surjective S.emb V hVaff sV
    refine ⟨V, htV, hVaff, a, ?_⟩
    have hpre_bo : S.emb ⁻¹ᵁ S.T.basicOpen a = (S.emb ⁻¹ᵁ V) ⊓ (S.U.ι ⁻¹ᵁ p1Open k 0) := by
      rw [Scheme.preimage_basicOpen, show (S.emb.app V).hom a = sV from ha,
        Scheme.basicOpen_res, ← Scheme.preimage_basicOpen, hs₁]
      ext v
      exact ⟨fun ⟨hvV, hv0, _⟩ => ⟨hvV, hv0⟩, fun ⟨hvV, hv0⟩ => ⟨hvV, hv0, hpre_le hvV⟩⟩
    ext z
    obtain ⟨v, rfl⟩ := hsurj z
    constructor
    · rintro ⟨hvV, ⟨v', hv0, heq⟩⟩
      exact (SetLike.ext_iff.mp hpre_bo v).mpr ⟨hvV, hinj heq ▸ hv0⟩
    · intro hvbo
      have ⟨hvV, hv0⟩ := (SetLike.ext_iff.mp hpre_bo v).mp hvbo
      exact ⟨hvV, ⟨v, hv0, rfl⟩⟩

private lemma wittTruncToField_surjective (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    {lvl : ℕ} (f : WittVector p k ⧸ Ideal.span {(p : WittVector p k) ^ (lvl + 1)} →+* k)
    (hf : ∀ w, f (Ideal.Quotient.mk _ w) = WittVector.constantCoeff w) :
    Function.Surjective f := fun c =>
  ⟨Ideal.Quotient.mk _ (@WittVector.mk' p k (fun n => if n = 0 then c else 0)), by
    rw [hf]; rfl⟩

private lemma perfectRing_algClosure (p : ℕ) [hp : Fact p.Prime] :
    let k := AlgebraicClosure (ZMod p)
    ∃ (_ : CharP k p), @PerfectRing k p _ := by
  intro k
  have hchar : CharP k p :=
    charP_of_injective_algebraMap (algebraMap (ZMod p) k).injective p
  have _ : PerfectField k := Algebra.IsAlgebraic.perfectField (ZMod p)
  have _ : ExpChar k p := ExpChar.prime hp.out
  exact ⟨hchar, inferInstance⟩

private lemma specOpen_isLocalization (R : CommRingCat.{0}) (r : R) :
    let U : (Spec R).Opens := PrimeSpectrum.basicOpen r
    @IsLocalization.Away R _ r Γ(Spec R, U) _
      ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op).hom.toAlgebra := by
  intro U
  let r0 : Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).inv.hom r
  let D0 : (Spec R).Opens := (Spec R).basicOpen r0
  have h0 : IsLocalization.Away r0 Γ(Spec R, D0) :=
    (isAffineOpen_top (Spec R)).isLocalization_basicOpen r0
  let e0 : R ≃+* Γ(Spec R, ⊤) := (Scheme.ΓSpecIso R).symm.commRingCatIsoToRingEquiv
  have hD : U = D0 := (basicOpen_eq_of_affine r).symm
  let eD : Γ(Spec R, D0) ≃+* Γ(Spec R, U) :=
    ((Spec R).presheaf.mapIso (eqToIso hD).op).commRingCatIsoToRingEquiv
  let f : R →+* Γ(Spec R, U) :=
    ((Scheme.ΓSpecIso R).inv ≫ (Spec R).presheaf.map (homOfLE le_top).op).hom
  have hf : ∀ x : R, f x = eD (algebraMap Γ(Spec R, ⊤) Γ(Spec R, D0) (e0 x)) := fun x => by
    have hmap : (Spec R).presheaf.map (homOfLE (le_top : U ≤ ⊤)).op =
        (Spec R).presheaf.map (homOfLE (le_top : D0 ≤ ⊤)).op ≫
          (Spec R).presheaf.map (eqToHom hD).op := by
      rw [← (Spec R).presheaf.map_comp]; rfl
    exact congr_arg (fun ψ => ((Scheme.ΓSpecIso R).inv ≫ ψ).hom x) hmap
  let _ := f.toAlgebra
  exact
    { map_units := fun s => by
        obtain ⟨n, hsn⟩ := s.2
        change r ^ n = (s : R) at hsn
        rw [show algebraMap R _ s = f s from rfl, ← hsn, map_pow, hf r]
        exact ((IsLocalization.map_units Γ(Spec R, D0)
          (⟨r0, ⟨1, pow_one _⟩⟩ : Submonoid.powers r0)).map eD.toRingHom).pow n
      surj := fun z => by
        obtain ⟨q, hq⟩ := IsLocalization.surj (M := Submonoid.powers r0) (eD.symm z)
        obtain ⟨n, hsn⟩ := q.2.2
        change r0 ^ n = (q.2 : Γ(Spec R, ⊤)) at hsn
        refine ⟨(e0.symm q.1, ⟨r ^ n, ⟨n, rfl⟩⟩), eD.symm.injective ?_⟩
        change eD.symm (z * f (r ^ n)) = eD.symm (f (e0.symm q.1))
        rw [map_mul, hf, hf, RingEquiv.apply_symm_apply, RingEquiv.symm_apply_apply,
          RingEquiv.symm_apply_apply, map_pow, show e0 r = r0 from rfl, hsn]
        exact hq
      exists_of_eq := fun {x y} hxy => by
        change f x = f y at hxy
        rw [hf, hf] at hxy
        obtain ⟨s, hs⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers r0)
          (x := e0 x) (y := e0 y) (eD.injective hxy)
        obtain ⟨n, hsn⟩ := s.2
        change r0 ^ n = (s : Γ(Spec R, ⊤)) at hsn
        refine ⟨⟨r ^ n, ⟨n, rfl⟩⟩, e0.injective ?_⟩
        change (s : Γ(Spec R, ⊤)) * e0 x = (s : Γ(Spec R, ⊤)) * e0 y at hs
        rwa [map_mul, map_mul, map_pow, show e0 r = r0 from rfl, hsn] }

private lemma specMap_basicOpen_comm {R₁ R₂ : Type} [CommRing R₁] [CommRing R₂]
    (φ : R₁ →+* R₂) (g : R₁) :
    let B₁ : (Spec (.of R₁)).Opens := PrimeSpectrum.basicOpen g
    let B₂ : (Spec (.of R₂)).Opens := PrimeSpectrum.basicOpen (φ g)
    let hpre : (Spec.map (CommRingCat.ofHom φ)) ⁻¹ᵁ B₁ = B₂ := PrimeSpectrum.comap_basicOpen φ g
    (((Spec.map (CommRingCat.ofHom φ)).app B₁ ≫
      (Spec (.of R₂)).presheaf.map (eqToHom hpre.symm).op).hom).comp
      ((Scheme.ΓSpecIso (.of R₁)).inv ≫
        (Spec (.of R₁)).presheaf.map (homOfLE (le_top : B₁ ≤ ⊤)).op).hom =
    ((Scheme.ΓSpecIso (.of R₂)).inv ≫
      (Spec (.of R₂)).presheaf.map (homOfLE (le_top : B₂ ≤ ⊤)).op).hom.comp φ := by
  intro B₁ B₂ hpre
  apply RingHom.ext; intro s
  let πMap : Spec (.of R₂) ⟶ Spec (.of R₁) := Spec.map (CommRingCat.ofHom φ)
  have hnat : (Scheme.ΓSpecIso (.of R₁)).inv ≫ πMap.appTop =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of R₂)).inv := by
    rw [← cancel_mono (Scheme.ΓSpecIso (.of R₂)).hom, Category.assoc, Category.assoc,
      Iso.inv_hom_id, Category.comp_id, Scheme.ΓSpecIso_naturality, Iso.inv_hom_id_assoc]
  have hres : (Spec (.of R₂)).presheaf.map (homOfLE (le_top : πMap ⁻¹ᵁ B₁ ≤ πMap ⁻¹ᵁ ⊤)).op ≫
      (Spec (.of R₂)).presheaf.map (eqToHom hpre.symm).op =
      (Spec (.of R₂)).presheaf.map (homOfLE (le_top : B₂ ≤ ⊤)).op :=
    ((Spec (.of R₂)).presheaf.map_comp _ _).symm
  have hmid : (Spec (.of R₁)).presheaf.map (homOfLE (le_top : B₁ ≤ ⊤)).op ≫
      (πMap.app B₁ ≫ (Spec (.of R₂)).presheaf.map (eqToHom hpre.symm).op) =
      πMap.appTop ≫ (Spec (.of R₂)).presheaf.map (homOfLE (le_top : B₂ ≤ ⊤)).op := by
    rw [← Category.assoc, πMap.naturality (homOfLE (le_top : B₁ ≤ ⊤)).op, Category.assoc]
    exact congr_arg (πMap.appTop ≫ ·) hres
  have hall : (Scheme.ΓSpecIso (.of R₁)).inv ≫
      ((Spec (.of R₁)).presheaf.map (homOfLE (le_top : B₁ ≤ ⊤)).op ≫
        (πMap.app B₁ ≫ (Spec (.of R₂)).presheaf.map (eqToHom hpre.symm).op)) =
      CommRingCat.ofHom φ ≫ (Scheme.ΓSpecIso (.of R₂)).inv ≫
        (Spec (.of R₂)).presheaf.map (homOfLE (le_top : B₂ ≤ ⊤)).op := by
    rw [hmid, ← Category.assoc, hnat, Category.assoc]
  exact congr_arg (fun ψ => ψ.hom s) hall

private lemma ker_sheaf_map_and_local {Z T : Scheme.{0}} (emb : Z ⟶ T) :
    (∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂) {x : Γ(T, V₂)},
      x ∈ RingHom.ker (emb.app V₂).hom →
        (T.presheaf.map (homOfLE h).op).hom x ∈ RingHom.ker (emb.app V₁).hom) ∧
    (∀ (V : T.Opens) (x : Γ(T, V)) {ι' : Type} (Ws : ι' → T.Opens)
      (hW : ∀ a, Ws a ≤ V), iSup Ws = V →
      (∀ a, (T.presheaf.map (homOfLE (hW a)).op).hom x ∈ RingHom.ker (emb.app (Ws a)).hom) →
        x ∈ RingHom.ker (emb.app V).hom) := by
  refine ⟨fun {V₁ V₂} h {x} hx => ?_, fun V x {ι'} Ws hW hsupW hloc => ?_⟩
  · change (T.presheaf.map (homOfLE h).op ≫ emb.app V₁).hom x = 0
    rw [emb.naturality (homOfLE h).op, CommRingCat.comp_apply, show (emb.app V₂).hom x = 0 from hx,
      map_zero]
  · change (emb.app V).hom x = 0
    refine TopCat.Sheaf.eq_of_locally_eq' Z.sheaf (fun a => emb ⁻¹ᵁ Ws a) (emb ⁻¹ᵁ V)
      (fun a => homOfLE fun u hu => hW a hu)
      (fun u hu => by
        have hmem : emb.base u ∈ iSup Ws := hsupW.symm ▸ hu
        obtain ⟨a, ha⟩ := TopologicalSpace.Opens.mem_iSup.mp hmem
        exact TopologicalSpace.Opens.mem_iSup.mpr ⟨a, ha⟩) _ _ fun a => ?_
    have hnat := congr_arg (fun ψ => ψ.hom x) (emb.naturality (homOfLE (hW a)).op)
    exact hnat.symm.trans ((hloc a).trans (map_zero _).symm)

private lemma truncPoly_basis_props (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (lvl : ℕ) {Z : Scheme.{0}} (isoZ : Z ≅ Spec (.of k[X]))
    (g : (WittTrunc p k lvl)[X]) :
    let Rn := (WittTrunc p k lvl)[X]
    let T : Scheme.{0} := Spec (.of Rn)
    let Bg : T.Opens := PrimeSpectrum.basicOpen g
    let emb : Z ⟶ T :=
      isoZ.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (wittTruncToField p k lvl)))
    (p : Γ(T, Bg)) ^ (lvl + 1) = 0 ∧
    (∀ a : Γ(T, Bg), (p : Γ(T, Bg)) * a = 0 → (p : Γ(T, Bg)) ^ lvl ∣ a) ∧
    RingHom.ker (emb.app Bg).hom = Ideal.span {(p : Γ(T, Bg))} := by
  intro Rn T Bg emb
  let modP : Rn →+* k[X] := Polynomial.mapRingHom (wittTruncToField p k lvl)
  let πMap : Spec (.of k[X]) ⟶ T := Spec.map (CommRingCat.ofHom modP)
  let toG : Rn →+* Γ(T, Bg) :=
    ((Scheme.ΓSpecIso (.of Rn)).inv ≫ T.presheaf.map (homOfLE (le_top : Bg ≤ ⊤)).op).hom
  let gk : k[X] := Polynomial.map (wittTruncToField p k lvl) g
  let Bk : (Spec (.of k[X])).Opens := PrimeSpectrum.basicOpen gk
  have hpre_g : πMap ⁻¹ᵁ Bg = Bk := PrimeSpectrum.comap_basicOpen modP g
  let toK : k[X] →+* Γ(Spec (.of k[X]), Bk) :=
    ((Scheme.ΓSpecIso (.of k[X])).inv ≫
      (Spec (.of k[X])).presheaf.map (homOfLE (le_top : Bk ≤ ⊤)).op).hom
  let eqIso := (Spec (.of k[X])).presheaf.mapIso (eqToIso hpre_g.symm).op
  let πg : Γ(T, Bg) →+* Γ(Spec (.of k[X]), Bk) := (πMap.app Bg ≫ eqIso.hom).hom
  obtain ⟨h1, h2, h3⟩ := @wittTruncPoly_loc_props p _ k _ _ _ lvl g Γ(T, Bg) _
    toG.toAlgebra (specOpen_isLocalization (.of Rn) g) _ _ toK.toAlgebra
    (specOpen_isLocalization (.of k[X]) gk) πg (specMap_basicOpen_comm modP g)
  refine ⟨h1, h2, ?_⟩
  rw [← h3]
  ext x
  have _ : IsIso (isoZ.hom.app (πMap ⁻¹ᵁ Bg)) := inferInstance
  have hinj1 := (ConcreteCategory.bijective_of_isIso (isoZ.hom.app (πMap ⁻¹ᵁ Bg))).1
  have hinj2 := (ConcreteCategory.bijective_of_isIso eqIso.hom).1
  change (isoZ.hom.app (πMap ⁻¹ᵁ Bg)).hom ((πMap.app Bg).hom x) = 0 ↔
    eqIso.hom.hom ((πMap.app Bg).hom x) = 0
  exact ⟨fun h => by rw [hinj1 (h.trans (map_zero _).symm), map_zero],
    fun h => by rw [hinj2 (h.trans (map_zero _).symm), map_zero]⟩

private lemma glue_flatTrunc_dpow (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    (lvl : ℕ) {R : Type} [CommRing R] (baseHom : WittVector p k →+* R)
    {Z : Scheme.{0}} (emb : Z ⟶ Spec (.of R))
    (hbp : ∀ g : R,
      let Bg : (Spec (.of R)).Opens := PrimeSpectrum.basicOpen g
      (p : Γ(Spec (.of R), Bg)) ^ (lvl + 1) = 0 ∧
      (∀ a : Γ(Spec (.of R), Bg), (p : Γ(Spec (.of R), Bg)) * a = 0 →
        (p : Γ(Spec (.of R), Bg)) ^ lvl ∣ a) ∧
      RingHom.ker (emb.app Bg).hom = Ideal.span {(p : Γ(Spec (.of R), Bg))}) :
    ∃ dpow : ∀ V : (Spec (.of R)).Opens, DividedPowers (RingHom.ker (emb.app V).hom),
      (∀ {V₁ V₂ : (Spec (.of R)).Opens} (h : V₁ ≤ V₂),
        DividedPowers.IsDPMorphism (dpow V₂) (dpow V₁)
          ((Spec (.of R)).presheaf.map (homOfLE h).op).hom) ∧
      (∀ (V : (Spec (.of R)).Opens) (m : ℕ),
        ((m.factorial / p ^ padicValNat p m.factorial : ℕ) : Γ(Spec (.of R), V)) *
          (dpow V).dpow m (p : Γ(Spec (.of R), V)) =
          (p : Γ(Spec (.of R), V)) ^ (m - padicValNat p m.factorial)) := by
  let T : Scheme.{0} := Spec (.of R)
  let I : ∀ V : T.Opens, Ideal Γ(T, V) := fun V => RingHom.ker (emb.app V).hom
  have hker_sh := ker_sheaf_map_and_local emb
  have hI_map : ∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂) {x : Γ(T, V₂)},
      x ∈ I V₂ → (T.presheaf.map (homOfLE h).op).hom x ∈ I V₁ :=
    fun {_} {_} h {_} hx => hker_sh.1 h hx
  have hI_local : ∀ (V : T.Opens) (x : Γ(T, V)) {ι' : Type} (Ws : ι' → T.Opens)
      (hW : ∀ a, Ws a ≤ V), iSup Ws = V →
      (∀ a, (T.presheaf.map (homOfLE (hW a)).op).hom x ∈ I (Ws a)) → x ∈ I V :=
    fun V x {_} Ws hW hsup hloc => hker_sh.2 V x Ws hW hsup hloc
  let B : R → T.Opens := fun g => PrimeSpectrum.basicOpen g
  have hB : TopologicalSpace.Opens.IsBasis (Set.range B) := PrimeSpectrum.isBasis_basic_opens
  let toG (g : R) : R →+* Γ(T, B g) :=
    ((Scheme.ΓSpecIso (.of R)).inv ≫ T.presheaf.map (homOfLE le_top).op).hom
  let algWG (g : R) : Algebra (WittVector p k) Γ(T, B g) := ((toG g).comp baseHom).toAlgebra
  let dpRaw (g : R) :=
    @dividedPowersOfFlatTrunc p _ k _ _ lvl Γ(T, B g) _ (algWG g) (hbp g).1 (hbp g).2.1
  let castDP : ∀ {A : Type} [CommRing A] {J₁ J₂ : Ideal A}, J₁ = J₂ →
      DividedPowers J₁ → DividedPowers J₂ := fun h d => h ▸ d
  have castDP_dpow : ∀ {A : Type} [CommRing A] {J₁ J₂ : Ideal A} (h : J₁ = J₂)
      (d : DividedPowers J₁), (castDP h d).dpow = d.dpow := by
    intro A _ J₁ J₂ h d; subst h; rfl
  let dpB (g : R) : DividedPowers (I (B g)) := castDP (hbp g).2.2.symm (dpRaw g).1
  have hdpB_eq : ∀ (g : R) (m : ℕ) (a : Γ(T, B g)),
      (dpB g).dpow m ((p : Γ(T, B g)) * a) =
        toG g (baseHom (wittGamma p k m)) * a ^ m := fun g m a => by
    rw [castDP_dpow]; exact (dpRaw g).2 m a
  have htoG_res : ∀ {g₁ g₂ : R} (h : B g₁ ≤ B g₂) (r : R),
      (T.presheaf.map (homOfLE h).op).hom (toG g₂ r) = toG g₁ r := fun h r => by
    change ((Scheme.ΓSpecIso (.of R)).inv ≫
      (T.presheaf.map (homOfLE le_top).op ≫ T.presheaf.map (homOfLE h).op)).hom r = _
    rw [← T.presheaf.map_comp]; rfl
  have hdpB_compat : ∀ {g₁ g₂ : R} (h : B g₁ ≤ B g₂) (m : ℕ) {x : Γ(T, B g₂)},
      x ∈ I (B g₂) →
      (dpB g₁).dpow m ((T.presheaf.map (homOfLE h).op).hom x) =
        (T.presheaf.map (homOfLE h).op).hom ((dpB g₂).dpow m x) := by
    intro g₁ g₂ h m x hx
    have hx' : x ∈ Ideal.span {(p : Γ(T, B g₂))} := (hbp g₂).2.2 ▸ hx
    obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hx'
    rw [map_mul, map_natCast, hdpB_eq, hdpB_eq, map_mul, map_pow, htoG_res h]
  let dpow : ∀ V : T.Opens, DividedPowers (I V) := fun V =>
    (glueDividedPowersAux I hI_map hI_local B hB dpB hdpB_compat V).1
  refine ⟨dpow,
    fun {_} {_} h => ⟨Ideal.map_le_iff_le_comap.mpr fun _ hx => hI_map h hx,
      fun {m} _ hx => glueDividedPowers_res I hI_map hI_local B hB dpB hdpB_compat h m hx⟩,
    fun V m => ?_⟩
  have hsupV : (⨆ s : { g : R // B g ≤ V }, B s.1) = V := by
    apply le_antisymm (iSup_le fun s => s.2)
    intro t ht
    obtain ⟨_, ⟨g, rfl⟩, htg, hgV⟩ := (TopologicalSpace.Opens.isBasis_iff_nbhd.mp hB) ht
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨g, hgV⟩, htg⟩
  have hp_mem : (p : Γ(T, V)) ∈ I V :=
    hI_local V (p : Γ(T, V)) (fun s : { g : R // B g ≤ V } => B s.1) (fun s => s.2) hsupV
      fun s => by
        rw [map_natCast]
        exact (SetLike.ext_iff.mp (hbp s.1).2.2 _).mpr
          (Ideal.mem_span_singleton_self (p : Γ(T, B s.1)))
  refine TopCat.Sheaf.eq_of_locally_eq' T.sheaf (fun s : { g : R // B g ≤ V } => B s.1) V
    (fun s => homOfLE s.2) hsupV.ge _ _ fun s => ?_
  change (T.presheaf.map (homOfLE s.2).op).hom (_ * _) =
    (T.presheaf.map (homOfLE s.2).op).hom _
  have hgl := (glueDividedPowersAux I hI_map hI_local B hB dpB hdpB_compat V).2 s.2 m hp_mem
  have hdp_p : (dpB s.1).dpow m (p : Γ(T, B s.1)) = toG s.1 (baseHom (wittGamma p k m)) := by
    simpa only [mul_one, one_pow] using hdpB_eq s.1 m 1
  rw [map_mul, map_natCast, map_pow, map_natCast, hgl, map_natCast, hdp_p]
  have hfg := congr_arg (fun w => toG s.1 (baseHom w)) (factCoprimePart_mul_wittGamma p k m)
  simpa only [factCoprimePart, map_mul, map_pow, map_natCast] using hfg

private lemma exists_truncPoly_dpow (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] (lvl : ℕ) {Z : Scheme.{0}}
    (isoZ : Z ≅ Spec (.of k[X])) :
    let Rn := (WittTrunc p k lvl)[X]
    let T : Scheme.{0} := Spec (.of Rn)
    let emb : Z ⟶ T :=
      isoZ.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (wittTruncToField p k lvl)))
    ∃ dpow : ∀ V : T.Opens, DividedPowers (RingHom.ker (emb.app V).hom),
      (∀ {V₁ V₂ : T.Opens} (h : V₁ ≤ V₂),
        DividedPowers.IsDPMorphism (dpow V₂) (dpow V₁) (T.presheaf.map (homOfLE h).op).hom) ∧
      (∀ (V : T.Opens) (m : ℕ),
        ((m.factorial / p ^ padicValNat p m.factorial : ℕ) : Γ(T, V)) *
          (dpow V).dpow m (p : Γ(T, V)) =
          (p : Γ(T, V)) ^ (m - padicValNat p m.factorial)) :=
  glue_flatTrunc_dpow p k lvl (Polynomial.C.comp (Ideal.Quotient.mk _))
    (isoZ.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (wittTruncToField p k lvl))))
    (truncPoly_basis_props p k lvl isoZ)

private lemma exists_pullbackSpecTildeIso {W R : Type} [CommRing W] [CommRing R]
    (φ : W →+* R) (M : ModuleCat.{0} W) :
    Nonempty ((Scheme.Modules.pullback (Spec.map (CommRingCat.ofHom φ))).obj (tilde M) ≅
      tilde ((ModuleCat.extendScalars φ).obj M)) :=
  ⟨(pullbackSpecTildeIso (CommRingCat.ofHom φ)).app M⟩

private lemma exists_tildeIsoTop (R : CommRingCat.{0}) (N : ModuleCat.{0} R) :
    Nonempty ((moduleSpecΓFunctor (R := R)).obj (tilde N) ≅ N) :=
  ⟨(tilde.isoTop N).symm⟩

private lemma spec_poly_retract_natCast_eq_zero {W Wn : Type} [CommRing W] [CommRing Wn]
    (qW : W →+* Wn) (N : ℕ) (M : ModuleCat.{0} W)
    (W₁ : (Spec (.of Wn[X])).Opens) (hW₁ : W₁ = PrimeSpectrum.basicOpen (X : Wn[X]))
    (Cval : (Spec (.of Wn[X])).Modules)
    (eC : (Scheme.Modules.pullback
      (Spec.map (CommRingCat.ofHom (Polynomial.C.comp qW)))).obj (tilde M) ≅ Cval)
    (f : (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁) ⟶ Cval)
    (g : Cval ⟶ (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁))
    (hfg : f ≫ g = N • 𝟙 ((Scheme.Modules.pushforward W₁.ι).obj (structMod W₁))) :
    (N : Wn) = 0 := by
  let Rn := Wn[X]
  let baseHom : W →+* Rn := Polynomial.C.comp qW
  let T : Scheme.{0} := Spec (.of Rn)
  let E₁ : T.Modules := (Scheme.Modules.pushforward W₁.ι).obj (structMod W₁)
  obtain ⟨pbIso⟩ := exists_pullbackSpecTildeIso baseHom M
  obtain ⟨topIso⟩ := exists_tildeIsoTop (.of Rn) ((ModuleCat.extendScalars baseHom).obj M)
  let G := moduleSpecΓFunctor (R := .of Rn)
  let mIso : G.obj Cval ≅ (ModuleCat.extendScalars baseHom).obj M :=
    G.mapIso (eC.symm ≪≫ pbIso) ≪≫ topIso
  let αMod : G.obj E₁ ⟶ (ModuleCat.extendScalars baseHom).obj M := G.map f ≫ mIso.hom
  let βMod : (ModuleCat.extendScalars baseHom).obj M ⟶ G.obj E₁ := mIso.inv ≫ G.map g
  have hmapN : ∀ (m : ℕ) (x : G.obj E₁), (G.map (m • 𝟙 E₁)).hom x = m • x := fun m x => by
    induction m with
    | zero => rw [zero_smul, zero_smul]; rfl
    | succ r ihr => rw [succ_nsmul, succ_nsmul]; exact congr_arg (· + x) ihr
  have hαβ_apply : ∀ x : G.obj E₁, βMod.hom (αMod.hom x) = N • x := fun x => by
    calc βMod.hom (αMod.hom x)
        = (αMod ≫ βMod).hom x := rfl
      _ = (G.map (N • 𝟙 E₁)).hom x := by
            rw [Category.assoc, mIso.hom_inv_id_assoc, ← G.map_comp, hfg]
      _ = N • x := hmapN N x
  have hringIso_open : ∀ {Z : Scheme.{0}} {V₁ V₂ : Z.Opens} (_ : V₁ = V₂),
      ∃ e : Γ(V₂, V₂.ι ⁻¹ᵁ ⊤) ≃+* Γ(V₁, V₁.ι ⁻¹ᵁ ⊤),
        ∀ u : Γ(Z, ⊤), e ((V₂.ι.app ⊤).hom u) = (V₁.ι.app ⊤).hom u := by
    intro Z V₁ V₂ hV; subst hV; exact ⟨RingEquiv.refl _, fun _ => rfl⟩
  let DX : T.Opens := PrimeSpectrum.basicOpen (X : Rn)
  let L : Type := Γ(DX, DX.ι ⁻¹ᵁ ⊤)
  let fL : Rn →+* L :=
    ((Scheme.ΓSpecIso (.of Rn)).inv ≫ T.presheaf.map (homOfLE le_top).op ≫ DX.ι.app ⊤).hom
  have hLloc : @IsLocalization.Away Rn _ (X : Rn) L _ fL.toAlgebra :=
    specBasicOpen_isLocalization (.of Rn) (X : Rn) ⊤ rfl
  obtain ⟨eL, heL0⟩ := hringIso_open hW₁
  have heL_alg : ∀ P : Rn,
      eL (fL P) = ((Scheme.ΓSpecIso (.of Rn)).inv ≫ T.presheaf.map (homOfLE le_top).op ≫
        W₁.ι.app ⊤).hom P := fun P =>
    heL0 (((Scheme.ΓSpecIso (.of Rn)).inv ≫ T.presheaf.map (homOfLE le_top).op).hom P)
  let _ : Algebra W Wn := qW.toAlgebra
  let Rres := (ModuleCat.restrictScalars baseHom).obj (ModuleCat.of Rn Rn)
  let Next := (ModuleCat.extendScalars baseHom).obj M
  let eRn : ↑Rres ≃ₗ[W] Rn :=
    { toFun := id, invFun := id, map_add' := fun _ _ => rfl,
      map_smul' := fun w P => Polynomial.C_mul' (qW w) P,
      left_inv := fun _ => rfl, right_inv := fun _ => rfl }
  let eTP : ↑Next ≃+ TensorProduct W Rn M :=
    (TensorProduct.congr eRn (LinearEquiv.refl W M)).toAddEquiv
  have heTP_smul : ∀ (P : Rn) (z : ↑Next), eTP (P • z) = P • eTP z := fun P z =>
    @TensorProduct.induction_on W _ (↑Rres) M _ _ _ _
      (fun z : ↑Next => eTP (P • z) = P • eTP z) z
      ((congr_arg eTP (smul_zero P : P • (0 : ↑Next) = 0)).trans
        ((map_zero eTP).trans (smul_zero P).symm))
      (fun _ _ => rfl)
      (fun (a b : ↑Next) ha hb =>
        (congr_arg eTP (smul_add P a b)).trans
          ((map_add eTP (P • a) (P • b)).trans
            ((congr_arg₂ (· + ·) ha hb).trans
              ((smul_add P (eTP a) (eTP b)).symm.trans
                (congr_arg (P • ·) (map_add eTP a b).symm)))))
  let φAdd : L →+ TensorProduct W Rn M :=
    eTP.toAddMonoidHom.comp (αMod.hom.toAddMonoidHom.comp eL.toAddMonoidHom)
  have hφ_smul : ∀ (P : Rn) (y : L), φAdd (fL P * y) = P • φAdd y := fun P y => by
    let y₁ : G.obj E₁ := eL y
    have hmul : (eL (fL P * y) : G.obj E₁) = P • y₁ :=
      (map_mul eL (fL P) y).trans (congr_arg (· * eL y) (heL_alg P))
    exact (congr_arg (fun t : G.obj E₁ => eTP (αMod.hom t)) hmul).trans
      ((congr_arg eTP (αMod.hom.map_smul P y₁)).trans (heTP_smul P (αMod.hom y₁)))
  have hretract : φAdd 1 = 0 → (N : L) = 0 := fun h0 => by
    apply eL.injective
    rw [map_zero, map_natCast]
    have hα0 : αMod.hom (eL 1) = 0 := eTP.injective (h0.trans (map_zero eTP).symm)
    have h1 : βMod.hom (αMod.hom (eL 1)) = N • (eL 1 : Γ(W₁, W₁.ι ⁻¹ᵁ ⊤)) := hαβ_apply (eL 1)
    rw [hα0, map_zero, map_one, nsmul_eq_mul, mul_one] at h1
    exact h1.symm
  exact @natCast_eq_zero_of_away_retract W Wn M L _ _ qW.toAlgebra _ _ _ fL.toAlgebra hLloc
    φAdd hφ_smul N hretract

private lemma exists_nonconst_crystal (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p]
    [PerfectRing k p] :
    ∃ E : QuasicoherentCrystal p (projSpaceToSpec k 1), ¬ IsConstantIsocrystal E := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin 2) (R := k)
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 2) k
  let W := WittVector p k
  let X1 : Scheme.{0} := projSpace k 1
  let π1 : X1 ⟶ Spec (.of k) := projSpaceToSpec k 1
  let U1 : X1.Opens := p1Open k 1
  let e1 := p1ChartEquiv k 1
  let ι1 : Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1))) ⟶ X1 :=
    Proj.awayι 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos
  have _ : IsOpenImmersion ι1 :=
    p1_awayι_isOpenImmersion k (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos
  have hι1_pre0 : ι1 ⁻¹ᵁ p1Open k 0 = PrimeSpectrum.basicOpen (e1.symm X) := by
    rw [p1ChartEquiv_symm_X k 1, ← away_isLocalizationElem_X k 1]
    exact Proj.awayι_preimage_basicOpen 𝒜 (MvPolynomial.isHomogeneous_X k 1)
      Nat.one_pos (MvPolynomial.isHomogeneous_X k 0) Nat.one_pos
  have hex_s₁ : ∃ s₁ : Γ(X1, U1), X1.basicOpen s₁ = p1Open k 0 ⊓ U1 :=
    ⟨((Scheme.ΓSpecIso _).inv ≫ (ι1.appIso ⊤).inv ≫ X1.presheaf.map (eqToHom (by
        rw [Scheme.Hom.image_top_eq_opensRange]
        exact (Proj.opensRange_awayι 𝒜 (MvPolynomial.X 1)
          (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos).symm)).op).hom (e1.symm X),
      p1_chart_basicOpen_X k 1 e1 (p1ChartEquiv_symm_X k 1) _ rfl⟩
  obtain ⟨s₁, hs₁⟩ := hex_s₁
  have hlbo : ∀ S : CrysObj p π1, HasLocallyBasicOpen (crysOpen S) :=
    crysOpen_hasLocallyBasicOpen (p1_basicOpen_sup_eq_top k) s₁ hs₁
  let E : QuasicoherentCrystal p π1 :=
    { val := fun S => (Scheme.Modules.pushforward (crysOpen S).ι).obj (structMod (crysOpen S))
      isQuasicoherent := fun S => isQuasicoherent_of_hasLocallyBasicOpen (crysOpen S) (hlbo S)
      transition := fun {S₁ S₂} φ =>
        @asIso _ _ _ _ (bcMap φ.mor (crysOpen S₂) (crysOpen S₁) (crysOpen_preimage φ))
          (isIso_bcMap_of_hasLocallyBasicOpen φ.mor (crysOpen S₂) (crysOpen S₁)
            (crysOpen_preimage φ) (hlbo S₂))
      transition_id := fun S φ h => bcMap_id φ.mor (crysOpen S) h (crysOpen_preimage φ)
      transition_comp := fun {S₁ S₂ S₃} φ ψ θ h =>
        bcMap_comp φ.mor ψ.mor θ.mor h (crysOpen S₃) (crysOpen S₂) (crysOpen S₁)
          (crysOpen_preimage ψ) (crysOpen_preimage φ) (crysOpen_preimage θ) }
  refine ⟨E, ?_⟩
  rintro ⟨C0, ⟨M, eC, _⟩, ⟨Φ, Ψ, N, hNpos, hΦΨ, _⟩⟩
  let lvl : ℕ := padicValNat p N
  let Wn : Type := WittTrunc p k lvl
  let qW : W →+* Wn := Ideal.Quotient.mk _
  let Rn : Type := Wn[X]
  let baseHom : W →+* Rn := Polynomial.C.comp qW
  let T : Scheme.{0} := Spec (.of Rn)
  let toBase : T ⟶ Spec (.of W) := Spec.map (CommRingCat.ofHom baseHom)
  let modP : Rn →+* k[X] := Polynomial.mapRingHom (wittTruncToField p k lvl)
  have hmodP_surj : Function.Surjective modP :=
    Polynomial.map_surjective (wittTruncToField p k lvl)
      (wittTruncToField_surjective p k (wittTruncToField p k lvl) (fun _ => rfl))
  let bIso1 : U1.toScheme ≅ Spec (.of (HomogeneousLocalization.Away 𝒜 (MvPolynomial.X 1))) :=
    Proj.basicOpenIsoSpec 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos
  let isoU1 : U1.toScheme ≅ Spec (.of k[X]) :=
    bIso1 ≪≫ Scheme.Spec.mapIso e1.toCommRingCatIso.symm.op
  let πMap : Spec (.of k[X]) ⟶ T := Spec.map (CommRingCat.ofHom modP)
  have _ : IsClosedImmersion πMap :=
    IsClosedImmersion.spec_of_surjective (CommRingCat.ofHom modP) hmodP_surj
  let emb : U1.toScheme ⟶ T := isoU1.hom ≫ πMap
  have hci : IsClosedImmersion emb := inferInstance
  have hw : emb ≫ toBase = U1.ι ≫ π1 ≫
      Spec.map (CommRingCat.ofHom (WittVector.constantCoeff (p := p) (R := k))) := by
    have hU1_π : U1.ι ≫ π1 =
        isoU1.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X])) := by
      have hhi : bIso1.inv ≫ isoU1.hom = Spec.map (CommRingCat.ofHom e1.symm.toRingHom) :=
        Iso.inv_hom_id_assoc bIso1 (Scheme.Spec.mapIso e1.toCommRingCatIso.symm.op).hom
      have h0 : Proj.awayι 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos ≫
          Proj.toSpecZero 𝒜 = Spec.map (CommRingCat.ofHom (algebraMap (𝒜 0) _)) :=
        Proj.awayι_toSpecZero 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos
      have hpost : bIso1.inv ≫ (U1.ι ≫ π1) =
          bIso1.inv ≫ (isoU1.hom ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]))) := by
        calc bIso1.inv ≫ (U1.ι ≫ π1)
            = (Proj.awayι 𝒜 (MvPolynomial.X 1) (MvPolynomial.isHomogeneous_X k 1) Nat.one_pos ≫
                Proj.toSpecZero 𝒜) ≫ Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0))) := rfl
          _ = Spec.map (CommRingCat.ofHom (algebraMap k (𝒜 0)) ≫
                CommRingCat.ofHom (algebraMap (𝒜 0) _)) := by rw [h0, ← Spec.map_comp]
          _ = Spec.map (CommRingCat.ofHom (Polynomial.C : k →+* k[X]) ≫
                CommRingCat.ofHom e1.symm.toRingHom) := by
                congr 1; ext1; apply RingHom.ext; intro c
                exact e1.injective (by
                  change e1 (algebraMap (𝒜 0) _ (algebraMap k (𝒜 0) c)) =
                    e1 (e1.symm (Polynomial.C c))
                  rw [RingEquiv.apply_symm_apply, p1ChartEquiv_algebraMap k 1 c])
          _ = bIso1.inv ≫ (isoU1.hom ≫ Spec.map (CommRingCat.ofHom Polynomial.C)) := by
                rw [Spec.map_comp, ← hhi, Category.assoc]
      exact (Iso.cancel_iso_inv_left bIso1 _ _).mp hpost
    rw [← Category.assoc U1.ι, hU1_π, Category.assoc, Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp]
    congr 2; ext1; apply RingHom.ext; intro w
    change Polynomial.map (wittTruncToField p k lvl) (Polynomial.C (qW w)) =
      Polynomial.C (WittVector.constantCoeff w)
    exact Polynomial.map_C _
  have hp_nil : ∀ t : T, ∃ V : T.Opens, t ∈ V ∧ IsNilpotent (p : Γ(T, V)) := fun _ => by
    refine ⟨⊤, trivial, lvl + 1, ?_⟩
    have hpW : (p : Wn) ^ (lvl + 1) = 0 := by
      change qW ((p : W) ^ (lvl + 1)) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      exact Ideal.mem_span_singleton_self _
    have hpR : (p : Rn) ^ (lvl + 1) = Polynomial.C ((p : Wn) ^ (lvl + 1)) := by
      rw [map_pow, map_natCast]
    rw [← map_natCast (Scheme.ΓSpecIso (.of Rn)).inv.hom, ← map_pow, hpR, hpW, map_zero, map_zero]
  obtain ⟨dpow, hdpow_res, hdpow_base⟩ := exists_truncPoly_dpow p k lvl isoU1
  let S₁ : CrysObj p π1 :=
    { U := U1
      T := T
      toBase := toBase
      isLocallyNilpotent_p := hp_nil
      emb := emb
      isClosedImmersion_emb := hci
      w := hw
      dpow := dpow
      dpow_res := hdpow_res
      dpow_base := hdpow_base }
  have hcrys : crysOpen S₁ = PrimeSpectrum.basicOpen (X : Rn) := by
    have hpre1 : emb ⁻¹ᵁ PrimeSpectrum.basicOpen (X : Rn) = U1.ι ⁻¹ᵁ p1Open k 0 := by
      have hπpre : πMap ⁻¹ᵁ (PrimeSpectrum.basicOpen (X : Rn) : T.Opens) =
          PrimeSpectrum.basicOpen (X : k[X]) :=
        (PrimeSpectrum.comap_basicOpen modP (X : Rn)).trans
          (congr_arg PrimeSpectrum.basicOpen (Polynomial.map_X (wittTruncToField p k lvl)))
      have hiso_pre : isoU1.inv ⁻¹ᵁ (U1.ι ⁻¹ᵁ p1Open k 0) =
          PrimeSpectrum.basicOpen (X : k[X]) := by
        have hcomp : isoU1.inv ≫ U1.ι = Spec.map (CommRingCat.ofHom e1.toRingHom) ≫ ι1 :=
          Category.assoc (Scheme.Spec.map e1.toCommRingCatIso.symm.op.inv) bIso1.inv U1.ι
        change (isoU1.inv ≫ U1.ι) ⁻¹ᵁ p1Open k 0 = _
        rw [hcomp]
        change (Spec.map (CommRingCat.ofHom e1.toRingHom)) ⁻¹ᵁ (ι1 ⁻¹ᵁ p1Open k 0) = _
        rw [hι1_pre0]
        exact (PrimeSpectrum.comap_basicOpen e1.toRingHom (e1.symm X)).trans
          (congr_arg PrimeSpectrum.basicOpen (e1.apply_symm_apply X))
      change isoU1.hom ⁻¹ᵁ (πMap ⁻¹ᵁ PrimeSpectrum.basicOpen (X : Rn)) = _
      rw [hπpre, ← hiso_pre]
      ext u
      change (isoU1.hom ≫ isoU1.inv).base u ∈ U1.ι ⁻¹ᵁ p1Open k 0 ↔ u ∈ U1.ι ⁻¹ᵁ p1Open k 0
      rw [isoU1.hom_inv_id]; rfl
    have hsurj := crysEmb_surjective S₁
    have hinj := S₁.emb.isClosedEmbedding.injective
    ext z
    obtain ⟨u, hu⟩ := hsurj z
    have hpre_u : emb.base u ∈ PrimeSpectrum.basicOpen (X : Rn) ↔ u ∈ U1.ι ⁻¹ᵁ p1Open k 0 :=
      SetLike.ext_iff.mp hpre1 u
    refine ⟨fun ⟨u', hu', heq⟩ => ?_, fun hz => ?_⟩
    · have huu : u' = u := hinj (heq.trans hu.symm)
      rw [← hu]
      exact hpre_u.mpr (huu ▸ hu')
    · refine ⟨u, hpre_u.mp ?_, hu⟩
      rwa [← hu] at hz
  exact natCast_wittTrunc_ne_zero p k (Nat.ne_zero_of_lt hNpos)
    (spec_poly_retract_natCast_eq_zero qW N M (crysOpen S₁) hcrys (C0.val S₁) (eC S₁)
      (Φ.app S₁) (Ψ.app S₁) (hΦΨ S₁))

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_384696.main) := by
  intro hmain
  have _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let k : Type := AlgebraicClosure (ZMod 2)
  obtain ⟨hchar, hperf⟩ := perfectRing_algClosure 2
  have _ : CharP k 2 := hchar
  have _ : PerfectRing k 2 := hperf
  obtain ⟨hproj, hsmooth, hint⟩ := p1_projective_smooth_integral k
    (p1ChartEquiv k) (p1ChartEquiv_algebraMap k) (p1OverlapEquiv k) (p1_basicOpen_sup_eq_top k)
  have hsc : IsEtaleSimplyConnected (projSpace k 1) :=
    p1_isEtaleSimplyConnected k (p1ChartEquiv k) (p1ChartEquiv_symm_X k) (p1OverlapEquiv k)
      (p1OverlapEquiv_awayMap_zero k) (p1OverlapEquiv_awayMap_one k) (p1_basicOpen_sup_eq_top k)
      (fun B₀ B₁ B₀₁ _ _ _ _ _ _ _ _ _ _ _ ρ₀ ρ₁ hρ₀ hρ₁ h0 h1 hid =>
        @bijective_of_glued_finite_etale k _ _ B₀ B₁ B₀₁ _ _ _ _ _ _ _ _ _ _ _
          ρ₀ ρ₁ hρ₀ hρ₁ h0 h1 hid)
  obtain ⟨E, hnotC⟩ := exists_nonconst_crystal 2 k
  exact hnotC (@hmain 2 _ k _ _ hchar (projSpace k 1) (projSpaceToSpec k 1)
    hproj hsmooth hint hsc E)

end

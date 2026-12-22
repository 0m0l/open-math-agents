import OMAStatements.S_mo_49605

open Filter Set Polynomial
open scoped Topology BigOperators nonZeroDivisors Matrix

noncomputable section

namespace OMA.Mo49605

private abbrev A := algebraicClosure ℚ ℝ

private def algPoint {ι : Type} (x : ι → ℝ) : Prop := ∀ i, x i ∈ A

private theorem contMv {ι : Type} (p : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.aeval x p) := by
  simpa only [MvPolynomial.eval_map, MvPolynomial.aeval_def] using
    (MvPolynomial.continuous_eval (p := p.map (algebraMap ℚ ℝ)))

private theorem algMv {ι : Type} (p : MvPolynomial ι ℚ) (x : ι → ℝ)
    (hx : algPoint x) : MvPolynomial.aeval x p ∈ A := by
  let y : ι → A := fun i => ⟨x i, hx i⟩
  have he : A.val.comp (MvPolynomial.aeval y) = MvPolynomial.aeval x := by
    ext i
    simp [y]
  exact ((congrArg (fun f : MvPolynomial ι ℚ →ₐ[ℚ] ℝ => f p) he) ▸
    (MvPolynomial.aeval y p).property)

private theorem densRat {ι : Type} :
    DenseRange (fun x : ι → ℚ => fun i => (x i : ℝ)) :=
  DenseRange.piMap fun _ => Rat.denseRange_cast

private theorem gram {m d : ℕ} (M : Matrix (Fin m) (Fin m) ℝ)
    (h : M.PosSemidef) (hd : M.rank ≤ d) :
    ∃ B : Matrix (Fin m) (Fin d) ℝ, B * Bᴴ = M := by
  classical
  let U : Matrix (Fin m) (Fin m) ℝ := h.isHermitian.eigenvectorUnitary
  let lam := h.isHermitian.eigenvalues
  have hM : M = U * Matrix.diagonal lam * Uᴴ := by
    simpa [U, lam, mul_assoc, Matrix.star_eq_conjTranspose] using h.isHermitian.spectral_theorem
  have hr : Fintype.card {i // lam i ≠ 0} ≤ d := by
    rw [← h.isHermitian.rank_eq_card_non_zero_eigs]
    exact hd
  let e : {i // lam i ≠ 0} ↪ Fin d := (Function.Embedding.nonempty_of_card_le (by simpa using hr)).some
  let z : Fin d → Option {i // lam i ≠ 0} := fun j =>
    if hj : ∃ k, e k = j then some hj.choose else none
  let B : Matrix (Fin m) (Fin d) ℝ := fun i j =>
    (z j).elim 0 (fun k => U i k * Real.sqrt (lam k))
  have hz (k : {i // lam i ≠ 0}) : z (e k) = some k := by
    have hk : ∃ l, e l = e k := ⟨k, rfl⟩
    simp only [z, dif_pos hk, Option.some.injEq]
    exact e.injective hk.choose_spec
  refine ⟨B, ?_⟩
  ext i j
  rw [hM, Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, star_trivial]
  calc
    ∑ k, B i k * B j k =
        ∑ k : {i // lam i ≠ 0}, U i k * lam k * U j k := by
      calc
        _ = ∑ k ∈ Finset.univ.map e, B i k * B j k := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          have hn : ¬ ∃ l, e l = k := by simpa using hk
          change (z k).elim 0 _ * (z k).elim 0 _ = 0
          rw [show z k = none from dif_neg hn]
          exact zero_mul _
        _ = _ := by
          rw [Finset.sum_map]
          apply Finset.sum_congr rfl
          intro k hk
          simp only [B, hz, Option.elim_some]
          have hs := Real.mul_self_sqrt (h.eigenvalues_nonneg k)
          linear_combination U i k * U j k * hs
    _ = ∑ k, U i k * lam k * U j k := by
      classical
      calc
        _ = ∑ k ∈ Finset.univ.filter (fun k => lam k ≠ 0), U i k * lam k * U j k := by
          symm
          apply Finset.sum_subtype
          simp
        _ = _ := by
          apply Finset.sum_subset (Finset.subset_univ _)
          intro k _ hk
          have hk' : lam k = 0 := by simpa using hk
          simp [hk']

private abbrev Base {ι : Type} (b : ι → ℝ) :=
  IntermediateField.adjoin ℚ (Set.range b)

private theorem specialization {ι : Type} (b : ι → ℝ) (hb : AlgebraicIndependent ℚ b) :
    ∃ s : Base b → (ι → ℝ) → ℝ,
      (∀ a, s a b = a.val) ∧
      (∀ a, ContinuousAt (s a) b) ∧
      (∀ a x, algPoint x → s a x ∈ A) ∧
      ∀ {D : Type} (l : Filter D) (v : D → ι → ℝ) (_ : Tendsto v l (𝓝 b)),
        ∃ g : Base b →+* Germ l ℝ, ∀ a, g a = Germ.ofFun (fun x => s a (v x)) := by
  classical
  let e := hb.reprField
  choose n d he using fun a : Base b => IsLocalization.exists_mk'_eq (MvPolynomial ι ℚ)⁰ (e a)
  have hn (a : (MvPolynomial ι ℚ)⁰) : MvPolynomial.aeval b (a : (MvPolynomial ι ℚ)) ≠ 0 :=
    (algebraicIndependent_iff_injective_aeval.mp hb).ne (mem_nonZeroDivisors_iff_ne_zero.mp a.2) |>.trans_eq (map_zero _)
  let s (a : Base b) (x : ι → ℝ) :=
    MvPolynomial.aeval x (n a) / MvPolynomial.aeval x (d a : (MvPolynomial ι ℚ))
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro a
    have H := hb.lift_reprField a
    rw [← show IsLocalization.mk' (FractionRing (MvPolynomial ι ℚ)) (n a) (d a) = hb.reprField a from he a,
      IsFractionRing.mk'_eq_div, map_div₀] at H
    have H' (q : MvPolynomial ι ℚ) :
        IsFractionRing.lift ((algebraicIndependent_iff_injective_aeval.mp hb))
          ((algebraMap (MvPolynomial ι ℚ) (FractionRing (MvPolynomial ι ℚ))) q) =
          MvPolynomial.aeval b q := IsFractionRing.lift_algebraMap _ _
    rw [H' (n a), H' (d a)] at H
    exact H
  · intro a
    exact (contMv (n a)).continuousAt.div (contMv (d a : (MvPolynomial ι ℚ))).continuousAt (hn (d a))
  · intro a x hx
    exact A.div_mem (algMv _ _ hx) (algMv _ _ hx)
  · intro D l v hv
    let f : (MvPolynomial ι ℚ) →+* (D → ℝ) :=
      RingHom.pi fun x => (MvPolynomial.aeval (v x)).toRingHom
    let g : (MvPolynomial ι ℚ) →+* Germ l ℝ := (Germ.coeRingHom l).comp f
    have hne (a : (MvPolynomial ι ℚ)⁰) : ∀ᶠ x in l, MvPolynomial.aeval (v x) (a : (MvPolynomial ι ℚ)) ≠ 0 :=
      hv.eventually ((contMv (a : (MvPolynomial ι ℚ))).continuousAt.eventually_ne (hn a))
    have hu (a : (MvPolynomial ι ℚ)⁰) : IsUnit (g a) := by
      apply isUnit_iff_exists_inv.mpr
      refine ⟨Germ.ofFun (fun x => (MvPolynomial.aeval (v x) (a : (MvPolynomial ι ℚ)))⁻¹), ?_⟩
      change Germ.ofFun (fun x => MvPolynomial.aeval (v x) (a : (MvPolynomial ι ℚ)) *
        (MvPolynomial.aeval (v x) (a : (MvPolynomial ι ℚ)))⁻¹) = Germ.ofFun (fun _ => 1)
      apply Germ.coe_eq.mpr
      filter_upwards [hne a] with x hx using mul_inv_cancel₀ hx
    let er : Base b →+* FractionRing (MvPolynomial ι ℚ) :=
      { toFun := fun a => e a
        map_one' := e.map_one
        map_zero' := e.map_zero
        map_add' := e.map_add
        map_mul' := e.map_mul }
    refine ⟨(IsLocalization.lift hu).comp er, ?_⟩
    intro a
    change IsLocalization.lift hu (e a) = _
    rw [← he a]
    apply (IsLocalization.lift_mk'_spec hu _ _ _).mpr
    change Germ.ofFun (fun x => MvPolynomial.aeval (v x) (n a)) =
      Germ.ofFun (fun x => MvPolynomial.aeval (v x) (d a : (MvPolynomial ι ℚ)) * s a (v x))
    apply Germ.coe_eq.mpr
    filter_upwards [hne (d a)] with x hx
    simp [s, div_eq_mul_inv, mul_left_comm, mul_inv_cancel₀ hx]

private def spPoly {ι : Type} {B : Type} [Semiring B]
    (s : B → (ι → ℝ) → ℝ) (p : Polynomial B) (x : ι → ℝ) : Polynomial ℝ :=
  p.sum fun i a => C (s a x) * X ^ i

private theorem eval_spPoly {ι : Type} {B : Type} [Semiring B]
    (s : B → (ι → ℝ) → ℝ) (p : Polynomial B) (x : ι → ℝ) (y : ℝ) :
    (spPoly s p x).eval y = ∑ i ∈ p.support, s (p.coeff i) x * y ^ i := by
  simp [spPoly, Polynomial.sum_def, Polynomial.eval_finsetSum]

private theorem cont_spPoly {ι : Type} {B : Type} [Semiring B]
    {s : B → (ι → ℝ) → ℝ} {b : ι → ℝ} (hc : ∀ a, ContinuousAt (s a) b)
    (p : Polynomial B) (r : ℝ) :
    ContinuousAt (fun z : (ι → ℝ) × ℝ => (spPoly s p z.1).eval z.2) (b,r) := by
  simp only [eval_spPoly]
  have H (i : ℕ) : ContinuousAt (fun z : (ι → ℝ) × ℝ =>
      s (p.coeff i) z.1 * z.2 ^ i) (b,r) :=
    ((hc _).comp continuousAt_fst).mul (continuousAt_snd.pow i)
  generalize p.support = I
  induction I using Finset.induction_on with
  | empty => simpa using (continuousAt_const : ContinuousAt (fun _ : (ι → ℝ) × ℝ => (0 : ℝ)) (b,r))
  | insert i I hi hI =>
    simp only [Finset.sum_insert hi]
    exact (H i).add hI

private theorem germ_spPoly {ι B D : Type} [Semiring B] (l : Filter D)
    (s : B → (ι → ℝ) → ℝ) (g : B →+* Germ l ℝ)
    (v : D → ι → ℝ) (w : D → ℝ)
    (hg : ∀ a, g a = Germ.ofFun (fun x => s a (v x))) (p : Polynomial B) :
    p.eval₂ g (Germ.ofFun w) =
      Germ.ofFun (fun x => (spPoly s p (v x)).eval (w x)) := by
  simp only [Polynomial.eval₂_eq_sum, Polynomial.sum_def, hg, eval_spPoly]
  change ∑ i ∈ p.support, Germ.coeRingHom l (fun x => s (p.coeff i) (v x) * w x ^ i) =
    Germ.coeRingHom l (fun x => ∑ i ∈ p.support, s (p.coeff i) (v x) * w x ^ i)
  rw [← map_sum]
  congr 1
  ext x
  simp

private theorem spPoly_at {ι : Type} {B : Type} [Semiring B]
    {s : B → (ι → ℝ) → ℝ} {b : ι → ℝ} (f : B →+* ℝ)
    (hs : ∀ a, s a b = f a) (p : Polynomial B) : spPoly s p b = p.map f := by
  conv_rhs => rw [p.as_sum_support_C_mul_X_pow]
  simp [spPoly, Polynomial.sum_def, hs, Polynomial.map_sum]

private theorem rootClosure {ι B : Type} [Semiring B]
    {s : B → (ι → ℝ) → ℝ} {b : ι → ℝ} {r : ℝ} (p : Polynomial B)
    (hc : ∀ a, ContinuousAt (s a) b)
    (ha : ∀ a x, algPoint x → s a x ∈ A)
    (hr : (spPoly s p b).eval r = 0)
    (hd : (spPoly s p b).derivative.eval r ≠ 0) :
    (b,r) ∈ closure {z : (ι → ℝ) × ℝ |
      algPoint z.1 ∧ z.2 ∈ A ∧ (spPoly s p z.1).eval z.2 = 0} := by
  classical
  let P := spPoly s p b
  obtain ⟨Q, hQ⟩ : X - C r ∣ P := by
    simpa [P, hr] using (Polynomial.X_sub_C_dvd_sub_C_eval (p := P) (a := r))
  have hQr : Q.eval r ≠ 0 := by
    have H := hd
    change P.derivative.eval r ≠ 0 at H
    simpa [hQ, Polynomial.derivative_mul] using H
  let f (z : (ι → ℝ) × ℝ) := Q.eval r * (spPoly s p z.1).eval z.2
  have hf (y : ℝ) : ContinuousAt f (b,y) :=
    continuousAt_const.mul (cont_spPoly hc p y)
  have hpos : ∀ᶠ y in 𝓝 r, 0 < Q.eval r * Q.eval y :=
    continuousAt_const.eventually_lt
      (continuousAt_const.mul Q.continuous.continuousAt) (mul_self_pos.mpr hQr)
  rw [mem_closure_iff_nhds]
  intro N hN
  obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.mp hN
  obtain ⟨l, u, ⟨hl, hu⟩, hlu⟩ := mem_nhds_iff_exists_Ioo_subset.mp (inter_mem hV hpos)
  obtain ⟨x, hlx, hxr⟩ := exists_between hl
  obtain ⟨y, hry, hyu⟩ := exists_between hu
  have hxV := hlu (show x ∈ Ioo l u from ⟨hlx, hxr.trans hu⟩)
  have hyV := hlu (show y ∈ Ioo l u from ⟨hl.trans hry, hyu⟩)
  have hfactor (t : ℝ) : f (b,t) = (t-r) * (Q.eval r * Q.eval t) := by
    change Q.eval r * P.eval t = _
    rw [hQ]
    simp
    ring
  have hneg : f (b,x) < 0 := by
    rw [hfactor]
    exact mul_neg_of_neg_of_pos (sub_neg.mpr hxr) hxV.2
  have hp : 0 < f (b,y) := by
    rw [hfactor]
    exact mul_pos (sub_pos.mpr hry) hyV.2
  have hcontX : ContinuousAt (fun v => f (v,x)) b := by
    have hh : Tendsto (fun v : ι → ℝ => (v,x)) (𝓝 b) (𝓝 (b,x)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (hf x).tendsto.comp hh
  have hcontY : ContinuousAt (fun v => f (v,y)) b := by
    have hh : Tendsto (fun v : ι → ℝ => (v,y)) (𝓝 b) (𝓝 (b,y)) :=
      continuousAt_id.prodMk continuousAt_const
    exact (hf y).tendsto.comp hh
  obtain ⟨v, hv, v', rfl⟩ := (mem_closure_iff_nhds.mp (densRat b)) _
    (inter_mem (inter_mem hU (hcontX.eventually_lt continuousAt_const hneg))
      (continuousAt_const.eventually_lt hcontY hp))
  have hvA : algPoint (fun i => (v' i : ℝ)) := fun i =>
    A.algebraMap_mem (v' i)
  let v : ι → ℝ := fun i => (v' i : ℝ)
  have hfy : Continuous (fun t => f (v,t)) :=
    continuous_const.mul (spPoly s p v).continuous
  obtain ⟨t, ht, hzero⟩ := intermediate_value_Icc (hxr.trans hry).le hfy.continuousOn
    (show (0 : ℝ) ∈ Icc (f (v,x)) (f (v,y)) from ⟨hv.1.2.le, hv.2.le⟩)
  have hz : (spPoly s p v).eval t = 0 :=
    (mul_eq_zero.mp hzero).resolve_left hQr
  have hn : spPoly s p v ≠ 0 := by
    intro he
    have hh := hv.2
    change 0 < Q.eval r * (spPoly s p v).eval y at hh
    simp [he] at hh
  let pol : Polynomial A :=
    p.sum fun i a => C ⟨s a v, ha a v hvA⟩ * X ^ i
  have he : pol.map A.val.toRingHom = spPoly s p v := by
    simp [pol, spPoly, Polynomial.sum_def, Polynomial.map_sum]
  have hAlg : IsAlgebraic A t := by
    refine ⟨pol, fun hp0 => hn (by simp [← he, hp0]), ?_⟩
    rwa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map, show algebraMap A ℝ = A.val.toRingHom from rfl, he]
  let : Algebra.IsIntegral ℚ A := ⟨fun x => (isIntegral_algHom_iff A.val Subtype.val_injective).mp x.property⟩
  exact ⟨(v,t), hUV ⟨hv.1.1, hlu ⟨hlx.trans_le ht.1, ht.2.trans_lt hyu⟩ |>.1⟩,
    hvA, isIntegral_trans t hAlg.isIntegral, hz⟩

private theorem density {σ η : Type} [Finite σ] [Finite η]
    (eqs : η → MvPolynomial σ ℤ) (a : σ → ℝ)
    (h : ∀ i, MvPolynomial.eval₂ (Int.castRingHom ℝ) a (eqs i) = 0) :
    a ∈ closure {x : σ → ℝ | algPoint x ∧
      ∀ i, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (eqs i) = 0} := by
  classical
  obtain ⟨T, hT⟩ := exists_isTranscendenceBasis (R := ℚ) (A := ℝ)
  let b : T → ℝ := Subtype.val
  obtain ⟨s, hs, hc, ha, hg⟩ := specialization b hT.1
  let B := Base b
  let E := IntermediateField.adjoin B (range a)
  let : Algebra.IsAlgebraic B ℝ := hT.isAlgebraic_field
  let : Finite (range a) := (Set.finite_range a).to_subtype
  let : FiniteDimensional B E :=
    IntermediateField.finiteDimensional_adjoin fun x _ =>
      (Algebra.IsAlgebraic.isAlgebraic (R := B) x).isIntegral
  let pb := Field.powerBasisOfFiniteOfSeparable B E
  let r : ℝ := pb.gen.val
  let p := minpoly B pb.gen
  let aa (i : σ) : E := ⟨a i, IntermediateField.subset_adjoin B (range a) (mem_range_self i)⟩
  choose q _ hq using fun i => pb.exists_eq_aeval (aa i)
  have he (f : Polynomial B) :
      (spPoly s f b).eval r = (Polynomial.aeval pb.gen f : E).val := by
    rw [spPoly_at (algebraMap B ℝ) hs, Polynomial.eval_map_algebraMap]
    exact (Polynomial.aeval_algHom_apply E.val pb.gen f)
  have hp0 : (spPoly s p b).eval r = 0 := by
    rw [he, minpoly.aeval]
    rfl
  have hp1 : (spPoly s p b).derivative.eval r ≠ 0 := by
    rw [spPoly_at (algebraMap B ℝ) hs, Polynomial.derivative_map,
      Polynomial.eval_map_algebraMap]
    have hsep : p.Separable := Algebra.IsSeparable.isSeparable B pb.gen
    exact hsep.aeval_derivative_ne_zero (by
      rw [← Polynomial.eval_map_algebraMap, ← spPoly_at (algebraMap B ℝ) hs]
      exact hp0)
  let S : Set ((T → ℝ) × ℝ) := {z | algPoint z.1 ∧ z.2 ∈ A ∧
    (spPoly s p z.1).eval z.2 = 0}
  let l := 𝓝[S] (b,r)
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (rootClosure p hc ha hp0 hp1)
  have hS : ∀ᶠ z in l, z ∈ S := self_mem_nhdsWithin
  have hF : Tendsto Prod.fst l (𝓝 b) := continuousAt_fst.mono_left nhdsWithin_le_nhds
  obtain ⟨g, hg'⟩ := hg l Prod.fst hF
  let : Algebra B (Germ l ℝ) := g.toAlgebra
  have hg0 : Polynomial.aeval (Germ.ofFun (l := l) Prod.snd) p = 0 := by
    change p.eval₂ g _ = _
    rw [germ_spPoly l s g Prod.fst Prod.snd hg']
    exact Germ.coe_eq.mpr (hS.mono fun z hz => hz.2.2)
  let F := pb.lift (Germ.ofFun Prod.snd) hg0
  let w (z : (T → ℝ) × ℝ) (i : σ) := (spPoly s (q i) z.1).eval z.2
  have hFw (i : σ) : F (aa i) = Germ.ofFun (fun z => w z i) := by
    change pb.lift _ hg0 (aa i) = _
    rw [hq i, pb.lift_aeval]
    exact germ_spPoly l s g Prod.fst Prod.snd hg' _
  have hw : Tendsto w l (𝓝 a) := by
    have hh : w (b,r) = a := by
      funext i
      change (spPoly s (q i) b).eval r = _
      rw [he, ← hq]
    rw [← hh]
    exact (continuousAt_pi.mpr fun i => cont_spPoly hc (q i) r :
      ContinuousAt w (b,r)).mono_left nhdsWithin_le_nhds
  have halg : ∀ᶠ z in l, algPoint (w z) := hS.mono fun z hz i => by
    rw [show w z i = _ from eval_spPoly s (q i) z.1 z.2]
    exact A.sum_mem fun j _ => A.mul_mem (ha _ _ hz.1) (A.pow_mem hz.2.1 j)
  have heq : ∀ᶠ z in l, ∀ i, MvPolynomial.eval₂ (Int.castRingHom ℝ) (w z) (eqs i) = 0 := by
    apply eventually_all.mpr
    intro i
    have hv : MvPolynomial.eval₂ (Int.castRingHom E) aa (eqs i) = 0 := by
      apply Subtype.val_injective
      change E.val (MvPolynomial.eval₂ (Int.castRingHom E) aa (eqs i)) = E.val 0
      change E.val.toRingHom (MvPolynomial.eval₂ (Int.castRingHom E) aa (eqs i)) = 0
      rw [MvPolynomial.hom_eval₂]
      have hcast : E.val.toRingHom.comp (Int.castRingHom E) = Int.castRingHom ℝ :=
        Subsingleton.elim _ _
      rw [hcast]
      exact h i
    have H := congrArg F.toRingHom hv
    rw [MvPolynomial.hom_eval₂, map_zero] at H
    rw [show F.toRingHom.comp (Int.castRingHom E) = Int.castRingHom (Germ l ℝ) from Subsingleton.elim _ _] at H
    change MvPolynomial.eval₂ (Int.castRingHom (Germ l ℝ)) (fun j => F (aa j)) (eqs i) = 0 at H
    simp only [hFw] at H
    have H' := MvPolynomial.hom_eval₂ (eqs i) (Int.castRingHom ((T → ℝ) × ℝ → ℝ))
      (Germ.coeRingHom l) (fun j z => w z j)
    rw [show (Germ.coeRingHom l).comp (Int.castRingHom ((T → ℝ) × ℝ → ℝ)) =
      Int.castRingHom (Germ l ℝ) from Subsingleton.elim _ _] at H'
    have HH := H'.trans H
    change Germ.ofFun (MvPolynomial.eval₂ (Int.castRingHom ((T → ℝ) × ℝ → ℝ))
      (fun j z => w z j) (eqs i)) = Germ.ofFun (fun _ => 0) at HH
    have H'' := Germ.coe_eq.mp HH
    filter_upwards [H''] with z hz
    let ev : (((T → ℝ) × ℝ) → ℝ) →+* ℝ := Pi.evalRingHom _ z
    change ev (MvPolynomial.eval₂ (Int.castRingHom _) (fun j z => w z j) (eqs i)) = 0 at hz
    rw [MvPolynomial.hom_eval₂] at hz
    rw [show ev.comp (Int.castRingHom _) = Int.castRingHom ℝ from Subsingleton.elim _ _] at hz
    exact hz
  rw [mem_closure_iff_nhds]
  intro U hU
  obtain ⟨z, hzu, hza, hze⟩ := ((show ∀ᶠ z in l, w z ∈ U from hw hU).and (halg.and heq)).exists
  exact ⟨w z, hzu, hza, hze⟩

open OMA.S_mo_49605

private abbrev Vars (m d : ℕ) := Option (Fin m × Fin d)

private def dotPoly {m d : ℕ} (i j : Fin m) : MvPolynomial (Vars m d) ℤ :=
  ∑ k : Fin d, MvPolynomial.X (some (i,k)) * MvPolynomial.X (some (j,k))

private def toData {m d : ℕ} (v : Vars m d → ℝ) : Matrix (Fin m) (Fin m) ℝ × ℝ :=
  (fun i j => ∑ k : Fin d, v (some (i,k)) * v (some (j,k)), v none)

private theorem dataCont {m d : ℕ} : Continuous (toData (m := m) (d := d)) := by
  unfold toData
  fun_prop

private theorem dot_eval {m d : ℕ} (v : Vars m d → ℝ) (i j : Fin m) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) v (dotPoly (d := d) i j) = (toData v).1 i j := by
  change MvPolynomial.eval₂Hom (Int.castRingHom ℝ) v (dotPoly i j) = _
  simp [dotPoly, toData, map_sum]

end OMA.Mo49605

open OMA.Mo49605 OMA.S_mo_49605 in
theorem OMA.solution : type_of% @OMA.S_mo_49605.main := by
  classical
  intro d m E p rigid hp _ hRigid
  obtain ⟨hpos, hrank, hdiag, hlt, hEdge, hij⟩ := hp
  obtain ⟨M, hM⟩ := gram p.1 hpos hrank
  let a : Vars m d → ℝ := fun o => o.elim p.2 (fun z => M z.1 z.2)
  have ha : toData a = p := by
    refine Prod.ext ?_ rfl
    ext i j
    rw [← hM, Matrix.mul_apply]
    simp [toData, a, Matrix.conjTranspose_apply]
  let eqs (z : Fin m × Fin m) : MvPolynomial (Vars m d) ℤ :=
    if z.1 = z.2 then dotPoly z.1 z.2 - 1
    else if E.Adj z.1 z.2 then dotPoly z.1 z.2 - MvPolynomial.X none
    else 0
  have he (v : Vars m d → ℝ) (z : Fin m × Fin m) :
      MvPolynomial.eval₂ (Int.castRingHom ℝ) v (eqs z) =
        if z.1 = z.2 then (toData v).1 z.1 z.2 - 1
        else if E.Adj z.1 z.2 then (toData v).1 z.1 z.2 - (toData v).2 else 0 := by
    by_cases h : z.1 = z.2
    · simp [eqs, h, MvPolynomial.eval₂_sub, dot_eval]
    · by_cases h' : E.Adj z.1 z.2
      · simp [eqs, h, h', MvPolynomial.eval₂_sub, dot_eval, toData]
      · simp [eqs, h, h']
  have hEq : ∀ i, MvPolynomial.eval₂ (Int.castRingHom ℝ) a (eqs i) = 0 := by
    rintro ⟨i,j⟩
    rw [he, ha]
    by_cases h : i = j
    · subst j
      simp [hdiag]
    · by_cases h' : E.Adj i j
      · simp [h, h', (hij i j h).1 h']
      · simp [h, h']
  let S : Set (Vars m d → ℝ) := {v | algPoint v ∧
    ∀ z, MvPolynomial.eval₂ (Int.castRingHom ℝ) v (eqs z) = 0}
  let l := 𝓝[S] a
  let : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (density eqs a hEq)
  have hS : ∀ᶠ v in l, v ∈ S := self_mem_nhdsWithin
  have hlim : Tendsto toData l (𝓝 p) := by
    rw [← ha]
    exact dataCont.continuousAt.mono_left nhdsWithin_le_nhds
  have hentry (i j : Fin m) : Tendsto (fun v => (toData v).1 i j) l (𝓝 (p.1 i j)) := by
    have H : Continuous (fun q : Matrix (Fin m) (Fin m) ℝ × ℝ => q.1 i j) := by
      exact (continuous_apply j).comp ((continuous_apply i).comp continuous_fst)
    exact H.continuousAt.tendsto.comp hlim
  have hval : Tendsto (fun v => (toData v).2) l (𝓝 p.2) := continuous_snd.continuousAt.tendsto.comp hlim
  have hu : ∀ᶠ v in l, (toData v).2 < 1 := hval.eventually (gt_mem_nhds hlt)
  have hstrict : ∀ᶠ v in l, ∀ i j, i ≠ j → ¬ E.Adj i j →
      (toData v).1 i j < (toData v).2 := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i ≠ j ∧ ¬ E.Adj i j
    · exact ((hentry i j).eventually_lt hval ((hij i j h.1).2 h.2)).mono
        (fun v hv _ _ => hv)
    · exact Eventually.of_forall fun v h1 h2 => False.elim (h ⟨h1,h2⟩)
  have hc : ∀ᶠ v in l, toData v ∈ contactData d m E := by
    filter_upwards [hS, hu, hstrict] with v hv hvu hvstrict
    let B : Matrix (Fin m) (Fin d) ℝ := fun i k => v (some (i,k))
    have hB : (toData v).1 = B * Bᴴ := by
      ext i j
      rw [Matrix.mul_apply]
      simp only [Matrix.conjTranspose_apply, star_trivial]
      rfl
    have h' z := (he v z).symm.trans (hv.2 z)
    refine ⟨?_, ?_, ?_, hvu, hEdge, ?_⟩
    · rw [hB]
      exact Matrix.posSemidef_self_mul_conjTranspose B
    · rw [hB]
      exact (Matrix.rank_mul_le_left B Bᴴ).trans (by simpa using Matrix.rank_le_card_width B)
    · intro i
      simpa using sub_eq_zero.mp (show (toData v).1 i i - 1 = 0 from by simpa using h' (i,i))
    · intro i j h
      refine ⟨fun hE => ?_, hvstrict i j h⟩
      exact sub_eq_zero.mp (by simpa [h, hE] using h' (i,j))
  have hl : Tendsto toData l (𝓝[contactData d m E] p) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, hc⟩
  let D : Prop := ∀ᶠ q in 𝓝[contactData d m E] p, q.2 = p.2
  have hD : ∀ᶠ v in l, D → (toData v).2 = p.2 := by
    by_cases h : D
    · exact (hl.eventually h).mono (fun v hv _ => hv)
    · exact Eventually.of_forall fun _ h' => (h h').elim
  obtain ⟨v, hv, hvr, hvd⟩ := (hS.and ((hl.eventually hRigid).and hD)).exists
  let K := IntermediateField.adjoin ℚ (Set.range v)
  let : Finite (Set.range v) := (Set.finite_range v).to_subtype
  have hk : FiniteDimensional ℚ K := IntermediateField.finiteDimensional_adjoin
    (fun z hz => by obtain ⟨i, rfl⟩ := hz; exact hv.1 i)
  refine ⟨K, hk, ?_, ?_⟩
  · intro h
    rw [← hvd h]
    exact IntermediateField.subset_adjoin ℚ (range v) (mem_range_self none)
  · refine ⟨fun i k => ⟨v (some (i,k)), IntermediateField.subset_adjoin ℚ (range v)
      (mem_range_self (some (i.val,k)))⟩, ?_⟩
    intro i j
    exact hvr i i.property j j.property

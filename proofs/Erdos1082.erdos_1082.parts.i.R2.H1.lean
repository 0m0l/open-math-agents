import OMAReductions.R_Erdos1082_erdos_1082_parts_i_R2
import Mathlib

/-!
# Real algebraic realizations of finite planar distance patterns

A real zero of a finite system over the integers can be approximated by
zeros with algebraic coordinates. We specialize a transcendence basis to
rationals. Germs at the original parameters retain the finitely many exact
polynomial divisibilities, and the intermediate value theorem retains a
nearby simple real root of a primitive element's minimal polynomial.

The equations used here equate original pairs of equal squared distances.
Positive distances and the strict triangle inequalities are open conditions.
-/

open EuclideanGeometry

open Filter Topology Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

namespace OMA.AlgebraicSpecialization

private theorem continuous_mv {ι : Type} (p : MvPolynomial ι ℚ) :
    Continuous (fun x : ι → ℝ => MvPolynomial.aeval x p) := by
  simpa only [MvPolynomial.aeval_def, MvPolynomial.eval_map] using
    (p.map (algebraMap ℚ ℝ)).continuous_eval

private theorem eval_tendsto {ι : Type} (b : ι → ℝ) (p : MvPolynomial ι ℚ) :
    Tendsto (fun q : ι → ℚ => ((MvPolynomial.eval q p : ℚ) : ℝ))
      (comap (fun q : ι → ℚ => fun i => (q i : ℝ)) (𝓝 b))
      (𝓝 (MvPolynomial.aeval b p)) := by
  have h := (continuous_mv p).continuousAt (x := b) |>.tendsto
  convert h.comp (tendsto_comap (f := fun q : ι → ℚ => fun i => (q i : ℝ))) using 1
  ext q
  exact MvPolynomial.hom_eval₂ p (RingHom.id _) (algebraMap ℚ ℝ) q

private theorem specialization_hom {ι : Type} (b : ι → ℝ) (hb : AlgebraicIndependent ℚ b) :
    let L := comap (fun q : ι → ℚ => fun i => (q i : ℝ)) (𝓝 b)
    let K := IntermediateField.adjoin ℚ (Set.range b)
    ∃ g : K →+* Germ L ℚ, ∀ c : K, ∃ f : (ι → ℚ) → ℚ,
      (f : Germ L ℚ) = g c ∧ Tendsto (fun q => (f q : ℝ)) L (𝓝 (c : ℝ)) := by
  classical
  intro L K
  let B := Algebra.adjoin ℚ (Set.range b)
  let e : MvPolynomial ι ℚ ≃ₐ[ℚ] B := hb.aevalEquiv
  let G : B →+* Germ L ℚ := (Germ.coeRingHom L).comp
    ((RingHom.pi fun q : ι → ℚ => MvPolynomial.eval q).comp e.symm.toRingHom)
  have unit (c : nonZeroDivisors B) : IsUnit (G c.val) := by
    let p := e.symm c.val
    let f : (ι → ℚ) → ℚ := fun q => MvPolynomial.eval q p
    have hb0 : MvPolynomial.aeval b p ≠ 0 := by
      rw [← hb.algebraMap_aevalEquiv]
      change ((e p : B) : ℝ) ≠ 0
      rw [show e p = c.val from e.apply_symm_apply _]
      exact fun he => nonZeroDivisors.ne_zero c.property (Subtype.ext he)
    have he := (eval_tendsto b p).eventually_ne hb0
    change IsUnit (f : Germ L ℚ)
    apply isUnit_iff_exists_inv.mpr
    refine ⟨((fun q => (f q)⁻¹) : (ι → ℚ) → ℚ), ?_⟩
    rw [← Germ.coe_mul, ← Germ.coe_one, Germ.coe_eq]
    filter_upwards [he] with q hq
    have hf : f q ≠ 0 := by exact_mod_cast hq
    exact mul_inv_cancel₀ hf
  let g : K →+* Germ L ℚ := IsLocalization.lift unit
  have hg (c : B) : g (algebraMap B K c) = G c := IsLocalization.lift_eq unit c
  refine ⟨g, fun c => ?_⟩
  obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective B c
  let p := e.symm u
  let q := e.symm v
  have hg' (c : B) : G c = ((fun r : ι → ℚ => MvPolynomial.eval r (e.symm c)) : (ι → ℚ) → ℚ) := rfl
  have hu : MvPolynomial.aeval b p = (u : ℝ) := by
    rw [← hb.algebraMap_aevalEquiv]
    exact congrArg Subtype.val (e.apply_symm_apply u)
  have hv' : MvPolynomial.aeval b q = (v : ℝ) := by
    rw [← hb.algebraMap_aevalEquiv]
    exact congrArg Subtype.val (e.apply_symm_apply v)
  have hv0 : (v : ℝ) ≠ 0 := fun h => nonZeroDivisors.ne_zero hv (Subtype.ext h)
  refine ⟨fun r => MvPolynomial.eval r p / MvPolynomial.eval r q, ?_, ?_⟩
  · have he : G u = g (algebraMap B K u / algebraMap B K v) * G v := by
      rw [← hg v, ← map_mul, div_mul_cancel₀ _ (fun h => hv0 (congrArg Subtype.val h)), hg u]
    have hunit := unit ⟨v, hv⟩
    apply hunit.mul_right_cancel
    rw [← he, hg' u, hg' v, ← Germ.coe_mul, Germ.coe_eq]
    have hne := (eval_tendsto b q).eventually_ne (hv' ▸ hv0 : MvPolynomial.aeval b q ≠ 0)
    filter_upwards [hne] with r hr
    exact div_mul_cancel₀ _ (by exact_mod_cast hr)
  · change Tendsto _ L (𝓝 ((u : ℝ) / (v : ℝ)))
    have h := (eval_tendsto b p).div (eval_tendsto b q) (by rwa [hv'])
    rw [hu, hv'] at h
    apply h.congr'
    exact Eventually.of_forall fun r => (Rat.cast_div _ _).symm


private def germHom {α R S : Type} [Semiring R] [Semiring S]
    (l : Filter α) (h : R →+* S) : Germ l R →+* Germ l S where
  toFun := Germ.map h
  map_zero' := by simp [← Germ.coe_zero, Germ.map_coe, Function.comp_def]; rfl
  map_one' := by simp [← Germ.coe_one, Germ.map_coe, Function.comp_def]; rfl
  map_add' f g := by
    induction f using Germ.inductionOn with
    | _ f =>
      induction g using Germ.inductionOn with
      | _ g => simp [← Germ.coe_add, Germ.map_coe, Function.comp_def, Pi.add_apply]; rfl
  map_mul' f g := by
    induction f using Germ.inductionOn with
    | _ f =>
      induction g using Germ.inductionOn with
      | _ g => simp [← Germ.coe_mul, Germ.map_coe, Function.comp_def, Pi.mul_apply]; rfl

private noncomputable def polyHom {α K : Type} [Field K] {l : Filter α}
    (g : K →+* Germ l ℚ) : K[X] →+* Germ l ℚ[X] :=
  Polynomial.eval₂RingHom ((germHom l C).comp g) ((fun _ : α => (X : ℚ[X])) : Germ l ℚ[X])

private theorem poly_represent {α K : Type} [Field K] [Algebra K ℝ]
    {l : Filter α} {g : K →+* Germ l ℚ}
    (hg : ∀ c : K, ∃ f : α → ℚ, (f : Germ l ℚ) = g c ∧
      Tendsto (fun q => (f q : ℝ)) l (𝓝 (algebraMap K ℝ c))) (p : K[X]) :
    ∃ F : α → ℚ[X], (F : Germ l ℚ[X]) = polyHom g p ∧
      ∀ a : ℝ, Tendsto (fun q : α × ℝ => aeval q.2 (F q.1)) (l ×ˢ 𝓝 a) (𝓝 (aeval a p)) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
      obtain ⟨P, hP, hPt⟩ := hp
      obtain ⟨Q, hQ, hQt⟩ := hq
      refine ⟨P + Q, ?_, ?_⟩
      · rw [Germ.coe_add, hP, hQ, map_add]
      · intro a
        simpa [Pi.add_apply, map_add] using (hPt a).add (hQt a)
  | monomial n c =>
      obtain ⟨f, hf, hft⟩ := hg c
      refine ⟨fun q => monomial n (f q), ?_, ?_⟩
      · change _ = Polynomial.eval₂ _ _ (monomial n c)
        rw [Polynomial.eval₂_monomial, RingHom.comp_apply]
        rw [← hf]
        change (↑(fun q => monomial n (f q)) : Germ l ℚ[X]) =
          ((fun q => C (f q)) : Germ l ℚ[X]) * (↑(fun _ : α => (X : ℚ[X])) : Germ l ℚ[X]) ^ n
        rw [← Germ.coe_pow, ← Germ.coe_mul]
        congr 1
        funext q
        simp [Pi.mul_apply, Pi.pow_apply, C_mul_X_pow_eq_monomial]
      · intro a
        simp only [aeval_monomial]
        change Tendsto (fun q : α × ℝ => (f q.1 : ℝ) * q.2 ^ n) _
          (𝓝 (algebraMap K ℝ c * a ^ n))
        exact
          (hft.comp tendsto_fst).mul (tendsto_snd.pow n)


private theorem bracket_root {p : ℝ[X]} {a : ℝ} (hroot : p.eval a = 0)
    (hsimple : p.derivative.eval a ≠ 0) {V : Set ℝ} (hV : V ∈ 𝓝 a) :
    ∃ lo hi : ℝ, lo ≤ hi ∧ Set.Icc lo hi ⊆ V ∧ p.eval lo * p.eval hi < 0 := by
  obtain ⟨q, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot
  have hqa : q.eval a ≠ 0 := by
    simpa [derivative_mul] using hsimple
  have hcontQ : Continuous (fun x : ℝ => q.eval x) := by
    convert q.continuous_aeval (A := ℝ) using 1
    ext x
    rw [Polynomial.aeval_def, show algebraMap ℝ ℝ = RingHom.id ℝ from rfl, Polynomial.eval₂_id]
  have hcont : Continuous fun x => q.eval x * q.eval a := hcontQ.mul continuous_const
  have hnear : ∀ᶠ x in 𝓝 a, x ∈ V ∧ 0 < q.eval x * q.eval a := by
    exact (show ∀ᶠ x in 𝓝 a, x ∈ V from hV).and
      (hcont.continuousAt.eventually (lt_mem_nhds (mul_self_pos.mpr hqa)))
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hnear
  let lo := a - δ / 2
  let hi := a + δ / 2
  have hsub {r : ℝ} (hr : r ∈ Set.Icc lo hi) : dist r a < δ := by
    rw [Real.dist_eq, abs_lt]
    dsimp [lo, hi] at hr
    constructor <;> linarith [hr.1, hr.2]
  have hle : lo ≤ hi := by dsimp [lo, hi]; linarith
  refine ⟨lo, hi, hle, fun r hr => (hball (hsub hr)).1, ?_⟩
  have ha := (hball (hsub (Set.left_mem_Icc.mpr hle))).2
  have hb := (hball (hsub (Set.right_mem_Icc.mpr hle))).2
  have hprod : 0 < q.eval lo * q.eval hi := by
    rcases mul_pos_iff.mp ha with h | h <;> rcases mul_pos_iff.mp hb with hh | hh
    · exact mul_pos h.1 hh.1
    · linarith [h.2, hh.2]
    · linarith [h.2, hh.2]
    · exact mul_pos_of_neg_of_neg h.1 hh.1
  have hlo : lo - a < 0 := by dsimp [lo]; linarith
  have hhi : 0 < hi - a := by dsimp [hi]; linarith
  calc
    ((X - C a) * q).eval lo * ((X - C a) * q).eval hi =
        ((lo - a) * (hi - a)) * (q.eval lo * q.eval hi) := by simp; ring
    _ < 0 := mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hlo hhi) hprod


private theorem map_integer_eval {ι R S : Type} [CommRing R] [CommRing S]
    (g : R →+* S) (x : ι → R) (p : MvPolynomial ι ℤ) :
    g (MvPolynomial.eval₂ (Int.castRingHom R) x p) =
      MvPolynomial.eval₂ (Int.castRingHom S) (fun i => g (x i)) p := by
  rw [MvPolynomial.hom_eval₂, show g.comp (Int.castRingHom R) = Int.castRingHom S from Subsingleton.elim _ _]

private theorem aeval_algebraic {a : ℝ} (ha : IsAlgebraic ℚ a) (p : ℚ[X]) :
    IsAlgebraic ℚ (aeval a p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add hq
  | monomial n c =>
      rw [aeval_monomial]
      exact (isAlgebraic_algebraMap c).mul (ha.pow n)

/-- A real zero of finitely many integer polynomials can be approximated by
zeros with algebraic coordinates. Specialize a transcendence basis to rational
values and keep the nearby real root of a primitive element's minimal polynomial. -/
private theorem algebraic_point {ι ε : Type} [Finite ι] [Finite ε]
    (P : ε → MvPolynomial ι ℤ) (x : ι → ℝ) {U : Set (ι → ℝ)} (hU : U ∈ 𝓝 x)
    (hx : ∀ j, MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P j) = 0) :
    ∃ y ∈ U, (∀ i, IsAlgebraic ℚ (y i)) ∧
      ∀ j, MvPolynomial.eval₂ (Int.castRingHom ℝ) y (P j) = 0 := by
  classical
  obtain ⟨σ, b, hb⟩ := exists_isTranscendenceBasis' ℚ ℝ
  let bCast : (σ → ℚ) → σ → ℝ := fun q i => q i
  let L := comap bCast (𝓝 b)
  have hdense : DenseRange bCast := DenseRange.piMap (fun _ => Rat.denseRange_cast)
  have : L.NeBot := by
    apply comap_neBot
    intro s hs
    obtain ⟨y, ⟨q, rfl⟩, hy⟩ := hdense.inter_nhds_nonempty hs
    exact ⟨q, hy⟩
  let K := IntermediateField.adjoin ℚ (Set.range b)
  have : Algebra.IsAlgebraic K ℝ := hb.isAlgebraic_field
  let E := IntermediateField.adjoin K (Set.range x)
  have : Finite (Set.range x) := Finite.Set.finite_range x
  have : FiniteDimensional K E := IntermediateField.finiteDimensional_adjoin
    (fun z _ => (Algebra.IsAlgebraic.isAlgebraic (R := K) z).isIntegral)
  obtain ⟨z, hz⟩ := Field.exists_primitive_element K E
  let a : ℝ := z
  have hcoord (i : ι) : ∃ q : K[X], aeval a q = x i := by
    let v : E := ⟨x i, IntermediateField.subset_adjoin K _ ⟨i, rfl⟩⟩
    have he : v ∈ Algebra.adjoin K ({z} : Set E) := by
      rw [← IntermediateField.adjoin_toSubalgebra, hz, IntermediateField.top_toSubalgebra]
      trivial
    rw [Algebra.adjoin_singleton_eq_range_aeval] at he
    obtain ⟨q, hq⟩ := he
    refine ⟨q, ?_⟩
    change aeval a q = (v : ℝ)
    rw [← hq]
    exact Polynomial.aeval_algHom_apply (IsScalarTower.toAlgHom K E ℝ) z q
  choose Q hQ using hcoord
  let p := minpoly K a
  have hroot : aeval a p = 0 := minpoly.aeval _ _
  have hpderiv : aeval a p.derivative ≠ 0 :=
    (IsSeparable.of_integral (F := K) a).aeval_derivative_ne_zero hroot
  obtain ⟨g, hg⟩ := specialization_hom b hb.1
  obtain ⟨F, hF, hFt⟩ := poly_represent hg p
  have hrep (i : ι) := poly_represent hg (Q i)
  choose T hT hTt using hrep
  let Z (j : ε) : K[X] := MvPolynomial.eval₂ (Int.castRingHom _) Q (P j)
  have hdivide (j : ε) : p ∣ Z j := by
    apply minpoly.dvd K a
    rw [show aeval a (Z j) = MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P j) by
      have he := map_integer_eval (aeval a : K[X] →ₐ[K] ℝ).toRingHom Q (P j)
      change aeval a (Z j) = MvPolynomial.eval₂ (Int.castRingHom ℝ) (fun i => aeval a (Q i)) (P j) at he
      simpa only [hQ] using he]
    exact hx j
  have hexact (j : ε) : ∀ᶠ q in L, (F q) ∣ MvPolynomial.eval₂ (Int.castRingHom ℚ[X])
      (fun i => T i q) (P j) := by
    obtain ⟨R, hR⟩ := hdivide j
    obtain ⟨W, hW, -⟩ := poly_represent hg R
    have hpw := congrArg (polyHom g) hR
    rw [map_mul, ← hF, ← hW] at hpw
    unfold Z at hpw
    rw [map_integer_eval] at hpw
    simp_rw [← hT] at hpw
    have hmap := map_integer_eval (Germ.coeRingHom L) T (P j)
    change (↑(MvPolynomial.eval₂ (Int.castRingHom ((σ → ℚ) → ℚ[X])) T (P j)) : Germ L ℚ[X]) =
      MvPolynomial.eval₂ (Int.castRingHom (Germ L ℚ[X])) (fun i => (T i : Germ L ℚ[X])) (P j) at hmap
    change MvPolynomial.eval₂ (Int.castRingHom (Germ L ℚ[X]))
      (fun i => (T i : Germ L ℚ[X])) (P j) = (F : Germ L ℚ[X]) * (W : Germ L ℚ[X]) at hpw
    rw [← hmap, ← Germ.coe_mul, Germ.coe_eq] at hpw
    filter_upwards [hpw] with q hq
    refine ⟨W q, ?_⟩
    have he := map_integer_eval (Pi.evalRingHom (fun _ : σ → ℚ => ℚ[X]) q) T (P j)
    exact he.symm.trans hq
  have hAll : ∀ᶠ q in L, ∀ j, (F q) ∣ MvPolynomial.eval₂ (Int.castRingHom ℚ[X])
      (fun i => T i q) (P j) := Filter.eventually_all.mpr hexact
  let y (q : σ → ℚ) (t : ℝ) (i : ι) : ℝ := aeval t (T i q)
  have hy : Tendsto (fun u : (σ → ℚ) × ℝ => y u.1 u.2) (L ×ˢ 𝓝 a) (𝓝 x) := by
    apply tendsto_pi_nhds.mpr
    intro i
    simpa only [y, hQ] using hTt i a
  obtain ⟨Gp, hGp, V, hV, hboxes⟩ := eventually_prod_iff.mp (hy.eventually hU)
  have hemap (t : ℝ) : (p.map (algebraMap K ℝ)).eval t = aeval t p := by
    rw [Polynomial.eval_map, Polynomial.aeval_def]
  have hdm : (p.map (algebraMap K ℝ)).derivative.eval a ≠ 0 := by
    rw [derivative_map, Polynomial.eval_map, ← Polynomial.aeval_def]
    exact hpderiv
  obtain ⟨lo, hi, hle, hsub, hsign⟩ := bracket_root ((hemap a).trans hroot) hdm hV
  have ht (t : ℝ) : Tendsto (fun q : σ → ℚ => aeval t (F q)) L (𝓝 (aeval t p)) :=
    (hFt t).comp (tendsto_id.prodMk tendsto_const_nhds)
  have hlarge : ∀ᶠ q in L, aeval lo (F q) * aeval hi (F q) < (0 : ℝ) :=
    ((ht lo).mul (ht hi)).eventually (gt_mem_nhds (by simpa only [hemap] using hsign))
  obtain ⟨q, hs, hQbox, hqe⟩ := (hlarge.and (hGp.and hAll)).exists
  have cont : ContinuousOn (fun t : ℝ => aeval t (F q)) (Set.Icc lo hi) :=
    (F q).continuous_aeval.continuousOn
  have hzero : (0 : ℝ) ∈ (fun t : ℝ => aeval t (F q)) '' Set.Icc lo hi := by
    rcases mul_neg_iff.mp hs with ⟨hgt, hlt⟩ | ⟨hlt, hgt⟩
    · exact intermediate_value_Icc' hle cont ⟨hlt.le, hgt.le⟩
    · exact intermediate_value_Icc hle cont ⟨hlt.le, hgt.le⟩
  obtain ⟨t, htI, ht0⟩ := hzero
  change aeval t (F q) = 0 at ht0
  have hta : IsAlgebraic ℚ t := ⟨F q, fun h => by simp [h] at hs, ht0⟩
  refine ⟨y q t, hboxes hQbox (hsub htI), fun i => aeval_algebraic hta (T i q), fun j => ?_⟩
  obtain ⟨W, hW⟩ := hqe j
  have he := congrArg (aeval t : ℚ[X] →ₐ[ℚ] ℝ).toRingHom hW
  rw [map_integer_eval, map_mul] at he
  change MvPolynomial.eval₂ (Int.castRingHom ℝ) (y q t) (P j) = aeval t (F q) * aeval t W at he
  rwa [ht0, zero_mul] at he


private def plane {I : Type} (x : I × Fin 2 → ℝ) (i : I) : ℝ² :=
  WithLp.toLp 2 (fun j => x (i,j))

private theorem plane_continuous {I : Type} (i : I) :
    Continuous (fun x : I × Fin 2 → ℝ => plane x i) :=
  (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j => continuous_apply (i,j))

private noncomputable def distPoly {I : Type} (s : I × I) : MvPolynomial (I × Fin 2) ℤ :=
  ∑ j : Fin 2, (MvPolynomial.X (s.1,j) - MvPolynomial.X (s.2,j)) ^ 2

private theorem eval_distPoly {I : Type} (x : I × Fin 2 → ℝ) (s : I × I) :
    MvPolynomial.eval₂ (Int.castRingHom ℝ) x (distPoly s) = dist (plane x s.1) (plane x s.2) ^ 2 := by
  simp [distPoly, plane, EuclideanSpace.dist_sq_eq, Real.dist_eq, sq_abs]

private theorem specialize_planar
    (A : Finset ℝ²) (hA : NonTrilinear (A : Set ℝ²)) :
    ∃ (φ : ℝ² → ℝ²) (f : ℝ → ℝ),
      Set.InjOn φ (A : Set ℝ²) ∧ NonTrilinear (φ '' (A : Set ℝ²)) ∧
      (∀ r ∈ distanceSet A, IsAlgebraic ℚ (f r)) ∧
      ∀ x ∈ A, ∀ y ∈ A, dist (φ x) (φ y) ^ 2 = f (dist x y) := by
  classical
  let I := {x // x ∈ A}
  let x : I × Fin 2 → ℝ := fun s => s.1.val s.2
  have hplane (i : I) : plane x i = i.val := by ext j; rfl
  let d (s : I × I) := dist s.1.val s.2.val
  let E := {s : (I × I) × (I × I) // d s.1 = d s.2}
  let P (s : E) := distPoly s.val.1 - distPoly s.val.2
  let U : Set (I × Fin 2 → ℝ) := {y |
    (∀ i j : I, i ≠ j → 0 < dist (plane y i) (plane y j)) ∧
      ∀ i j k : I, i ≠ j → j ≠ k → i ≠ k →
        dist (plane y i) (plane y k) < dist (plane y i) (plane y j) + dist (plane y j) (plane y k)}
  have cdist (i j : I) : Continuous (fun y : I × Fin 2 → ℝ => dist (plane y i) (plane y j)) :=
    (plane_continuous i).dist (plane_continuous j)
  have hU : U ∈ 𝓝 x := by
    change ∀ᶠ y in 𝓝 x, y ∈ U
    simp only [U, Set.mem_ofPred_eq, eventually_and]
    constructor
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
      by_cases h : i = j
      · simp [h]
      · have ho := (cdist i j).continuousAt.eventually
          (lt_mem_nhds (show 0 < dist (plane x i) (plane x j) by
            rw [hplane, hplane]
            exact dist_pos.mpr (fun he => h (Subtype.ext he))))
        exact ho.mono fun _ hw _ => hw
    · refine eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_all.mpr fun k => ?_
      by_cases h : i ≠ j ∧ j ≠ k ∧ i ≠ k
      · have hn := hA i.property j.property k.property
          (fun he => h.1 (Subtype.ext he)) (fun he => h.2.1 (Subtype.ext he))
          (fun he => h.2.2 (Subtype.ext he))
        have hdist : dist (plane x i) (plane x k) < dist (plane x i) (plane x j) + dist (plane x j) (plane x k) := by
          simp only [hplane]
          exact dist_lt_dist_add_dist_iff.mpr (fun h => hn h.collinear)
        have ho := (cdist i k).continuousAt.eventually_lt ((cdist i j).add (cdist j k)).continuousAt hdist
        exact ho.mono fun w hw _ _ _ => hw
      · exact Eventually.of_forall fun w hij hjk hik => (h ⟨hij,hjk,hik⟩).elim
  have hP (s : E) : MvPolynomial.eval₂ (Int.castRingHom ℝ) x (P s) = 0 := by
    change (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) x) (P s) = 0
    rw [show P s = distPoly s.val.1 - distPoly s.val.2 from rfl, map_sub]
    change MvPolynomial.eval₂ (Int.castRingHom ℝ) x (distPoly s.val.1) -
      MvPolynomial.eval₂ (Int.castRingHom ℝ) x (distPoly s.val.2) = 0
    simp only [eval_distPoly, hplane]
    exact sub_eq_zero.mpr (congrArg (fun r : ℝ => r ^ 2) s.property)
  obtain ⟨y, hyU, hyalg, hyeq⟩ := algebraic_point P x hU hP
  let φ (p : ℝ²) := if hp : p ∈ A then plane y ⟨p,hp⟩ else 0
  have hφ (i : I) : φ i.val = plane y i := dif_pos i.property
  let e (s : I × I) := dist (plane y s.1) (plane y s.2) ^ 2
  have he (s t : I × I) (hst : d s = d t) : e s = e t := by
    have hz := hyeq ⟨(s,t),hst⟩
    change (MvPolynomial.eval₂Hom (Int.castRingHom ℝ) y) (distPoly s - distPoly t) = 0 at hz
    rw [map_sub] at hz
    change MvPolynomial.eval₂ (Int.castRingHom ℝ) y (distPoly s) -
      MvPolynomial.eval₂ (Int.castRingHom ℝ) y (distPoly t) = 0 at hz
    simpa only [eval_distPoly, sub_eq_zero] using hz
  let f (r : ℝ) := if h : ∃ s : I × I, d s = r then e h.choose else 0
  have hf (s : I × I) : e s = f (d s) := by
    let h : ∃ t : I × I, d t = d s := ⟨s,rfl⟩
    rw [show f (d s) = e h.choose from dif_pos h]
    exact he s h.choose h.choose_spec.symm
  refine ⟨φ, f, ?_, ?_, ?_, ?_⟩
  · intro p hp q hq hpq
    by_contra hn
    have hpos := hyU.1 ⟨p,hp⟩ ⟨q,hq⟩ (fun he => hn (congrArg Subtype.val he))
    rw [← hφ, ← hφ, hpq, dist_self] at hpos
    exact (lt_irrefl _ hpos)
  · intro p hp q hq r hr hpq hqr hpr hcol
    obtain ⟨p, hp, rfl⟩ := hp
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨r, hr, rfl⟩ := hr
    let i : I := ⟨p,hp⟩
    let j : I := ⟨q,hq⟩
    let k : I := ⟨r,hr⟩
    have hpq' : i ≠ j := fun h => hpq (congrArg (φ ∘ Subtype.val) h)
    have hqr' : j ≠ k := fun h => hqr (congrArg (φ ∘ Subtype.val) h)
    have hpr' : i ≠ k := fun h => hpr (congrArg (φ ∘ Subtype.val) h)
    rw [hφ i, hφ j, hφ k] at hcol
    rcases hcol.wbtw_or_wbtw_or_wbtw with h | h | h
    · exact (hyU.2 i j k hpq' hqr' hpr').not_ge h.dist_add_dist.le
    · exact (hyU.2 j k i hqr' hpr'.symm hpq'.symm).not_ge h.dist_add_dist.le
    · exact (hyU.2 k i j hpr'.symm hpq' hqr'.symm).not_ge h.dist_add_dist.le
  · intro r hr
    obtain ⟨⟨p,q⟩,hpq,rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hp,hq,-⟩ := Finset.mem_offDiag.mp hpq
    let s : I × I := (⟨p,hp⟩,⟨q,hq⟩)
    change IsAlgebraic ℚ (f (d s))
    rw [← hf s]
    change IsAlgebraic ℚ (dist (plane y s.1) (plane y s.2) ^ 2)
    rw [EuclideanSpace.dist_sq_eq]
    rw [Fin.sum_univ_two]
    have alg (j : Fin 2) : IsAlgebraic ℚ (dist (y (s.1,j)) (y (s.2,j)) ^ 2) := by
      rw [Real.dist_eq, sq_abs]
      exact ((hyalg _).sub (hyalg _)).pow 2
    exact (alg 0).add (alg 1)
  · intro p hp q hq
    rw [hφ (⟨p,hp⟩ : I), hφ (⟨q,hq⟩ : I)]
    exact hf (⟨p,hp⟩,⟨q,hq⟩)

end OMA.AlgebraicSpecialization


theorem OMA.solution : OMA.R_Erdos1082_erdos_1082_parts_i_R2.H1 :=
  OMA.AlgebraicSpecialization.specialize_planar

import OMAStatements.S_mo_105598

open OMA.S_mo_105598
open scoped BigOperators

namespace OMA.P_mo_105598

def pos (t : Y) : X := ⟨t.val, by constructor <;> linarith [t.property.1, t.property.2]⟩

def neg (t : Y) : X := reflect (pos t)

def negpart (x : X) : Y :=
  ⟨max (-x.val) 0, ⟨le_max_right _ _, max_le (by linarith [x.property.1]) (by norm_num)⟩⟩

lemma cpos : Continuous pos := continuous_subtype_val.subtype_mk _
lemma cneg : Continuous neg := continuous_subtype_val.neg.subtype_mk _
lemma cpart : Continuous negpart := (continuous_subtype_val.neg.max continuous_const).subtype_mk _

lemma op (t : Y) : orbit (pos t) = t := Subtype.ext (abs_of_nonneg t.property.1)
lemma on (t : Y) : orbit (neg t) = t := Subtype.ext (by change |(-t.val)| = t.val; rw [abs_neg, abs_of_nonneg t.property.1])
lemma pos_orbit (x : X) (h : 0 ≤ x.val) : pos (orbit x) = x := Subtype.ext (abs_of_nonneg h)
lemma neg_orbit (x : X) (h : x.val ≤ 0) : neg (orbit x) = x := Subtype.ext (by change -|x.val| = x.val; rw [abs_of_nonpos h, neg_neg])
lemma pb (f : C(Y, ℂ)) (x : X) : pullback f x = f (orbit x) := rfl

noncomputable def restriction : C(X, ℂ) →+* C(Y, ℂ) where
  toFun f := ⟨fun t => f (pos t), f.continuous.comp cpos⟩
  map_one' := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

lemma split : restriction.comp pullback = RingHom.id _ := by
  ext f t
  change f (orbit (pos t)) = f t
  rw [op]

lemma sum_eval {Z : Type*} [TopologicalSpace Z] {ι : Type*} [Fintype ι]
    (f : ι → C(Z, ℂ)) (z : Z) : (∑ i, f i) z = ∑ i, f i z :=
  map_sum ((Pi.evalRingHom _ z).comp ContinuousMap.coeFnRingHom) _ _

lemma quotient_cont {d : Y → ℂ} {g : Y → ℝ} (hd : Continuous d) (hg : Continuous g)
    (hn : ∀ t, 0 ≤ g t) (hb : ∀ t, ‖d t‖ ≤ g t ^ 2) :
    Continuous (fun t => d t / (g t : ℂ)) := by
  have hbound (t : Y) : ‖d t / (g t : ℂ)‖ ≤ g t := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (hn t)]
    by_cases h : g t = 0
    · simp [h]
    · apply (div_le_iff₀ (lt_of_le_of_ne (hn t) (Ne.symm h))).2
      simpa [pow_two] using hb t
  apply continuous_iff_continuousAt.mpr
  intro t
  by_cases h : g t = 0
  · change Filter.Tendsto _ _ (nhds (d t / (g t : ℂ)))
    rw [h, Complex.ofReal_zero, div_zero]
    apply squeeze_zero_norm hbound
    have ht : Filter.Tendsto g (nhds t) (nhds (g t)) := hg.continuousAt
    rwa [h] at ht
  · exact hd.continuousAt.div (Complex.continuous_ofReal.comp hg).continuousAt (Complex.ofReal_ne_zero.mpr h)

set_option maxHeartbeats 800000 in
lemma flat : pullback.Flat := by
  classical
  letI : Algebra C(Y, ℂ) C(X, ℂ) := pullback.toAlgebra
  change Module.Flat C(Y, ℂ) C(X, ℂ)
  apply Module.Flat.of_forall_isTrivialRelation
  intro l f x h
  have sm (a : C(Y, ℂ)) (b : C(X, ℂ)) (z : X) : (a • b) z = a (orbit z) * b z := rfl
  have he (z : X) : ∑ i, f i (orbit z) * x i z = 0 := by
    have hh := congrArg (fun b : C(X, ℂ) => b z) h
    simpa only [sum_eval, sm, ContinuousMap.zero_apply] using hh
  let a (i : Fin l) : C(Y, ℂ) := restriction (x i)
  let d (i : Fin l) (t : Y) : ℂ := x i (neg t) - x i (pos t)
  have cd (i : Fin l) : Continuous (d i) := ((x i).continuous.comp cneg).sub ((x i).continuous.comp cpos)
  let g (t : Y) : ℝ := Real.sqrt (∑ i, ‖d i t‖)
  have gn (t : Y) : 0 ≤ g t := Real.sqrt_nonneg _
  have gs (t : Y) : g t ^ 2 = ∑ i, ‖d i t‖ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => norm_nonneg _)
  have gb (i : Fin l) (t : Y) : ‖d i t‖ ≤ g t ^ 2 := by
    rw [gs]
    exact Finset.single_le_sum (fun j _ => norm_nonneg (d j t)) (Finset.mem_univ i)
  have cg : Continuous g := Real.continuous_sqrt.comp (continuous_finset_sum _ fun i _ => (cd i).norm)
  have g0 : g 0 = 0 := by
    have hz : neg (0 : Y) = pos 0 := Subtype.ext (by norm_num [neg, reflect, pos])
    simp [g, d, hz]
  let b (i : Fin l) : C(Y, ℂ) := ⟨fun t => d i t / (g t : ℂ), quotient_cont (cd i) cg gn (gb i)⟩
  let v : C(X, ℂ) := ⟨fun z => (g (negpart z) : ℂ), Complex.continuous_ofReal.comp (cg.comp cpart)⟩
  have hb (i : Fin l) (t : Y) : b i t * (g t : ℂ) = d i t := by
    change d i t / (g t : ℂ) * (g t : ℂ) = d i t
    by_cases hz : g t = 0
    · have hd0 : d i t = 0 := norm_eq_zero.mp (le_antisymm (by simpa [hz] using gb i t) (norm_nonneg _))
      simp [hd0]
    · exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hz)
  have ha (t : Y) : ∑ i, f i t * x i (pos t) = 0 := by
    simpa only [op] using he (pos t)
  have hneg (t : Y) : ∑ i, f i t * x i (neg t) = 0 := by simpa only [on] using he (neg t)
  refine ⟨2, fun i => ![a i, b i], ![1, v], ?_, ?_⟩
  · intro i
    ext z
    rw [Fin.sum_univ_two]
    simp only [ContinuousMap.add_apply, sm, Matrix.cons_val_zero, Matrix.cons_val_one, ContinuousMap.one_apply, mul_one]
    change x i z = x i (pos (orbit z)) + b i (orbit z) * (g (negpart z) : ℂ)
    by_cases hz : 0 ≤ z.val
    · have hp : negpart z = 0 := Subtype.ext (by change max (-z.val) 0 = 0; exact max_eq_right (by linarith))
      rw [pos_orbit z hz, hp, g0]
      simp
    · have hn := le_of_not_ge hz
      have hp : negpart z = orbit z := Subtype.ext (by change max (-z.val) 0 = |z.val|; rw [abs_of_nonpos hn, max_eq_left (by linarith)])
      rw [hp, hb]
      change x i z = x i (pos (orbit z)) + (x i (neg (orbit z)) - x i (pos (orbit z)))
      rw [neg_orbit z hn]
      ring
  · intro j
    fin_cases j
    · ext t
      simp only [sum_eval, ContinuousMap.mul_apply, ContinuousMap.zero_apply]
      change ∑ i, f i t * x i (pos t) = 0
      exact ha t
    · ext t
      simp only [sum_eval, ContinuousMap.mul_apply, Matrix.cons_val_one, ContinuousMap.zero_apply]
      change ∑ i, f i t * (d i t / (g t : ℂ)) = 0
      simp_rw [← mul_div_assoc]
      rw [← Finset.sum_div]
      have hs : ∑ i, f i t * d i t = 0 := by
        simp only [d, mul_sub, Finset.sum_sub_distrib]
        rw [hneg t, ha t, sub_zero]
      simp [hs]

end OMA.P_mo_105598

open OMA.P_mo_105598

theorem OMA.solution : type_of% @OMA.S_mo_105598.main := by
  refine ⟨fun x => Subtype.ext (neg_neg x.val), ⟨⟨0, by norm_num⟩, Subtype.ext (by norm_num [reflect])⟩, ?_, ?_, ?_⟩
  · refine ⟨⟨1, by norm_num⟩, fun h => ?_⟩
    have hh := congrArg Subtype.val h
    norm_num [reflect] at hh
  · intro f
    constructor
    · intro h
      refine ⟨restriction f, ?_⟩
      ext x
      rw [pb]
      change f (pos (orbit x)) = f x
      by_cases hx : 0 ≤ x.val
      · rw [pos_orbit x hx]
      · rw [← h (pos (orbit x))]
        exact congrArg f (neg_orbit x (le_of_not_ge hx))
    · rintro ⟨g, rfl⟩ x
      simp only [pb]
      congr 1
      exact Subtype.ext (abs_neg x.val)
  · rw [RingHom.FaithfullyFlat.iff_flat_and_comap_surjective]
    refine ⟨flat, fun p => ⟨p.comap restriction, ?_⟩⟩
    rw [← PrimeSpectrum.comap_comp_apply, split, PrimeSpectrum.comap_id]

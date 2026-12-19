import OMAStatements.S_mo_477839

namespace OMA.X_mo_477839

open Polynomial
open scoped Polynomial Pointwise TensorProduct

abbrev B := (ℚ[X])[X]

noncomputable instance : CommRing B := (inferInstance : CommRing (ℚ[X])[X])

noncomputable def value : B →+* ℚ := Polynomial.constantCoeff.comp Polynomial.constantCoeff

noncomputable def deriv (f : B) : ℚ := (f.coeff 0).coeff 1

lemma value_apply (f : B) : value f = (f.coeff 0).coeff 0 := rfl

@[simp] lemma deriv_zero : deriv 0 = 0 := by simp [deriv]

@[simp] lemma deriv_one : deriv 1 = 0 := by simp [deriv, Polynomial.coeff_one]

@[simp] lemma deriv_add (f g : B) : deriv (f + g) = deriv f + deriv g := by simp [deriv]

@[simp] lemma deriv_sub (f g : B) : deriv (f - g) = deriv f - deriv g := by simp [deriv]

lemma deriv_mul (f g : B) : deriv (f * g) = value f * deriv g + deriv f * value g := by
  unfold deriv
  rw [show (f * g).coeff 0 = f.coeff 0 * g.coeff 0 from (Polynomial.constantCoeff.map_mul f g)]
  rw [Polynomial.coeff_mul]
  rw [show Finset.HasAntidiagonal.antidiagonal (1 : ℕ) = {(0, 1), (1, 0)} by decide]
  simp [Finset.sum_insert, value_apply]

@[simp] lemma value_C_C (q : ℚ) : value (Polynomial.C (Polynomial.C q)) = q := by
  simp [value_apply]

@[simp] lemma deriv_C_C (q : ℚ) : deriv (Polynomial.C (Polynomial.C q)) = 0 := by
  simp [deriv]

@[simp] lemma value_algebraMap (q : ℚ) : value (algebraMap ℚ B q) = q := by
  simp [value_apply, IsScalarTower.algebraMap_apply ℚ ℚ[X] B]

@[simp] lemma deriv_algebraMap (q : ℚ) : deriv (algebraMap ℚ B q) = 0 := by
  simp [deriv, IsScalarTower.algebraMap_apply ℚ ℚ[X] B]

noncomputable def A : Subalgebra ℚ B where
  carrier := {f | deriv f = 0}
  add_mem' := by
    intro f g hf hg
    change deriv f = 0 at hf
    change deriv g = 0 at hg
    change deriv (f + g) = 0
    simp [hf, hg]
  mul_mem' := by
    intro f g hf hg
    change deriv f = 0 at hf
    change deriv g = 0 at hg
    change deriv (f * g) = 0
    simp [deriv_mul, hf, hg]
  algebraMap_mem' := deriv_algebraMap

lemma mem_A (f : B) : f ∈ A ↔ deriv f = 0 := Iff.rfl

@[simp] lemma deriv_coe (f : A) : deriv (f : B) = 0 := f.property

noncomputable def x : A := ⟨Polynomial.X, by change deriv Polynomial.X = 0; simp [deriv]⟩

noncomputable def y : B := Polynomial.C Polynomial.X

@[simp] lemma value_x : value (x : B) = 0 := by simp [x, value_apply]

@[simp] lemma value_y : value y = 0 := by simp [y, value_apply]

@[simp] lemma deriv_y : deriv y = 1 := by simp [deriv, y]

lemma y_not_mem : y ∉ A := by simp [mem_A]

noncomputable def yy : A := ⟨y ^ 2, by change deriv (y ^ 2) = 0; simp [pow_two, deriv_mul]⟩

noncomputable def ev : A →+* ℚ := value.comp A.val.toRingHom

@[simp] lemma ev_apply (f : A) : ev f = value (f : B) := rfl

noncomputable def closedPoint : Ideal A := RingHom.ker ev

lemma mem_closedPoint (f : A) : f ∈ closedPoint ↔ value (f : B) = 0 := Iff.rfl

instance : closedPoint.IsMaximal := RingHom.ker_isMaximal_of_surjective ev <| by
  intro q
  exact ⟨algebraMap ℚ A q, value_algebraMap q⟩

lemma conductor (f : A) (hf : f ∈ closedPoint) (b : B) : (f : B) * b ∈ A := by
  simp [(mem_closedPoint f).mp hf, mem_A, deriv_mul]

lemma module_finite : Module.Finite A B := by
  classical
  constructor
  refine ⟨{1, y}, eq_top_iff.mpr ?_⟩
  intro p _
  let q : A := algebraMap ℚ A (deriv p)
  have hq : (q : B) = algebraMap ℚ B (deriv p) := rfl
  have hp : p - (q : B) * y ∈ A := by
    rw [mem_A, deriv_sub, deriv_mul, value_y, deriv_y, hq, value_algebraMap]
    ring
  let p₀ : A := ⟨p - (q : B) * y, hp⟩
  have heq : p = p₀ • (1 : B) + q • y := by
    change p = (p - (q : B) * y) * 1 + (q : B) * y
    ring
  rw [heq]
  exact Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
    (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

instance : Algebra.FiniteType ℚ A := by
  have hB : Algebra.FiniteType ℚ B := Algebra.FiniteType.trans
    (inferInstance : Algebra.FiniteType ℚ ℚ[X]) (inferInstance : Algebra.FiniteType ℚ[X] B)
  exact ⟨fg_of_fg_of_fg ℚ A B hB.out (Module.finite_def.mp module_finite) Subtype.val_injective⟩

lemma base_field_fg : (⊤ : IntermediateField ℚ ℚ).FG := by
  rw [show (⊤ : IntermediateField ℚ ℚ) = ⊥ from Subsingleton.elim _ _]
  exact IntermediateField.fg_bot

noncomputable def xEval : A →+* ℚ[X] :=
  Polynomial.constantCoeff.comp A.val.toRingHom

noncomputable def curvePrime : Ideal A := RingHom.ker xEval

instance : curvePrime.IsPrime := RingHom.ker_isPrime xEval

lemma curve_ne_bot : curvePrime ≠ ⊥ := by
  intro h
  have hx : x ∈ curvePrime := by change (Polynomial.X : B).coeff 0 = 0; simp
  have hzero : x = 0 := by simpa [h] using hx
  exact Polynomial.X_ne_zero (congrArg Subtype.val hzero)

lemma yy_closed : yy ∈ closedPoint := by
  rw [mem_closedPoint]
  change value (y ^ 2) = 0
  simp

lemma curve_lt_closed : curvePrime < closedPoint := by
  refine lt_of_le_of_ne (fun f hf => ?_) (fun hh => ?_)
  · have he : (f : B).coeff 0 = 0 := hf
    exact (mem_closedPoint f).mpr (by simp [value_apply, he])
  · have hf : yy ∈ curvePrime := hh.symm ▸ yy_closed
    change (y ^ 2).coeff 0 = 0 at hf
    simp [y, ← map_pow] at hf

lemma dimension_closed : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime closedPoint) := by
  rw [IsLocalization.AtPrime.ringKrullDim_eq_height closedPoint (Localization.AtPrime closedPoint)]
  have h0 := Ideal.height_add_one_le_of_lt_of_isPrime (bot_lt_iff_ne_bot.mpr curve_ne_bot)
  have h1 := Ideal.height_add_one_le_of_lt_of_isPrime curve_lt_closed
  calc
    (2 : WithBot ℕ∞) = (↑((⊥ : Ideal A).height + 1 + 1) : WithBot ℕ∞) := by simp only [Ideal.height_bot, zero_add]; decide
    _ ≤ closedPoint.height := WithBot.coe_le_coe.mpr (le_trans (add_le_add_left h0 1) h1)

noncomputable abbrev mappedDenominators (p : Ideal A) [p.IsPrime] : Submonoid B :=
  p.primeCompl.map A.val.toRingHom

abbrev LargerLocal (p : Ideal A) [p.IsPrime] :=
  Localization (mappedDenominators p)

noncomputable def localCompare (p : Ideal A) [p.IsPrime] :
    Localization.AtPrime p →+* LargerLocal p :=
  IsLocalization.map (LargerLocal p) A.val.toRingHom p.primeCompl.le_comap_map

lemma localCompare_injective (p : Ideal A) [p.IsPrime] : Function.Injective (localCompare p) :=
  IsLocalization.map_injective_of_injective p.primeCompl (Localization.AtPrime p)
    (LargerLocal p) (g := A.val.toRingHom) Subtype.val_injective

lemma localCompare_mk (p : Ideal A) [p.IsPrime] (a : A) (s : p.primeCompl) :
    localCompare p (IsLocalization.mk' (Localization.AtPrime p) a s) =
      IsLocalization.mk' (LargerLocal p) (a : B) (⟨((s : A) : B), ⟨s, s.property, rfl⟩⟩ : mappedDenominators p) :=
  IsLocalization.map_mk' _ _ _

lemma localCompare_surjective (p : Ideal A) [p.IsPrime] (hp : p ≠ closedPoint) :
    Function.Surjective (localCompare p) := by
  have hnot : ¬ closedPoint ≤ p := fun h =>
    hp (Ideal.IsMaximal.eq_of_le (inferInstance : closedPoint.IsMaximal) Ideal.IsPrime.ne_top' h).symm
  change ¬ ∀ a, a ∈ closedPoint → a ∈ p at hnot
  push Not at hnot
  obtain ⟨a, ha, hap⟩ := hnot
  intro t
  obtain ⟨b, s, rfl⟩ := IsLocalization.exists_mk'_eq (mappedDenominators p) t
  obtain ⟨s₀, hs₀, hEq⟩ := s.property
  let d : p.primeCompl := ⟨s₀, hs₀⟩
  let e : p.primeCompl := ⟨a, hap⟩
  refine ⟨IsLocalization.mk' (Localization.AtPrime p)
    ⟨(a : B) * b, conductor a ha b⟩ (d * e), ?_⟩
  rw [localCompare_mk]
  refine IsLocalization.mk'_eq_of_eq ?_
  change (s₀ : B) * (a : B) * b = (s : B) * ((a : B) * b)
  rw [← hEq, mul_assoc]
  rfl

lemma local_regular (p : Ideal A) [p.IsPrime] (hp : p ≠ closedPoint) :
    IsRegularLocalRing (Localization.AtPrime p) := by
  let E := RingEquiv.ofBijective (localCompare p)
    ⟨localCompare_injective p, localCompare_surjective p hp⟩
  let F : LargerLocal p →+* Localization.AtPrime p := E.symm.toRingHom
  let e : B →+* Localization.AtPrime p := F.comp (algebraMap B (LargerLocal p))
  let q := (IsLocalRing.maximalIdeal (Localization.AtPrime p)).comap e
  have : q.IsPrime := Ideal.IsPrime.comap _
  have hsub : mappedDenominators p ≤ q.primeCompl := by
    intro b hb
    change ¬ e b ∈ IsLocalRing.maximalIdeal _
    exact IsLocalRing.notMem_maximalIdeal.mpr
      ((IsLocalization.map_units (LargerLocal p) ⟨b, hb⟩).map F)
  have : IsLocalization.AtPrime (LargerLocal p) q := by
    apply (isLocalization_iff _ _).mpr
    refine ⟨?_, ?_, ?_⟩
    · intro b
      have hb : IsUnit (e b) := IsLocalRing.notMem_maximalIdeal.mp b.property
      simpa [e, F] using hb.map E.toRingHom
    · intro b
      obtain ⟨⟨a,s⟩, hs⟩ := IsLocalization.surj (mappedDenominators p) b
      exact ⟨⟨a, ⟨s, hsub s.property⟩⟩, hs⟩
    · intro a b h
      obtain ⟨t, ht⟩ := IsLocalization.exists_of_eq (M := mappedDenominators p) h
      exact ⟨⟨t, hsub t.property⟩, ht⟩
  let e' := IsLocalization.algEquiv q.primeCompl (Localization.AtPrime q) (LargerLocal p)
  exact IsRegularLocalRing.of_ringEquiv (e'.toRingEquiv.trans E.symm)

lemma mappedDenominators_le (p : Ideal A) [p.IsPrime] :
    mappedDenominators p ≤ nonZeroDivisors B := by
  rintro _ ⟨a, ha, rfl⟩
  rw [mem_nonZeroDivisors_iff_ne_zero]
  intro h
  exact ha (show a ∈ p from (Subtype.ext h : a = 0).symm ▸ p.zero_mem)

instance (p : Ideal A) [p.IsPrime] : IsDomain (LargerLocal p) :=
  IsLocalization.isDomain_of_le_nonZeroDivisors (LargerLocal p) (mappedDenominators_le p)

abbrev Local := Localization.AtPrime closedPoint

noncomputable def localY : LargerLocal closedPoint :=
  algebraMap B (LargerLocal closedPoint) y

lemma localY_not_image (t : Local) : localCompare closedPoint t ≠ localY := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq closedPoint.primeCompl t
  rw [localCompare_mk]
  intro h
  have he : (a : B) = y * (s : A) := by
    apply IsLocalization.injective (LargerLocal closedPoint) (mappedDenominators_le closedPoint)
    simpa [localY, map_mul] using (IsLocalization.mk'_eq_iff_eq_mul.mp h)
  have he' := congrArg deriv he
  have hs : value ((s : A) : B) ≠ 0 := fun hz => s.property ((mem_closedPoint (s : A)).mpr hz)
  exact hs (by simpa [deriv_mul, localY] using he'.symm)

lemma mul_localY_in_image (t : Local) (ht : t ∈ IsLocalRing.maximalIdeal Local) :
    ∃ u : Local, localCompare closedPoint u = localCompare closedPoint t * localY := by
  obtain ⟨a,s,rfl⟩ := IsLocalization.exists_mk'_eq closedPoint.primeCompl t
  have ha : a ∈ closedPoint := (IsLocalization.AtPrime.mk'_mem_maximal_iff _ _ a s).mp ht
  refine ⟨IsLocalization.mk' Local ⟨(a : B) * y, conductor a ha y⟩ s, ?_⟩
  rw [localCompare_mk, localCompare_mk]
  let d : mappedDenominators closedPoint := ⟨((s : A) : B), ⟨s, s.property, rfl⟩⟩
  change IsLocalization.mk' (LargerLocal closedPoint) ((a : B) * y) d =
    IsLocalization.mk' (LargerLocal closedPoint) (a : B) d *
      algebraMap B (LargerLocal closedPoint) y
  calc
    _ = IsLocalization.mk' (LargerLocal closedPoint) (y * (a : B)) d := by rw [mul_comm]
    _ = _ := (IsLocalization.mul_mk'_eq_mk'_of_mul y (a : B) d).symm.trans (mul_comm _ _)

lemma no_regular_pair (a b : Local)
    (ha : a ∈ IsLocalRing.maximalIdeal Local) (hb : b ∈ IsLocalRing.maximalIdeal Local) :
    ¬ RingTheory.Sequence.IsRegular Local [a,b] := by
  intro h
  obtain ⟨hreg, hreg'⟩ := (RingTheory.Sequence.isRegular_cons_iff Local a [b]).mp h
  have han : a ≠ 0 := by
    intro hh
    exact one_ne_zero (hreg (show a • (1 : Local) = a • 0 by simp [hh]))
  obtain ⟨u, hu⟩ := mul_localY_in_image a ha
  obtain ⟨v, hv⟩ := mul_localY_in_image b hb
  have hum : u ∉ a • (⊤ : Submodule Local Local) := by
    intro hmem
    obtain ⟨z, -, hz⟩ := (Submodule.mem_smul_pointwise_iff_exists _ _ _).mp hmem
    change a * z = u at hz
    have hcancel : localCompare closedPoint a ≠ 0 := fun hh =>
      han (localCompare_injective closedPoint (hh.trans (map_zero _).symm))
    apply localY_not_image z
    apply mul_left_cancel₀ hcancel
    rw [← map_mul, hz, hu]
  have hbum : b • u ∈ a • (⊤ : Submodule Local Local) := by
    apply (Submodule.mem_smul_pointwise_iff_exists _ _ _).mpr
    refine ⟨v, Submodule.mem_top, ?_⟩
    change a * v = b * u
    apply localCompare_injective closedPoint
    rw [map_mul, map_mul, hv, hu]
    ring
  have hregb := ((RingTheory.Sequence.isRegular_cons_iff _ b []).mp hreg').1
  exact hum ((isSMulRegular_quotient_iff_mem_of_smul_mem _ _).mp hregb u hbum)

noncomputable def Line (t : ℚ) : Submodule A B where
  carrier := {f | deriv f = t * value f}
  zero_mem' := by change deriv 0 = t * value 0; simp
  add_mem' := by
    intro a b ha hb
    change deriv a = t * value a at ha
    change deriv b = t * value b at hb
    change deriv (a + b) = t * value (a + b)
    rw [deriv_add, ha, hb, map_add, mul_add]
  smul_mem' := by
    intro r f hf
    change deriv f = t * value f at hf
    change deriv ((r : B) * f) = t * value ((r : B) * f)
    rw [deriv_mul, deriv_coe, zero_mul, add_zero, hf, map_mul]
    ring

lemma line_coeff {t : ℚ} (f : Line t) : deriv (f : B) = t * value (f : B) := f.property

lemma line_zero_eq : ∀ f : B, f ∈ Line 0 ↔ f ∈ A := by
  intro f
  change (deriv f = (0 : ℚ) * value f) ↔ deriv f = 0
  rw [zero_mul]

noncomputable def lineZero : Line 0 ≃ₗ[A] A where
  toFun f := ⟨f, (line_zero_eq _).mp f.property⟩
  invFun f := ⟨f, (line_zero_eq _).mpr f.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

lemma line_mul {s t : ℚ} (f : Line s) (g : Line t) :
    (f : B) * (g : B) ∈ Line (s + t) := by
  change deriv ((f : B) * (g : B)) = (s + t) * value ((f : B) * (g : B))
  rw [deriv_mul, line_coeff f, line_coeff g, map_mul]
  ring

noncomputable def lineProduct (s t : ℚ) : Line s →ₗ[A] Line t →ₗ[A] Line (s + t) where
  toFun f :=
    { toFun := fun g => ⟨(f : B) * (g : B), line_mul f g⟩
      map_add' := by intro g h; apply Subtype.ext; exact mul_add _ _ _
      map_smul' := by intro a g; apply Subtype.ext; change _ * ((a : B) * _) = (a : B) * (_ * _); ring }
  map_add' := by
    intro f g
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    exact add_mul (f : B) (g : B) (h : B)
  map_smul' := by
    intro a f
    apply LinearMap.ext
    intro h
    apply Subtype.ext
    change ((a : B) * (f : B)) * (h : B) = (a : B) * ((f : B) * (h : B))
    ring

noncomputable def unitLike (t : ℚ) : Line t :=
  ⟨1 + algebraMap ℚ B t * y, by
    change deriv (1 + algebraMap ℚ B t * y) = t * value (1 + algebraMap ℚ B t * y)
    simp [deriv_mul]⟩

lemma line_dualBasis (s : ℚ) :
    ∃ (f₁ f₂ : Line s) (g₁ g₂ : Line (-s)),
      (f₁ : B) * (g₁ : B) + (f₂ : B) * (g₂ : B) = 1 := by
  have hy₂ : value (y ^ 2) = 0 := by simp
  have hy₃ : value (y ^ 3) = 0 := by simp
  have hd₂ : deriv (y ^ 2) = 0 := by simp [pow_two, deriv_mul]
  have hd₃ : deriv (y ^ 3) = 0 := by simp [pow_succ, deriv_mul]
  let c := algebraMap ℚ B s
  let f₁ := unitLike s
  let f₂ : Line s := ⟨c ^ 4 * y ^ 2, by
    change deriv (c ^ 4 * y ^ 2) = s * value (c ^ 4 * y ^ 2)
    simp [deriv_mul, hd₂, hy₂]⟩
  let g₁ : Line (-s) := ⟨(1 - c * y) + (c ^ 2 * y ^ 2 - c ^ 3 * y ^ 3), by
    change deriv ((1 - c * y) + (c ^ 2 * y ^ 2 - c ^ 3 * y ^ 3)) =
      (-s) * value ((1 - c * y) + (c ^ 2 * y ^ 2 - c ^ 3 * y ^ 3))
    simp [deriv_mul, c, hd₂, hd₃, hy₂, hy₃]⟩
  let g₂ : Line (-s) := ⟨y ^ 2, by change deriv (y ^ 2) = (-s) * value (y ^ 2); simp [hd₂, hy₂]⟩
  refine ⟨f₁, f₂, g₁, g₂, ?_⟩
  change (1 + c * y) * ((1 - c * y) + (c ^ 2 * y ^ 2 - c ^ 3 * y ^ 3)) +
      c ^ 4 * y ^ 2 * y ^ 2 = 1
  ring

noncomputable def scalarPair {s : ℚ} (g : Line (-s)) (f : Line s) : A :=
  ⟨(g : B) * (f : B), by rw [mem_A, deriv_mul, line_coeff f, line_coeff g]; ring⟩

noncomputable def lineAction {s t : ℚ} (g : Line (-s)) : Line (s+t) →ₗ[A] Line t where
  toFun f := ⟨(g : B) * (f : B), by
    simpa only [neg_add_cancel_left] using line_mul g f⟩
  map_add' _ _ := Subtype.ext (mul_add _ _ _)
  map_smul' a f := Subtype.ext (by
    change (g : B) * ((a : B) * (f : B)) = (a : B) * ((g : B) * (f : B))
    ring)

lemma lineAction_coe {s t : ℚ} (g : Line (-s)) (f : Line (s+t)) :
    (lineAction g f : B) = (g : B) * (f : B) := rfl

lemma lineHom_is_mul {s t : ℚ} (F : Line s →ₗ[A] Line t) :
    ∃ c : B, ∀ f : Line s, (F f : B) = c * (f : B) := by
  obtain ⟨f₁, f₂, g₁, g₂, hdual⟩ := line_dualBasis s
  refine ⟨(g₁ : B) * (F f₁ : B) + (g₂ : B) * (F f₂ : B), fun f => ?_⟩
  have hrepr : scalarPair g₁ f • f₁ + scalarPair g₂ f • f₂ = f := by
    apply Subtype.ext
    change ((g₁ : B) * (f : B)) * (f₁ : B) + ((g₂ : B) * (f : B)) * (f₂ : B) = f
    linear_combination (f : B) * hdual
  rw [← hrepr, map_add, map_smul, map_smul]
  change ((g₁ : B) * (f : B)) * (F f₁ : B) + ((g₂ : B) * (f : B)) * (F f₂ : B) =
    ((g₁ : B) * (F f₁ : B) + (g₂ : B) * (F f₂ : B)) *
      (((g₁ : B) * (f : B)) * (f₁ : B) + ((g₂ : B) * (f : B)) * (f₂ : B))
  linear_combination -((g₁ : B) * (F f₁ : B) + (g₂ : B) * (F f₂ : B)) * (f : B) * hdual

lemma value_unitLike (s : ℚ) : value (unitLike s : B) = 1 := by
  change value (1 + algebraMap ℚ B s * y) = 1
  simp

lemma line_iso_injective {s t : ℚ} (E : Line s ≃ₗ[A] Line t) : s = t := by
  obtain ⟨c, hc⟩ := lineHom_is_mul E.toLinearMap
  obtain ⟨d, hd⟩ := lineHom_is_mul E.symm.toLinearMap
  have h := hd (E (unitLike s))
  change (E.symm (E (unitLike s)) : B) = d * (E (unitLike s) : B) at h
  rw [E.symm_apply_apply, show (E (unitLike s) : B) = c * (unitLike s : B) from hc _,
    ← mul_assoc] at h
  have hne : (unitLike s : B) ≠ 0 := fun hz => by
    have hz' := congrArg value hz
    simp [value_unitLike] at hz'
  have hdc : d * c = 1 := mul_right_cancel₀ hne (h.symm.trans (one_mul _).symm)
  have hunit : IsUnit c := isUnit_iff_exists_inv.mpr ⟨d, by rw [mul_comm, hdc]⟩
  obtain ⟨p, hp, rfl⟩ := Polynomial.isUnit_iff.mp hunit
  obtain ⟨q, hq, rfl⟩ := Polynomial.isUnit_iff.mp hp
  have hh := line_coeff (E (unitLike s))
  rw [show (E (unitLike s) : B) = Polynomial.C (Polynomial.C q) * (unitLike s : B) from hc _] at hh
  have hder : deriv (Polynomial.C (Polynomial.C q)) = 0 := by simp [deriv]
  have hval : value (Polynomial.C (Polynomial.C q)) = q := by simp [value_apply]
  rw [deriv_mul, hder, zero_mul, add_zero, hval, line_coeff, value_unitLike, mul_one, map_mul,
    hval, value_unitLike, mul_one] at hh
  exact mul_left_cancel₀ hq.ne_zero (hh.trans (mul_comm _ _))

noncomputable def lineTensor (s t : ℚ) : Line s ⊗[A] Line t ≃ₗ[A] Line (s + t) := by
  classical
  let h := line_dualBasis s
  let f₁ := h.choose
  let f₂ := h.choose_spec.choose
  let g₁ := h.choose_spec.choose_spec.choose
  let g₂ := h.choose_spec.choose_spec.choose_spec.choose
  have hunit : (f₁ : B) * (g₁ : B) + (f₂ : B) * (g₂ : B) = 1 :=
    h.choose_spec.choose_spec.choose_spec.choose_spec
  let F := TensorProduct.lift (lineProduct s t)
  let G : Line (s+t) →ₗ[A] Line s ⊗[A] Line t :=
    ((TensorProduct.mk A (Line s) (Line t) f₁).comp (lineAction g₁)) +
    ((TensorProduct.mk A (Line s) (Line t) f₂).comp (lineAction g₂))
  have applyF (f : Line s) (g : Line t) : (F (f ⊗ₜ[A] g) : B) = (f : B) * (g : B) := by
    rw [show F (f ⊗ₜ[A] g) = lineProduct s t f g from TensorProduct.lift.tmul _ _]
    rfl
  refine LinearEquiv.ofLinearMap F G ?_ ?_
  · apply LinearMap.ext
    intro z
    change F (G z) = z
    apply Subtype.ext
    dsimp only [G, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [map_add]
    change (F (f₁ ⊗ₜ[A] lineAction g₁ z) : B) +
      (F (f₂ ⊗ₜ[A] lineAction g₂ z) : B) = z
    rw [applyF, applyF, lineAction_coe, lineAction_coe]
    linear_combination (z : B) * hunit
  · apply TensorProduct.ext'
    intro f g
    change G (F (f ⊗ₜ[A] g)) = f ⊗ₜ[A] g
    have heq (v : Line (-s)) : lineAction v (F (f ⊗ₜ[A] g)) = scalarPair v f • g := by
      apply Subtype.ext
      rw [lineAction_coe, applyF]
      change (v : B) * ((f : B) * (g : B)) = ((v : B) * (f : B)) * (g : B)
      exact (mul_assoc _ _ _).symm
    dsimp only [G, LinearMap.add_apply, LinearMap.comp_apply, TensorProduct.mk_apply]
    rw [heq, heq, ← TensorProduct.smul_tmul, ← TensorProduct.smul_tmul, ← TensorProduct.add_tmul]
    congr 1
    apply Subtype.ext
    change ((g₁ : B) * (f : B)) * (f₁ : B) + ((g₂ : B) * (f : B)) * (f₂ : B) = f
    linear_combination (f : B) * hunit

open AlgebraicGeometry CategoryTheory

noncomputable def pinchScheme : Scheme := Spec (CommRingCat.of A)

noncomputable def pinchToBase : pinchScheme ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ A))

lemma pinch_qc : QuasiCompact pinchToBase := by
  have : IsAffine pinchScheme := inferInstanceAs (IsAffine (Spec (CommRingCat.of A)))
  have : IsAffineHom pinchToBase := isAffineHom_of_isAffine _
  infer_instance

lemma pinch_finite_type : LocallyOfFiniteType pinchToBase := by
  apply (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mpr
  exact RingHom.finiteType_algebraMap.mpr inferInstance

noncomputable def pinchStalk (x : pinchScheme) :
    Localization.AtPrime (show PrimeSpectrum A from x).asIdeal ≃+* pinchScheme.presheaf.stalk x := by
  let q : PrimeSpectrum (↥A) := x
  letI : Algebra (↥A) ↑((structurePresheafInCommRingCat (↥A)).stalk q) :=
    (StructureSheaf.toStalk (↥A) q).hom.toAlgebra
  exact (StructureSheaf.stalkIso (↥A) q).toRingEquiv

lemma pinch_R1 (x : pinchScheme) (hx : ringKrullDim (pinchScheme.presheaf.stalk x) ≤ 1) :
    IsRegularLocalRing (pinchScheme.presheaf.stalk x) := by
  let p := (show PrimeSpectrum A from x).asIdeal
  have : p.IsPrime := (show PrimeSpectrum A from x).isPrime
  have eq := ringKrullDim_eq_of_ringEquiv (pinchStalk x)
  have hne : p ≠ closedPoint := by
    intro h
    have hd : (2 : WithBot ℕ∞) ≤ ringKrullDim (Localization.AtPrime p) := by
      rw [IsLocalization.AtPrime.ringKrullDim_eq_height p (Localization.AtPrime p), h]
      simpa only [IsLocalization.AtPrime.ringKrullDim_eq_height closedPoint
        (Localization.AtPrime closedPoint)] using dimension_closed
    exact (by decide : ¬ (2 : WithBot ℕ∞) ≤ 1) (hd.trans (eq.trans_le hx))
  let E : Localization.AtPrime p ≃+* pinchScheme.presheaf.stalk x := pinchStalk x
  have : IsRegularLocalRing (Localization.AtPrime p) := local_regular p hne
  exact IsRegularLocalRing.of_ringEquiv (R := Localization.AtPrime p) E

noncomputable def pinchPoint : pinchScheme := (⟨closedPoint, inferInstance⟩ : PrimeSpectrum A)

lemma pinch_point_dim : (2 : WithBot ℕ∞) ≤ ringKrullDim (pinchScheme.presheaf.stalk pinchPoint) :=
  dimension_closed.trans_eq (ringKrullDim_eq_of_ringEquiv (pinchStalk pinchPoint))

lemma no_regular_pair_stalk (a b : pinchScheme.presheaf.stalk pinchPoint)
    (ha : a ∈ IsLocalRing.maximalIdeal _) (hb : b ∈ IsLocalRing.maximalIdeal _) :
    ¬ RingTheory.Sequence.IsRegular (pinchScheme.presheaf.stalk pinchPoint) [a, b] := by
  let e : Local ≃+* pinchScheme.presheaf.stalk pinchPoint := pinchStalk pinchPoint
  intro hr
  have hm (c z : pinchScheme.presheaf.stalk pinchPoint) :
      e.symm.toAddEquiv (c • z) = e.symm c • e.symm.toAddEquiv z := e.symm.map_mul c z
  have hrel : List.Forall₂ (fun (c : pinchScheme.presheaf.stalk pinchPoint) (d : Local) =>
      ∀ z : pinchScheme.presheaf.stalk pinchPoint, e.symm.toAddEquiv (c • z) =
        d • e.symm.toAddEquiv z) [a, b] [e.symm a, e.symm b] :=
    .cons (hm a) (.cons (hm b) .nil)
  have hiff : RingTheory.Sequence.IsRegular (pinchScheme.presheaf.stalk pinchPoint) [a,b] ↔
      RingTheory.Sequence.IsRegular Local [e.symm a,e.symm b] :=
    AddEquiv.isRegular_congr (R := ↑(pinchScheme.presheaf.stalk pinchPoint)) (S := Local)
      (M := ↑(pinchScheme.presheaf.stalk pinchPoint)) (M₂ := Local) (e := e.symm.toAddEquiv) hrel
  have hreg := hiff.mp hr
  refine no_regular_pair (e.symm a) (e.symm b) ?_ ?_ hreg
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at ha ⊢
    intro h
    have hh := h.map e.toRingHom
    change IsUnit (e (e.symm a)) at hh
    exact ha (e.apply_symm_apply a ▸ hh)
  · rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff] at hb ⊢
    intro h
    have hh := h.map e.toRingHom
    change IsUnit (e (e.symm b)) at hh
    exact hb (e.apply_symm_apply b ▸ hh)

lemma pinch_no_S2_at_point :
    ¬ ∃ s : List (pinchScheme.presheaf.stalk pinchPoint), s.length = 2 ∧
      (∀ a ∈ s, a ∈ IsLocalRing.maximalIdeal _) ∧
      RingTheory.Sequence.IsRegular (pinchScheme.presheaf.stalk pinchPoint) s := by
  rintro ⟨s, hs, hmem, hreg⟩
  obtain ⟨a, b, rfl⟩ := List.length_eq_two.mp hs
  exact no_regular_pair_stalk a b (hmem _ (by simp)) (hmem _ (by simp)) hreg

end OMA.X_mo_477839

namespace OMA.X_mo_477839

open CategoryTheory Limits TopologicalSpace TopCat Opposite
open scoped TensorProduct MonoidalCategory

variable {X : TopCat.{0}} {R : X.Presheaf CommRingCat.{0}}
  (M N : PresheafOfModules (R ⋙ forget₂ _ RingCat)) (x : X)

noncomputable abbrev asPresheaf (P : PresheafOfModules (R ⋙ forget₂ _ RingCat)) : X.Presheaf AddCommGrpCat :=
  P.presheaf

abbrev st (x : X) (P : PresheafOfModules (R ⋙ forget₂ _ RingCat)) :=
  ((asPresheaf P).stalk x : Type)

noncomputable def tGerm (U : Opens X) (hx : x ∈ U) (a : M.obj (op U)) (b : N.obj (op U)) :
    st x (M ⊗ N) :=
  TopCat.Presheaf.germ (asPresheaf (M ⊗ N)) U x hx (a ⊗ₜ[R.obj (op U)] b)

lemma tGerm_res {U V : Opens X} (i : V ⟶ U) (hx : x ∈ V) (hxU : x ∈ U)
    (a : M.obj (op U)) (b : N.obj (op U)) :
    tGerm M N x V hx (M.map i.op a) (N.map i.op b) = tGerm M N x U hxU a b := by
  change TopCat.Presheaf.germ (asPresheaf (M ⊗ N)) V x hx _ = _
  erw [← PresheafOfModules.Monoidal.tensorObj_map_tmul]
  exact TopCat.Presheaf.germ_res_apply (asPresheaf (M ⊗ N)) i x hx (a ⊗ₜ[R.obj (op U)] b)

lemma tGerm_same {U V : Opens X} (hxU : x ∈ U) (hxV : x ∈ V)
    (a : M.obj (op U)) (b : N.obj (op U)) (c : M.obj (op V)) (d : N.obj (op V))
    (ha : (asPresheaf M).germ U x hxU a = (asPresheaf M).germ V x hxV c)
    (hb : (asPresheaf N).germ U x hxU b = (asPresheaf N).germ V x hxV d) :
    tGerm M N x U hxU a b = tGerm M N x V hxV c d := by
  obtain ⟨W, hxW, i, j, hij⟩ := (asPresheaf M).germ_eq x hxU hxV a c ha
  obtain ⟨W', hxW', i', j', hij'⟩ := (asPresheaf N).germ_eq x hxU hxV b d hb
  let k : W ⊓ W' ⟶ W := homOfLE inf_le_left
  let k' : W ⊓ W' ⟶ W' := homOfLE inf_le_right
  have hx : x ∈ W ⊓ W' := ⟨hxW, hxW'⟩
  rw [← tGerm_res M N x (k ≫ i) hx hxU, ← tGerm_res M N x (k ≫ j) hx hxV]
  have hM : M.map (k ≫ i).op a = M.map (k ≫ j).op c := by
    change (asPresheaf M).map (k ≫ i).op a = (asPresheaf M).map (k ≫ j).op c
    rw [show (k ≫ i).op = i.op ≫ k.op from rfl, show (k ≫ j).op = j.op ≫ k.op from rfl,
      Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => (asPresheaf M).map k.op t) hij
  have hN : N.map (k ≫ i).op b = N.map (k ≫ j).op d := by
    rw [show k ≫ i = k' ≫ i' from Subsingleton.elim _ _,
      show k ≫ j = k' ≫ j' from Subsingleton.elim _ _]
    change (asPresheaf N).map (k' ≫ i').op b = (asPresheaf N).map (k' ≫ j').op d
    rw [show (k' ≫ i').op = i'.op ≫ k'.op from rfl, show (k' ≫ j').op = j'.op ≫ k'.op from rfl,
      Functor.map_comp, Functor.map_comp]
    exact congrArg (fun t => (asPresheaf N).map k'.op t) hij'
  rw [hM, hN]

lemma two_germs (a : st x M) (b : st x N) :
    ∃ (U : Opens X) (hx : x ∈ U) (a₀ : M.obj (op U)) (b₀ : N.obj (op U)),
      (asPresheaf M).germ U x hx a₀ = a ∧ (asPresheaf N).germ U x hx b₀ = b := by
  obtain ⟨U, hxU, a₀, rfl⟩ := (asPresheaf M).exists_germ_eq a
  obtain ⟨V, hV, hxV, b₀, rfl⟩ := (asPresheaf N).exists_le_germ_eq b hxU
  exact ⟨V, hxV, M.map (homOfLE hV).op a₀, b₀, (asPresheaf M).germ_res_apply .., rfl⟩

noncomputable def tProduct (a : st x M) (b : st x N) : st x (M ⊗ N) :=
  let h := two_germs M N x a b
  tGerm M N x h.choose h.choose_spec.choose
    h.choose_spec.choose_spec.choose h.choose_spec.choose_spec.choose_spec.choose

lemma tProduct_germ (U : Opens X) (hx : x ∈ U) (a : M.obj (op U)) (b : N.obj (op U)) :
    tProduct M N x ((asPresheaf M).germ U x hx a) ((asPresheaf N).germ U x hx b) =
      tGerm M N x U hx a b := by
  unfold tProduct
  let h := two_germs M N x ((asPresheaf M).germ U x hx a) ((asPresheaf N).germ U x hx b)
  exact tGerm_same M N x _ _ _ _ a b
    h.choose_spec.choose_spec.choose_spec.choose_spec.1
    h.choose_spec.choose_spec.choose_spec.choose_spec.2

lemma tProduct_add_left (a a' : st x M) (b : st x N) :
    tProduct M N x (a + a') b = tProduct M N x a b + tProduct M N x a' b := by
  obtain ⟨U, hxU, a₀, b₀, rfl, rfl⟩ := two_germs M N x a b
  obtain ⟨V, hV, hxV, a₁, rfl⟩ := (asPresheaf M).exists_le_germ_eq a' hxU
  erw [← (asPresheaf M).germ_res_apply (homOfLE hV) x hxV a₀,
    ← (asPresheaf N).germ_res_apply (homOfLE hV) x hxV b₀, ← map_add,
    tProduct_germ, tProduct_germ, tProduct_germ]
  unfold tGerm
  erw [TensorProduct.add_tmul, map_add]

lemma tProduct_add_right (a : st x M) (b b' : st x N) :
    tProduct M N x a (b + b') = tProduct M N x a b + tProduct M N x a b' := by
  obtain ⟨U, hxU, a₀, b₀, rfl, rfl⟩ := two_germs M N x a b
  obtain ⟨V, hV, hxV, b₁, rfl⟩ := (asPresheaf N).exists_le_germ_eq b' hxU
  erw [← (asPresheaf M).germ_res_apply (homOfLE hV) x hxV a₀,
    ← (asPresheaf N).germ_res_apply (homOfLE hV) x hxV b₀, ← map_add,
    tProduct_germ, tProduct_germ, tProduct_germ]
  unfold tGerm
  erw [TensorProduct.tmul_add, map_add]

lemma tProduct_smul_left (r : R.stalk x) (a : st x M) (b : st x N) :
    tProduct M N x (r • a) b = r • tProduct M N x a b := by
  obtain ⟨U, hxU, a₀, b₀, rfl, rfl⟩ := two_germs M N x a b
  obtain ⟨V, hV, hxV, r₀, rfl⟩ := R.exists_le_germ_eq r hxU
  erw [← (asPresheaf M).germ_res_apply (homOfLE hV) x hxV a₀,
    ← (asPresheaf N).germ_res_apply (homOfLE hV) x hxV b₀, ← M.germ_smul,
    tProduct_germ, tProduct_germ]
  unfold tGerm
  let a : M.obj (op V) := M.map (homOfLE hV).op a₀
  let b : N.obj (op V) := N.map (homOfLE hV).op b₀
  change (asPresheaf (M ⊗ N)).germ V x hxV ((r₀ • a) ⊗ₜ[R.obj (op V)] b) = _
  exact (congrArg ((asPresheaf (M ⊗ N)).germ V x hxV)
    (TensorProduct.smul_tmul' (R := ↑(R.obj (op V))) (R' := ↑(R.obj (op V))) r₀ a b).symm).trans ((M ⊗ N).germ_smul x V hxV r₀ (a ⊗ₜ[R.obj (op V)] b))

lemma tProduct_smul_right (r : R.stalk x) (a : st x M) (b : st x N) :
    tProduct M N x a (r • b) = r • tProduct M N x a b := by
  obtain ⟨U, hxU, a₀, b₀, rfl, rfl⟩ := two_germs M N x a b
  obtain ⟨V, hV, hxV, r₀, rfl⟩ := R.exists_le_germ_eq r hxU
  erw [← (asPresheaf M).germ_res_apply (homOfLE hV) x hxV a₀,
    ← (asPresheaf N).germ_res_apply (homOfLE hV) x hxV b₀, ← N.germ_smul,
    tProduct_germ, tProduct_germ]
  unfold tGerm
  erw [TensorProduct.tmul_smul, (M ⊗ N).germ_smul]

noncomputable def stalkTensorMap : st x M ⊗[R.stalk x] st x N →ₗ[R.stalk x] st x (M ⊗ N) :=
  TensorProduct.lift {
    toFun := fun a => {
      toFun := tProduct M N x a
      map_add' := tProduct_add_right M N x a
      map_smul' := by intro r b; exact tProduct_smul_right M N x r a b }
    map_add' := by intro a a'; apply LinearMap.ext; intro b; exact tProduct_add_left M N x a a' b
    map_smul' := by intro r a; apply LinearMap.ext; intro b; exact tProduct_smul_left M N x r a b }

noncomputable def tSectionData (U : Opens X) (hx : x ∈ U) :
    { f : (asPresheaf (M ⊗ N)).obj (op U) ⟶ AddCommGrpCat.of (st x M ⊗[R.stalk x] st x N) //
      ∀ (a : M.obj (op U)) (b : N.obj (op U)), f (a ⊗ₜ[R.obj (op U)] b) =
        (asPresheaf M).germ U x hx a ⊗ₜ[R.stalk x] (asPresheaf N).germ U x hx b } := by
  let T := st x M ⊗[R.stalk x] st x N
  let ρ := (R.germ U x hx).hom
  letI : Module (R.obj (op U)) T := Module.compHom _ ρ
  let F : M.obj (op U) →ₗ[R.obj (op U)] N.obj (op U) →ₗ[R.obj (op U)] T :=
    { toFun := fun a => {
        toFun := fun b => (asPresheaf M).germ U x hx a ⊗ₜ[R.stalk x]
          (asPresheaf N).germ U x hx b
        map_add' := fun b c => by erw [map_add, TensorProduct.tmul_add]
        map_smul' := by
          intro r b
          change _ = ρ r • ((asPresheaf M).germ U x hx a ⊗ₜ[R.stalk x]
            (asPresheaf N).germ U x hx b)
          erw [N.germ_smul, TensorProduct.tmul_smul] }
      map_add' := fun a b => by
        apply LinearMap.ext
        intro c
        change (asPresheaf M).germ U x hx (a + b) ⊗ₜ[R.stalk x] (asPresheaf N).germ U x hx c = _
        erw [map_add, TensorProduct.add_tmul]
        rfl
      map_smul' := by
        intro r a
        apply LinearMap.ext
        intro b
        change (asPresheaf M).germ U x hx (r • a) ⊗ₜ[R.stalk x] (asPresheaf N).germ U x hx b =
          ρ r • ((asPresheaf M).germ U x hx a ⊗ₜ[R.stalk x] (asPresheaf N).germ U x hx b)
        erw [M.germ_smul, TensorProduct.smul_tmul'] }
  refine ⟨AddCommGrpCat.ofHom (TensorProduct.lift F).toAddMonoidHom, ?_⟩
  intro a b
  exact TensorProduct.lift.tmul (f' := F) a b

noncomputable def tSection (U : Opens X) (hx : x ∈ U) :=
  (tSectionData M N x U hx).val

lemma tSection_tmul (U : Opens X) (hx : x ∈ U) (a : M.obj (op U)) (b : N.obj (op U)) :
    tSection M N x U hx (a ⊗ₜ[R.obj (op U)] b) =
      (asPresheaf M).germ U x hx a ⊗ₜ[R.stalk x] (asPresheaf N).germ U x hx b :=
  (tSectionData M N x U hx).property a b

noncomputable def tCocone : Cocone ((OpenNhds.inclusion x).op ⋙ asPresheaf (M ⊗ N)) where
  pt := AddCommGrpCat.of (st x M ⊗[R.stalk x] st x N)
  ι :=
    { app := fun U => tSection M N x U.unop.1 U.unop.2
      naturality := by
        intro U V f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro a
        change tSection M N x V.unop.1 V.unop.2
          ((asPresheaf (M ⊗ N)).map ((OpenNhds.inclusion x).map f.unop).op a) =
          tSection M N x U.unop.1 U.unop.2 a
        induction a using TensorProduct.induction_on with
        | zero => erw [map_zero]
        | tmul a b =>
          change tSection M N x V.unop.1 V.unop.2
            ((M ⊗ N).map ((OpenNhds.inclusion x).map f.unop).op
              (a ⊗ₜ[((R ⋙ forget₂ _ RingCat).obj ((OpenNhds.inclusion x).op.obj U))] b)) = _
          erw [PresheafOfModules.Monoidal.tensorObj_map_tmul,
            tSection_tmul, tSection_tmul, (asPresheaf M).germ_res_apply,
            (asPresheaf N).germ_res_apply]
          rfl
        | add a b ha hb => erw [map_add, map_add, map_add, ha, hb] }

noncomputable def tBackward : (asPresheaf (M ⊗ N)).stalk x ⟶
    AddCommGrpCat.of (st x M ⊗[R.stalk x] st x N) :=
  (colimit.isColimit _).desc (tCocone M N x)

lemma tBackward_germ (U : Opens X) (hx : x ∈ U) (z : (M ⊗ N).obj (op U)) :
    tBackward M N x ((asPresheaf (M ⊗ N)).germ U x hx z) = tSection M N x U hx z := by
  have h := (colimit.isColimit _).fac (tCocone M N x) (op (⟨U, hx⟩ : OpenNhds x))
  exact ConcreteCategory.congr_hom h z

lemma stalkTensorMap_bijective : Function.Bijective (stalkTensorMap M N x) := by
  have hL : Function.LeftInverse (tBackward M N x) (stalkTensorMap M N x) := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      obtain ⟨U, hx, a₀, b₀, rfl, rfl⟩ := two_germs M N x a b
      rw [show stalkTensorMap M N x ((asPresheaf M).germ U x hx a₀ ⊗ₜ[R.stalk x]
            (asPresheaf N).germ U x hx b₀) = tGerm M N x U hx a₀ b₀ from
          (TensorProduct.lift.tmul _ _).trans (tProduct_germ M N x U hx a₀ b₀)]
      erw [tGerm, tBackward_germ, tSection_tmul]
    | add a b ha hb => simp [map_add, ha, hb]
  have hR : Function.RightInverse (tBackward M N x) (stalkTensorMap M N x) := by
    intro z
    obtain ⟨U, hx, a, rfl⟩ := (asPresheaf (M ⊗ N)).exists_germ_eq z
    change stalkTensorMap M N x (tBackward M N x ((asPresheaf (M ⊗ N)).germ U x hx a)) = _
    erw [tBackward_germ]
    induction a using TensorProduct.induction_on with
    | zero => erw [map_zero, map_zero]
    | tmul a b =>
      erw [tSection_tmul]
      exact (TensorProduct.lift.tmul _ _).trans (tProduct_germ M N x U hx a b)
    | add a b ha hb => erw [map_add, map_add, map_add, ha, hb]
  exact ⟨hL.injective, hR.surjective⟩

open PresheafOfModules

noncomputable def stalkLinear {P Q : PresheafOfModules (R ⋙ forget₂ _ RingCat)}
    (f : P ⟶ Q) (x : X) : st x P →ₗ[R.stalk x] st x Q :=
  let F : (asPresheaf P).stalk x ⟶ (asPresheaf Q).stalk x :=
    (TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map ((toPresheaf _).map f)
  { F.hom with
    map_smul' := by
      intro r m
      obtain ⟨U, hxU, a, rfl⟩ := (asPresheaf P).exists_germ_eq m
      obtain ⟨V, hV, hxV, r₀, rfl⟩ := R.exists_le_germ_eq r hxU
      erw [← (asPresheaf P).germ_res_apply (homOfLE hV) x hxV a, ← P.germ_smul]
      change F ((asPresheaf P).germ V x hxV _) =
        R.germ V x hxV r₀ • F ((asPresheaf P).germ V x hxV _)
      dsimp only [F]
      erw [TopCat.Presheaf.stalkFunctor_map_germ_apply, TopCat.Presheaf.stalkFunctor_map_germ_apply]
      change (asPresheaf Q).germ V x hxV ((f.app (op V)) (r₀ • _)) =
        R.germ V x hxV r₀ • (asPresheaf Q).germ V x hxV ((f.app (op V)) _)
      erw [map_smul, Q.germ_smul] }

lemma stalkLinear_germ {P Q : PresheafOfModules (R ⋙ forget₂ _ RingCat)} (f : P ⟶ Q)
    (x : X) (U : Opens X) (hx : x ∈ U) (p : P.obj (op U)) :
    stalkLinear f x ((asPresheaf P).germ U x hx p) = (asPresheaf Q).germ U x hx (f.app _ p) :=
  TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx ((toPresheaf _).map f) p

lemma stalkTensorMap_natural
    {P Q P' Q' : PresheafOfModules (R ⋙ forget₂ _ RingCat)} (f : P ⟶ P') (g : Q ⟶ Q')
    (x : X) :
    (stalkTensorMap P' Q' x).comp (TensorProduct.map (stalkLinear f x) (stalkLinear g x)) =
      (stalkLinear (f ⊗ₘ g) x).comp (stalkTensorMap P Q x) := by
  apply TensorProduct.ext'
  intro p q
  obtain ⟨U, hx, a, b, rfl, rfl⟩ := two_germs P Q x p q
  rw [LinearMap.comp_apply, TensorProduct.map_tmul, stalkLinear_germ, stalkLinear_germ]
  erw [show _ = tGerm P' Q' x U hx (f.app _ a) (g.app _ b) from
      (TensorProduct.lift.tmul _ _).trans (tProduct_germ P' Q' x U hx _ _),
    LinearMap.comp_apply, show _ = tGerm P Q x U hx a b from
      (TensorProduct.lift.tmul _ _).trans (tProduct_germ P Q x U hx a b)]
  unfold tGerm
  erw [stalkLinear_germ, PresheafOfModules.Monoidal.tensorHom_app,
    ModuleCat.MonoidalCategory.tensorHom_tmul]
  rfl

private lemma injective_iff_on_stalks {P Q : X.Presheaf AddCommGrpCat} (f : P ⟶ Q) :
    CategoryTheory.Presheaf.IsLocallyInjective (Opens.grothendieckTopology X) f ↔
      ∀ x : X, Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f) := by
  constructor
  · intro hf x
    intro p q hpq
    obtain ⟨U, hxU, p₀, rfl⟩ := P.exists_germ_eq p
    obtain ⟨V, hV, hxV, q₀, rfl⟩ := P.exists_le_germ_eq q hxU
    rw [← P.germ_res_apply (homOfLE hV) x hxV p₀] at hpq ⊢
    rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
      TopCat.Presheaf.stalkFunctor_map_germ_apply] at hpq
    obtain ⟨W, hxW, i, j, he⟩ := Q.germ_eq x hxV hxV _ _ hpq
    have hij : j = i := Subsingleton.elim _ _
    rw [hij] at he
    have hc (r : P.obj (op V)) : Q.map i.op (f.app (op V) r) =
        f.app (op W) (P.map i.op r) := ConcreteCategory.congr_hom (f.naturality i.op).symm r
    rw [hc, hc] at he
    obtain ⟨Z, k, hk, hxZ⟩ := hf.equalizerSieve_mem _ _ he x hxW
    change P.map k.op _ = P.map k.op _ at hk
    rw [← P.germ_res_apply i x hxW, ← P.germ_res_apply i x hxW,
      ← P.germ_res_apply k x hxZ, ← P.germ_res_apply k x hxZ, hk]
  · intro hf
    constructor
    intro U a b h
    intro x hx
    obtain ⟨V, hxV, i, j, hiv⟩ := P.germ_eq x hx hx a b (hf x (by
      rw [TopCat.Presheaf.stalkFunctor_map_germ_apply,
        TopCat.Presheaf.stalkFunctor_map_germ_apply, h]))
    refine ⟨V, i, ?_, hxV⟩
    change P.map i.op a = P.map i.op b
    simpa only [show j = i from Subsingleton.elim _ _] using hiv

lemma W_iff_stalk_bijective {P Q : PresheafOfModules (R ⋙ forget₂ _ RingCat)} (f : P ⟶ Q) :
    (Opens.grothendieckTopology X).W ((toPresheaf _).map f) ↔
      ∀ x : X, Function.Bijective (stalkLinear f x) := by
  have hs := TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks
    ((toPresheaf _).map f)
  change CategoryTheory.Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    ((toPresheaf _).map f) ↔ _ at hs
  rw [GrothendieckTopology.W_iff_isLocallyBijective, injective_iff_on_stalks, hs]
  exact forall_and.symm

lemma W_tensor {P Q P' Q' : PresheafOfModules (R ⋙ forget₂ _ RingCat)}
    (f : P ⟶ P') (g : Q ⟶ Q')
    (hf : (Opens.grothendieckTopology X).W ((toPresheaf _).map f))
    (hg : (Opens.grothendieckTopology X).W ((toPresheaf _).map g)) :
    (Opens.grothendieckTopology X).W ((toPresheaf _).map (f ⊗ₘ g)) := by
  rw [W_iff_stalk_bijective] at hf hg ⊢
  intro x
  let u := LinearEquiv.ofBijective _ (hf x)
  let v := LinearEquiv.ofBijective _ (hg x)
  have hUV : Function.Bijective (TensorProduct.map (stalkLinear f x) (stalkLinear g x)) :=
    (TensorProduct.congr u v).bijective
  have h₁ : Function.Bijective ((stalkLinear (f ⊗ₘ g) x).comp (stalkTensorMap P Q x)) := by
    rw [← stalkTensorMap_natural]
    exact (stalkTensorMap_bijective _ _ _).comp hUV
  obtain ⟨hI,hS⟩ := stalkTensorMap_bijective P Q x
  exact ⟨fun a b h => by
    obtain ⟨a',rfl⟩ := hS a
    obtain ⟨b',rfl⟩ := hS b
    exact congrArg _ (h₁.1 h),
    fun y => by obtain ⟨z,hz⟩ := h₁.2 y; exact ⟨stalkTensorMap P Q x z,hz⟩⟩

end OMA.X_mo_477839
namespace OMA.X_mo_477839

open CategoryTheory TopCat Opposite MonoidalCategory PresheafOfModules
open scoped MonoidalCategory

variable {X : TopCat.{0}} (R : X.Sheaf CommRingCat.{0})

noncomputable abbrev ringSheaf : Sheaf (Opens.grothendieckTopology X) RingCat :=
  ⟨R.obj ⋙ forget₂ CommRingCat RingCat,
    ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj R).property⟩

noncomputable abbrev forgetMod := SheafOfModules.forget (ringSheaf R)

noncomputable abbrev sheafifyMod :=
  PresheafOfModules.sheafification (𝟙 (ringSheaf R).obj)

noncomputable abbrev adjMod :=
  PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)

noncomputable def tensorMod (M N : SheafOfModules (ringSheaf R)) :
    SheafOfModules (ringSheaf R) :=
  (sheafifyMod R).obj ((forgetMod R).obj M ⊗ (forgetMod R).obj N)

noncomputable def tensorModIso {M M' N N' : SheafOfModules (ringSheaf R)}
    (f : M ≅ M') (g : N ≅ N') : tensorMod R M N ≅ tensorMod R M' N' :=
  (sheafifyMod R).mapIso (tensorIso ((forgetMod R).mapIso f) ((forgetMod R).mapIso g))

lemma sheafify_isIso {P Q : PresheafOfModules (ringSheaf R).obj} (f : P ⟶ Q)
    (hf : (Opens.grothendieckTopology X).W ((PresheafOfModules.toPresheaf _).map f)) :
    IsIso ((sheafifyMod R).map f) := by
  rw [← isIso_iff_of_reflects_iso _ (SheafOfModules.toSheaf _)]
  exact (GrothendieckTopology.W_iff _ _).mp hf

noncomputable def sheafifyTensorIso (P Q : PresheafOfModules (ringSheaf R).obj) :
    (sheafifyMod R).obj (P ⊗ Q) ≅ tensorMod R ((sheafifyMod R).obj P) ((sheafifyMod R).obj Q) := by
  let adj := adjMod R
  let f : P ⊗ Q ⟶ (forgetMod R).obj ((sheafifyMod R).obj P) ⊗
      (forgetMod R).obj ((sheafifyMod R).obj Q) := adj.unit.app P ⊗ₘ adj.unit.app Q
  have hf (T : PresheafOfModules (ringSheaf R).obj) :
      (Opens.grothendieckTopology X).W ((PresheafOfModules.toPresheaf _).map (adj.unit.app T)) := by
    dsimp only [adj, adjMod]
    rw [toPresheaf_map_sheafificationAdjunction_unit_app]
    exact (Opens.grothendieckTopology X).W_toSheafify _
  have hi : IsIso ((sheafifyMod R).map f) :=
    sheafify_isIso R f (W_tensor _ _ (hf P) (hf Q))
  exact @asIso _ _ _ _ ((sheafifyMod R).map f) hi

noncomputable def sheafifyForget (M : SheafOfModules (ringSheaf R)) :
    (sheafifyMod R).obj ((forgetMod R).obj M) ≅ M :=
  have hi : IsIso (adjMod R).counit := inferInstanceAs
    (IsIso (PresheafOfModules.sheafificationAdjunction (𝟙 (ringSheaf R).obj)).counit)
  @asIso _ _ _ _ ((adjMod R).counit.app M)
    (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ (adjMod R).counit hi M)

noncomputable def isoAssoc (M N P : SheafOfModules (ringSheaf R)) :
    tensorMod R (tensorMod R M N) P ≅ tensorMod R M (tensorMod R N P) :=
  let V := (forgetMod R).obj M
  let W := (forgetMod R).obj N
  let T := (forgetMod R).obj P
  tensorModIso R (Iso.refl _) (sheafifyForget R P).symm ≪≫
    (sheafifyTensorIso R (V ⊗ W) T).symm ≪≫
    (sheafifyMod R).mapIso (α_ V W T) ≪≫
    sheafifyTensorIso R V (W ⊗ T) ≪≫
    tensorModIso R (sheafifyForget R M) (Iso.refl _)

noncomputable def isoComm (M N : SheafOfModules (ringSheaf R)) :
    tensorMod R M N ≅ tensorMod R N M :=
  (sheafifyMod R).mapIso (BraidedCategory.braiding _ _)

noncomputable def isoUnit (M : SheafOfModules (ringSheaf R)) :
    tensorMod R (SheafOfModules.unit _) M ≅ M :=
  (sheafifyMod R).mapIso (λ_ ((forgetMod R).obj M)) ≪≫ sheafifyForget R M

def classSetoid : Setoid (SheafOfModules (ringSheaf R)) where
  r M N := Nonempty (M ≅ N)
  iseqv :=
    ⟨fun M => ⟨Iso.refl M⟩, fun ⟨e⟩ => ⟨e.symm⟩, fun ⟨e⟩ ⟨f⟩ => ⟨e ≪≫ f⟩⟩

def ModulesClasses := Quotient (classSetoid R)

def moduleClass (M : SheafOfModules (ringSheaf R)) : ModulesClasses R :=
  Quotient.mk _ M

lemma eq_moduleClass {M N : SheafOfModules (ringSheaf R)} :
    moduleClass R M = moduleClass R N ↔ Nonempty (M ≅ N) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound (s := classSetoid R) h⟩

noncomputable instance : CommMonoid (ModulesClasses R) where
  mul := Quotient.map₂ (tensorMod R) (fun _ _ ⟨f⟩ _ _ ⟨g⟩ => ⟨tensorModIso R f g⟩)
  one := moduleClass R (SheafOfModules.unit _)
  mul_assoc := by
    intro x y z
    refine Quotient.inductionOn₃ x y z ?_
    intro a b c
    exact Quotient.sound ⟨isoAssoc R a b c⟩
  mul_comm := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b
    exact Quotient.sound ⟨isoComm R a b⟩
  one_mul := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound ⟨isoUnit R a⟩
  mul_one := by
    intro x
    refine Quotient.inductionOn x ?_
    intro a
    exact Quotient.sound ⟨isoComm R a _ ≪≫ isoUnit R a⟩

noncomputable def lineClass {M N : SheafOfModules (ringSheaf R)}
    (h : Nonempty (tensorMod R M N ≅ SheafOfModules.unit _)) : (ModulesClasses R)ˣ :=
  Units.mkOfMulEqOne (moduleClass R M) (moduleClass R N) (Quotient.sound h)

theorem fg_classes_of_word_generators
    (n : ℕ) (G H : Fin n → SheafOfModules (ringSheaf R))
    (hgen : ∀ i, Nonempty (tensorMod R (G i) (H i) ≅ SheafOfModules.unit _))
    (hwords : ∀ M : SheafOfModules (ringSheaf R),
      (∃ N, Nonempty (tensorMod R M N ≅ SheafOfModules.unit _)) →
      ∃ w : List (Fin n ⊕ Fin n), Nonempty (w.foldr
        (fun i P => tensorMod R (Sum.elim G H i) P) (SheafOfModules.unit _) ≅ M)) :
    Group.FG (ModulesClasses R)ˣ := by
  classical
  let g (i : Fin n) := lineClass R (hgen i)
  let generators : Finset (ModulesClasses R)ˣ := Finset.univ.image g
  let U := Subgroup.closure (generators : Set (ModulesClasses R)ˣ)
  have hgi (i : Fin n) : g i ∈ U :=
    Subgroup.subset_closure (Finset.mem_image_of_mem g (Finset.mem_univ i))
  let f : Fin n ⊕ Fin n → (ModulesClasses R)ˣ :=
    Sum.elim g (fun i => (g i)⁻¹)
  have hf (i : Fin n ⊕ Fin n) : f i ∈ U := by
    cases i with
    | inl i => exact hgi i
    | inr i => exact U.inv_mem (hgi i)
  have hw (w : List (Fin n ⊕ Fin n)) :
      w.foldr (fun i v => f i * v) 1 ∈ U ∧
      ↑(w.foldr (fun i v => f i * v) 1) =
        moduleClass R (w.foldr (fun i P => tensorMod R (Sum.elim G H i) P) (SheafOfModules.unit _)) := by
    induction w with
    | nil => exact ⟨U.one_mem, rfl⟩
    | cons i w ih =>
      refine ⟨U.mul_mem (hf i) ih.1, ?_⟩
      change (f i : ModulesClasses R) * ↑(w.foldr (fun i v => f i * v) 1) = _
      rw [ih.2]
      cases i <;> rfl
  refine ⟨⟨generators, eq_top_iff.mpr ?_⟩⟩
  intro u _
  obtain ⟨M, hM⟩ := Quotient.exists_rep (↑u : ModulesClasses R)
  obtain ⟨N, hN⟩ := Quotient.exists_rep (↑u⁻¹ : ModulesClasses R)
  have hprod : moduleClass R (tensorMod R M N) = 1 := by
    calc
      moduleClass R (tensorMod R M N) = moduleClass R M * moduleClass R N := rfl
      _ = (↑u : ModulesClasses R) * ↑u⁻¹ :=
        congrArg₂ (fun a b : ModulesClasses R => a * b) hM hN
      _ = 1 := Units.mul_inv u
  obtain ⟨w, hw'⟩ := hwords M ⟨N, Quotient.exact (s := classSetoid R) hprod⟩
  have heq : w.foldr (fun i v => f i * v) 1 = u := Units.ext
    ((hw w).2.trans ((Quotient.sound hw').trans hM))
  exact heq ▸ (hw w).1

lemma no_injective_rat_map {G : Type*} [CommGroup G] [Group.FG G]
    (f : Multiplicative ℚ →* G) : ¬ Function.Injective f := by
  intro hf
  haveI : Module.Finite ℤ (Additive G) := by
    constructor
    rw [Submodule.fg_iff_addSubgroup_fg]
    exact (AddGroup.fg_iff_mul_fg.mpr (inferInstanceAs (Group.FG G))).out
  let f' : ℚ →+ Additive G :=
    { toFun := fun q => Additive.ofMul (f (Multiplicative.ofAdd q))
      map_zero' := map_one f
      map_add' := fun x y => map_mul f (Multiplicative.ofAdd x) (Multiplicative.ofAdd y) }
  haveI : Module.Finite ℤ ℚ := Module.Finite.of_injective f'.toIntLinearMap hf
  have hh : IsIntegral ℤ (1 / 2 : ℚ) := IsIntegral.of_finite ℤ _
  obtain ⟨m, hm⟩ := IsIntegrallyClosed.isIntegral_iff.mp hh
  change (m : ℚ) = 1 / 2 at hm
  have he : (2 * m : ℤ) = 1 := by
    exact_mod_cast (show (2 : ℚ) * m = 1 by rw [hm]; norm_num)
  omega

end OMA.X_mo_477839
namespace OMA.X_mo_477839

open AlgebraicGeometry CategoryTheory TopologicalSpace TopCat Opposite PresheafOfModules TensorProduct
open scoped AlgebraicGeometry TensorProduct MonoidalCategory

variable (C : CommRingCat.{0})


noncomputable def affineRes {U V : (Opens (Spec C : TopCat))ᵒᵖ} (i : U ⟶ V) :
    Γ((Spec C), U.unop) →ₐ[C] Γ((Spec C), V.unop) :=
  ⟨((Spec C).presheaf.map i).hom, by
    intro r
    change ((Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.map U.unop.leTop.op ≫ (Spec C).presheaf.map i) r =
      ((Scheme.ΓSpecIso C).inv ≫ (Spec C).presheaf.map V.unop.leTop.op) r
    rw [← (Spec C).presheaf.map_comp]
    congr 2⟩

noncomputable def baseRes (M : ModuleCat C) {U V : (Opens (Spec C : TopCat))ᵒᵖ} (i : U ⟶ V) :
    (Γ(Spec C, U.unop) ⊗[C] M) →ₛₗ[(affineRes C i).toRingHom]
      (Γ(Spec C, V.unop) ⊗[C] M) where
  toFun := TensorProduct.map (affineRes C i).toLinearMap LinearMap.id
  map_add' := map_add _
  map_smul' s z := by
    induction z using TensorProduct.induction_on with
    | zero => exact (map_zero _).trans (smul_zero _).symm
    | add z w hz hw => simpa only [smul_add, map_add] using congrArg₂ (· + ·) hz hw
    | tmul t m =>
      change TensorProduct.map (affineRes C i).toLinearMap LinearMap.id ((s * t) ⊗ₜ[C] m) =
        (affineRes C i s * (affineRes C i t)) ⊗ₜ[C] m
      rw [TensorProduct.map_tmul, AlgHom.toLinearMap_apply, LinearMap.id_apply, map_mul]

lemma baseRes_tmul (M : ModuleCat C) {U V : (Opens (Spec C : TopCat))ᵒᵖ} (i : U ⟶ V) (s : Γ((Spec C), U.unop)) (m : M) :
    baseRes C M i (s ⊗ₜ[C] m) = (affineRes C i s) ⊗ₜ[C] m :=
  TensorProduct.map_tmul _ _ _ _

noncomputable def basePresheaf (M : ModuleCat C) : PresheafOfModules (ringSheaf (Spec C).sheaf).obj where
  obj U := ModuleCat.of Γ((Spec C), U.unop) (Γ((Spec C), U.unop) ⊗[C] M)
  map i := ModuleCat.semilinearMapAddEquiv (affineRes C i).toRingHom _ _ (baseRes C M i)
  map_id U := by
    apply ModuleCat.hom_ext
    ext z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s m =>
      change baseRes C M (𝟙 U) (s ⊗ₜ[C] m) = s ⊗ₜ[C] m
      rw [baseRes_tmul]
      congr 1
  map_comp i j := by
    apply ModuleCat.hom_ext
    ext z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s m =>
      change baseRes C M (i ≫ j) (s ⊗ₜ[C] m) = baseRes C M j (baseRes C M i (s ⊗ₜ[C] m))
      rw [baseRes_tmul, baseRes_tmul, baseRes_tmul]
      congr 1

noncomputable def baseGen (M : ModuleCat C) (U : (Spec C).Opens) :
    M →ₗ[C] Γ(tilde M, U) :=
  (tilde.toOpen M U).hom

noncomputable def baseToTildeAt (M : ModuleCat C) (U : (Spec C).Opens) :
    (Γ(Spec C, U) ⊗[C] M) →ₗ[Γ(Spec C, U)] Γ(tilde M, U) :=
  AlgebraTensorModule.lift
    { toFun := fun s => s • baseGen C M U
      map_add' := fun x y => add_smul x y _
      map_smul' := fun x y => mul_smul x y _ }

lemma baseToTildeAt_tmul (M : ModuleCat C) (U : (Spec C).Opens)
    (s : Γ(Spec C, U)) (m : M) :
    baseToTildeAt C M U (s ⊗ₜ[C] m) = s • baseGen C M U m :=
  AlgebraTensorModule.lift_tmul _ _ _

noncomputable def baseToTilde (M : ModuleCat C) :
    basePresheaf C M ⟶ (tilde M).val where
  app U := by
    change ModuleCat.of Γ(Spec C, U.unop) (Γ(Spec C, U.unop) ⊗[C] M) ⟶
      ModuleCat.of Γ(Spec C, U.unop) Γ(tilde M, U.unop)
    exact ModuleCat.ofHom (baseToTildeAt C M U.unop)
  naturality {U V} i := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    let f := (baseToTildeAt C M V.unop).toAddMonoidHom.comp (baseRes C M i).toAddMonoidHom
    let g := ((tilde M).val.map i).hom.toAddMonoidHom.comp (baseToTildeAt C M U.unop).toAddMonoidHom
    change f z = g z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]; rfl
    | add a b ha hb => simp only [map_add, ha, hb]; rfl
    | tmul s m =>
      change baseToTildeAt C M V.unop (baseRes C M i (s ⊗ₜ[C] m)) =
        (tilde M).val.map i (baseToTildeAt C M U.unop (s ⊗ₜ[C] m))
      rw [baseRes_tmul, baseToTildeAt_tmul, baseToTildeAt_tmul]
      change affineRes C i s • baseGen C M V.unop m =
        (tilde M).val.map i (s • baseGen C M U.unop m)
      have h := (tilde M).val.map_smul i
        (show (Spec C).ringCatSheaf.obj.obj U from s) (baseGen C M U.unop m)
      change (tilde M).val.map i (s • baseGen C M U.unop m) =
        affineRes C i s • (show Γ(tilde M, V.unop) from (tilde M).val.map i (baseGen C M U.unop m)) at h
      rw [h]
      congr 1


lemma baseToTilde_basic_bijective (M : ModuleCat C) (f : C) :
    Function.Bijective ((baseToTilde C M).app (op (PrimeSpectrum.basicOpen f))) := by
  let U : (Spec C).Opens := PrimeSpectrum.basicOpen f
  letI : IsLocalizedModule (Submonoid.powers f) (baseGen C M U) :=
    inferInstanceAs (IsLocalizedModule.Away f (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom)
  let h := IsLocalizedModule.isBaseChange (Submonoid.powers f) Γ(Spec C, U) (baseGen C M U)
  have he : baseToTildeAt C M U = h.equiv.toLinearMap := by
    apply LinearMap.ext
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp only [map_zero]
    | add a b ha hb => simp only [map_add, ha, hb]
    | tmul s m => exact (baseToTildeAt_tmul C M U s m).trans (h.equiv_tmul s m).symm
  change Function.Bijective (baseToTildeAt C M U)
  rw [he]
  exact h.equiv.bijective

lemma baseToTilde_W (M : ModuleCat C) :
    (Opens.grothendieckTopology (Spec C)).W
      ((PresheafOfModules.toPresheaf _).map (baseToTilde C M)) := by
  apply (W_iff_stalk_bijective (R := (Spec C).sheaf.obj) (baseToTilde C M)).mpr
  intro x
  let f := (PresheafOfModules.toPresheaf _).map (baseToTilde C M)
  change Function.Bijective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat x).map f)
  have hb (U : (Spec C).Opens) (hU : U ∈ Set.range (@PrimeSpectrum.basicOpen C _)) :
      Function.Bijective (f.app (op U)) := by
    obtain ⟨r, rfl⟩ := hU
    exact baseToTilde_basic_bijective C M r
  refine ⟨TopCat.Presheaf.stalkFunctor_map_injective_of_isBasis
    PrimeSpectrum.isBasis_basic_opens (fun U hU => (hb U hU).1) x, ?_⟩
  intro t
  obtain ⟨U, hx, hU, s, rfl⟩ :=
    TopCat.Presheaf.exists_mem_germ_eq_of_isBasis PrimeSpectrum.isBasis_basic_opens _ x t
  obtain ⟨s', hs'⟩ := (hb U hU).2 s
  exact ⟨_, (TopCat.Presheaf.stalkFunctor_map_germ_apply U x hx f s').trans
    (congrArg _ hs')⟩

noncomputable def sheafifyBaseIso (M : ModuleCat C) :
    (sheafifyMod (Spec C).sheaf).obj (basePresheaf C M) ≅ tilde M :=
  let f := baseToTilde C M
  let F := sheafifyMod (Spec C).sheaf
  @asIso _ _ _ _ (F.map f) (sheafify_isIso (Spec C).sheaf f (baseToTilde_W C M)) ≪≫
    sheafifyForget (Spec C).sheaf (tilde M)

noncomputable abbrev moduleTensor (M N : ModuleCat C) : ModuleCat C :=
  ModuleCat.of C (M ⊗[C] N)

lemma tensor_pair_ext {R S P Q T : Type} [CommRing R] [CommRing S] [Algebra R S]
    [AddCommGroup P] [Module R P] [AddCommGroup Q] [Module R Q] [AddCommGroup T]
    (f g : S ⊗[R] (P ⊗[R] Q) →+ T)
    (h : ∀ s p q, f (s ⊗ₜ[R] (p ⊗ₜ[R] q)) = g (s ⊗ₜ[R] (p ⊗ₜ[R] q)))
    (z : S ⊗[R] (P ⊗[R] Q)) : f z = g z := by
  induction z using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul s x =>
    induction x using TensorProduct.induction_on with
    | zero => simp only [TensorProduct.tmul_zero, map_zero]
    | add x y hx hy => simp only [TensorProduct.tmul_add, map_add, hx, hy]
    | tmul p q => exact h s p q

noncomputable def affineBaseTensor (M N : ModuleCat C) :
    basePresheaf C (moduleTensor C M N) ≅ basePresheaf C M ⊗ basePresheaf C N := by
  refine PresheafOfModules.isoMk
    (fun U => (AlgebraTensorModule.distribBaseChange C Γ(Spec C, U.unop) M N).toModuleIso) ?_
  intro U V i
  apply ModuleCat.hom_ext
  apply LinearMap.ext
  intro x
  let f := (AlgebraTensorModule.distribBaseChange C Γ(Spec C, V.unop) M N).toLinearMap.toAddMonoidHom.comp
    (baseRes C (moduleTensor C M N) i).toAddMonoidHom
  let g := ((basePresheaf C M ⊗ basePresheaf C N).map i).hom.toAddMonoidHom.comp
    (AlgebraTensorModule.distribBaseChange C Γ(Spec C, U.unop) M N).toLinearMap.toAddMonoidHom
  change f x = g x
  refine tensor_pair_ext (R := C) (S := Γ(Spec C, U.unop)) (P := M) (Q := N) f g ?_ x
  intro s m n
  change AlgebraTensorModule.distribBaseChange C Γ(Spec C, V.unop) M N
    (baseRes C (moduleTensor C M N) i (s ⊗ₜ[C] (m ⊗ₜ[C] n))) =
      (basePresheaf C M ⊗ basePresheaf C N).map i
        (AlgebraTensorModule.distribBaseChange C Γ(Spec C, U.unop) M N (s ⊗ₜ[C] (m ⊗ₜ[C] n)))
  erw [baseRes_tmul C (moduleTensor C M N) i, AlgebraTensorModule.distribBaseChange_tmul]

noncomputable def affineTildeTensor (M N : ModuleCat C) :
    tensorMod (Spec C).sheaf (tilde M) (tilde N) ≅ tilde (moduleTensor C M N) :=
  tensorModIso (Spec C).sheaf (sheafifyBaseIso C M).symm (sheafifyBaseIso C N).symm ≪≫
    (sheafifyTensorIso (Spec C).sheaf (basePresheaf C M) (basePresheaf C N)).symm ≪≫
    (sheafifyMod (Spec C).sheaf).mapIso (affineBaseTensor C M N).symm ≪≫
    sheafifyBaseIso C (moduleTensor C M N)

end OMA.X_mo_477839
namespace OMA.X_mo_477839

open AlgebraicGeometry CategoryTheory

noncomputable def lineSheaf (s : ℚ) : pinchScheme.Modules :=
  tilde (ModuleCat.of A (Line s))

noncomputable def lineSheafMul (s t : ℚ) :
    tensorMod pinchScheme.sheaf (lineSheaf s) (lineSheaf t) ≅ lineSheaf (s + t) :=
  affineTildeTensor (CommRingCat.of A) _ _ ≪≫
    (tilde.functor (CommRingCat.of A)).mapIso (lineTensor s t).toModuleIso

noncomputable def lineSheafOne :
    lineSheaf 0 ≅ SheafOfModules.unit pinchScheme.ringCatSheaf :=
  (tilde.functor (CommRingCat.of A)).mapIso lineZero.toModuleIso ≪≫
    tildeSelf

lemma lineSheaf_injective {s t : ℚ} (e : lineSheaf s ≅ lineSheaf t) : s = t := by
  let z := tilde.toTildeΓNatIso (R := CommRingCat.of A)
  exact line_iso_injective
    ((z.app (ModuleCat.of A (Line s)) ≪≫ moduleSpecΓFunctor.mapIso e ≪≫
      (z.app (ModuleCat.of A (Line t))).symm).toLinearEquiv)

noncomputable def ratPicUnit (s : ℚ) : (ModulesClasses pinchScheme.sheaf)ˣ :=
  lineClass pinchScheme.sheaf (M := lineSheaf s) (N := lineSheaf (-s))
    ⟨lineSheafMul s (-s) ≪≫ eqToIso (congrArg lineSheaf (add_neg_cancel s)) ≪≫ lineSheafOne⟩

noncomputable def ratPic : Multiplicative ℚ →* (ModulesClasses pinchScheme.sheaf)ˣ where
  toFun s := ratPicUnit s.toAdd
  map_one' := by
    apply Units.ext
    exact (eq_moduleClass pinchScheme.sheaf).2 ⟨lineSheafOne⟩
  map_mul' s t := by
    apply Units.ext
    exact (eq_moduleClass pinchScheme.sheaf).2 ⟨(lineSheafMul s.toAdd t.toAdd).symm⟩

lemma ratPic_injective : Function.Injective ratPic := by
  intro s t h
  have e := congrArg (fun u : (ModulesClasses pinchScheme.sheaf)ˣ => u.val) h
  have eq : moduleClass pinchScheme.sheaf (lineSheaf s.toAdd) =
      moduleClass pinchScheme.sheaf (lineSheaf t.toAdd) := e
  obtain ⟨e'⟩ := (eq_moduleClass pinchScheme.sheaf).mp eq
  exact congrArg Multiplicative.ofAdd (lineSheaf_injective e')

end OMA.X_mo_477839
open OMA.X_mo_477839 AlgebraicGeometry in
theorem OMA.solution : type_of% @OMA.S_mo_477839.main := by
  refine ⟨ℚ, inferInstance, inferInstance, IntermediateField.fg_top _ _,
    pinchScheme, pinchToBase, pinch_qc, pinch_finite_type, pinch_R1, ?_, ?_⟩
  · intro h
    exact pinch_no_S2_at_point (h pinchPoint 2 ⟨le_rfl, pinch_point_dim⟩)
  · rintro ⟨n, G, H, hgen, hwords⟩
    letI : Group.FG (ModulesClasses pinchScheme.sheaf)ˣ :=
      fg_classes_of_word_generators pinchScheme.sheaf n G H hgen hwords
    exact no_injective_rat_map ratPic ratPic_injective

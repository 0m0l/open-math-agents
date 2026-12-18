import OMAStatements.S_mo_89819

/-!
The fraction field of the rational group algebra of the integer sequences gives
a counterexample to https://mathoverflow.net/questions/89819.
-/

noncomputable section

namespace Counter89819

private def height {I : Type*} (x : I →₀ ℤ) : ℕ :=
  x.support.sup fun i => (x i).natAbs

private theorem le_height {I : Type*} (x : I →₀ ℤ) (i : I) :
    (x i).natAbs ≤ height x := by
  by_cases h : x i = 0
  · simp [h]
  · exact Finset.le_sup (f := fun j => (x j).natAbs) (Finsupp.mem_support_iff.mpr h)

private theorem height_bound {I : Type*} (x y z : I →₀ ℤ) (a : ℕ)
    (h : z = x + a • y) : a * height y ≤ height z + height x := by
  rw [height, Finset.mul_sup₀]
  apply Finset.sup_le
  intro i _
  have he : (a : ℤ) * y i = z i - x i := by
    simp [h, nsmul_eq_mul]
  calc
    a * (y i).natAbs = ((a : ℤ) * y i).natAbs := by rw [Int.natAbs_mul]; rfl
    _ ≤ (z i).natAbs + (x i).natAbs := by
      rw [he, sub_eq_add_neg]
      simpa using Int.natAbs_add_le (z i) (-x i)
    _ ≤ _ := Nat.add_le_add (le_height z i) (le_height x i)

private def nestedTail (g : ℕ → ℕ → ℤ) (a : ℕ → ℕ) (n i : ℕ) : ℤ :=
  if n ≤ i then g n i + a n * nestedTail g a (n + 1) i else 0
termination_by i + 1 - n

/-- Every homomorphism from a product of copies of the integers to a free abelian
group vanishes on a tail. A nonzero image on every tail would give a strictly
decreasing sequence of heights. -/
private theorem finite_dependence {I : Type*} (f : (ℕ → ℤ) →+ (I →₀ ℤ)) :
    ∃ n, ∀ g, (∀ i < n, g i = 0) → f g = 0 := by
  classical
  by_contra! h
  choose g vanish nonzero using h
  let a n := height (f (g n)) + 2
  let x := nestedTail g a
  have rec_eq (n : ℕ) : x n = g n + a n • x (n + 1) := by
    funext i
    change nestedTail g a n i = g n i + a n • nestedTail g a (n + 1) i
    rw [nestedTail]
    split_ifs with hni
    · simp
    · rw [vanish n i (by omega), nestedTail, if_neg (by omega)]
      simp
  have hmap (n : ℕ) : f (x n) = f (g n) + a n • f (x (n + 1)) := by
    conv_lhs => rw [rec_eq n, map_add, map_nsmul]
  have pos (n : ℕ) : 0 < height (f (x n)) := by
    by_contra! hz
    have hz' : f (x n) = 0 := by
      ext i
      simpa using Nat.eq_zero_of_le_zero ((le_height _ i).trans hz)
    obtain ⟨i, hi⟩ : ∃ i, f (g n) i ≠ 0 := by
      by_contra! hh
      exact nonzero n (Finsupp.ext hh)
    have he := DFunLike.congr_fun (hmap n) i
    simp [hz', nsmul_eq_mul] at he
    have hab : (f (g n) i).natAbs = a n * (f (x (n + 1)) i).natAbs := by
      have hh : f (g n) i = -((a n : ℤ) * f (x (n + 1)) i) := by omega
      rw [hh, Int.natAbs_neg, Int.natAbs_mul]
      rfl
    have := le_height (f (g n)) i
    have hab' : a n ∣ (f (g n) i).natAbs := ⟨_, hab⟩
    have := Nat.le_of_dvd (Int.natAbs_pos.mpr hi) hab'
    dsimp [a] at this
    omega
  have dec (n : ℕ) : height (f (x (n + 1))) < height (f (x n)) := by
    have hb := height_bound _ _ _ _ (hmap n)
    have hp := pos (n + 1)
    dsimp [a] at hb
    nlinarith
  have bound (n : ℕ) : height (f (x n)) + n ≤ height (f (x 0)) := by
    induction n with
    | zero => simp
    | succ n ih => have := dec n; omega
  have := bound (height (f (x 0)) + 1)
  omega

section Divisors

variable {D : Type*} [CommRing D] [IsDomain D] [UniqueFactorizationMonoid D]
  [NormalizationMonoid D] [DecidableEq D]
variable {F : Type*} [Field F] [Algebra D F] [IsFractionRing D F]

private def factors (p : D) : D →₀ ℤ :=
  (factorization p).mapRange Int.ofNat (by rfl)

omit [IsDomain D] in
private theorem factors_mul {p q : D} (hp : p ≠ 0) (hq : q ≠ 0) :
    factors (p * q) = factors p + factors q := by
  ext i
  simp [factors, factorization_mul hp hq]

private theorem exists_divisor (x : Fˣ) :
    ∃ v : D →₀ ℤ, ∀ p q : D, q ≠ 0 →
      algebraMap D F p / algebraMap D F q = x → v = factors p - factors q := by
  obtain ⟨a, b, hb, hab⟩ := IsFractionRing.div_surjective D (x : F)
  have hb' := nonZeroDivisors.ne_zero hb
  have ha : a ≠ 0 := by
    rintro rfl
    simp at hab
    exact x.ne_zero hab.symm
  refine ⟨factors a - factors b, fun p q hq hpq => ?_⟩
  have hp : p ≠ 0 := by
    rintro rfl
    simp at hpq
    exact x.ne_zero hpq.symm
  have hinj := IsFractionRing.injective D F
  have he := (div_eq_div_iff ((map_ne_zero_iff _ hinj).mpr hb')
    ((map_ne_zero_iff _ hinj).mpr hq)).mp (hab.trans hpq.symm)
  simp only [← map_mul] at he
  have hh := congrArg factors (hinj he)
  rw [factors_mul ha hq, factors_mul hp hb'] at hh
  exact sub_eq_sub_iff_add_eq_add.mpr hh

private def divisor (x : Fˣ) : D →₀ ℤ := (exists_divisor (D := D) x).choose

private theorem divisor_eval (x : Fˣ) (p q : D) (hq : q ≠ 0)
    (h : algebraMap D F p / algebraMap D F q = x) :
    divisor x = factors p - factors q := (exists_divisor x).choose_spec p q hq h

private theorem divisor_mul (x y : Fˣ) :
    divisor (D := D) (x * y) = divisor x + divisor y := by
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective D (x : F)
  obtain ⟨r, s, hs, hy⟩ := IsFractionRing.div_surjective D (y : F)
  have hp : p ≠ 0 := by rintro rfl; simp at hx; exact x.ne_zero hx.symm
  have hr : r ≠ 0 := by rintro rfl; simp at hy; exact y.ne_zero hy.symm
  have hq' := nonZeroDivisors.ne_zero hq
  have hs' := nonZeroDivisors.ne_zero hs
  rw [divisor_eval x p q hq' hx, divisor_eval y r s hs' hy,
    divisor_eval (x * y) (p * r) (q * s) (mul_ne_zero hq' hs') (by
      simp only [map_mul, Units.val_mul, ← hx, ← hy, div_mul_div_comm]),
    factors_mul hp hr, factors_mul hq' hs']
  abel

private theorem unit_of_divisor_zero (x : Fˣ) (h : divisor (D := D) x = 0) :
    ∃ u : Dˣ, algebraMap D F (u : D) = x := by
  obtain ⟨p, q, hq, hx⟩ := IsFractionRing.div_surjective D (x : F)
  have hp : p ≠ 0 := by rintro rfl; simp at hx; exact x.ne_zero hx.symm
  have hq' := nonZeroDivisors.ne_zero hq
  rw [divisor_eval x p q hq' hx, sub_eq_zero] at h
  have he : factorization q = factorization p := by
    ext i
    exact Int.ofNat_inj.mp (DFunLike.congr_fun h.symm i)
  obtain ⟨u, hu⟩ := associated_of_factorization_eq q p hq' hp he
  refine ⟨u, ?_⟩
  rw [← hx, eq_div_iff ((map_ne_zero_iff _ (IsFractionRing.injective D F)).mpr hq'),
    ← hu, map_mul, mul_comm]

end Divisors

private abbrev SeqZ := ℕ → ℤ
private abbrev GroupRing := AddMonoidAlgebra ℚ SeqZ

private instance groupDomain : IsDomain GroupRing := by
  change IsDomain (AddMonoidAlgebra ℚ (Lex SeqZ))
  infer_instance

section Monomials

variable (K : Type*) [Field K] [Algebra GroupRing K] [IsFractionRing GroupRing K]

private def mon (g : SeqZ) : K :=
  algebraMap GroupRing K (.single g 1)

omit [IsFractionRing GroupRing K] in
@[simp] private theorem mon_zero : mon K 0 = 1 := map_one (algebraMap GroupRing K)

omit [IsFractionRing GroupRing K] in
private theorem mon_add (g h : SeqZ) : mon K (g + h) = mon K g * mon K h := by
  simp [mon, ← map_mul, AddMonoidAlgebra.single_mul_single]

omit [IsFractionRing GroupRing K] in
private theorem mon_ne_zero (g : SeqZ) : mon K g ≠ 0 := by
  have h := mon_add K g (-g)
  simp only [add_neg_cancel, mon_zero] at h
  intro he
  simp [he] at h

private def monUnit (g : SeqZ) : Kˣ :=
  Units.mk0 _ (mon_ne_zero K g)

private theorem mon_generates (B : Subfield K) (h : ∀ g, mon K g ∈ B) :
    ∀ x : K, x ∈ B := by
  have hr (p : GroupRing) : algebraMap GroupRing K p ∈ B := by
    induction p using AddMonoidAlgebra.induction_on with
    | of g => exact h g
    | add x y hx hy => simpa only [map_add] using B.add_mem hx hy
    | smul r x hx =>
      rw [Algebra.smul_def, map_mul]
      apply B.mul_mem _ hx
      change algebraMap GroupRing K (algebraMap ℚ GroupRing r) ∈ B
      change ((algebraMap GroupRing K).comp (algebraMap ℚ GroupRing)) r ∈ B
      rw [eq_ratCast]
      exact SubfieldClass.ratCast_mem B r
  intro x
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective GroupRing x
  exact B.div_mem (hr p) (hr q)

private def laurentMap : LaurentPolynomial GroupRing →+* RatFunc K :=
  LaurentPolynomial.eval₂ (RatFunc.C.comp (algebraMap GroupRing K))
    (Units.mk0 RatFunc.X RatFunc.X_ne_zero)

omit [IsFractionRing GroupRing K] in
private theorem laurentMap_poly (p : Polynomial GroupRing) :
    laurentMap K (Polynomial.toLaurent p) =
      algebraMap (Polynomial K) (RatFunc K) (p.map (algebraMap GroupRing K)) := by
  rw [← RatFunc.aeval_X_left_eq_algebraMap, Polynomial.aeval_def, Polynomial.eval₂_map]
  simp [laurentMap, RatFunc.algebraMap_eq_C]

private theorem laurentMap_inj : Function.Injective (laurentMap K) := by
  apply (injective_iff_map_eq_zero _).mpr
  intro p hp
  obtain ⟨n, q, hq⟩ := LaurentPolynomial.exists_T_pow p
  have he := congrArg (laurentMap K) hq
  rw [laurentMap_poly, map_mul, hp, zero_mul] at he
  have hq0 := (map_eq_zero_iff _ (RatFunc.algebraMap_injective K)).mp he
  have hq' := (Polynomial.map_injective _ (IsFractionRing.injective GroupRing K))
    (hq0.trans (Polynomial.map_zero _).symm)
  rw [hq', map_zero] at hq
  exact (mul_eq_zero.mp hq.symm).resolve_right (LaurentPolynomial.isUnit_T _).ne_zero

private def splitRing (e : SeqZ ≃+ ℤ × SeqZ) : GroupRing ≃+* LaurentPolynomial GroupRing :=
  (AddMonoidAlgebra.mapDomainRingEquiv ℚ e).trans AddMonoidAlgebra.curryRingEquiv

private def splitMap (e : SeqZ ≃+ ℤ × SeqZ) : K →+* RatFunc K :=
  IsFractionRing.lift (g := (laurentMap K).comp (splitRing e).toRingHom)
    ((laurentMap_inj K).comp (splitRing e).injective)

private theorem split_mon (e : SeqZ ≃+ ℤ × SeqZ) (g : SeqZ) :
    splitMap K e (mon K g) = RatFunc.C (mon K (e g).2) * RatFunc.X ^ (e g).1 := by
  rw [mon, splitMap, IsFractionRing.lift_algebraMap]
  change laurentMap K (AddMonoidAlgebra.curryRingEquiv
    (AddMonoidAlgebra.mapDomainRingEquiv ℚ e (.single g 1))) = _
  rw [AddMonoidAlgebra.mapDomainRingEquiv_single]
  obtain ⟨i, h⟩ := e g
  rw [AddMonoidAlgebra.curryRingEquiv_single, LaurentPolynomial.single_eq_C_mul_T]
  simp [laurentMap, mon]

end Monomials

private theorem ratFunc_generates {K : Type*} [Field K] (B : Subfield (RatFunc K))
    (hC : ∀ a : K, RatFunc.C a ∈ B) (hX : RatFunc.X ∈ B) (x : RatFunc K) : x ∈ B := by
  have hp (p : Polynomial K) : algebraMap (Polynomial K) (RatFunc K) p ∈ B := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simpa only [map_add] using B.add_mem hp hq
    | monomial n a =>
      rw [RatFunc.algebraMap_monomial]
      exact B.mul_mem (hC a) (B.pow_mem hX n)
  obtain ⟨p, q, _, rfl⟩ := IsFractionRing.div_surjective (Polynomial K) x
  exact B.div_mem (hp p) (hp q)

private theorem splitEquiv_exists (K : Type*) [Field K] [Algebra GroupRing K]
    [IsFractionRing GroupRing K] (e : SeqZ ≃+ ℤ × SeqZ) :
    ∃ E : K ≃+* RatFunc K, ∀ g,
      E (mon K g) = RatFunc.C (mon K (e g).2) * RatFunc.X ^ (e g).1 := by
  let f := splitMap K e
  have hC (a : K) : RatFunc.C a ∈ f.fieldRange := by
    apply mon_generates K (f.fieldRange.comap RatFunc.C) _ a
    intro g
    exact ⟨mon K (e.symm (0, g)), by simp [f, split_mon]⟩
  have hX : RatFunc.X ∈ f.fieldRange :=
    ⟨mon K (e.symm (1, 0)), by simp [f, split_mon]⟩
  let E := RingEquiv.ofBijective f ⟨f.injective, ratFunc_generates f.fieldRange hC hX⟩
  exact ⟨E, split_mon K e⟩

private def presentation {K : Type*} [Field K] (L : Subfield K) {ι : Type*}
    (s : ι → K) (hi : AlgebraicIndependent L s)
    (ht : IntermediateField.adjoin L (Set.range s) = ⊤) :
    FractionRing (MvPolynomial ι L) ≃ₐ[L] K :=
  (hi.aevalEquivField.trans (IntermediateField.equivOfEq ht)).trans IntermediateField.topEquiv

/-- Factoring the numerator and denominator in a rational presentation detects
membership in the coefficient field. Applied to monomials, the divisor map
therefore puts an entire tail in the coefficient field. -/
private theorem tail_in_base {K : Type*} [Field K] [Algebra GroupRing K]
    (L : Subfield K) {ι : Type*} (s : ι → K) (hi : AlgebraicIndependent L s)
    (ht : IntermediateField.adjoin L (Set.range s) = ⊤) :
    ∃ n, ∀ g, (∀ i < n, g i = 0) → mon K g ∈ L := by
  classical
  let D := MvPolynomial ι L
  let _ : StrongNormalizationMonoid D := UniqueFactorizationMonoid.strongNormalizationMonoid
  let F := FractionRing D
  let e := presentation L s hi ht
  let u (g : SeqZ) : Fˣ := Units.map e.symm.toRingEquiv.toMonoidHom (monUnit K g)
  have umul (g h : SeqZ) : u (g + h) = u g * u h := by
    ext
    simp [u, monUnit, mon_add]
  let f : SeqZ →+ (D →₀ ℤ) := AddMonoidHom.mk' (fun g => divisor (D := D) (u g))
    (fun g h => by rw [umul, divisor_mul])
  obtain ⟨n, hn⟩ := finite_dependence f
  refine ⟨n, fun g hg => ?_⟩
  obtain ⟨v, hv⟩ := unit_of_divisor_zero (D := D) (u g) (hn g hg)
  obtain ⟨c, _, hc⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.mp v.isUnit
  rw [hc] at hv
  change algebraMap D F (algebraMap L D c) = e.symm (mon K g) at hv
  rw [← IsScalarTower.algebraMap_apply] at hv
  have hh := congrArg e hv
  rw [e.commutes, AlgEquiv.apply_symm_apply] at hh
  exact hh ▸ c.property

private def deleteCoord (m : ℕ) : SeqZ ≃+ ℤ × SeqZ where
  toFun g := (g m, fun i => if i < m then g i else g (i + 1))
  invFun x i := if i < m then x.2 i else if i = m then x.1 else x.2 (i - 1)
  left_inv g := by
    funext i
    dsimp
    split_ifs <;> congr 1 <;> omega
  right_inv x := by
    apply Prod.ext
    · simp
    · funext i
      dsimp
      split_ifs <;> congr 1 <;> omega
  map_add' g h := by
    apply Prod.ext
    · rfl
    funext i
    dsimp
    split <;> rfl

private def shear (m : ℕ) (w : ℕ → (Fin m → ℤ) →ₗ[ℤ] ℤ) : SeqZ ≃+ SeqZ where
  toFun g i := if i < m then g i else g i - w i (fun j => g j)
  invFun g i := if i < m then g i else g i + w i (fun j => g j)
  left_inv g := by funext i; dsimp; split_ifs <;> simp
  right_inv g := by funext i; dsimp; split_ifs <;> simp
  map_add' g h := by
    funext i
    dsimp
    split_ifs
    · rfl
    · change g i + h i - w i ((fun j : Fin m => g j) + (fun j : Fin m => h j)) = _
      rw [map_add]
      abel

/-- The coordinate rows of a finite family generate a Noetherian module.
Once their span stabilizes, a shear makes every later coordinate of the
family zero. Deleting one of these coordinates then fixes the family. -/
private theorem finite_split (s : Finset SeqZ) (n : ℕ) :
    ∃ e : SeqZ ≃+ ℤ × SeqZ,
      (∀ g ∈ s, e g = (0, g)) ∧ ∀ g, ∀ i < n, (e g).2 i = g i := by
  classical
  let row (i : ℕ) (g : s) := g.val i
  let chain : ℕ →o Submodule ℤ (s → ℤ) :=
    ⟨fun m => Submodule.span ℤ (row '' Set.Iio m),
      fun _ _ h => Submodule.span_mono (Set.image_mono (Set.Iio_subset_Iio h))⟩
  obtain ⟨k, hk⟩ := monotone_stabilizes_iff_noetherian.mpr
    (inferInstance : IsNoetherian ℤ (s → ℤ)) chain
  let m := max n k
  have hr (i : ℕ) : row i ∈ chain m := by
    rw [← hk m (le_max_right ..), hk (i + k + 1) (by omega)]
    exact Submodule.subset_span ⟨i, by change i < i + k + 1; omega, rfl⟩
  have represent (v : s → ℤ) (hv : v ∈ chain m) :
      ∃ w : (Fin m → ℤ) →ₗ[ℤ] ℤ, ∀ g : s, w (fun j => g.val j) = v g := by
    induction hv using Submodule.span_induction with
    | mem v hv =>
      obtain ⟨i, hi, rfl⟩ := hv
      exact ⟨LinearMap.proj (R := ℤ) (φ := fun _ : Fin m => ℤ) ⟨i, hi⟩, fun _ => rfl⟩
    | zero => exact ⟨0, fun _ => rfl⟩
    | add x y _ _ hx hy =>
      obtain ⟨a, ha⟩ := hx
      obtain ⟨b, hb⟩ := hy
      exact ⟨a + b, fun g => by simp [ha, hb]⟩
    | smul r x _ hx =>
      obtain ⟨a, ha⟩ := hx
      exact ⟨r • a, fun g => by simp [ha]⟩
  choose w hw using fun i => represent (row i) (hr i)
  let a := shear m w
  let e := (a.trans (deleteCoord m)).trans ((AddEquiv.refl ℤ).prodCongr a.symm)
  refine ⟨e, ?_, ?_⟩
  · intro g hg
    have hz (i : ℕ) (hi : m ≤ i) : a g i = 0 := by
      simpa [a, shear, if_neg (by omega : ¬ i < m), row] using
        sub_eq_zero.mpr (hw i ⟨g, hg⟩).symm
    apply Prod.ext
    · exact hz m le_rfl
    · apply a.injective
      change a (a.symm ((deleteCoord m (a g)).2)) = _
      rw [a.apply_symm_apply]
      funext i
      by_cases hi : i < m
      · simp [deleteCoord, hi]
      · simp [deleteCoord, hi, hz i (by omega), hz (i + 1) (by omega)]
  · intro g i hi
    have hi' : i < m := lt_of_lt_of_le hi (le_max_left ..)
    change a.symm ((deleteCoord m (a g)).2) i = g i
    simp [a, shear, deleteCoord, hi']

private def monGroup {K : Type*} [Field K] [Algebra GroupRing K] (B : Subfield K) :
    AddSubgroup SeqZ where
  carrier := {g | mon K g ∈ B}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by simpa only [Set.mem_ofPred_eq, mon_add] using B.mul_mem hx hy
  neg_mem' {g} hg := by
    have hh := mon_add K (-g) g
    simp only [neg_add_cancel, mon_zero] at hh
    change mon K (-g) ∈ B
    rw [eq_inv_of_mul_eq_one_left hh.symm]
    exact B.inv_mem hg

private def tailSet {K : Type*} [Field K] [Algebra GroupRing K] (n : ℕ) : Set K :=
  mon K '' {g | ∀ i < n, g i = 0}

private def headSet (K : Type*) [Field K] [Algebra GroupRing K] (n : ℕ) : Finset K := by
  classical
  exact (Finset.range n).image (fun j => mon K (Pi.single j 1))

private theorem head_tail_generate {K : Type*} [Field K] [Algebra GroupRing K]
    [IsFractionRing GroupRing K] (n : ℕ) (B : Subfield K) (ht : tailSet n ⊆ (B : Set K))
    (hh : ∀ x ∈ headSet K n, x ∈ B) (x : K) : x ∈ B := by
  classical
  apply mon_generates K B _ x
  intro g
  let a : SeqZ := ∑ j ∈ Finset.range n, g j • Pi.single j (1 : ℤ)
  have ha : a ∈ monGroup B := by
    apply (monGroup B).sum_mem
    intro j hj
    exact (monGroup B).zsmul_mem (hh _ (Finset.mem_image_of_mem _ hj)) _
  have hb : g - a ∈ monGroup B := by
    apply ht
    refine ⟨g - a, ?_, rfl⟩
    intro i hi
    change g i - a i = 0
    simp only [a, Finset.sum_apply, zsmul_eq_mul]
    rw [Finset.sum_eq_single i] <;> simp_all
  exact (sub_add_cancel g a) ▸ (monGroup B).add_mem hb ha

private theorem finite_monomials {K : Type*} [Field K] [Algebra GroupRing K]
    [IsFractionRing GroupRing K] (u : Finset K) :
    ∃ t : Finset SeqZ, ∀ x ∈ u, x ∈ Subfield.closure (mon K '' (t : Set SeqZ)) := by
  classical
  let A (t : Finset SeqZ) := Subfield.closure (mon K '' (t : Set SeqZ))
  have hm : Monotone A := fun _ _ h => Subfield.closure_mono (Set.image_mono h)
  have hd : Directed (· ≤ ·) A := hm.directed_le
  have hall (x : K) : ∃ t, x ∈ A t := by
    apply (Subfield.mem_iSup_of_directed hd).mp
    apply mon_generates K _ _ x
    intro g
    exact le_iSup A {g} (Subfield.subset_closure ⟨g, Finset.mem_singleton_self _, rfl⟩)
  choose t ht using hall
  exact ⟨u.biUnion t, fun x hx => hm (Finset.subset_biUnion_of_mem t hx) (ht x)⟩

/-- Adjoin to the tail the coefficients used to express the head generators
as rational functions. Algebraic independence lets us recover each constant
from a pair of corresponding polynomial coefficients. -/
private theorem finite_base_generators {K : Type*} [Field K] [Algebra GroupRing K]
    [IsFractionRing GroupRing K] (L : Subfield K) {ι : Type*} (s : ι → K)
    (hi : AlgebraicIndependent L s) (ht : IntermediateField.adjoin L (Set.range s) = ⊤)
    (n : ℕ) (hL : tailSet n ⊆ (L : Set K)) :
    ∃ U : Finset L, ∀ B : Subfield K, tailSet n ⊆ (B : Set K) →
      (∀ c ∈ U, (c : K) ∈ B) → L ≤ B := by
  classical
  let D := MvPolynomial ι L
  let F := FractionRing D
  let ev : D →+* K := (MvPolynomial.aeval s).toRingHom
  have inj : Function.Injective ev := algebraicIndependent_iff_injective_aeval.mp hi
  let e := presentation L s hi ht
  have rep (x : K) : ∃ p q : D, q ≠ 0 ∧ ev p / ev q = x := by
    obtain ⟨p, q, hq, he⟩ := IsFractionRing.div_surjective D (e.symm x)
    refine ⟨p, q, nonZeroDivisors.ne_zero hq, ?_⟩
    have hh := congrArg e he
    rw [map_div₀, e.apply_symm_apply] at hh
    have value (a : D) : e (algebraMap D F a) = ev a :=
      hi.aevalEquivField_algebraMap_apply_coe a
    exact (congrArg₂ (· / ·) (value p) (value q)).symm.trans hh
  choose p q hq hpq using rep
  let U := (headSet K n).biUnion fun x => (p x).coeffs ∪ (q x).coeffs
  refine ⟨U, fun B hT hU => ?_⟩
  let A := B.comap L.subtype
  let φ : MvPolynomial ι A →+* K := ev.comp (MvPolynomial.map A.subtype)
  have hφ : Function.Injective φ := inj.comp (MvPolynomial.map_injective _ A.subtype.injective)
  let f : FractionRing (MvPolynomial ι A) →+* K := IsFractionRing.lift hφ
  have val (r : MvPolynomial ι A) :
      f (algebraMap _ _ r) = ev (MvPolynomial.map A.subtype r) :=
    IsFractionRing.lift_algebraMap hφ r
  have const (c : A) : (c.val : K) ∈ f.fieldRange := by
    refine ⟨algebraMap (MvPolynomial ι A) _ (MvPolynomial.C c), ?_⟩
    rw [val, MvPolynomial.map_C]
    exact MvPolynomial.aeval_C _ _
  have full (x : K) : x ∈ f.fieldRange := by
    apply head_tail_generate n _ _ _ x
    · intro z hz
      exact const ⟨⟨z, hL hz⟩, hT hz⟩
    · intro y hy
      have hh {r : D} (hr : r.coeffs ⊆ U) : ev r ∈ f.fieldRange := by
        obtain ⟨r', he⟩ : r ∈ Set.range (MvPolynomial.map A.subtype) :=
          MvPolynomial.mem_range_map_iff_coeffs_subset.mpr fun c hc => ⟨⟨c, hU c (hr hc)⟩, rfl⟩
        exact ⟨algebraMap _ _ r', (val r').trans (congrArg ev he)⟩
      have hu : (p y).coeffs ∪ (q y).coeffs ⊆ U :=
        Finset.subset_biUnion_of_mem (fun z => (p z).coeffs ∪ (q z).coeffs) hy
      rw [← hpq y]
      exact f.fieldRange.div_mem (hh (Finset.subset_union_left.trans hu))
        (hh (Finset.subset_union_right.trans hu))
  intro x hx
  let c : L := ⟨x, hx⟩
  obtain ⟨z, hz⟩ := full x
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (MvPolynomial ι A) z
  rw [map_div₀, val, val] at hz
  have hb' := nonZeroDivisors.ne_zero hb
  have hbK : ev (MvPolynomial.map A.subtype b) ≠ 0 := (map_ne_zero_iff φ hφ).mpr hb'
  have he : MvPolynomial.map A.subtype a = MvPolynomial.C c * MvPolynomial.map A.subtype b := by
    apply inj
    rw [map_mul]
    rw [show ev (MvPolynomial.C c) = x from MvPolynomial.aeval_C _ c]
    exact (div_eq_iff hbK).mp hz
  obtain ⟨d, hd⟩ : ∃ d, b.coeff d ≠ 0 := by
    by_contra! h
    exact hb' (MvPolynomial.ext _ _ (by simpa using h))
  have hd' : ((b.coeff d : A) : L) ≠ 0 := Subtype.coe_ne_coe.mpr hd
  have coeff := congrArg (MvPolynomial.coeff d) he
  simp only [MvPolynomial.coeff_map, MvPolynomial.coeff_C_mul] at coeff
  have hmem : c ∈ A := by
    rw [← (div_eq_iff hd').mpr coeff]
    exact A.div_mem (a.coeff d).property (b.coeff d).property
  exact hmem

private def ratInclude {K : Type*} [Field K] (L : Subfield K) : RatFunc L →+* RatFunc K :=
  IsFractionRing.lift (g := (algebraMap (Polynomial K) (RatFunc K)).comp
    (Polynomial.mapRingHom L.subtype))
    ((RatFunc.algebraMap_injective K).comp (Polynomial.map_injective _ L.subtype.injective))

@[simp] private theorem ratInclude_C {K : Type*} [Field K] (L : Subfield K) (a : L) :
    ratInclude L (RatFunc.C a) = RatFunc.C (a : K) := by
  rw [← RatFunc.algebraMap_C, ratInclude, IsFractionRing.lift_algebraMap]
  simp

@[simp] private theorem ratInclude_X {K : Type*} [Field K] (L : Subfield K) :
    ratInclude L RatFunc.X = RatFunc.X := by
  rw [← RatFunc.algebraMap_X, ratInclude, IsFractionRing.lift_algebraMap]
  simp

private theorem stable_base {K : Type*} [Field K] [Algebra GroupRing K] [IsFractionRing GroupRing K]
    (L : Subfield K) {ι : Type*} (s : ι → K) (hi : AlgebraicIndependent L s)
    (ht : IntermediateField.adjoin L (Set.range s) = ⊤) : Nonempty (L ≃+* RatFunc L) := by
  classical
  obtain ⟨n, hn⟩ := tail_in_base L s hi ht
  have htL : tailSet n ⊆ (L : Set K) := by
    rintro _ ⟨g, hg, rfl⟩
    exact hn g hg
  obtain ⟨U, hU⟩ := finite_base_generators L s hi ht n htL
  obtain ⟨T, hT⟩ := finite_monomials (U.image L.subtype)
  obtain ⟨e, hfix, hprefix⟩ := finite_split T n
  obtain ⟨E, hE⟩ := splitEquiv_exists K e
  have fixed (v : L) (hv : v ∈ U) : E (v : K) = RatFunc.C (v : K) := by
    apply RingHom.eqOn_field_closure (f := E.toRingHom) (g := RatFunc.C) _
      (hT v (Finset.mem_image_of_mem L.subtype hv))
    rintro _ ⟨g, hg, rfl⟩
    simp [hE, hfix g hg]
  have hback (p : ℤ × SeqZ) (i : ℕ) (hi : i < n) :
      e.symm p i = p.2 i := by
    simpa using (hprefix (e.symm p) i hi).symm
  let j := ratInclude L
  have cmem (v : K) (hv : v ∈ L) : RatFunc.C v ∈ j.fieldRange :=
    ⟨RatFunc.C (⟨v, hv⟩ : L), ratInclude_C ..⟩
  have xmem : RatFunc.X ∈ j.fieldRange := ⟨RatFunc.X, ratInclude_X L⟩
  have forward : L ≤ j.fieldRange.comap E.toRingHom := by
    apply hU
    · rintro _ ⟨g, hg, rfl⟩
      change E (mon K g) ∈ j.fieldRange
      rw [hE]
      apply j.fieldRange.mul_mem _ (j.fieldRange.zpow_mem xmem _)
      exact cmem _ (hn _ fun i hi => (hprefix g i hi).trans (hg i hi))
    · intro v hv
      change E (v : K) ∈ j.fieldRange
      rw [fixed v hv]
      exact cmem _ v.property
  have revC : L ≤ (L.comap E.symm.toRingHom).comap RatFunc.C := by
    apply hU
    · rintro _ ⟨g, hg, rfl⟩
      have hh : E (mon K (e.symm (0, g))) = RatFunc.C (mon K g) := by simp [hE]
      change E.symm (RatFunc.C (mon K g)) ∈ L
      rw [← hh, E.symm_apply_apply]
      exact hn _ fun i hi => (hback (0, g) i hi).trans (hg i hi)
    · intro v hv
      change E.symm (RatFunc.C (v : K)) ∈ L
      rw [← fixed v hv, E.symm_apply_apply]
      exact v.property
  have reverse (z : RatFunc L) : E.symm (j z) ∈ L := by
    apply ratFunc_generates (L.comap (E.symm.toRingHom.comp j)) _ _ z
    · intro v
      change E.symm (ratInclude L (RatFunc.C v)) ∈ L
      rw [ratInclude_C]
      exact revC v.property
    · change E.symm (ratInclude L RatFunc.X) ∈ L
      have hh : E (mon K (e.symm (1, 0))) = RatFunc.X := by simp [hE]
      rw [ratInclude_X, ← hh, E.symm_apply_apply]
      exact hn _ fun i hi => hback (1, 0) i hi
  let f := E.toRingHom.comp L.subtype
  have ranges : f.fieldRange = j.fieldRange := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      exact forward v.property
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨_, reverse z⟩, E.apply_symm_apply _⟩
  exact ⟨(f.rangeRestrictFieldEquiv.trans (RingEquiv.subfieldCongr ranges)).trans
    j.rangeRestrictFieldEquiv.symm⟩

universe u

private abbrev LiftedField := ULift.{u} (FractionRing GroupRing)

private instance : IsFractionRing GroupRing LiftedField.{u} :=
  IsFractionRing.of_algEquiv ULift.algEquiv.symm

end Counter89819

open Counter89819 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_89819.main) := by
  intro claim
  obtain ⟨L, _, hn, ι, s, hi, ht⟩ :=
    claim LiftedField ⟨(splitEquiv_exists LiftedField (deleteCoord 0)).choose⟩
  exact hn (stable_base L s hi ht)

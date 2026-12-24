import OMAStatements.S_mo_459687
set_option maxHeartbeats 800000 in
lemma mo_smooth (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] :
    ∃ b : A, b ≠ 0 ∧ ∀ (p : Ideal A) [p.IsPrime], b ∉ p → Algebra.IsSmoothAt k p := by
  have : Algebra.FinitePresentation k A :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have h : Algebra.IsSmoothAt k (⊥ : Ideal A) := by
    have : IsFractionRing A (Localization.AtPrime (⊥ : Ideal A)) := by
      simpa [Ideal.primeCompl_bot] using Localization.isLocalization (M := (⊥ : Ideal A).primeCompl)
    let : Field (Localization.AtPrime (⊥ : Ideal A)) := IsFractionRing.toField A
    have : Algebra.EssFiniteType A (Localization.AtPrime (⊥ : Ideal A)) :=
      .of_isLocalization _ (⊥ : Ideal A).primeCompl
    have : Algebra.EssFiniteType k (Localization.AtPrime (⊥ : Ideal A)) := .comp _ A _
    exact Algebra.FormallySmooth.of_perfectField
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hb, hsub⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show (⟨⊥, inferInstance⟩ : PrimeSpectrum A) ∈ Algebra.smoothLocus k A from h)
      Algebra.isOpen_smoothLocus
  refine ⟨b, ?_, fun p hp hbp ↦ @hsub ⟨p, hp⟩ ((PrimeSpectrum.mem_basicOpen b ⟨p, hp⟩).mpr hbp)⟩
  intro e
  subst b
  exact (PrimeSpectrum.mem_basicOpen 0 _).mp hb (Ideal.zero_mem _)
/- 在 y = 0 的直线上 x 取遍基域。若 y 在 k(x) 上代数，清分母会得到
一个非零的一元多项式 q，使 q(x) 属于 (y)，这与基域无限矛盾。 -/
open Polynomial in
set_option maxHeartbeats 800000 in
lemma mo_trans (k A : Type) [Field k] [Infinite k] [CommRing A] [IsDomain A] [Algebra k A]
    (x y : A) (hy : y ≠ 0) (h : ∀ t : k, ∃ f : A →ₐ[k] k, f x = t ∧ f y = 0) :
    Transcendental (IntermediateField.adjoin k ({algebraMap A (FractionRing A) x} :
      Set (FractionRing A))) (algebraMap A (FractionRing A) y) := by
  let i : A →ₐ[k] FractionRing A := IsScalarTower.toAlgHom k A (FractionRing A)
  have hi : Function.Injective i := IsFractionRing.injective A (FractionRing A)
  change Transcendental (IntermediateField.adjoin k {i x}) (i y)
  rw [IntermediateField.transcendental_adjoin_iff]
  intro ha
  have hiy : i y ≠ 0 := fun e => hy (hi (e.trans (map_zero i).symm))
  obtain ⟨z, hz, b, hb, e⟩ := ha.exists_nonzero_eq_adjoin_mul
    (mem_nonZeroDivisors_of_ne_zero hiy)
  have hz' : z ∈ i.range := by
    clear e
    induction hz using Algebra.adjoin_induction with
    | mem a ha =>
      obtain rfl : a = i y := ha
      exact ⟨y, rfl⟩
    | algebraMap r =>
      obtain ⟨p, hp⟩ := Algebra.adjoin_eq_exists_aeval k (i x) r
      exact ⟨aeval x p, (aeval_algHom_apply i x p).symm.trans hp⟩
    | add _ _ _ _ u v => exact i.range.add_mem u v
    | mul _ _ _ _ u v => exact i.range.mul_mem u v
  obtain ⟨a, rfl⟩ := hz'
  obtain ⟨q, hq⟩ := Algebra.adjoin_eq_exists_aeval k (i x) b
  have eq : y * a = aeval x q := by
    apply hi
    rw [map_mul, ← aeval_algHom_apply, hq]
    exact e
  have hq0 : q = 0 := by
    apply Polynomial.funext
    intro t
    obtain ⟨f, hx, hfy⟩ := h t
    rw [eval_zero, ← coe_aeval_eq_eval, ← hx, aeval_algHom_apply, ← eq, map_mul, hfy, zero_mul]
  apply hb
  apply Subtype.ext
  rw [hq0, map_zero] at hq
  exact hq.symm

/- 若相对微分全为零，本质有限型的域扩张将是非分歧的，因而是有限扩张。 -/
private lemma mo_field_deriv (F K : Type) [Field F] [Field K] [Algebra F K]
    [Algebra.EssFiniteType F K] (w : K) (hw : Transcendental F w) :
    ∃ (d : Derivation F K K) (z : K), d z ≠ 0 := by
  classical
  have hd : ∃ z, KaehlerDifferential.D F K z ≠ 0 := by
    by_contra! h
    have : Subsingleton (KaehlerDifferential F K) := by
      suffices (⊤ : Submodule K (KaehlerDifferential F K)) ≤ ⊥ from
        (subsingleton_iff_forall_eq 0).mpr fun y ↦ this trivial
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_le]
      rintro _ ⟨z, rfl⟩
      exact h z
    have : Algebra.FormallyUnramified F K := ⟨inferInstance⟩
    have : Module.Finite F K :=
      Algebra.FormallyUnramified.finite_of_free (R := F) (S := K)
    exact hw (Algebra.IsIntegral.isIntegral (R := F) w).isAlgebraic
  obtain ⟨z, hz⟩ := hd
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero K hz
  exact ⟨f.compDer (KaehlerDifferential.D F K), z, hf⟩

set_option maxHeartbeats 800000 in
private lemma mo_clear_deriv (k A K : Type) [Field k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] [Field K] [Algebra k K]
    [Algebra A K] [IsScalarTower k A K] [IsFractionRing A K]
    (x : A) (d : Derivation k K K) (hx : d (algebraMap A K x) = 0)
    (z : K) (hz : d z ≠ 0) : ∃ D : Derivation k A A, D x = 0 ∧ D ≠ 0 := by
  classical
  let g := d.compAlgebraMap A
  obtain ⟨s, hs⟩ := Algebra.FiniteType.out (R := k) (A := A)
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors A) s g
  let e : Derivation k A K := (b : A) • g
  have hi (a : A) : IsLocalization.IsInteger A (e a) := by
    have ha : a ∈ Algebra.adjoin k (s : Set A) := by rw [hs]; trivial
    induction ha using Algebra.adjoin_induction with
    | mem u hu => exact hb u hu
    | algebraMap r => rw [e.map_algebraMap]; exact IsLocalization.isInteger_zero
    | add u v _ _ hu hv => rw [map_add]; exact IsLocalization.isInteger_add hu hv
    | mul u v _ _ hu hv =>
      rw [e.leibniz]
      exact IsLocalization.isInteger_add (IsLocalization.isInteger_smul hv)
        (IsLocalization.isInteger_smul hu)
  have hi' (a : A) : ∃ t : A, algebraMap A K t = e a := hi a
  choose f hf using hi'
  have inj := IsFractionRing.injective A K
  let D : Derivation k A A :=
    { toFun := f
      map_add' := by
        intro u v
        apply inj
        rw [map_add, hf, hf, hf, map_add]
      map_smul' := by
        intro r u
        change f (r • u) = r • f u
        apply inj
        rw [hf, e.map_smul, ← hf, Algebra.smul_def, Algebra.smul_def,
          map_mul, IsScalarTower.algebraMap_apply k A K]
      map_one_eq_zero' := by
        change f 1 = 0
        apply inj
        rw [hf, map_zero, e.map_one_eq_zero]
      leibniz' := by
        intro u v
        change f (u * v) = u • f v + v • f u
        apply inj
        rw [smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hf, hf, hf,
          e.leibniz, Algebra.smul_def, Algebra.smul_def] }
  refine ⟨D, ?_, ?_⟩
  · change f x = 0
    apply inj
    rw [hf, map_zero]
    change (b : A) • d (algebraMap A K x) = 0
    rw [hx, smul_zero]
  · intro hD
    have hall (a : A) : d (algebraMap A K a) = 0 := by
      have hfa : f a = 0 := Derivation.congr_fun hD a
      have he := (hf a).symm
      rw [hfa, map_zero] at he
      change (b : A) • d (algebraMap A K a) = 0 at he
      rw [Algebra.smul_def] at he
      exact (mul_eq_zero.mp he).resolve_left
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.property)
    obtain ⟨u, v, _, rfl⟩ := IsFractionRing.div_surjective A z
    exact hz (by rw [d.leibniz_div, hall, hall, smul_zero, smul_zero, sub_zero, smul_zero])

set_option maxHeartbeats 800000 in
lemma mo_deriv (k A : Type) [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A]
    [Algebra k A] [Algebra.FiniteType k A] (x y : A)
    (hy : Transcendental
      (IntermediateField.adjoin k ({algebraMap A (FractionRing A) x} : Set (FractionRing A)))
      (algebraMap A (FractionRing A) y)) :
    ∃ D : Derivation k A A, D x = 0 ∧ D ≠ 0 := by
  let K := FractionRing A
  let F := IntermediateField.adjoin k ({algebraMap A K x} : Set K)
  have : Algebra.EssFiniteType k K := by
    have : Algebra.EssFiniteType A K :=
      Algebra.EssFiniteType.of_isLocalization K (nonZeroDivisors A)
    exact Algebra.EssFiniteType.comp k A K
  have : Algebra.EssFiniteType F K := Algebra.EssFiniteType.of_comp k F K
  obtain ⟨d, z, hz⟩ := mo_field_deriv F K (algebraMap A K y) hy
  refine mo_clear_deriv k A K x (d.restrictScalars k) ?_ z hz
  exact d.map_algebraMap (⟨algebraMap A K x, IntermediateField.subset_adjoin k _
    (Set.mem_singleton _)⟩ : F)


open OMA.S_mo_459687 Polynomial

section
variable {k A : Type} [Field k] [IsAlgClosed k] [CommRing A] [IsDomain A] [Algebra k A]

omit [IsAlgClosed k] [IsDomain A] in
private lemma mo_test (p : Ideal A) [hp : p.IsPrime] (D : Derivation k A A)
    (h : A) (hh : h ∈ p) (hd : D h ∉ p) (s : A) (hs : s ∉ p) : s * h ∉ p ^ 2 := by
  rw [pow_two]
  intro he
  have he' : D (s * h) ∈ p := by
    refine Submodule.mul_induction_on (C := fun a => D a ∈ p) he ?_ ?_
    · intro a ha b hb
      rw [D.leibniz, smul_eq_mul, smul_eq_mul]
      exact p.add_mem (p.mul_mem_right _ ha) (p.mul_mem_right _ hb)
    · intro a b ha hb
      rw [map_add]
      exact p.add_mem ha hb
  rw [D.leibniz, smul_eq_mul, smul_eq_mul] at he'
  exact hd ((hp.mem_or_mem ((p.add_mem_iff_left (p.mul_mem_right _ hh)).mp he')).resolve_left hs)

private lemma mo_min [IsNoetherianRing A] {p : Ideal A} [p.IsPrime] (hp : p.height ≤ 1)
    {a : A} (ha : a ≠ 0) (hm : a ∈ p) : p ∈ (Ideal.span {a}).minimalPrimes :=
  Ideal.mem_minimalPrimes_of_height_le (p.span_singleton_le_iff_mem.mpr hm)
    (hp.trans (Ideal.one_le_height_span_singleton_of_mem_nonZeroDivisors
      (mem_nonZeroDivisors_of_ne_zero ha)))

/- 选 g 同时避开 D 的核和 (x) 的所有极小素理想。对 h = g + c x，
D h = D g。光滑开集之外或 D g 消失处的每个余维一分支至多排除一个 c。 -/
set_option maxHeartbeats 800000 in
private lemma mo_pencil [Algebra.FiniteType k A] (V : Submodule k A)
    (hV : Algebra.adjoin k (V : Set A) = ⊤)
    (x : A) (hx : x ∈ V) (hx0 : x ≠ 0)
    (D : Derivation k A A) (hDx : D x = 0) (hD : D ≠ 0)
    (hv : ∀ p ∈ (Ideal.span {x}).minimalPrimes, ∃ a ∈ V, a ∉ p) :
    ∃ h ∈ V, h ≠ 0 ∧ SimpleSection k A h := by
  classical
  have := Algebra.FiniteType.isNoetherianRing k A
  let S := (Ideal.span {x}).minimalPrimes
  have : Finite S := (Ideal.span {x}).finite_minimalPrimes_of_isNoetherianRing
  let bad : Option S → Submodule k V
    | none => (LinearMap.ker D.toLinearMap).comap V.subtype
    | some p => (p.val.restrictScalars k).comap V.subtype
  have hb : ∀ i, bad i ≠ ⊤ := by
    rintro (_ | p) e
    · apply hD
      apply Derivation.ext_of_adjoin_eq_top _ hV
      intro a ha
      exact show (⟨a, ha⟩ : V) ∈ bad none from e.symm ▸ Submodule.mem_top
    · obtain ⟨a, ha, ha'⟩ := hv p.val p.property
      exact ha' (show (⟨a, ha⟩ : V) ∈ bad (some p) from e.symm ▸ Submodule.mem_top)
  obtain ⟨g, hg⟩ := Submodule.exists_forall_notMem_of_forall_ne_top bad hb
  have hdg : D g.val ≠ 0 := hg none
  obtain ⟨b, hb0, hsm⟩ := mo_smooth k A
  let T := (Ideal.span {b * D g.val}).minimalPrimes
  have ht : T.Finite := Ideal.finite_minimalPrimes_of_isNoetherianRing A _
  let E (p : Ideal A) := {c : k | g.val + c • x ∈ p}
  have he : ∀ p ∈ T, (E p).Finite := by
    intro p hp
    have := hp.isPrime
    have hp1 := Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp
    apply Set.Subsingleton.finite
    intro c hc d hd
    change g.val + c • x ∈ p at hc
    change g.val + d • x ∈ p at hd
    by_contra hne
    have hm : (c - d) • x ∈ p := by
      rw [sub_smul, ← add_sub_add_left_eq_sub (c • x) (d • x) g.val]
      exact p.sub_mem hc hd
    have hxp : x ∈ p := ((p.restrictScalars k).smul_mem_iff (sub_ne_zero.mpr hne)).mp hm
    exact hg (some ⟨p, mo_min hp1 hx0 hxp⟩)
      ((p.add_mem_iff_left ((p.restrictScalars k).smul_mem c hxp)).mp hc)
  obtain ⟨c, hc⟩ := (ht.biUnion he).exists_notMem
  let h := g.val + c • x
  have dh : D h = D g.val := by simp [h, hDx]
  refine ⟨h, V.add_mem g.property (V.smul_mem c hx), fun e => hdg ?_, ?_⟩
  · rw [← dh, e, map_zero]
  intro p hp
  have := hp.isPrime
  have hm := p.span_singleton_le_iff_mem.mp hp.le
  have hn : b * D g.val ∉ p := by
    intro hz
    exact hc (Set.mem_biUnion (mo_min
      (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
      (mul_ne_zero hb0 hdg) hz) hm)
  refine ⟨hp.isPrime, hsm p (fun e => hn (p.mul_mem_right _ e)), mo_test p D h hm ?_⟩
  rw [dh]
  exact fun e => hn (p.mul_mem_left _ e)
end

private lemma mo_point (k B : Type) [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] [Algebra.FiniteType k B] (x : B) (hx : x ≠ 0) :
    ∃ Q : B →ₐ[k] k, Q x ≠ 0 := by
  have : IsJacobsonRing B := isJacobsonRing_of_finiteType (A := k)
  by_contra! h
  apply hx
  change x ∈ (⊥ : Ideal B)
  rw [← Ideal.radical_bot_of_isReduced, Ideal.radical_eq_jacobson]
  apply Ideal.mem_sInf.mpr
  rintro m ⟨_, hm⟩
  let := Ideal.Quotient.field m
  have := finite_of_finite_type_of_isJacobsonRing k (B ⧸ m)
  let f : (B ⧸ m) →ₐ[k] k := IsAlgClosed.lift
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  exact f.injective ((h (f.comp (Ideal.Quotient.mkₐ k m))).trans (map_zero f).symm)

/- 径向直线的核严格包含于锥顶的极大理想。先推出 W 至少二维，
再用过 P 的非零线性形式证明直线的核非零，故 W 至少三维。 -/
set_option maxHeartbeats 800000 in
private lemma mo_coords {k B : Type} [Field k] [IsAlgClosed k] [CommRing B] [IsDomain B]
    [Algebra k B] (W : Submodule k B) (hW : W.FG) (gen : Algebra.adjoin k (W : Set B) = ⊤)
    (scale : ∀ Q : B →ₐ[k] k, ∃ L : B →ₐ[k] k[X], ∀ w ∈ W, L w = C (Q w) * X)
    (dim : ringKrullDim B < Module.finrank k W)
    (P : B →ₐ[k] k) (nz : ∃ z ∈ W, P z ≠ 0) :
    ∃ (Q : B →ₐ[k] k) (x y : B), x ∈ through W P ∧ y ∈ through W P ∧
      Q x = 1 ∧ Q y = 0 ∧ y ≠ 0 := by
  have : Module.Finite k W := Module.Finite.of_fg hW
  have : Algebra.FiniteType k B := by
    obtain ⟨s, hs⟩ := hW
    exact ⟨s, by rw [← Algebra.adjoin_span, hs, gen]⟩
  obtain ⟨z, hz, hpz⟩ := nz
  obtain ⟨L, hl⟩ := scale P
  let O := (aeval (0 : k)).comp L
  have := RingHom.ker_isPrime L
  have := RingHom.ker_isPrime O
  have lt : RingHom.ker L < RingHom.ker O := by
    refine lt_of_le_not_ge (fun a ha => RingHom.mem_ker.mpr ?_) ?_
    · rw [AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero]
    · intro h
      have e : z ∈ RingHom.ker O := RingHom.mem_ker.mpr (by
        rw [AlgHom.comp_apply, hl z hz, map_mul, aeval_X, mul_zero])
      exact (mul_ne_zero (C_ne_zero.mpr hpz) X_ne_zero)
        ((hl z hz).symm.trans (RingHom.mem_ker.mp (h e)))
  have bd : (RingHom.ker L).height + 1 < (Module.finrank k W : ℕ∞) := by
    apply lt_of_le_of_lt (Ideal.height_add_one_le_of_lt_of_isPrime lt)
    rw [← WithBot.coe_lt_coe, WithBot.coe_natCast]
    exact lt_of_le_of_lt Ideal.height_le_ringKrullDim_of_isPrime dim
  have d1 : 1 < Module.finrank k W := by
    exact_mod_cast lt_of_le_of_lt (le_add_self : (1 : ℕ∞) ≤ (RingHom.ker L).height + 1) bd
  let F := P.toLinearMap.comp W.subtype
  obtain ⟨x, hx, hx0⟩ := (LinearMap.ker F).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simpa using d1))
  have hpx : P x = 0 := hx
  have hx' : x.val ≠ 0 := fun e => hx0 (Subtype.ext e)
  have pos : 1 ≤ (RingHom.ker L).height := by
    rw [Order.one_le_iff_ne_zero, Ne, Ideal.height_eq_zero_iff_eq_bot]
    intro e
    have m : x.val ∈ RingHom.ker L := RingHom.mem_ker.mpr (by
      rw [hl _ x.property, hpx, map_zero, zero_mul])
    exact hx' (show x.val ∈ (⊥ : Ideal B) from e ▸ m)
  have d2 : 2 < Module.finrank k W := by
    have h2 : (2 : ℕ∞) < Module.finrank k W := by
      rw [one_add_one_eq_two.symm]
      exact lt_of_le_of_lt (add_le_add_left pos _) bd
    exact_mod_cast h2
  obtain ⟨Q, hq⟩ := mo_point k B x.val hx'
  let G := F.prod (Q.toLinearMap.comp W.subtype)
  obtain ⟨y, hy, hy0⟩ := (LinearMap.ker G).ne_bot_iff.mp
    (LinearMap.ker_ne_bot_of_finrank_lt (by simpa [Module.finrank_prod] using d2))
  have e : (P y, Q y) = (0, 0) := hy
  refine ⟨Q, (Q x)⁻¹ • x.val, y.val, (through W P).smul_mem _ ⟨x.property, hpx⟩,
    ⟨y.property, (Prod.mk.inj e).1⟩, ?_, (Prod.mk.inj e).2, fun h => hy0 (Subtype.ext h)⟩
  rw [map_smul, smul_eq_mul, inv_mul_cancel₀ hq]

/- 若 (x) 的某个极小素理想包含全部线性形式，则它包含径向直线的核。
该核含非零的 y，却不含 x，与主理想定理矛盾。 -/
set_option maxHeartbeats 800000 in
private lemma mo_vertex {k A : Type} [Field k] [CommRing A] [IsDomain A] [Algebra k A]
    [IsNoetherianRing A] (V : Submodule k A) (hV : Algebra.adjoin k (V : Set A) = ⊤)
    (L : A →ₐ[k] k[X]) (hL : ∀ a ∈ V, aeval (0 : k) (L a) = 0)
    (x y : A) (hx : L x = X) (hy : L y = 0) (hy0 : y ≠ 0) (hyV : y ∈ V) :
    ∀ p ∈ (Ideal.span {x}).minimalPrimes, ∃ a ∈ V, a ∉ p := by
  intro p hp
  have := hp.isPrime
  by_contra! h
  have eq : Ideal.Quotient.mkₐ k p =
      (Algebra.ofId k (A ⧸ p)).comp ((aeval (0 : k)).comp L) := by
    apply AlgHom.ext_of_adjoin_eq_top hV
    intro a ha
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL a ha, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (h a ha)
  have sub : RingHom.ker L ≤ p := by
    intro a ha
    apply Ideal.Quotient.eq_zero_iff_mem.mp
    change Ideal.Quotient.mkₐ k p a = 0
    rw [eq, AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp ha, map_zero, map_zero]
  have hm := mo_min (Ideal.height_le_one_of_isPrincipal_of_mem_minimalPrimes _ _ hp)
    hy0 (h y hyV)
  have le : p ≤ RingHom.ker L := hm.2
    ⟨RingHom.ker_isPrime L, (RingHom.ker L).span_singleton_le_iff_mem.mpr (RingHom.mem_ker.mpr hy)⟩ sub
  exact X_ne_zero (hx.symm.trans (RingHom.mem_ker.mp
    (le (p.span_singleton_le_iff_mem.mp hp.le))))

set_option maxHeartbeats 800000 in
theorem OMA.solution : type_of% @OMA.S_mo_459687.main := by
  intro k B _ _ _ _ _ W hW gen scale dim P nz _
  obtain ⟨Q, x, y, hx, hy, hqx, hqy, hy0⟩ := mo_coords W hW gen scale dim P nz
  obtain ⟨l, hl⟩ := scale Q
  let U := through W P
  let A := Algebra.adjoin k (U : Set B)
  have : Algebra.FiniteType k A := by
    apply A.fg_iff_finiteType.mp
    obtain ⟨s, hs⟩ := hW.of_le (show U ≤ W from inf_le_left)
    exact ⟨s, by unfold A; rw [← hs, Algebra.adjoin_span]⟩
  let V := U.comap A.val.toLinearMap
  have hV : Algebra.adjoin k (V : Set A) = ⊤ := Algebra.adjoin_adjoin_coe_preimage
  let a : A := ⟨x, Algebra.subset_adjoin hx⟩
  let b : A := ⟨y, Algebra.subset_adjoin hy⟩
  let L := l.comp A.val
  have ha : L a = X := by change l x = X; rw [hl x hx.1, hqx, map_one, one_mul]
  have hb : L b = 0 := by change l y = 0; rw [hl y hy.1, hqy, map_zero, zero_mul]
  have ha0 : a ≠ 0 := fun e => X_ne_zero (ha.symm.trans (by rw [e, map_zero]))
  have hb0 : b ≠ 0 := fun e => hy0 (congrArg Subtype.val e)
  have hL : ∀ u ∈ V, aeval (0 : k) (L u) = 0 := by
    intro u hu
    change (u : B) ∈ through W P at hu
    change aeval (0 : k) (l (u : B)) = 0
    rw [hl _ hu.1, map_mul, aeval_X, mul_zero]
  obtain ⟨D, hDa, hD⟩ := mo_deriv k A a b (mo_trans k A a b hb0 (by
    intro t
    exact ⟨(aeval t).comp L, by rw [AlgHom.comp_apply, ha, aeval_X],
      by rw [AlgHom.comp_apply, hb, map_zero]⟩))
  have := Algebra.FiniteType.isNoetherianRing k A
  exact mo_pencil V hV a hx ha0 D hDa hD (mo_vertex V hV L hL a b ha hb hb0 hy)

import OMAStatements.S_mo_159648

-- Problem: Iterated extensions of quotients of vector bundles
-- Upstream: formal-conjectures statements/mo-159648.lean:0 (declaration OMA.S_mo_159648.main)
-- Credit: @qadmium (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-!
The statement is false. Let k be a field, let V be the total space of two copies of the
tautological line bundle on the projective line, and let U be the spectrum of its ring of
global functions (the cone x * w = y * z). The scheme X is V glued with U along the complement W
of the zero section. Vector bundles on X have sections over the two charts of V which are spanned
by compatible pairs (Hartogs on U). This property passes to tensor products, quotients and
extensions, and it fails for the ideal sheaf of the origin of one chart.
-/

universe u

namespace OMA.Aux

/-- Exponents with a natural third coordinate. -/
abbrev M3 := ℕ × ℕ × ℕ

/-- Exponents with an integer third coordinate. -/
abbrev ML := ℕ × ℕ × ℤ

def incl : M3 →+ ML where
  toFun m := (m.1, m.2.1, (m.2.2 : ℤ))
  map_zero' := rfl
  map_add' a b := by ext <;> simp

lemma incl_inj : Function.Injective incl := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simpa [incl] using h

def flipE : ML ≃+ ML where
  toFun m := (m.1, m.2.1, (m.1 : ℤ) + m.2.1 - m.2.2)
  invFun m := (m.1, m.2.1, (m.1 : ℤ) + m.2.1 - m.2.2)
  left_inv m := by ext <;> simp
  right_inv m := by ext <;> simp
  map_add' a b := by
    ext
    · simp
    · simp
    · simp
      ring

variable (k : Type u) [Field k]

abbrev RR := AddMonoidAlgebra k M3

abbrev LL := AddMonoidAlgebra k ML

noncomputable def io : RR k →+* LL k := AddMonoidAlgebra.mapDomainRingHom k incl

noncomputable def ta : LL k ≃+* LL k := AddMonoidAlgebra.mapDomainRingEquiv k flipE

variable {k}

lemma io_coeff (a : RR k) (m : M3) : (io k a).coeff (incl m) = a.coeff m :=
  Finsupp.mapDomain_apply incl_inj _ _

lemma io_coeff_not (a : RR k) (n : ML) (h : n ∉ Set.range incl) : (io k a).coeff n = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ h

lemma io_single (m : M3) (r : k) : io k (AddMonoidAlgebra.single m r) =
    AddMonoidAlgebra.single (incl m) r := AddMonoidAlgebra.mapDomain_single

lemma ta_single (m : ML) (r : k) : ta k (AddMonoidAlgebra.single m r) =
    AddMonoidAlgebra.single (flipE m) r := AddMonoidAlgebra.mapDomainRingEquiv_single _ _ _

lemma ta_coeff (x : LL k) (n : ML) : (ta k x).coeff n = x.coeff (flipE.symm n) := by
  rw [ta, AddMonoidAlgebra.coeff_mapDomainRingEquiv]
  rfl

lemma io_inj : Function.Injective (io k) := AddMonoidAlgebra.mapDomain_injective incl_inj

lemma ta_ta (x : LL k) : ta k (ta k x) = x := by
  ext n
  rw [ta_coeff, ta_coeff]
  congr 1
  exact flipE.symm.left_inv n

lemma glue_coeff {a b : RR k} (h : io k a = ta k (io k b)) (i j c : ℕ) :
    a.coeff (i, j, c) = (io k b).coeff (i, j, (i : ℤ) + j - c) := by
  rw [← io_coeff, h, ta_coeff]
  rfl

lemma glue_zero {a b : RR k} (h : io k a = ta k (io k b)) : a.coeff 0 = b.coeff 0 := by
  have h1 := glue_coeff h 0 0 0
  have h2 := io_coeff b 0
  have h3 : a.coeff (0, 0, 0) = b.coeff 0 := by
    rw [h1, ← h2]
    rfl
  exact h3

lemma glue_le {a b : RR k} (h : io k a = ta k (io k b)) (m : M3) (hm : a.coeff m ≠ 0) :
    m.2.2 ≤ m.1 + m.2.1 := by
  obtain ⟨i, j, c⟩ := m
  by_contra hc
  apply hm
  rw [glue_coeff h, io_coeff_not]
  rintro ⟨⟨i', j', c'⟩, h'⟩
  simp only [incl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk.injEq] at h'
  simp only at hc
  omega

lemma split_alg (c : LL k) : ∃ a b : RR k, c = io k a + ta k (io k b) := by
  induction c using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨a, b, rfl⟩ := hx
    obtain ⟨a', b', rfl⟩ := hy
    refine ⟨a + a', b + b', ?_⟩
    rw [map_add, map_add, map_add]
    abel
  | single m r =>
    obtain ⟨i, j, c⟩ := m
    by_cases hc : 0 ≤ c
    · refine ⟨AddMonoidAlgebra.single (i, j, c.toNat) r, 0, ?_⟩
      rw [io_single, map_zero, map_zero, add_zero]
      congr 1
      simp [incl, hc]
    · refine ⟨0, AddMonoidAlgebra.single (i, j, ((i : ℤ) + j - c).toNat) r, ?_⟩
      rw [io_single, ta_single, map_zero, zero_add]
      congr 1
      simp only [incl, flipE, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.coe_mk, Equiv.coe_fn_mk,
        Prod.mk.injEq, true_and]
      omega

variable (k)

noncomputable def eP : RR k := AddMonoidAlgebra.single (1, 0, 0) 1

noncomputable def eQ : RR k := AddMonoidAlgebra.single (0, 1, 0) 1

noncomputable def eT : RR k := AddMonoidAlgebra.single (0, 0, 1) 1

variable {k}

lemma eP_pow (n : ℕ) : eP k ^ n = AddMonoidAlgebra.single (n, 0, 0) 1 := by
  rw [eP, AddMonoidAlgebra.single_pow]
  simp

lemma eQ_pow (n : ℕ) : eQ k ^ n = AddMonoidAlgebra.single (0, n, 0) 1 := by
  rw [eQ, AddMonoidAlgebra.single_pow]
  simp

lemma eT_pow (n : ℕ) : eT k ^ n = AddMonoidAlgebra.single (0, 0, n) 1 := by
  rw [eT, AddMonoidAlgebra.single_pow]
  simp

instance noeth_RR : IsNoetherianRing (RR k) := Algebra.FiniteType.isNoetherianRing k _

lemma dvd_of_coeff (a : RR k) (g : M3) (h : ∀ m : M3, (¬ ∃ d, m = g + d) → a.coeff m = 0) :
    ∃ c : RR k, a = c * AddMonoidAlgebra.single g 1 := by
  have h1 : AddMonoidAlgebra.of' k M3 g ∣ a := by
    rw [AddMonoidAlgebra.of'_dvd_iff_modOf_eq_zero]
    ext m
    by_cases hm : ∃ d, m = g + d
    · rw [AddMonoidAlgebra.coeff_modOf_of_exists_add _ _ _ hm]
      rfl
    · rw [AddMonoidAlgebra.coeff_modOf_of_not_exists_add _ _ _ hm, h m hm]
      rfl
  obtain ⟨c, hc⟩ := h1
  exact ⟨c, by rw [hc, mul_comm]; rfl⟩

lemma coprime_PQ (a b : RR k) (n m : ℕ) (h : a * eQ k ^ m = b * eP k ^ n) :
    ∃ c, a = c * eP k ^ n := by
  rw [eP_pow]
  refine dvd_of_coeff a (n, 0, 0) fun ⟨i, j, l⟩ hd ↦ ?_
  have h1 : (a * eQ k ^ m).coeff (i, j + m, l) = a.coeff (i, j, l) := by
    rw [eQ_pow, AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := (i, j, l)), mul_one]
    rintro ⟨i', j', l'⟩ -
    simp
  rw [← h1, h, eP_pow]
  refine AddMonoidAlgebra.coeff_mul_single_of_forall_add_ne _ _ ?_
  rintro ⟨i', j', l'⟩ h2
  apply hd
  simp only [Prod.mk_add_mk, Prod.mk.injEq] at h2
  refine ⟨(i', j, l), ?_⟩
  simp only [Prod.mk_add_mk, Prod.mk.injEq]
  omega

lemma mul_mono_inj (g : M3) (x y : RR k) (h : x * AddMonoidAlgebra.single g 1 =
    y * AddMonoidAlgebra.single g 1) : x = y := by
  ext m
  have h1 : ∀ z : RR k, (z * AddMonoidAlgebra.single g 1).coeff (m + g) = z.coeff m := by
    intro z
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := m), mul_one]
    intro m' _
    exact add_left_inj g
  rw [← h1, h, h1]

lemma mul_mono_inj' (g : ML) (x y : LL k) (h : x * AddMonoidAlgebra.single g 1 =
    y * AddMonoidAlgebra.single g 1) : x = y := by
  ext m
  have h1 : ∀ z : LL k, (z * AddMonoidAlgebra.single g 1).coeff (m + g) = z.coeff m := by
    intro z
    rw [AddMonoidAlgebra.coeff_mul_single_eq_coeff_mul (m₂ := m), mul_one]
    intro m' _
    exact add_left_inj g
  rw [← h1, h, h1]

lemma io_eT_mul (n : ℕ) : io k (eT k) ^ n * AddMonoidAlgebra.single (0, 0, -(n : ℤ)) 1 = 1 := by
  rw [← map_pow, eT_pow, io_single, AddMonoidAlgebra.single_mul_single]
  simp [incl]
  rfl

lemma surj_alg (z : LL k) : ∃ (n : ℕ) (a : RR k), z * io k (eT k) ^ n = io k a := by
  induction z using AddMonoidAlgebra.induction_linear with
  | zero => exact ⟨0, 0, by simp⟩
  | add x y hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    refine ⟨n + m, a * eT k ^ m + b * eT k ^ n, ?_⟩
    rw [map_add, map_mul, map_mul, ← ha, ← hb, map_pow, map_pow]
    ring
  | single m r =>
    obtain ⟨i, j, c⟩ := m
    refine ⟨(-c).toNat, AddMonoidAlgebra.single (i, j, (c + (-c).toNat).toNat) r, ?_⟩
    rw [← map_pow, eT_pow, io_single, io_single, AddMonoidAlgebra.single_mul_single, mul_one]
    congr 1
    simp only [incl, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_add_mk, Prod.mk.injEq, add_zero,
      true_and]
    omega

end OMA.Aux

namespace OMA.Aux

variable {k : Type u} [Field k]

theorem io_away : @IsLocalization.Away (RR k) _ (eT k) (LL k) _ (io k).toAlgebra := by
  let _ := (io k).toAlgebra
  have hu : IsUnit (io k (eT k)) := by
    have h := io_eT_mul (k := k) 1
    rw [pow_one] at h
    exact IsUnit.of_mul_eq_one _ h
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨_, n, rfl⟩
    change IsUnit (io k (eT k ^ n))
    rw [map_pow]
    exact hu.pow n
  · intro z
    obtain ⟨n, a, h⟩ := surj_alg z
    refine ⟨⟨a, ⟨_, n, rfl⟩⟩, ?_⟩
    change z * io k (eT k ^ n) = io k a
    rw [map_pow, h]
  · intro x y h
    exact ⟨1, by rw [io_inj h]⟩

/-- The four generators of the ring of compatible pairs. -/
noncomputable def gens : Fin 4 → RR k × RR k :=
  ![(eP k, eP k * eT k), (eQ k, eQ k * eT k), (eP k * eT k, eP k), (eQ k * eT k, eQ k)]

noncomputable def th : MvPolynomial (Fin 4) k →+* RR k × RR k :=
  (MvPolynomial.aeval (R := k) (gens (k := k))).toRingHom

lemma mono_range (i j c : ℕ) (hc : c ≤ i + j) (r : k) :
    ((AddMonoidAlgebra.single (i, j, c) r, AddMonoidAlgebra.single (i, j, i + j - c) r) :
      RR k × RR k) ∈ (th (k := k)).range := by
  let c1 := min c i
  let c2 := c - c1
  have h1 : c1 ≤ i := min_le_right _ _
  have h2 : c2 ≤ j := by omega
  have h3 : c1 + c2 = c := by omega
  refine ⟨MvPolynomial.C r * (MvPolynomial.X 2 ^ c1 * MvPolynomial.X 0 ^ (i - c1) *
    (MvPolynomial.X 3 ^ c2 * MvPolynomial.X 1 ^ (j - c2))), ?_⟩
  have h4 : ∀ x, th (k := k) (MvPolynomial.X x) = gens x := fun x ↦ MvPolynomial.aeval_X _ _
  have h5 : th (k := k) (MvPolynomial.C r) =
      (AddMonoidAlgebra.single 0 r, AddMonoidAlgebra.single 0 r) := MvPolynomial.aeval_C _ _
  simp only [map_mul, map_pow, h4, h5]
  simp only [gens, Matrix.cons_val, Prod.mk_mul_mk, Prod.pow_mk, mul_pow, eP_pow, eQ_pow, eT_pow,
    AddMonoidAlgebra.single_mul_single, Prod.mk_add_mk, mul_one, zero_add, add_zero]
  congr 3 <;> first | omega | (simp only [Prod.mk.injEq]; omega)

theorem glue_range {a b : RR k} (h : io k a = ta k (io k b)) : (a, b) ∈ (th (k := k)).range := by
  let s : RR k × RR k := ∑ m ∈ a.coeff.support,
    ((AddMonoidAlgebra.single m (a.coeff m),
      AddMonoidAlgebra.single (m.1, m.2.1, m.1 + m.2.1 - m.2.2) (a.coeff m)) : RR k × RR k)
  have hs : s ∈ (th (k := k)).range := by
    refine Subring.sum_mem _ fun m hm ↦ ?_
    obtain ⟨i, j, c⟩ := m
    exact mono_range i j c (glue_le h (i, j, c) (Finsupp.mem_support_iff.mp hm)) _
  have h1 : s.1 = a := by
    have : s.1 = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := Prod.fst_sum
    rw [this]
    exact AddMonoidAlgebra.sum_coeff_single a
  have h2 : io k s.1 = ta k (io k s.2) := by
    have e1 : s.1 = ∑ m ∈ a.coeff.support, AddMonoidAlgebra.single m (a.coeff m) := Prod.fst_sum
    have e2 : s.2 = ∑ m ∈ a.coeff.support,
      AddMonoidAlgebra.single (m.1, m.2.1, m.1 + m.2.1 - m.2.2) (a.coeff m) := Prod.snd_sum
    rw [e1, e2, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have h3 := glue_le h m (Finsupp.mem_support_iff.mp hm)
    rw [io_single, io_single, ta_single]
    congr 1
    simp only [incl, flipE, AddMonoidHom.coe_mk, ZeroHom.coe_mk, AddEquiv.coe_mk,
      Equiv.coe_fn_mk, Prod.mk.injEq, true_and]
    omega
  have h3 : s.2 = b := by
    apply io_inj
    apply (ta k).injective
    rw [← h2, h1, h]
  have h4 : (a, b) = s := by rw [← h1, ← h3]
  rw [h4]
  exact hs

/-- The ideal of the origin. -/
def orig (k : Type u) [Field k] : Ideal (RR k) where
  carrier := {a | a.coeff 0 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.coeff 0 + b.coeff 0 = 0
    rw [show a.coeff 0 = 0 from ha, show b.coeff 0 = 0 from hb, add_zero]
  smul_mem' c x hx := by
    classical
    change (c * x).coeff 0 = 0
    rw [AddMonoidAlgebra.coeff_mul]
    refine Finset.sum_eq_zero fun m _ ↦ Finset.sum_eq_zero fun n _ ↦ ?_
    beta_reduce
    split_ifs with h
    · have h1 : n = 0 := by
        obtain ⟨i, j, c⟩ := m
        obtain ⟨i', j', c'⟩ := n
        have e1 : (0 : M3) = (0, 0, 0) := rfl
        simp only [e1, Prod.mk_add_mk, Prod.mk.injEq] at h ⊢
        omega
      rw [h1, show x.coeff 0 = 0 from hx, mul_zero]
    · rfl

lemma orig_ne : orig k ≠ ⊤ := by
  intro h
  have h1 : (1 : RR k) ∈ orig k := by rw [h]; trivial
  have h2 : (1 : RR k).coeff 0 = 0 := h1
  rw [AddMonoidAlgebra.coeff_one_zero] at h2
  exact one_ne_zero h2

lemma eP_mem : eP k ∈ orig k := by
  change (AddMonoidAlgebra.single ((1, 0, 0) : M3) (1 : k)).coeff 0 = 0
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (by decide)

lemma eQ_mem : eQ k ∈ orig k := by
  change (AddMonoidAlgebra.single ((0, 1, 0) : M3) (1 : k)).coeff 0 = 0
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (by decide)

lemma eT_mem : eT k ∈ orig k := by
  change (AddMonoidAlgebra.single ((0, 0, 1) : M3) (1 : k)).coeff 0 = 0
  rw [AddMonoidAlgebra.coeff_single]
  exact Finsupp.single_eq_of_ne (by decide)

lemma glue_P : io k (eP k) = ta k (io k (eP k * eT k)) := by
  rw [eP, eT, AddMonoidAlgebra.single_mul_single, io_single, io_single, ta_single]
  congr 1
  simp

lemma glue_P' : io k (eP k * eT k) = ta k (io k (eP k)) := by
  rw [glue_P, ta_ta]

lemma glue_Q : io k (eQ k) = ta k (io k (eQ k * eT k)) := by
  rw [eQ, eT, AddMonoidAlgebra.single_mul_single, io_single, io_single, ta_single]
  congr 1
  simp

lemma glue_Q' : io k (eQ k * eT k) = ta k (io k (eQ k)) := by
  rw [glue_Q, ta_ta]

end OMA.Aux

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite Limits

namespace OMA.Aux

variable {X : Scheme.{u}}

lemma fromSpec_image_le {V : X.Opens} (hV : IsAffineOpen V) (W : (Spec Γ(X, V)).Opens) :
    hV.fromSpec ''ᵁ W ≤ V := by
  conv_rhs => rw [← hV.opensRange_fromSpec]
  exact Scheme.Hom.image_le_opensRange _ _

lemma appIso_inv_eq {V : X.Opens} (hV : IsAffineOpen V) (W : (Spec Γ(X, V)).Opens) (r : Γ(X, V)) :
    (hV.fromSpec.appIso W).inv ((Spec Γ(X, V)).presheaf.map W.leTop.op
      ((Scheme.ΓSpecIso Γ(X, V)).inv r)) =
    X.presheaf.map (homOfLE (fromSpec_image_le hV W)).op r := by
  have : (Scheme.ΓSpecIso Γ(X, V)).inv ≫ (Spec Γ(X, V)).presheaf.map W.leTop.op ≫
      (hV.fromSpec.appIso W).inv = X.presheaf.map (homOfLE (fromSpec_image_le hV W)).op := by
    rw [← Category.assoc, Iso.comp_inv_eq, Scheme.Hom.appIso_hom']
    rw [Scheme.Hom.map_appLE]
    rw [Scheme.Hom.appLE, hV.fromSpec_app_self, Category.assoc, ← Functor.map_comp]
    rfl
  exact congr($this r)

lemma res_smul {V : X.Opens} (hV : IsAffineOpen V) (F : X.Modules) (W : (Spec Γ(X, V)).Opens)
    (r : Γ(X, V)) (x : Γ(F.restrict hV.fromSpec, W)) :
    (F.restrictAppIso hV.fromSpec W).hom (r • x) =
      X.presheaf.map (homOfLE (fromSpec_image_le hV W)).op r •
        (F.restrictAppIso hV.fromSpec W).hom x := by
  rw [Scheme.Modules.smul_Spec_def, Scheme.Modules.smul_restrictAppIso_hom_apply]
  congr 1
  exact appIso_inv_eq hV W r

end OMA.Aux

namespace OMA.Aux

variable {X : Scheme.{u}}

theorem qc_lift (F : X.Modules) [F.IsQuasicoherent] {V : X.Opens} (hV : IsAffineOpen V)
    (f : Γ(X, V)) (s : Γ(F, X.basicOpen f)) : ∃ (n : ℕ) (y : Γ(F, V)),
      F.presheaf.map (homOfLE (X.basicOpen_le f)).op y =
        X.presheaf.map (homOfLE (X.basicOpen_le f)).op f ^ n • s := by
  have h1 : hV.fromSpec ''ᵁ PrimeSpectrum.basicOpen f = X.basicOpen f :=
    hV.fromSpec_image_basicOpen f
  have h2 : hV.fromSpec ''ᵁ ⊤ = V := by simp
  have hN : IsLocalizing (modulesSpecToSheaf.obj (F.restrict hV.fromSpec)) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mp inferInstance
  let D : (Spec Γ(X, V)).Opens := PrimeSpectrum.basicOpen f
  let s' : Γ(F.restrict hV.fromSpec, D) :=
    F.presheaf.map (homOfLE h1.le).op s
  obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := (hN f).surj s'
  have hy' : f ^ n • s' = (F.restrict hV.fromSpec).presheaf.map
    (homOfLE (le_top (a := D))).op y := hy
  let y' : Γ(F, hV.fromSpec ''ᵁ ⊤) := y
  refine ⟨n, F.presheaf.map (homOfLE h2.ge).op y', ?_⟩
  have h3 := res_smul hV F _ (f ^ n) s'
  rw [hy'] at h3
  have h4 := congr(F.presheaf.map (homOfLE h1.ge).op $h3)
  rw [Scheme.Modules.map_smul] at h4
  have e1 : F.presheaf.map (homOfLE h1.ge).op ((F.restrictAppIso hV.fromSpec _).hom s') = s := by
    change F.presheaf.map (homOfLE h1.ge).op (F.presheaf.map (homOfLE h1.le).op s) = s
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
    exact congr($(F.presheaf.map_id _) s)
  rw [e1] at h4
  convert h4 using 1
  · change _ = F.presheaf.map (homOfLE h1.ge).op (F.presheaf.map (homOfLE _).op y')
    rw [← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl
  · congr 1
    rw [← map_pow, ← ConcreteCategory.comp_apply, ← Functor.map_comp]
    rfl

theorem spec_epi_surj {R : CommRingCat.{u}} {M N : (Spec R).Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ] : Function.Surjective (φ.app ⊤) := by
  have i1 : IsIso M.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent M
  have i2 : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have h : tilde.map (moduleSpecΓFunctor.map φ) ≫ N.fromTildeΓ = M.fromTildeΓ ≫ φ :=
    Scheme.Modules.fromTildeΓNatTrans.naturality φ
  have h1 : Epi (M.fromTildeΓ ≫ φ) := epi_comp _ _
  rw [← h] at h1
  have h2 : Epi (tilde.map (moduleSpecΓFunctor.map φ)) :=
    (@epi_comp_iff_of_isIso _ _ _ _ _ (tilde.map (moduleSpecΓFunctor.map φ)) N.fromTildeΓ i2).mp h1
  have h3 : Epi (moduleSpecΓFunctor.map φ) := (tilde.functor R).epi_of_epi_map h2
  exact (ModuleCat.epi_iff_surjective (moduleSpecΓFunctor.map φ)).mp h3

theorem qc_epi_surj {M N : X.Modules} [M.IsQuasicoherent]
    [N.IsQuasicoherent] (φ : M ⟶ N) [Epi φ] {V : X.Opens} (hV : IsAffineOpen V) :
    Function.Surjective (φ.app V) := by
  have h2 : hV.fromSpec ''ᵁ ⊤ = V := by simp
  have h3 : Function.Surjective (φ.app (hV.fromSpec ''ᵁ ⊤)) :=
    spec_epi_surj ((Scheme.Modules.restrictFunctor hV.fromSpec).map φ)
  have h4 : ∀ (V W : X.Opens), V = W → Function.Surjective (φ.app V) →
      Function.Surjective (φ.app W) := by
    rintro V _ rfl h
    exact h
  exact h4 _ _ h2 h3

theorem sections_exact (e : ShortComplex X.Modules) (he : e.Exact) [Mono e.f] (W : X.Opens)
    (y : Γ(e.X₂, W)) (hy : e.g.app W y = 0) : ∃ x : Γ(e.X₁, W), e.f.app W x = y := by
  let G : X.Modules ⥤ Ab := Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op W)
  have : PreservesLimits G := by
    have : PreservesLimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op W)) := inferInstance
    exact comp_preservesLimits _ _
  have h := he.map_of_mono_of_preservesKernel G inferInstance inferInstance
  exact (ShortComplex.ab_exact_iff _).mp h y hy

theorem sections_inj {M N : X.Modules} (φ : M ⟶ N) [Mono φ] (W : X.Opens) :
    Function.Injective (φ.app W) := by
  let G : X.Modules ⥤ Ab := Scheme.Modules.toPresheaf X ⋙ (evaluation _ _).obj (op W)
  have : PreservesLimits G := by
    have : PreservesLimits ((evaluation (Opens X)ᵒᵖ Ab).obj (op W)) := inferInstance
    exact comp_preservesLimits _ _
  have h : Mono (G.map φ) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective _).mp h

end OMA.Aux

namespace OMA.Aux

variable {X : Scheme.{u}}

open OMA.S_mo_159648

lemma map_map (F : X.Modules) {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (x : Γ(F, U)) :
    F.presheaf.map (homOfLE h2).op (F.presheaf.map (homOfLE h1).op x) =
      F.presheaf.map (homOfLE (h2.trans h1)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma map_self (F : X.Modules) {U : X.Opens} (h1 : U ≤ U) (x : Γ(F, U)) :
    F.presheaf.map (homOfLE h1).op x = x :=
  congr($(F.presheaf.map_id _) x)

lemma omap_map {U V W : X.Opens} (h1 : V ≤ U) (h2 : W ≤ V) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h2).op (X.presheaf.map (homOfLE h1).op x) =
      X.presheaf.map (homOfLE (h2.trans h1)).op x := by
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp]
  rfl

lemma omap_self {U : X.Opens} (h1 : U ≤ U) (x : Γ(X, U)) :
    X.presheaf.map (homOfLE h1).op x = x :=
  congr($(X.presheaf.map_id _) x)

lemma app_map {M N : X.Modules} (φ : M ⟶ N) {U V : X.Opens} (h : V ≤ U) (x : Γ(M, U)) :
    φ.app V (M.presheaf.map (homOfLE h).op x) = N.presheaf.map (homOfLE h).op (φ.app U x) :=
  congr($(φ.mapPresheaf.naturality (homOfLE h).op) x)

theorem exists_tilde_quot {R : CommRingCat.{u}} (P : ModuleCat.{u} R)
    (S : Submodule R P) : ∃ (Q : (Spec R).Modules) (π : tilde P ⟶ Q),
      ∀ z : P, (modulesSpecToSheaf.map π).1.app (op ⊤) (tilde.toOpen P ⊤ z) = 0 ↔ z ∈ S := by
  let g : P ⟶ ModuleCat.of R (P ⧸ S) := ModuleCat.ofHom S.mkQ
  refine ⟨tilde (ModuleCat.of R (P ⧸ S)), tilde.map g, fun z ↦ ?_⟩
  have h3 : (modulesSpecToSheaf.map (tilde.map g)).1.app (op ⊤) (tilde.toOpen P ⊤ z) =
      tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤ (S.mkQ z) := by
    have := congr($(tilde.toOpen_map_app g ⊤).hom z)
    exact this
  have h4 : Function.Injective (tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤) :=
    (ConcreteCategory.bijective_of_isIso (tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤)).1
  rw [h3]
  constructor
  · intro h
    have := h4 (h.trans (map_zero (tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤).hom).symm)
    simpa using this
  · intro h
    have : S.mkQ z = 0 := by simpa using h
    rw [this]
    exact map_zero (tilde.toOpen (ModuleCat.of R (P ⧸ S)) ⊤).hom

theorem exists_spec_quot {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (S : Submodule R Γ(N, ⊤)) : ∃ (Q : (Spec R).Modules) (π : N ⟶ Q),
      ∀ z : Γ(N, ⊤), π.app ⊤ z = 0 ↔ z ∈ S := by
  have i2 : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  obtain ⟨Q, π, h⟩ := exists_tilde_quot ((modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)) S
  refine ⟨Q, inv N.fromTildeΓ ≫ π, fun z ↦ ?_⟩
  refine Iff.trans ?_ (h z)
  have h1 : N.fromTildeΓ.app ⊤ ((tilde.toOpen _ ⊤).hom z) = z := by
    have := congr($(N.toOpen_fromTildeΓ_app ⊤).hom z)
    refine Eq.trans this ?_
    exact congr($((modulesSpecToSheaf.obj N).obj.map_id _).hom z)
  have h2 : ∀ w, N.fromTildeΓ.app ⊤ w = z → (inv N.fromTildeΓ).app ⊤ z = w := by
    rintro w rfl
    rw [← ConcreteCategory.comp_apply, ← Scheme.Modules.Hom.comp_app, IsIso.hom_inv_id]
    rfl
  rw [Scheme.Modules.Hom.comp_app, ConcreteCategory.comp_apply, h2 _ h1]
  rfl

end OMA.Aux

namespace OMA.Aux

variable {X : Scheme.{u}}

open OMA.S_mo_159648

theorem spec_lift {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] (f : R)
    (D : (Spec R).Opens) (hD : D = PrimeSpectrum.basicOpen f) (s : Γ(N, D)) :
    ∃ (n : ℕ) (y : Γ(N, ⊤)), N.presheaf.map (homOfLE (le_top (a := D))).op y = f ^ n • s := by
  subst hD
  have hN : IsLocalizing (modulesSpecToSheaf.obj N) :=
    (isIso_fromTildeΓ_iff_isLocalizing _).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N)
  obtain ⟨⟨y, ⟨_, n, rfl⟩⟩, hy⟩ := (hN f).surj s
  exact ⟨n, y, hy.symm⟩

section

variable {A B T : X.Modules} (p : Pairing A B T) {V : X.Opens} (hV : IsAffineOpen V)

/-- The pairing on the restriction to an affine open. -/
noncomputable def pS (W : (Spec Γ(X, V)).Opens) (x : Γ(A.restrict hV.fromSpec, W))
    (y : Γ(B.restrict hV.fromSpec, W)) : Γ(T.restrict hV.fromSpec, W) :=
  (T.restrictAppIso hV.fromSpec W).inv (p (hV.fromSpec ''ᵁ W)
    ((A.restrictAppIso hV.fromSpec W).hom x) ((B.restrictAppIso hV.fromSpec W).hom y))

lemma pS_smul_left (W : (Spec Γ(X, V)).Opens) (r : Γ(X, V)) (x : Γ(A.restrict hV.fromSpec, W))
    (y : Γ(B.restrict hV.fromSpec, W)) : pS p hV W (r • x) y = r • pS p hV W x y := by
  have h := res_smul hV T W r (pS p hV W x y)
  apply (ConcreteCategory.bijective_of_isIso (T.restrictAppIso hV.fromSpec W).hom).1
  rw [h]
  unfold pS
  rw [res_smul, map_smul, LinearMap.smul_apply]
  simp

lemma pS_smul_right (W : (Spec Γ(X, V)).Opens) (r : Γ(X, V)) (x : Γ(A.restrict hV.fromSpec, W))
    (y : Γ(B.restrict hV.fromSpec, W)) : pS p hV W x (r • y) = r • pS p hV W x y := by
  have h := res_smul hV T W r (pS p hV W x y)
  apply (ConcreteCategory.bijective_of_isIso (T.restrictAppIso hV.fromSpec W).hom).1
  rw [h]
  unfold pS
  rw [res_smul, map_smul]
  simp

lemma pS_map (hp : Compatible p) {W W' : (Spec Γ(X, V)).Opens} (h : W' ≤ W)
    (x : Γ(A.restrict hV.fromSpec, W)) (y : Γ(B.restrict hV.fromSpec, W)) :
    (T.restrict hV.fromSpec).presheaf.map (homOfLE h).op (pS p hV W x y) =
      pS p hV W' ((A.restrict hV.fromSpec).presheaf.map (homOfLE h).op x)
        ((B.restrict hV.fromSpec).presheaf.map (homOfLE h).op y) :=
  hp _ _ (Scheme.Hom.image_mono hV.fromSpec h) x y

theorem pS_vanish (hp : Compatible p) [A.IsQuasicoherent] [B.IsQuasicoherent]
    {Q : (Spec Γ(X, V)).Modules} (π : T.restrict hV.fromSpec ⟶ Q)
    (h0 : ∀ x y, π.app ⊤ (pS p hV ⊤ x y) = 0) (W : (Spec Γ(X, V)).Opens) (x) (y) :
    π.app W (pS p hV W x y) = 0 := by
  -- basic opens first
  have key : ∀ (g : Γ(X, V)) (D : (Spec Γ(X, V)).Opens) (hD : D = PrimeSpectrum.basicOpen g)
      (x) (y), π.app D (pS p hV D x y) = 0 := by
    intro g D hD x y
    obtain ⟨n, x', hx'⟩ := spec_lift _ g D hD x
    obtain ⟨m, y', hy'⟩ := spec_lift _ g D hD y
    have h1 : g ^ (n + m) • π.app D (pS p hV D x y) = 0 := by
      have h2 := congr(($(app_map π (le_top (a := D)) (pS p hV ⊤ x' y'))))
      rw [h0, map_zero, pS_map p hV hp, hx', hy', pS_smul_left, pS_smul_right, ← mul_smul,
        ← pow_add] at h2
      rw [← h2]
      exact ((modulesSpecToSheaf.map π).1.app (op D)).hom.map_smul _ _ |>.symm
    have h3 := (Q.isSMulRegular_of_le_basicOpen (U := D) (f := g) hD.le).pow (n + m)
    exact h3.right_eq_zero_of_smul h1
  apply TopCat.Presheaf.IsSheaf.section_ext Q.isSheaf
  intro z hz
  obtain ⟨_, ⟨_, ⟨g, rfl⟩, rfl⟩, hzg, hgW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hz W.2
  let D : (Spec Γ(X, V)).Opens := PrimeSpectrum.basicOpen g
  have hDW : D ≤ W := hgW
  refine ⟨D, hDW, hzg, ?_⟩
  rw [map_zero]
  refine (app_map π hDW _).symm.trans ?_
  rw [pS_map p hV hp]
  exact key g D rfl _ _

end

theorem tensor_span {A B T : X.Modules} [A.IsQuasicoherent] [B.IsQuasicoherent]
    [T.IsQuasicoherent] (p : Pairing A B T) (hp : Compatible p)
    (hu : ∀ (C : X.Modules) (q : Pairing A B C), Compatible q →
      ∃! f : T ⟶ C, ∀ (U : X.Opens) (x : Γ(A, U)) (y : Γ(B, U)), f.app U (p U x y) = q U x y)
    {V : X.Opens} (hV : IsAffineOpen V) :
    Submodule.span Γ(X, V) {z : Γ(T, V) | ∃ x y, z = p V x y} = ⊤ := by
  let S : Submodule Γ(X, V) Γ(T.restrict hV.fromSpec, ⊤) :=
    Submodule.span Γ(X, V) {z | ∃ x y, z = pS p hV ⊤ x y}
  obtain ⟨Q, π, hπ⟩ := exists_spec_quot (T.restrict hV.fromSpec) S
  have h0 : ∀ x y, π.app ⊤ (pS p hV ⊤ x y) = 0 := fun x y ↦
    (hπ _).mpr (Submodule.subset_span ⟨x, y, rfl⟩)
  let adj := Scheme.Modules.restrictAdjunction hV.fromSpec
  let f : T ⟶ (Scheme.Modules.pushforward hV.fromSpec).obj Q := adj.homEquiv _ _ π
  have hf : f = adj.unit.app T ≫ (Scheme.Modules.pushforward hV.fromSpec).map π :=
    adj.homEquiv_unit _ _ _
  have hf0 : ∀ (U : X.Opens) (x : Γ(A, U)) (y : Γ(B, U)), f.app U (p U x y) = 0 := by
    intro U x y
    have h1 : f.app U (p U x y) = π.app (hV.fromSpec ⁻¹ᵁ U)
        (T.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le U)).op (p U x y)) := by
      rw [hf]
      rfl
    rw [h1, hp]
    exact pS_vanish p hV hp π h0 (hV.fromSpec ⁻¹ᵁ U)
      (A.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le U)).op x)
      (B.presheaf.map (homOfLE (hV.fromSpec.image_preimage_le U)).op y)
  have hf1 : f = 0 := by
    obtain ⟨f', -, h'⟩ := hu ((Scheme.Modules.pushforward hV.fromSpec).obj Q) (fun U ↦ 0)
      (fun U V i x y ↦ map_zero (ConcreteCategory.hom (((Scheme.Modules.pushforward hV.fromSpec).obj Q).presheaf.map (homOfLE i).op)))
    rw [h' f (fun U x y ↦ by rw [hf0]; rfl), h' 0 (fun U x y ↦ rfl)]
  have hπ0 : π = 0 := by
    have : adj.homEquiv _ _ π = adj.homEquiv _ _ 0 := by
      change f = _
      rw [hf1, adj.homEquiv_unit, Functor.map_zero, comp_zero]
    exact (adj.homEquiv _ _).injective this
  have hS : S = ⊤ := by
    rw [eq_top_iff]
    intro z _
    rw [← hπ, hπ0]
    rfl
  have h2 : hV.fromSpec ''ᵁ ⊤ = V := by simp
  rw [eq_top_iff]
  intro z _
  let θ : Γ(T, hV.fromSpec ''ᵁ ⊤) → Γ(T, V) := T.presheaf.map (homOfLE h2.ge).op
  let z' : Γ(T, hV.fromSpec ''ᵁ ⊤) := T.presheaf.map (homOfLE h2.le).op z
  have hz : θ z' = z := by
    change T.presheaf.map _ (T.presheaf.map _ z) = z
    rw [map_map, map_self]
  rw [← hz]
  have hz' : (z' : Γ(T.restrict hV.fromSpec, ⊤)) ∈ S := by rw [hS]; trivial
  clear_value z'
  clear hz
  induction hz' using Submodule.span_induction with
  | mem w hw =>
    obtain ⟨x, y, rfl⟩ := hw
    refine Submodule.subset_span ⟨_, _, hp _ _ h2.ge x y⟩
  | zero =>
    have : θ 0 = 0 := map_zero _
    erw [this]
    exact zero_mem _
  | add a b _ _ ha hb =>
    have : θ (a + b) = θ a + θ b := map_add _ _ _
    erw [this]
    exact add_mem ha hb
  | smul r a _ ha =>
    have h3 := res_smul hV T ⊤ r a
    let a' : Γ(T.restrict hV.fromSpec, ⊤) := a
    have : θ (r • a') = r • θ a' := by
      have h4 := congr(T.presheaf.map (homOfLE h2.ge).op $h3)
      rw [Scheme.Modules.map_smul, omap_map, omap_self] at h4
      exact h4
    erw [this]
    exact Submodule.smul_mem _ _ ha

end OMA.Aux

namespace OMA.Aux

variable {X : Scheme.{u}}

open OMA.S_mo_159648

section Abs

universe v₁ u₁ v₂ u₂

variable {C : Type u₁} [Category.{v₁} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {C' : Type u₂} [Category.{v₂} C'] {J' : GrothendieckTopology C'} {S : Sheaf J' RingCat.{u}}
  [HasSheafify J' AddCommGrpCat.{u}] [J'.WEqualsLocallyBijective AddCommGrpCat.{u}]

lemma abs_gen_iso {M N : SheafOfModules.{u} R} (e : M ≅ N) (σ : M.GeneratingSections) :
    ∃ σ' : N.GeneratingSections, σ'.I = σ.I ∧ (IsIso σ.π → IsIso σ'.π) := by
  refine ⟨σ.ofEpi e.hom, rfl, fun h ↦ ?_⟩
  have h2 : (σ.ofEpi e.hom).π = σ.π ≫ e.hom :=
    SheafOfModules.GeneratingSections.ofEpi_π σ e.hom
  have h3 : IsIso (σ.π ≫ e.hom) := @IsIso.comp_isIso _ _ _ _ _ _ _ h inferInstance
  exact h2 ▸ h3

lemma abs_gen_map {M : SheafOfModules.{u} R} (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    (hF : PreservesColimitsOfSize.{u, u} F)
    (η : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)) (σ : M.GeneratingSections) :
    ∃ σ' : (F.obj M).GeneratingSections, σ'.I = σ.I ∧ (IsIso σ.π → IsIso σ'.π) :=
  ⟨σ.map F η, rfl, fun _ ↦ inferInstance⟩

lemma abs_pres_iso {M N : SheafOfModules.{u} R} (e : M ≅ N) (P : M.Presentation)
    (h : P.IsFinite) : ∃ P' : N.Presentation, P'.IsFinite :=
  ⟨P.ofIsIso e.hom, inferInstance⟩

lemma abs_pres_map {M : SheafOfModules.{u} R} (F : SheafOfModules.{u} R ⥤ SheafOfModules.{u} S)
    (hF : PreservesColimitsOfSize.{u, u} F)
    (η : SheafOfModules.unit S ≅ F.obj (SheafOfModules.unit R)) (P : M.Presentation)
    (h : P.IsFinite) : ∃ P' : (F.obj M).Presentation, P'.IsFinite :=
  ⟨P.map F η, ⟨⟨h.isFiniteType_generators.finite⟩, ⟨h.isFiniteType_relations.finite⟩⟩⟩

omit [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}] in
lemma abs_qc [∀ X, HasWeakSheafify (J.over X) AddCommGrpCat.{u}]
    [∀ X, (J.over X).WEqualsLocallyBijective AddCommGrpCat.{u}] {M : SheafOfModules.{u} R}
    (h : SheafOfModules.IsFinitePresentation M) : SheafOfModules.IsQuasicoherent M :=
  inferInstance

end Abs

open Scheme.Modules in
theorem loc_gen (M : X.Modules) {W : X.Opens} (σ : (M.over W).GeneratingSections)
    {S : CommRingCat.{u}} (j : Spec S ⟶ X) [IsOpenImmersion j] (hj : j.opensRange ≤ W) :
    ∃ σ' : (M.restrict j).GeneratingSections, σ'.I = σ.I ∧ (IsIso σ.π → IsIso σ'.π) := by
  let u : Spec S ⟶ W.toScheme := IsOpenImmersion.lift W.ι j (by simpa using (show Set.range j ⊆ (W : Set X) from hj))
  have hu : u ≫ W.ι = j := IsOpenImmersion.lift_fac _ _ _
  have : IsOpenImmersion u := by
    have : IsOpenImmersion (u ≫ W.ι) := hu ▸ inferInstance
    exact IsOpenImmersion.of_comp u W.ι
  have p1 : PreservesColimitsOfSize.{u, u} (restrictFunctor u) := inferInstance
  have p2 : PreservesColimitsOfSize.{u, u} (overEquiv W).functor :=
    (overEquiv W).toAdjunction.leftAdjoint_preservesColimits
  let F := (overEquiv W).functor ⋙ restrictFunctor u
  have p3 : PreservesColimitsOfSize.{u, u} F := @comp_preservesColimits _ _ _ _ _ _ _ _ p2 p1
  let iso : SheafOfModules.overFunctor X.ringCatSheaf _ ⋙ F ≅ restrictFunctor j :=
    (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (Scheme.Modules.overFunctorEquiv _) _ ≪≫
        (restrictFunctorComp _ _).symm ≪≫ (restrictFunctorCongr hu)
  obtain ⟨σ1, h1, h2⟩ := abs_gen_map F p3 (Scheme.Modules.restrictUnitIso _).symm σ
  obtain ⟨σ2, h3, h4⟩ := abs_gen_iso (iso.app M) σ1
  exact ⟨σ2, h3.trans h1, fun h ↦ h4 (h2 h)⟩

open Scheme.Modules in
theorem pres_over (M : X.Modules) {W : X.Opens} (P : (M.restrict W.ι).Presentation)
    (hP : P.IsFinite) : ∃ P' : (M.over W).Presentation, P'.IsFinite := by
  let e := overEquiv W
  have p1 : PreservesColimitsOfSize.{u, u} e.inverse :=
    e.symm.toAdjunction.leftAdjoint_preservesColimits
  let i0 : (SheafOfModules.overFunctor X.ringCatSheaf W).obj (.unit X.ringCatSheaf) ≅
      .unit (X.ringCatSheaf.over W) := Iso.refl _
  let i1 : e.functor.obj (.unit (X.ringCatSheaf.over W)) ≅ .unit W.toScheme.ringCatSheaf :=
    e.functor.mapIso i0.symm ≪≫ (overFunctorEquiv W).app _ ≪≫ restrictUnitIso _
  let η : SheafOfModules.unit (X.ringCatSheaf.over W) ≅
      e.inverse.obj (.unit W.toScheme.ringCatSheaf) :=
    e.unitIso.app _ ≪≫ e.inverse.mapIso i1
  let i2 : e.inverse.obj (M.restrict W.ι) ≅ M.over W :=
    e.inverse.mapIso ((overFunctorEquiv W).app M).symm ≪≫ (e.unitIso.app _).symm
  obtain ⟨P1, hP1⟩ := abs_pres_map e.inverse p1 η P hP
  exact abs_pres_iso i2 P1 hP1

open Scheme.Modules in
theorem pres_restrict {Y Z : Scheme.{u}} (M : Z.Modules) (f : Y ⟶ Z) [IsOpenImmersion f]
    (P : M.Presentation) (hP : P.IsFinite) :
    ∃ P' : (M.restrict f).Presentation, P'.IsFinite :=
  ⟨presentationRestrict f P,
    ⟨⟨hP.isFiniteType_generators.finite⟩, ⟨hP.isFiniteType_relations.finite⟩⟩⟩

theorem fp_of_local (M : X.Modules) {ι : Type u} (W : ι → X.Opens) (hcov : ⨆ i, W i = ⊤)
    (h : ∀ i, ∃ P : (M.restrict (W i).ι).Presentation, P.IsFinite) :
    Coherent M := by
  choose P hP using h
  choose P' hP' using fun i ↦ pres_over M (P i) (hP i)
  let σ : M.QuasicoherentData :=
    { I := ι
      X := W
      coversTop := by
        rw [Opens.coversTop_iff]
        exact hcov
      presentation := P' }
  have hσ : σ.IsFinitePresentation := by
    constructor
    exact hP'
  constructor
  exact ⟨σ, hσ⟩

theorem pres_spec {R : CommRingCat.{u}} [IsNoetherianRing R] (N : (Spec R).Modules)
    [N.IsQuasicoherent] (hfin : Module.Finite R Γ(N, ⊤)) :
    ∃ P : N.Presentation, P.IsFinite := by
  have i2 : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let M : ModuleCat R := (modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)
  have hM : Module.Finite R M := hfin
  obtain ⟨s, hs⟩ := hM.fg_top
  have : Module.Finite R (LinearMap.ker (Finsupp.linearCombination R
    (Subtype.val : ↥(s : Set M) → M))) := inferInstance
  obtain ⟨t, ht⟩ := (Module.Finite.iff_fg.mp this)
  let P1 := presentationTilde M s hs t ht
  have hP1 : P1.IsFinite :=
    { isFiniteType_generators := ⟨inferInstanceAs (Finite (s : Set M))⟩
      isFiniteType_relations := ⟨inferInstanceAs (Finite (t : Set ((s : Set M) →₀ R)))⟩ }
  exact abs_pres_iso (@asIso _ _ _ _ N.fromTildeΓ i2) P1 hP1

open Scheme.Modules in
theorem fp_of_affine_cover (M : X.Modules) {ι : Type u} (W : ι → X.Opens) (hcov : ⨆ i, W i = ⊤)
    (hW : ∀ i, IsAffineOpen (W i)) (hN : ∀ i, IsNoetherianRing Γ(X, W i))
    (h1 : ∀ i, (M.restrict (hW i).fromSpec).IsQuasicoherent)
    (h2 : ∀ i, Module.Finite Γ(X, W i) Γ(M.restrict (hW i).fromSpec, ⊤)) :
    Coherent M := by
  refine fp_of_local M W hcov fun i ↦ ?_
  have := hN i
  have := h1 i
  obtain ⟨P, hP⟩ := pres_spec (M.restrict (hW i).fromSpec) (h2 i)
  obtain ⟨P', hP'⟩ := pres_restrict _ (hW i).isoSpec.hom P hP
  let iso := (restrictFunctorComp (hW i).isoSpec.hom (hW i).fromSpec).symm ≪≫
    restrictFunctorCongr (show _ = (W i).ι by simp)
  exact abs_pres_iso (iso.app M) P' hP'

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

/-- The localization as an object of the category of rings. -/
noncomputable def awayRing {R : CommRingCat.{u}} (f : R) : CommRingCat.{u} :=
  CommRingCat.of (Localization.Away f)

noncomputable instance {R : CommRingCat.{u}} (f : R) : Algebra R (awayRing f) :=
  inferInstanceAs (Algebra R (Localization.Away f))

theorem isLoc_away {R : Type u} [CommRing R] (f : R) :
    IsLocalization.Away f (Localization.Away f) := inferInstance

instance {R : CommRingCat.{u}} (f : R) : IsLocalization.Away f (awayRing f) :=
  isLoc_away f

noncomputable def awayHom {R : CommRingCat.{u}} (f : R) : R ⟶ awayRing f :=
  CommRingCat.ofHom (algebraMap R (awayRing f))

/-- The localization morphism on spectra. -/
noncomputable abbrev awayMap {R : CommRingCat.{u}} (f : R) : Spec (awayRing f) ⟶ Spec R :=
  Spec.map (awayHom f)

instance {R : CommRingCat.{u}} (f : R) : IsOpenImmersion (awayMap f) :=
  have h : IsLocalization.Away f (awayRing f) := inferInstance
  @IsOpenImmersion.of_isLocalization R (awayRing f) _ _ _ f h

lemma awayMap_image_top {R : CommRingCat.{u}} (f : R) :
    awayMap f ''ᵁ ⊤ = PrimeSpectrum.basicOpen f := by
  rw [Scheme.Hom.image_top_eq_opensRange]
  ext1
  exact PrimeSpectrum.localization_away_comap_range (awayRing f) f

theorem isLocalized_res {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] (f : R)
    (D : (Spec R).Opens) (hD : D = PrimeSpectrum.basicOpen f) :
    IsLocalizedModule (.powers f) ((modulesSpecToSheaf.obj N).obj.map D.leTop.op).hom := by
  subst hD
  exact (isIso_fromTildeΓ_iff_isLocalizing _).mp
      (Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N) f

noncomputable instance {R : CommRingCat.{u}} (f : R) (M : Type u) [AddCommGroup M] [Module R M] :
    Module (awayRing f) (LocalizedModule.Away f M) :=
  inferInstanceAs (Module (Localization.Away f) (LocalizedModule.Away f M))

instance {R : CommRingCat.{u}} (f : R) (M : Type u) [AddCommGroup M] [Module R M] :
    IsScalarTower R (awayRing f) (LocalizedModule.Away f M) :=
  inferInstanceAs (IsScalarTower R (Localization.Away f) (LocalizedModule.Away f M))

theorem exists_locEquiv {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent] (f : R) :
    Nonempty (LocalizedModule.Away f Γ(N, ⊤) ≃ₗ[awayRing f]
      Γ(N.restrict (awayMap f), ⊤)) := by
  let S := awayRing f
  let Mf := Γ(N.restrict (awayMap f), ⊤)
  let i1 : Module R Mf := Module.compHom _ (algebraMap R S)
  have i2 : IsScalarTower R S Mf := .of_algebraMap_smul fun _ _ ↦ rfl
  let D := awayMap f ''ᵁ ⊤
  have h1 := isLocalized_res N f D (awayMap_image_top f)
  let m0 : Γ(N, ⊤) →ₗ[R] Γ(N, D) := ((modulesSpecToSheaf.obj N).obj.map D.leTop.op).hom
  have h1' : IsLocalizedModule (.powers f) m0 := h1
  let e0 : Γ(N, D) ≃ₗ[R] Mf := LinearEquiv.symm
    { toFun := fun x ↦ x
      invFun := fun x ↦ x
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun r x ↦ Scheme.Modules.restrictAppIso_smul_Spec
        (awayHom f) r x }
  have h2 : IsLocalizedModule (.powers f) (e0.toLinearMap ∘ₗ m0) :=
    IsLocalizedModule.of_linearEquiv _ _ _
  let e1 : LocalizedModule.Away f Γ(N, ⊤) ≃ₗ[R] Mf :=
    IsLocalizedModule.iso (.powers f) (e0.toLinearMap ∘ₗ m0)
  exact ⟨e1.extendScalarsOfIsLocalization (.powers f) S⟩

theorem finite_of_away {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (h : ∀ x : Spec R, ∃ f : R, x ∈ PrimeSpectrum.basicOpen f ∧
      Module.Finite (awayRing f) Γ(N.restrict (awayMap f), ⊤)) :
    Module.Finite R Γ(N, ⊤) := by
  let t : Set R := {f | Module.Finite (awayRing f) Γ(N.restrict (awayMap f), ⊤)}
  refine Module.Finite.of_localizationSpan t ?_ fun g ↦ ?_
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hf, hf'⟩ := h ⟨m, hm.isPrime⟩
    exact hf (hle (Ideal.subset_span hf'))
  · obtain ⟨e⟩ := exists_locEquiv N g.1
    have h1 : Module.Finite (awayRing g.1) Γ(N.restrict (awayMap g.1), ⊤) := g.2
    have h2 : Module.Finite (awayRing g.1) (LocalizedModule.Away g.1 Γ(N, ⊤)) :=
      Module.Finite.equiv e.symm
    exact h2

theorem flat_of_away {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (h : ∀ x : Spec R, ∃ f : R, x ∈ PrimeSpectrum.basicOpen f ∧
      Module.Flat (awayRing f) Γ(N.restrict (awayMap f), ⊤)) :
    Module.Flat R Γ(N, ⊤) := by
  let t : Set R := {f | Module.Flat (awayRing f) Γ(N.restrict (awayMap f), ⊤)}
  refine Module.flat_of_localized_span (S := R) Γ(N, ⊤) t ?_ fun g ↦ ?_
  · by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨f, hf, hf'⟩ := h ⟨m, hm.isPrime⟩
    exact hf (hle (Ideal.subset_span hf'))
  · obtain ⟨e⟩ := exists_locEquiv N g.1
    have h1 : Module.Flat (awayRing g.1) Γ(N.restrict (awayMap g.1), ⊤) := g.2
    have h2 : Module.Flat (awayRing g.1) (LocalizedModule.Away g.1 Γ(N, ⊤)) :=
      Module.Flat.of_linearEquiv e
    exact (Module.flat_iff_of_isLocalization (awayRing g.1) (.powers g.1) _).mp h2

/-- Global sections of a morphism as a linear map. -/
noncomputable def topLin {R : CommRingCat.{u}} {M N : (Spec R).Modules} (φ : M ⟶ N) :
    Γ(M, ⊤) →ₗ[R] Γ(N, ⊤) := ((modulesSpecToSheaf.map φ).1.app (op ⊤)).hom

noncomputable def freeTop {R : CommRingCat.{u}} (I : Type u) :
    (I →₀ R) ≃ₗ[R] Γ(tilde (ModuleCat.of R (I →₀ R)), ⊤) :=
  (tilde.isoTop (ModuleCat.of R (I →₀ R))).toLinearEquiv

theorem finite_of_gen {R : CommRingCat.{u}} (N : (Spec R).Modules) [N.IsQuasicoherent]
    (σ : N.GeneratingSections) (h : Finite σ.I) : Module.Finite R Γ(N, ⊤) := by
  let φ : tilde (ModuleCat.of R (σ.I →₀ R)) ⟶ N := (tildeFinsupp σ.I).hom ≫ σ.π
  have h0 : Epi σ.π := σ.epi
  let e := tildeFinsupp (R := R) σ.I
  have h1 : Epi e.hom := @IsIso.epi_of_iso _ _ _ _ _ e.isIso_hom
  have : Epi φ := @epi_comp _ _ _ _ _ _ h1 _ h0
  exact Module.Finite.of_surjective ((topLin φ) ∘ₗ (freeTop σ.I).toLinearMap)
    ((spec_epi_surj φ).comp (freeTop σ.I).surjective)

theorem flat_of_gen {R : CommRingCat.{u}} (N : (Spec R).Modules)
    (σ : N.GeneratingSections) (h : IsIso σ.π) : Module.Flat R Γ(N, ⊤) := by
  let φ : tilde (ModuleCat.of R (σ.I →₀ R)) ⟶ N := (tildeFinsupp σ.I).hom ≫ σ.π
  let e := tildeFinsupp (R := R) σ.I
  have : IsIso φ := @IsIso.comp_isIso _ _ _ _ _ _ _ e.isIso_hom h
  have h1 : Function.Bijective (topLin φ) :=
    ConcreteCategory.bijective_of_isIso (φ.app ⊤)
  exact Module.Flat.of_linearEquiv
    ((freeTop σ.I).trans (LinearEquiv.ofBijective (topLin φ) h1)).symm

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem exists_away {V : X.Opens} (hV : IsAffineOpen V) {ι : Type*} (W : ι → X.Opens)
    (hW : ⨆ i, W i = ⊤) (x : Spec Γ(X, V)) :
    ∃ (f : Γ(X, V)) (i : ι), x ∈ PrimeSpectrum.basicOpen f ∧
      (awayMap f ≫ hV.fromSpec).opensRange ≤ W i := by
  have hx : hV.fromSpec x ∈ ⨆ i, W i := by rw [hW]; trivial
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx
  obtain ⟨_, ⟨_, ⟨f, rfl⟩, rfl⟩, hxf, hfW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open
      (show x ∈ ((hV.fromSpec ⁻¹ᵁ W i : (Spec Γ(X, V)).Opens) : Set _) from hi)
      (hV.fromSpec ⁻¹ᵁ W i).2
  refine ⟨f, i, hxf, ?_⟩
  rintro _ ⟨y, rfl⟩
  have h1 : awayMap f y ∈ awayMap f ''ᵁ ⊤ := ⟨y, trivial, rfl⟩
  rw [awayMap_image_top] at h1
  exact hfW h1

open Scheme.Modules in
theorem finite_sections (M : X.Modules) (h : Coherent M)
    {V : X.Opens} (hV : IsAffineOpen V) :
    Module.Finite Γ(X, V) Γ(M.restrict hV.fromSpec, ⊤) := by
  have : M.IsQuasicoherent := abs_qc (R := X.ringCatSheaf) (M := M) h
  obtain ⟨σ, hσ⟩ := h.exists_quasicoherentData
  have hcov : ⨆ i, σ.X i = ⊤ := (Opens.coversTop_iff _ _).mp σ.coversTop
  apply finite_of_away
  intro x
  obtain ⟨f, i, hx, hr⟩ := exists_away hV σ.X hcov x
  refine ⟨f, hx, ?_⟩
  obtain ⟨σ', hI, -⟩ := loc_gen M (σ.presentation i).generators (awayMap f ≫ hV.fromSpec) hr
  let iso := (restrictFunctorComp (awayMap f) hV.fromSpec).app M
  obtain ⟨σ2, h5, -⟩ := abs_gen_iso iso σ'
  refine finite_of_gen _ σ2 ?_
  rw [h5, hI]
  exact (hσ.isFinite_presentation i).isFiniteType_generators.finite

open Scheme.Modules in
theorem flat_sections (M : X.Modules)
    (h : SheafOfModules.IsLocallyFree.{u, u, u} (R := X.ringCatSheaf) M)
    [M.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) :
    Module.Flat Γ(X, V) Γ(M.restrict hV.fromSpec, ⊤) := by
  obtain ⟨σ, hσ⟩ := h.exists_isLocallyFreeData
  have hcov : ⨆ i, σ.X i = ⊤ := (Opens.coversTop_iff _ _).mp σ.coversTop
  apply flat_of_away
  intro x
  obtain ⟨f, i, hx, hr⟩ := exists_away hV σ.X hcov x
  refine ⟨f, hx, ?_⟩
  obtain ⟨σ', hI, h2⟩ := loc_gen M (σ.generators i) (awayMap f ≫ hV.fromSpec) hr
  have h3 : IsIso σ'.π := h2 (hσ.isIso i)
  let iso := (restrictFunctorComp (awayMap f) hV.fromSpec).app M
  obtain ⟨σ2, -, h6⟩ := abs_gen_iso iso σ'
  exact flat_of_gen _ σ2 (h6 h3)

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

/-- The structure sheaf as a module. -/
noncomputable abbrev OO (X : Scheme.{u}) : X.Modules := SheafOfModules.unit X.ringCatSheaf

theorem dual_basis {R : Type u} [CommRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] [Module.Projective R M] :
    ∃ (n : ℕ) (l : Fin n → (M →ₗ[R] R)) (e : Fin n → (R →ₗ[R] M)),
      ∑ i, (e i) ∘ₗ (l i) = LinearMap.id := by
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  obtain ⟨g, hg⟩ := Module.projective_lifting_property f LinearMap.id hf
  refine ⟨n, fun i ↦ LinearMap.proj i ∘ₗ g, fun i ↦ f ∘ₗ LinearMap.single R (fun _ ↦ R) i, ?_⟩
  ext x
  have h1 : f (g x) = x := congr($hg x)
  conv_rhs => rw [LinearMap.id_apply, ← h1]
  rw [LinearMap.sum_apply]
  simp only [LinearMap.comp_apply, LinearMap.proj_apply]
  rw [← map_sum]
  congr 1
  exact LinearMap.sum_single_apply (fun _ ↦ R) (g x)

theorem retract_abs {A B : Type*} [Category A] [Category B] [Preadditive A] [Preadditive B]
    (F : A ⥤ B) [F.Additive] {M I : A} {N J : B} (φ : F.obj M ≅ N) (ψ : F.obj I ≅ J) {n : ℕ}
    (l : Fin n → (M ⟶ I)) (e : Fin n → (I ⟶ M)) (h : ∑ i, l i ≫ e i = 𝟙 M) :
    ∑ i, (φ.inv ≫ F.map (l i) ≫ ψ.hom) ≫ (ψ.inv ≫ F.map (e i) ≫ φ.hom) = 𝟙 N := by
  have h5 : ∀ i, (φ.inv ≫ F.map (l i) ≫ ψ.hom) ≫ (ψ.inv ≫ F.map (e i) ≫ φ.hom) = φ.inv ≫
      F.map (l i ≫ e i) ≫ φ.hom := by
    intro i
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [Functor.map_comp, Category.assoc]
  simp only [h5]
  rw [← Preadditive.comp_sum, ← Preadditive.sum_comp, ← Functor.map_sum, h, F.map_id,
    Category.id_comp, Iso.inv_hom_id]

theorem retract_of_iso {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (N : (Spec R).Modules)
    (φ : tilde M ≅ N) (h1 : Module.Finite R M) (h2 : Module.Projective R M) :
    ∃ (n : ℕ) (L : Fin n → (N ⟶ OO (Spec R))) (ε : Fin n → (OO (Spec R) ⟶ N)),
      ∑ i, L i ≫ ε i = 𝟙 N := by
  obtain ⟨n, l, e, hle⟩ := dual_basis (R := R) M
  let l' : Fin n → (M ⟶ ModuleCat.of R R) := fun i ↦ ModuleCat.ofHom (l i)
  let e' : Fin n → (ModuleCat.of R R ⟶ M) := fun i ↦ ModuleCat.ofHom (e i)
  have h6 : ∑ i, l' i ≫ e' i = 𝟙 M := by
    ext x
    have := congr($hle x)
    simpa [l', e'] using this
  exact ⟨n, _, _, retract_abs (tilde.functor R) φ tildeSelf l' e' h6⟩

theorem spec_retract {R : CommRingCat.{u}} [IsNoetherianRing R] (N : (Spec R).Modules)
    [N.IsQuasicoherent] (h1 : Module.Finite R Γ(N, ⊤)) (h2 : Module.Flat R Γ(N, ⊤)) :
    ∃ (n : ℕ) (L : Fin n → (N ⟶ OO (Spec R))) (ε : Fin n → (OO (Spec R) ⟶ N)),
      ∑ i, L i ≫ ε i = 𝟙 N := by
  have i2 : IsIso N.fromTildeΓ := Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  have h3 : Module.FinitePresentation R Γ(N, ⊤) := Module.finitePresentation_of_finite R _
  have h4 : Module.Projective R Γ(N, ⊤) := Module.Flat.projective_of_finitePresentation
  exact retract_of_iso ((modulesSpecToSheaf.obj N).presheaf.obj (op ⊤)) N
    (asIso N.fromTildeΓ) h1 h4

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

lemma image_preimage_of_le {V : X.Opens} (hV : IsAffineOpen V) {W : X.Opens} (hW : W ≤ V) :
    hV.fromSpec ''ᵁ (hV.fromSpec ⁻¹ᵁ W) = W := by
  rw [Scheme.Hom.image_preimage_eq_opensRange_inf, hV.opensRange_fromSpec]
  exact inf_eq_right.mpr hW

lemma sum_app {M N : X.Modules} {ι : Type*} (s : Finset ι) (f : ι → (M ⟶ N)) (U : X.Opens)
    (x : Γ(M, U)) : (∑ i ∈ s, f i).app U x = ∑ i ∈ s, (f i).app U x := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Scheme.Modules.Hom.add_app, ← ih]
    rfl

/-- The unit section. -/
noncomputable def one (X : Scheme.{u}) (U : X.Opens) : Γ(OO X, U) := (1 : Γ(X, U))

lemma one_map {U V : X.Opens} (h : V ≤ U) :
    (OO X).presheaf.map (homOfLE h).op (one X U) = one X V :=
  map_one (X.presheaf.map (homOfLE h).op).hom

lemma smul_one' {U : X.Opens} (r : Γ(OO X, U)) : (show Γ(X, U) from r) • one X U = r :=
  mul_one (show Γ(X, U) from r)

theorem retract_transfer (E : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) (n : ℕ)
    (L : Fin n → (E.restrict hV.fromSpec ⟶ OO (Spec Γ(X, V))))
    (ε : Fin n → (OO (Spec Γ(X, V)) ⟶ E.restrict hV.fromSpec))
    (h : ∑ i, L i ≫ ε i = 𝟙 (E.restrict hV.fromSpec)) :
    ∃ (e : Fin n → Γ(E, V)) (Λ : Fin n → ∀ W : X.Opens, W ≤ V → Γ(E, W) → Γ(X, W)),
      (∀ i W W' (hW : W ≤ V) (hW' : W' ≤ W) x,
        Λ i W' (hW'.trans hW) (E.presheaf.map (homOfLE hW').op x) =
          X.presheaf.map (homOfLE hW').op (Λ i W hW x)) ∧
      (∀ W (hW : W ≤ V) x, x = ∑ i, Λ i W hW x • E.presheaf.map (homOfLE hW).op (e i)) := by
  let j := hV.fromSpec
  have himg : ∀ W ≤ V, j ''ᵁ (j ⁻¹ᵁ W) = W := fun W hW ↦ image_preimage_of_le hV hW
  have htop : V ≤ j ''ᵁ ⊤ := by simp [j]
  let e' : Fin n → Γ(E, j ''ᵁ ⊤) := fun i ↦ (ε i).app ⊤ (one _ ⊤)
  let Λ' : Fin n → ∀ W', Γ(E, j ''ᵁ W') → Γ(X, j ''ᵁ W') := fun i W' x ↦
    (j.appIso W').inv ((L i).app W' x)
  have hnat : ∀ i W' W'' (hW : W'' ≤ W') (x : Γ(E, j ''ᵁ W')),
      Λ' i W'' (E.presheaf.map (homOfLE (Scheme.Hom.image_mono j hW)).op x) =
        X.presheaf.map (homOfLE (Scheme.Hom.image_mono j hW)).op (Λ' i W' x) := by
    intro i W' W'' hW x
    have h1 := app_map (L i) hW x
    have h2 := congr($(Scheme.Hom.appIso_inv_naturality j (homOfLE hW).op) ((L i).app W' x))
    refine (congrArg (fun z ↦ (j.appIso W'').inv z) h1).trans ?_
    exact h2
  have hsum : ∀ W' (x : Γ(E, j ''ᵁ W')), x = ∑ i, Λ' i W' x •
      E.presheaf.map (homOfLE (Scheme.Hom.image_mono j le_top)).op (e' i) := by
    intro W' x
    let x' : Γ(E.restrict hV.fromSpec, W') := x
    have h0 : (∑ i, L i ≫ ε i).app W' x' = x' := by rw [h]; rfl
    have h1 : ∑ i, (L i ≫ ε i).app W' x' = x' := (sum_app _ _ W' x').symm.trans h0
    refine h1.symm.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    let r : Γ(OO (Spec Γ(X, V)), W') := (L i).app W' x'
    have h2 : (ε i).app W' r = (show Γ(Spec Γ(X, V), W') from r) •
        (ε i).app W' (one _ W') := by
      rw [← Scheme.Modules.Hom.app_smul, smul_one']
    have h3 := app_map (ε i) (le_top (a := W')) (one _ ⊤)
    rw [one_map] at h3
    rw [h3] at h2
    exact h2
  refine ⟨fun i ↦ E.presheaf.map (homOfLE htop).op (e' i),
    fun i W hW x ↦ X.presheaf.map (homOfLE (himg W hW).ge).op
      (Λ' i (j ⁻¹ᵁ W) (E.presheaf.map (homOfLE (himg W hW).le).op x)), ?_, ?_⟩
  · intro i W W' hW hW' x
    beta_reduce
    have h1 := hnat i (j ⁻¹ᵁ W) (j ⁻¹ᵁ W') (Scheme.Hom.preimage_mono j hW')
      (E.presheaf.map (homOfLE (himg W hW).le).op x)
    rw [map_map] at h1 ⊢
    rw [h1, omap_map, omap_map]
  · intro W hW x
    have h1 := hsum (j ⁻¹ᵁ W) (E.presheaf.map (homOfLE (himg W hW).le).op x)
    have h2 := congr(E.presheaf.map (homOfLE (himg W hW).ge).op $h1)
    rw [map_map, map_self, map_sum] at h2
    refine h2.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [Scheme.Modules.map_smul, map_map, map_map]

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

/-- Sections over V1 are generated by those compatible with a section over V2. -/
def Gen (F : X.Modules) {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1) (h2 : V12 ≤ V2) : Prop :=
  Submodule.span Γ(X, V1) {a : Γ(F, V1) | ∃ b : Γ(F, V2),
    F.presheaf.map (homOfLE h1).op a = F.presheaf.map (homOfLE h2).op b} = ⊤

/-- The map on sections as a linear map. -/
noncomputable def appL {M N : X.Modules} (φ : M ⟶ N) (U : X.Opens) :
    Γ(M, U) →ₗ[Γ(X, U)] Γ(N, U) where
  toFun x := φ.app U x
  map_add' x y := map_add _ x y
  map_smul' r x := Scheme.Modules.Hom.app_smul φ r x

theorem gen_quot {B C : X.Modules} [B.IsQuasicoherent] [C.IsQuasicoherent] (φ : B ⟶ C) [Epi φ]
    {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1) (h2 : V12 ≤ V2) (hV : IsAffineOpen V1)
    (hB : Gen B h1 h2) : Gen C h1 h2 := by
  unfold Gen at hB ⊢
  rw [eq_top_iff]
  intro c _
  obtain ⟨b, rfl⟩ := qc_epi_surj φ hV c
  have hb : b ∈ (⊤ : Submodule Γ(X, V1) Γ(B, V1)) := trivial
  rw [← hB] at hb
  have h3 := Submodule.mem_map_of_mem (f := appL φ V1) hb
  rw [Submodule.map_span] at h3
  refine Submodule.span_mono ?_ h3
  rintro _ ⟨a, ⟨a', ha⟩, rfl⟩
  refine ⟨φ.app V2 a', ?_⟩
  change C.presheaf.map (homOfLE h1).op (φ.app V1 a) = _
  rw [← app_map, ← app_map, ha]

theorem gen_tensor {A B T : X.Modules} (p : Pairing A B T) (hp : Compatible p)
    {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1) (h2 : V12 ≤ V2)
    (hT : Submodule.span Γ(X, V1) {z : Γ(T, V1) | ∃ x y, z = p V1 x y} = ⊤)
    (hA : Gen A h1 h2) (hB : Gen B h1 h2) : Gen T h1 h2 := by
  unfold Gen at hA hB ⊢
  rw [eq_top_iff, ← hT, Submodule.span_le]
  rintro _ ⟨x, y, rfl⟩
  refine LinearMap.BilinMap.apply_apply_mem_of_mem_span _ _ _ (p V1) ?_ x y
    (by rw [hA]; trivial) (by rw [hB]; trivial)
  rintro a ⟨a', ha⟩ b ⟨b', hb⟩
  refine Submodule.subset_span ⟨p V2 a' b', ?_⟩
  rw [hp, hp, ha, hb]

theorem split_sections (F : X.Modules) [F.IsQuasicoherent] {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1)
    (h2 : V12 ≤ V2) (hV : IsAffineOpen V1) (t : Γ(X, V1)) (ht : X.basicOpen t = V12)
    (hO : ∀ c : Γ(X, V12), ∃ (a : Γ(X, V1)) (b : Γ(X, V2)),
      c = X.presheaf.map (homOfLE h1).op a + X.presheaf.map (homOfLE h2).op b)
    (hF : Gen F h1 h2) (s : Γ(F, V12)) : ∃ (a : Γ(F, V1)) (b : Γ(F, V2)),
      s = F.presheaf.map (homOfLE h1).op a + F.presheaf.map (homOfLE h2).op b := by
  have key : ∀ y ∈ Submodule.span Γ(X, V1) {a : Γ(F, V1) | ∃ b : Γ(F, V2),
      F.presheaf.map (homOfLE h1).op a = F.presheaf.map (homOfLE h2).op b},
      ∀ c : Γ(X, V12), ∃ (a : Γ(F, V1)) (b : Γ(F, V2)),
      c • F.presheaf.map (homOfLE h1).op y =
        F.presheaf.map (homOfLE h1).op a + F.presheaf.map (homOfLE h2).op b := by
    intro y hy
    induction hy using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨y', hy'⟩ := hy
      intro c
      obtain ⟨c1, c2, rfl⟩ := hO c
      refine ⟨c1 • y, c2 • y', ?_⟩
      rw [Scheme.Modules.map_smul, Scheme.Modules.map_smul, add_smul, hy']
    | zero =>
      intro c
      exact ⟨0, 0, by simp⟩
    | add y z _ _ hy hz =>
      intro c
      obtain ⟨a, b, h⟩ := hy c
      obtain ⟨a', b', h'⟩ := hz c
      refine ⟨a + a', b + b', ?_⟩
      rw [map_add, smul_add, h, h', map_add, map_add]
      abel
    | smul r y _ hy =>
      intro c
      obtain ⟨a, b, h⟩ := hy (c * X.presheaf.map (homOfLE h1).op r)
      exact ⟨a, b, by rw [Scheme.Modules.map_smul, ← mul_smul, h]⟩
  subst ht
  obtain ⟨n, y, hy⟩ := qc_lift F hV t s
  have hu : IsUnit (X.presheaf.map (homOfLE h1).op t) := RingedSpace.isUnit_res_basicOpen _ t
  obtain ⟨w, hw⟩ := hu.pow n
  obtain ⟨a, b, h⟩ := key y (by rw [show _ = _ from hF]; trivial) (↑w⁻¹)
  refine ⟨a, b, ?_⟩
  rw [← h, hy, ← mul_smul, ← hw, Units.inv_mul, one_smul]

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem lift_pair (e : ShortComplex X.Modules) (he : e.ShortExact) [e.X₁.IsQuasicoherent]
    [e.X₂.IsQuasicoherent] [e.X₃.IsQuasicoherent] {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1)
    (h2 : V12 ≤ V2) (hV1 : IsAffineOpen V1) (hV2 : IsAffineOpen V2)
    (hs : ∀ s : Γ(e.X₁, V12), ∃ (a : Γ(e.X₁, V1)) (b : Γ(e.X₁, V2)),
      s = e.X₁.presheaf.map (homOfLE h1).op a + e.X₁.presheaf.map (homOfLE h2).op b)
    (c : Γ(e.X₃, V1)) (c' : Γ(e.X₃, V2))
    (hc : e.X₃.presheaf.map (homOfLE h1).op c = e.X₃.presheaf.map (homOfLE h2).op c') :
    ∃ (b : Γ(e.X₂, V1)) (b' : Γ(e.X₂, V2)), e.g.app V1 b = c ∧ e.g.app V2 b' = c' ∧
      e.X₂.presheaf.map (homOfLE h1).op b = e.X₂.presheaf.map (homOfLE h2).op b' := by
  have := he.mono_f
  have := he.epi_g
  obtain ⟨b, rfl⟩ := qc_epi_surj e.g hV1 c
  obtain ⟨b', rfl⟩ := qc_epi_surj e.g hV2 c'
  have h3 : e.g.app V12 (e.X₂.presheaf.map (homOfLE h1).op b -
      e.X₂.presheaf.map (homOfLE h2).op b') = 0 := by
    rw [map_sub, app_map, app_map, hc, sub_self]
  obtain ⟨x, hx⟩ := sections_exact e he.exact V12 _ h3
  obtain ⟨a, a', ha⟩ := hs x
  have h0 : ∀ (V : X.Opens) (z : Γ(e.X₁, V)), e.g.app V (e.f.app V z) = 0 := by
    intro V z
    have h4 : (e.f ≫ e.g).app V z = 0 := by rw [e.zero]; rfl
    exact h4
  refine ⟨b - e.f.app V1 a, b' + e.f.app V2 a', ?_, ?_, ?_⟩
  · rw [map_sub, h0, sub_zero]
  · rw [map_add, h0, add_zero]
  · rw [map_sub, map_add, ← app_map, ← app_map]
    rw [ha, map_add] at hx
    rw [← eq_sub_iff_add_eq.mp hx]
    abel

theorem gen_ext (e : ShortComplex X.Modules) (he : e.ShortExact) [e.X₁.IsQuasicoherent]
    [e.X₂.IsQuasicoherent] [e.X₃.IsQuasicoherent] {V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1)
    (h2 : V12 ≤ V2)
    (hl : ∀ (c : Γ(e.X₃, V1)) (c' : Γ(e.X₃, V2)),
      e.X₃.presheaf.map (homOfLE h1).op c = e.X₃.presheaf.map (homOfLE h2).op c' →
      ∃ (b : Γ(e.X₂, V1)) (b' : Γ(e.X₂, V2)), e.g.app V1 b = c ∧ e.g.app V2 b' = c' ∧
        e.X₂.presheaf.map (homOfLE h1).op b = e.X₂.presheaf.map (homOfLE h2).op b')
    (hG1 : Gen e.X₁ h1 h2) (hG3 : Gen e.X₃ h1 h2) : Gen e.X₂ h1 h2 := by
  have := he.mono_f
  unfold Gen at hG1 hG3 ⊢
  rw [eq_top_iff]
  intro y _
  have h3 : e.g.app V1 y ∈ (⊤ : Submodule Γ(X, V1) Γ(e.X₃, V1)) := trivial
  rw [← hG3] at h3
  have h4 : Submodule.span Γ(X, V1) {a : Γ(e.X₃, V1) | ∃ b : Γ(e.X₃, V2),
      e.X₃.presheaf.map (homOfLE h1).op a = e.X₃.presheaf.map (homOfLE h2).op b} ≤
      (Submodule.span Γ(X, V1) {a : Γ(e.X₂, V1) | ∃ b : Γ(e.X₂, V2),
      e.X₂.presheaf.map (homOfLE h1).op a = e.X₂.presheaf.map (homOfLE h2).op b}).map
        (appL e.g V1) := by
    rw [Submodule.span_le]
    rintro c ⟨c', hc⟩
    obtain ⟨b, b', rfl, -, hb⟩ := hl c c' hc
    exact ⟨b, Submodule.subset_span ⟨b', hb⟩, rfl⟩
  obtain ⟨z, hz, hzy⟩ := h4 h3
  have h5 : e.g.app V1 (y - z) = 0 := by
    rw [map_sub, sub_eq_zero]
    exact hzy.symm
  obtain ⟨x, hx⟩ := sections_exact e he.exact V1 _ h5
  have h6 : x ∈ (⊤ : Submodule Γ(X, V1) Γ(e.X₁, V1)) := trivial
  rw [← hG1] at h6
  have h7 := Submodule.mem_map_of_mem (f := appL e.f V1) h6
  rw [Submodule.map_span] at h7
  have h8 : appL e.f V1 x ∈ Submodule.span Γ(X, V1) {a : Γ(e.X₂, V1) | ∃ b : Γ(e.X₂, V2),
      e.X₂.presheaf.map (homOfLE h1).op a = e.X₂.presheaf.map (homOfLE h2).op b} := by
    refine Submodule.span_mono ?_ h7
    rintro _ ⟨a, ⟨a', ha⟩, rfl⟩
    refine ⟨e.f.app V2 a', ?_⟩
    change e.X₂.presheaf.map (homOfLE h1).op (e.f.app V1 a) = _
    rw [← app_map, ← app_map, ha]
  have h9 : y = z + appL e.f V1 x := by
    have : appL e.f V1 x = y - z := hx
    rw [this]
    abel
  rw [h9]
  exact add_mem hz h8

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

/-- On the open set V the module is a retract of a finite free one, compatibly with restrictions. -/
def Retr (E : X.Modules) (V : X.Opens) : Prop :=
  ∃ (n : ℕ) (e : Fin n → Γ(E, V)) (Λ : Fin n → ∀ W : X.Opens, W ≤ V → Γ(E, W) → Γ(X, W)),
      (∀ i W W' (hW : W ≤ V) (hW' : W' ≤ W) x,
        Λ i W' (hW'.trans hW) (E.presheaf.map (homOfLE hW').op x) =
          X.presheaf.map (homOfLE hW').op (Λ i W hW x)) ∧
      (∀ W (hW : W ≤ V) x, x = ∑ i, Λ i W hW x • E.presheaf.map (homOfLE hW).op (e i))

theorem qc_of_coh {F : X.Modules} (h : Coherent F) : F.IsQuasicoherent :=
  abs_qc (R := X.ringCatSheaf) (M := F) h

theorem retr_of_bundle (E : X.Modules) (hE : Coherent E)
    (hl : SheafOfModules.IsLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    {V : X.Opens} (hV : IsAffineOpen V) (hN : IsNoetherianRing Γ(X, V)) : Retr E V := by
  have : E.IsQuasicoherent := qc_of_coh hE
  obtain ⟨n, L, ε, h⟩ := spec_retract (E.restrict hV.fromSpec) (finite_sections E hE hV)
    (flat_sections E hl hV)
  exact ⟨n, retract_transfer E hV n L ε h⟩

theorem retr_inj {E : X.Modules} {V W W' : X.Opens} (h : Retr E V) (hW : W ≤ V) (hW' : W' ≤ W)
    (hi : Function.Injective (X.presheaf.map (homOfLE hW').op)) :
    Function.Injective (E.presheaf.map (homOfLE hW').op) := by
  obtain ⟨n, e, Λ, hn, hs⟩ := h
  intro x y hxy
  rw [hs W hW x, hs W hW y]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  congr 1
  apply hi
  rw [← hn i W W' hW hW', ← hn i W W' hW hW', hxy]

theorem retr_surj {E : X.Modules} {V W W' : X.Opens} (h : Retr E V) (hW : W ≤ V) (hW' : W' ≤ W)
    (hi : Function.Surjective (X.presheaf.map (homOfLE hW').op)) :
    Function.Surjective (E.presheaf.map (homOfLE hW').op) := by
  obtain ⟨n, e, Λ, hn, hs⟩ := h
  intro y
  choose r hr using fun i ↦ hi (Λ i W' (hW'.trans hW) y)
  refine ⟨∑ i, r i • E.presheaf.map (homOfLE hW).op (e i), ?_⟩
  conv_rhs => rw [hs W' (hW'.trans hW) y]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Scheme.Modules.map_smul, hr, map_map]

theorem gen_bundle (E : X.Modules) {U V1 V2 V12 : X.Opens} (h1 : V12 ≤ V1) (h2 : V12 ≤ V2)
    (hr1 : Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V1 ⊓ U ≤ V1)).op))
    (hr2 : Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V2 ⊓ U ≤ V2)).op))
    (hr12 : Function.Injective (X.presheaf.map (homOfLE (inf_le_left : V12 ⊓ U ≤ V12)).op))
    (hU : Retr E U) (hV1 : Retr E V1) (hV2 : Retr E V2) : Gen E h1 h2 := by
  have i1 := retr_inj hV1 le_rfl inf_le_left hr1.1
  have s1 := retr_surj hV1 le_rfl inf_le_left hr1.2
  have s2 := retr_surj hV2 le_rfl inf_le_left hr2.2
  have i12 := retr_inj hV1 h1 inf_le_left hr12
  obtain ⟨n, f, M, hn, hs⟩ := hU
  unfold Gen
  rw [eq_top_iff]
  intro y _
  choose F hF using fun j ↦ s1 (E.presheaf.map (homOfLE (inf_le_right : V1 ⊓ U ≤ U)).op (f j))
  choose F' hF' using fun j ↦ s2 (E.presheaf.map (homOfLE (inf_le_right : V2 ⊓ U ≤ U)).op (f j))
  have hc : ∀ j, E.presheaf.map (homOfLE h1).op (F j) = E.presheaf.map (homOfLE h2).op (F' j) := by
    intro j
    apply i12
    have a1 := congr(E.presheaf.map (homOfLE (inf_le_inf_right U h1)).op $(hF j))
    have a2 := congr(E.presheaf.map (homOfLE (inf_le_inf_right U h2)).op $(hF' j))
    rw [map_map, map_map] at a1 a2 ⊢
    exact a1.trans a2.symm
  choose r hr using fun j ↦ hr1.2 (M j (V1 ⊓ U) inf_le_right
    (E.presheaf.map (homOfLE (inf_le_left : V1 ⊓ U ≤ V1)).op y))
  have hy : y = ∑ j, r j • F j := by
    apply i1
    rw [map_sum]
    refine (hs (V1 ⊓ U) inf_le_right _).trans (Finset.sum_congr rfl fun j _ ↦ ?_)
    rw [Scheme.Modules.map_smul, hr, hF]
  rw [hy]
  exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨F' j, hc j⟩)

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem spec_quot {R : CommRingCat.{u}} (m : Ideal R) :
    ∃ (Q : (Spec R).Modules) (π : OO (Spec R) ⟶ Q), Q.IsQuasicoherent ∧
      (∀ r : R, π.app ⊤ ((Scheme.ΓSpecIso R).inv r) = 0 ↔ r ∈ m) ∧
      (∀ (W : (Spec R).Opens), (∀ x ∈ W, ∃ f ∈ m, x ∈ PrimeSpectrum.basicOpen f) →
        ∀ z : Γ(Q, W), z = 0) := by
  let P : ModuleCat.{u} R := ModuleCat.of R (R ⧸ m)
  let g : ModuleCat.of R R ⟶ P := ModuleCat.ofHom m.mkQ
  have hP : ∀ (f : R) (y : P), f ∈ m → f • y = 0 := by
    intro f y hf
    obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective y
    have h1 : f • (Ideal.Quotient.mk m y) = Ideal.Quotient.mk m (f * y) := rfl
    exact h1.trans (Ideal.Quotient.eq_zero_iff_mem.mpr (m.mul_mem_right y hf))
  have h4 : Function.Bijective (tilde.toOpen P ⊤) :=
    ConcreteCategory.bijective_of_isIso (tilde.toOpen P ⊤)
  refine ⟨tilde P, tildeSelf.inv ≫ tilde.map g, inferInstance, ?_, ?_⟩
  · intro r
    have h3 : (tildeSelf.inv ≫ tilde.map g).app ⊤ ((Scheme.ΓSpecIso R).inv r) =
        tilde.toOpen P ⊤ (g r) :=
      congr($(tilde.toOpen_map_app g ⊤).hom r)
    rw [h3]
    constructor
    · intro h
      have h5 := h4.1 (h.trans (map_zero (tilde.toOpen P ⊤).hom).symm)
      exact Ideal.Quotient.eq_zero_iff_mem.mp h5
    · intro h
      have h5 : g r = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr h
      rw [h5]
      exact map_zero (tilde.toOpen P ⊤).hom
  · intro W hW z
    apply TopCat.Presheaf.IsSheaf.section_ext (tilde P).isSheaf
    intro x hx
    obtain ⟨f, hf, hxf⟩ := hW x hx
    obtain ⟨_, ⟨_, ⟨g', rfl⟩, rfl⟩, hxg, hgW⟩ :=
      PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hx W.2
    let D : (Spec R).Opens := PrimeSpectrum.basicOpen (f * g')
    have hDW : D ≤ W := (PrimeSpectrum.basicOpen_mul_le_right f g').trans hgW
    refine ⟨D, hDW, ?_, ?_⟩
    · change x ∈ PrimeSpectrum.basicOpen (f * g')
      rw [PrimeSpectrum.basicOpen_mul]
      exact ⟨hxf, hxg⟩
    · rw [map_zero]
      obtain ⟨n, y, hy⟩ := spec_lift (tilde P) (f * g') D rfl
        ((tilde P).presheaf.map (homOfLE hDW).op z)
      obtain ⟨y', rfl⟩ := h4.2 y
      have h6 : (f * g') • (show Γ(tilde P, ⊤) from tilde.toOpen P ⊤ y') = 0 := by
        have h7 := (tilde.toOpen P ⊤).hom.map_smul (f * g') y'
        rw [hP _ _ (m.mul_mem_right g' hf), map_zero] at h7
        exact h7.symm
      have h8 := congr((tilde P).presheaf.map (homOfLE (le_top (a := D))).op $h6)
      rw [map_zero, Scheme.Modules.map_smul_Spec] at h8
      erw [hy] at h8
      rw [← mul_smul, ← pow_succ'] at h8
      have h9 := ((tilde P).isSMulRegular_of_le_basicOpen (U := D) (f := f * g') le_rfl).pow (n + 1)
      exact h9.right_eq_zero_of_smul h8

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem quot_sheaf {V : X.Opens} (hV : IsAffineOpen V) (m : Ideal Γ(X, V)) :
    ∃ (P : X.Modules) (π : OO X ⟶ P), (P.restrict hV.fromSpec).IsQuasicoherent ∧
      (∀ r : Γ(X, V), π.app V (show Γ(OO X, V) from r) = 0 ↔ r ∈ m) ∧
      (∀ W : X.Opens, (∀ x ∈ W ⊓ V, ∃ f ∈ m, x ∈ X.basicOpen f) →
        ∀ z : Γ(P, W), z = 0) := by
  obtain ⟨Q, π0, hQ, h1, h2⟩ := spec_quot (R := Γ(X, V)) m
  let j := hV.fromSpec
  let adj := Scheme.Modules.restrictAdjunction j
  let π1 : (OO X).restrict j ⟶ Q := (Scheme.Modules.restrictUnitIso j).hom ≫ π0
  let π : OO X ⟶ (Scheme.Modules.pushforward j).obj Q := adj.homEquiv _ _ π1
  have hπ : π = adj.unit.app (OO X) ≫ (Scheme.Modules.pushforward j).map π1 :=
    adj.homEquiv_unit _ _ _
  refine ⟨(Scheme.Modules.pushforward j).obj Q, π, ?_, ?_, ?_⟩
  · exact (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso
      ((Scheme.Modules.restrictFunctorAdjCounitIso j).app Q).symm hQ
  · intro r
    rw [← h1]
    let W : (Spec Γ(X, V)).Opens := j ⁻¹ᵁ V
    have e1 : π.app V (show Γ(OO X, V) from r) =
        π0.app W ((j.appIso W).hom (X.presheaf.map (homOfLE (fromSpec_image_le hV W)).op r)) := by
      rw [hπ]
      rfl
    have e2 : (j.appIso W).hom (X.presheaf.map (homOfLE (fromSpec_image_le hV W)).op r) =
        (Spec Γ(X, V)).presheaf.map W.leTop.op ((Scheme.ΓSpecIso Γ(X, V)).inv r) := by
      rw [← appIso_inv_eq hV W r]
      exact congr($((j.appIso W).inv_hom_id) _)
    have e3 : π0.app W ((Spec Γ(X, V)).presheaf.map W.leTop.op ((Scheme.ΓSpecIso Γ(X, V)).inv r)) =
        Q.presheaf.map (homOfLE (le_top (a := W))).op
          (π0.app ⊤ ((Scheme.ΓSpecIso Γ(X, V)).inv r)) :=
      app_map π0 (le_top (a := W)) ((Scheme.ΓSpecIso Γ(X, V)).inv r)
    rw [e1, e2, e3]
    have hW : (⊤ : (Spec Γ(X, V)).Opens) ≤ W := by
      have : W = ⊤ := hV.fromSpec_preimage_self
      exact this.ge
    constructor
    · intro h
      have h3 := congr(Q.presheaf.map (homOfLE hW).op $h)
      rw [map_map, map_self] at h3
      exact h3.trans (map_zero (Q.presheaf.map (homOfLE hW).op).hom)
    · intro h
      exact (congrArg (Q.presheaf.map (homOfLE (le_top (a := W))).op) h).trans
        (map_zero (Q.presheaf.map (homOfLE (le_top (a := W))).op).hom)
  · intro W hW z
    refine h2 (j ⁻¹ᵁ W) (fun x hx ↦ ?_) z
    have hx2 : j x ∈ V := by
      have : j x ∈ j.opensRange := ⟨x, rfl⟩
      rwa [hV.opensRange_fromSpec] at this
    obtain ⟨f, hf, hxf⟩ := hW (j x) ⟨hx, hx2⟩
    refine ⟨f, hf, ?_⟩
    rw [← hV.fromSpec_preimage_basicOpen f]
    exact hxf

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

/-- The kernel of a morphism of quasicoherent modules on an affine scheme is quasicoherent. -/
theorem ker_qc {R : CommRingCat.{u}} {N' N N'' : (Spec R).Modules} [N.IsQuasicoherent]
    [N''.IsQuasicoherent] (i : N' ⟶ N) (π : N ⟶ N'')
    (hi : ∀ W, Function.Injective (i.app W))
    (hex : ∀ W (x : Γ(N, W)), π.app W x = 0 ↔ ∃ y, i.app W y = x) : N'.IsQuasicoherent := by
  rw [isQuasicoherent_iff_isIso_fromTildeΓ, isIso_fromTildeΓ_iff_isLocalizing]
  intro f
  let D : (Spec R).Opens := PrimeSpectrum.basicOpen f
  have hN := isLocalized_res N f D rfl
  have hN2 := isLocalized_res N'' f D rfl
  have hsm : ∀ {A B : (Spec R).Modules} (φ : A ⟶ B) (W : (Spec R).Opens) (r : R) (x : Γ(A, W)),
      φ.app W (r • x) = r • φ.app W x := fun φ W r x ↦
    ((modulesSpecToSheaf.map φ).1.app (op W)).hom.map_smul r x
  apply IsLocalizedModule.Away.mk_of_addCommGroup
  · exact Scheme.Modules.isUnit_algebraMap_end_of_le_basicOpen f le_rfl
  · intro x
    let x' : Γ(N', D) := x
    obtain ⟨n, y, hy⟩ := spec_lift N f D rfl (i.app D x')
    have h1 : N''.presheaf.map (homOfLE (le_top (a := D))).op (π.app ⊤ y) = 0 := by
      rw [← app_map, hy, hsm, (hex D _).mpr ⟨x', rfl⟩, smul_zero]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
      ((modulesSpecToSheaf.obj N'').obj.map D.leTop.op).hom (m := π.app ⊤ y)).mp h1
    have hm' : f ^ m • π.app ⊤ y = 0 := hm
    rw [← hsm] at hm'
    obtain ⟨t, ht⟩ := (hex ⊤ _).mp hm'
    refine ⟨m + n, t, ?_⟩
    apply hi D
    have h2 : i.app D (N'.presheaf.map (homOfLE (le_top (a := D))).op t) =
        f ^ (m + n) • i.app D x' := by
      rw [app_map, ht, Scheme.Modules.map_smul_Spec]
      erw [hy]
      rw [← mul_smul, ← pow_add]
    rw [← hsm] at h2
    exact h2.symm
  · intro x hx
    let x' : Γ(N', ⊤) := x
    have h1 : N.presheaf.map (homOfLE (le_top (a := D))).op (i.app ⊤ x') = 0 := by
      rw [← app_map]
      have hx' : N'.presheaf.map (homOfLE (le_top (a := D))).op x' = 0 := hx
      rw [hx', map_zero]
    obtain ⟨⟨_, m, rfl⟩, hm⟩ := (IsLocalizedModule.eq_zero_iff (.powers f)
      ((modulesSpecToSheaf.obj N).obj.map D.leTop.op).hom (m := i.app ⊤ x')).mp h1
    have hm' : f ^ m • i.app ⊤ x' = 0 := hm
    refine ⟨m, ?_⟩
    apply hi ⊤
    rw [← hsm] at hm'
    exact hm'.trans (map_zero _).symm

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem chart_ker {G N P : X.Modules} (i : G ⟶ N) (π : N ⟶ P) {V : X.Opens}
    (hV : IsAffineOpen V) (hi : ∀ W, Function.Injective (i.app W))
    (hex : ∀ W ≤ V, ∀ x : Γ(N, W), π.app W x = 0 ↔ ∃ y, i.app W y = x)
    (hN : (N.restrict hV.fromSpec).IsQuasicoherent)
    (hP : (P.restrict hV.fromSpec).IsQuasicoherent) :
    (G.restrict hV.fromSpec).IsQuasicoherent :=
  ker_qc ((Scheme.Modules.restrictFunctor hV.fromSpec).map i)
    ((Scheme.Modules.restrictFunctor hV.fromSpec).map π) (fun W ↦ hi _)
    (fun W ↦ hex _ (fromSpec_image_le hV W))

theorem chart_fin {G N : X.Modules} (i : G ⟶ N) {V : X.Opens}
    (hV : IsAffineOpen V) (hi : ∀ W, Function.Injective (i.app W))
    (hR : IsNoetherianRing Γ(X, V))
    (hN : Module.Finite Γ(X, V) Γ(N.restrict hV.fromSpec, ⊤)) :
    Module.Finite Γ(X, V) Γ(G.restrict hV.fromSpec, ⊤) := by
  have h1 : IsNoetherian Γ(X, V) Γ(N.restrict hV.fromSpec, ⊤) :=
    isNoetherian_of_isNoetherianRing_of_finite _ _
  exact Module.Finite.of_injective
    (topLin ((Scheme.Modules.restrictFunctor hV.fromSpec).map i)) (hi _)

theorem finite_of_iso {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (N : (Spec R).Modules)
    (φ : tilde M ≅ N) (h1 : Module.Finite R M) : Module.Finite R Γ(N, ⊤) := by
  have h2 : Function.Surjective (topLin φ.hom) :=
    (ConcreteCategory.bijective_of_isIso (φ.hom.app ⊤)).2
  exact Module.Finite.of_surjective ((topLin φ.hom) ∘ₗ (tilde.isoTop M).toLinearEquiv.toLinearMap)
    (h2.comp (tilde.isoTop M).toLinearEquiv.surjective)

theorem oo_chart {V : X.Opens} (hV : IsAffineOpen V) :
    ((OO X).restrict hV.fromSpec).IsQuasicoherent ∧
      Module.Finite Γ(X, V) Γ((OO X).restrict hV.fromSpec, ⊤) := by
  let φ : tilde (ModuleCat.of Γ(X, V) Γ(X, V)) ≅ (OO X).restrict hV.fromSpec :=
    tildeSelf ≪≫ (Scheme.Modules.restrictUnitIso hV.fromSpec).symm
  refine ⟨?_, finite_of_iso _ _ φ (Module.Finite.self _)⟩
  exact (SheafOfModules.isQuasicoherent (Spec Γ(X, V)).ringCatSheaf).prop_of_iso φ inferInstance

theorem ideal_sheaf {U V V' : X.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (hV' : IsAffineOpen V') (hcov : U ⊔ V ⊔ V' = ⊤) (nU : IsNoetherianRing Γ(X, U))
    (nV : IsNoetherianRing Γ(X, V)) (nV' : IsNoetherianRing Γ(X, V')) (m : Ideal Γ(X, V))
    (h1 : ∀ x ∈ U ⊓ V, ∃ f ∈ m, x ∈ X.basicOpen f)
    (h2 : ∀ x ∈ V' ⊓ V, ∃ f ∈ m, x ∈ X.basicOpen f) :
    ∃ (G : X.Modules) (i : G ⟶ OO X), Coherent G ∧ (∀ W, Function.Injective (i.app W)) ∧
      (∀ r : Γ(OO X, V), (∃ y, i.app V y = r) ↔ (show Γ(X, V) from r) ∈ m) ∧
      (∀ r : Γ(OO X, V'), ∃ y, i.app V' y = r) := by
  obtain ⟨P, π, hP, hm, h0⟩ := quot_sheaf hV m
  let e : ShortComplex X.Modules := ShortComplex.mk (kernel.ι π) π (kernel.condition π)
  have he : e.Exact := ShortComplex.exact_of_f_is_kernel _ (kernelIsKernel π)
  have hmono : Mono e.f := inferInstanceAs (Mono (kernel.ι π))
  have hi : ∀ W, Function.Injective (e.f.app W) := fun W ↦ sections_inj e.f W
  have hex : ∀ W (x : Γ(OO X, W)), π.app W x = 0 ↔ ∃ y, e.f.app W y = x := by
    intro W x
    constructor
    · intro h
      exact sections_exact e he W x h
    · rintro ⟨y, rfl⟩
      have h4 : (e.f ≫ e.g).app W y = 0 := by rw [e.zero]; rfl
      exact h4
  have hz1 : ∀ W ≤ U, ∀ x : Γ(OO X, W), π.app W x = 0 := fun W hW x ↦
    h0 W (fun y hy ↦ h1 y ⟨hW hy.1, hy.2⟩) _
  have hz2 : ∀ W ≤ V', ∀ x : Γ(OO X, W), π.app W x = 0 := fun W hW x ↦
    h0 W (fun y hy ↦ h2 y ⟨hW hy.1, hy.2⟩) _
  refine ⟨e.X₁, e.f, ?_, hi, ?_, ?_⟩
  · refine fp_of_affine_cover (ι := {W : X.Opens // W = U ∨ W = V ∨ W = V'}) e.X₁
      (fun W ↦ W.1) ?_ ?_ ?_ ?_ ?_
    · rw [eq_top_iff, ← hcov]
      refine sup_le (sup_le ?_ ?_) ?_
      · exact le_iSup (fun W : {W : X.Opens // W = U ∨ W = V ∨ W = V'} ↦ W.1) ⟨U, .inl rfl⟩
      · exact le_iSup (fun W : {W : X.Opens // W = U ∨ W = V ∨ W = V'} ↦ W.1) ⟨V, .inr (.inl rfl)⟩
      · exact le_iSup (fun W : {W : X.Opens // W = U ∨ W = V ∨ W = V'} ↦ W.1) ⟨V', .inr (.inr rfl)⟩
    · rintro ⟨W, rfl | rfl | rfl⟩ <;> assumption
    · rintro ⟨W, rfl | rfl | rfl⟩ <;> assumption
    · rintro ⟨W, rfl | rfl | rfl⟩
      · refine chart_ker e.f (0 : OO X ⟶ OO X) _ hi (fun W' hW' x ↦ ?_) (oo_chart _).1 (oo_chart _).1
        rw [← hex, hz1 W' hW' x]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
      · exact chart_ker e.f π _ hi (fun W' _ x ↦ hex W' x) (oo_chart _).1 hP
      · refine chart_ker e.f (0 : OO X ⟶ OO X) _ hi (fun W' hW' x ↦ ?_) (oo_chart _).1 (oo_chart _).1
        rw [← hex, hz2 W' hW' x]
        exact ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩
    · rintro ⟨W, rfl | rfl | rfl⟩
      · exact chart_fin e.f _ hi nU (oo_chart _).2
      · exact chart_fin e.f _ hi nV (oo_chart _).2
      · exact chart_fin e.f _ hi nV' (oo_chart _).2
  · intro r
    rw [← hex]
    exact hm r
  · intro r
    exact (hex _ _).mp (hz2 V' le_rfl r)

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {X : Scheme.{u}}

theorem gen_closed_tensor {A B T : X.Modules} (hA : A ∈ Generated X) (hB : B ∈ Generated X)
    (hT : IsSheafTensor A B T) : T ∈ Generated X :=
  fun S hS ↦ hS.2.2.1 A (hA S hS) B (hB S hS) T hT

theorem gen_closed_ext (e : ShortComplex X.Modules) (he : e.ShortExact) (h1 : e.X₁ ∈ Generated X)
    (h3 : e.X₃ ∈ Generated X) : e.X₂ ∈ Generated X :=
  fun S hS ↦ hS.2.2.2.2 e he (h1 S hS) (h3 S hS)

theorem key (hmain : Generated X = {F : X.Modules | Coherent F}) {U V1 V2 V12 : X.Opens}
    (hU : IsAffineOpen U) (hV1 : IsAffineOpen V1) (hV2 : IsAffineOpen V2)
    (hcov : U ⊔ V1 ⊔ V2 = ⊤) (nU : IsNoetherianRing Γ(X, U)) (n1 : IsNoetherianRing Γ(X, V1))
    (n2 : IsNoetherianRing Γ(X, V2)) (h1 : V12 ≤ V1) (h2 : V12 ≤ V2) (h12 : V1 ⊓ V2 ≤ V12)
    (t : Γ(X, V1)) (ht : X.basicOpen t = V12)
    (hO : ∀ c : Γ(X, V12), ∃ (a : Γ(X, V1)) (b : Γ(X, V2)),
      c = X.presheaf.map (homOfLE h1).op a + X.presheaf.map (homOfLE h2).op b)
    (hr1 : Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V1 ⊓ U ≤ V1)).op))
    (hr2 : Function.Bijective (X.presheaf.map (homOfLE (inf_le_left : V2 ⊓ U ≤ V2)).op))
    (hr12 : Function.Injective (X.presheaf.map (homOfLE (inf_le_left : V12 ⊓ U ≤ V12)).op))
    (m : Ideal Γ(X, V1)) (htm : t ∈ m) (hUm : ∀ x ∈ U ⊓ V1, ∃ f ∈ m, x ∈ X.basicOpen f)
    (m2 : Ideal Γ(X, V2)) (hm2 : m2 ≠ ⊤)
    (hm12 : ∀ a ∈ m, ∀ b : Γ(X, V2),
      X.presheaf.map (homOfLE h1).op a = X.presheaf.map (homOfLE h2).op b → b ∈ m2) : False := by
  have hcoh : ∀ F : X.Modules, F ∈ Generated X ↔ Coherent F := by
    intro F
    rw [hmain]
    rfl
  let S : Set X.Modules := {F | Coherent F ∧ Gen F h1 h2 ∧ Gen F h2 h1}
  have hS : Admissible S := by
    refine ⟨fun A hA ↦ hA.1, ?_, ?_, ?_, ?_⟩
    · intro E hE hl
      have rU := retr_of_bundle E hE hl hU nU
      have r1 := retr_of_bundle E hE hl hV1 n1
      have r2 := retr_of_bundle E hE hl hV2 n2
      exact ⟨hE, gen_bundle E h1 h2 hr1 hr2 hr12 rU r1 r2, gen_bundle E h2 h1 hr2 hr1 hr12 rU r2 r1⟩
    · rintro A ⟨cA, gA, gA'⟩ B ⟨cB, gB, gB'⟩ T hT
      have cT : Coherent T :=
        (hcoh T).mp (gen_closed_tensor ((hcoh A).mpr cA) ((hcoh B).mpr cB) hT)
      have qA := qc_of_coh cA
      have qB := qc_of_coh cB
      have qT := qc_of_coh cT
      obtain ⟨p, hp, hu⟩ := hT
      exact ⟨cT, gen_tensor p hp h1 h2 (tensor_span p hp hu hV1) gA gB,
        gen_tensor p hp h2 h1 (tensor_span p hp hu hV2) gA' gB'⟩
    · rintro B ⟨cB, gB, gB'⟩ C f cC hf
      have qB := qc_of_coh cB
      have qC := qc_of_coh cC
      exact ⟨cC, gen_quot f h1 h2 hV1 gB, gen_quot f h2 h1 hV2 gB'⟩
    · rintro e he ⟨c1, g1, g1'⟩ ⟨c3, g3, g3'⟩
      have c2 : Coherent e.X₂ :=
        (hcoh _).mp (gen_closed_ext e he ((hcoh _).mpr c1) ((hcoh _).mpr c3))
      have q1 := qc_of_coh c1
      have q2 := qc_of_coh c2
      have q3 := qc_of_coh c3
      have hl := lift_pair e he h1 h2 hV1 hV2 (split_sections e.X₁ h1 h2 hV1 t ht hO g1)
      refine ⟨c2, gen_ext e he h1 h2 hl g1 g3, gen_ext e he h2 h1 ?_ g1' g3'⟩
      intro c c' hc
      obtain ⟨b, b', hb, hb', hbb⟩ := hl c' c hc.symm
      exact ⟨b', b, hb', hb, hbb.symm⟩
  obtain ⟨G, i, cG, hi, hG1, hG2⟩ := ideal_sheaf hU hV1 hV2 hcov nU n1 n2 m hUm (by
    intro x hx
    refine ⟨t, htm, ?_⟩
    rw [ht]
    exact h12 ⟨hx.2, hx.1⟩)
  have hGS : G ∈ S := (hcoh G).mpr cG S hS
  have hG := hGS.2.2
  unfold Gen at hG
  obtain ⟨y, hy⟩ := hG2 (one X V2)
  have hy1 : y ∈ (⊤ : Submodule Γ(X, V2) Γ(G, V2)) := trivial
  rw [← hG] at hy1
  have hy2 := Submodule.mem_map_of_mem (f := appL i V2) hy1
  rw [Submodule.map_span] at hy2
  have hle : Submodule.span Γ(X, V2) (appL i V2 '' {a : Γ(G, V2) | ∃ b : Γ(G, V1),
      G.presheaf.map (homOfLE h2).op a = G.presheaf.map (homOfLE h1).op b}) ≤
      (show Submodule Γ(X, V2) Γ(OO X, V2) from m2) := by
    rw [Submodule.span_le]
    rintro _ ⟨a, ⟨b, hab⟩, rfl⟩
    refine hm12 (i.app V1 b) ((hG1 _).mp ⟨b, rfl⟩) (i.app V2 a) ?_
    have a1 := app_map i h1 b
    have a2 := app_map i h2 a
    rw [hab] at a2
    exact a1.symm.trans a2
  have h1m : (1 : Γ(X, V2)) ∈ m2 := by
    have h5 := hle hy2
    have h6 : appL i V2 y = one X V2 := hy
    rw [h6] at h5
    exact h5
  exact hm2 ((Ideal.eq_top_iff_one m2).mpr h1m)

end OMA.Aux

namespace OMA.Aux

section Push

variable {Z X Y : Scheme.{u}} (f : Z ⟶ X) (g : Z ⟶ Y) [IsOpenImmersion f] [IsOpenImmersion g]

instance push_inl_open : IsOpenImmersion (pushout.inl f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.left))

instance push_inr_open : IsOpenImmersion (pushout.inr f g) :=
  inferInstanceAs (IsOpenImmersion (colimit.ι (span f g) WalkingSpan.right))

theorem push_surj (x : ↥(pushout f g)) :
    (∃ y, pushout.inl f g y = x) ∨ (∃ y, pushout.inr f g y = x) := by
  obtain ⟨i, y, hy⟩ := Scheme.IsLocallyDirected.ι_jointly_surjective (span f g) x
  match i, y, hy with
  | WalkingSpan.zero, y, hy =>
    refine Or.inl ⟨f y, ?_⟩
    have h1 : f ≫ pushout.inl f g = colimit.ι (span f g) WalkingSpan.zero :=
      colimit.w (span f g) WalkingSpan.Hom.fst
    rw [← hy, ← h1]
    rfl
  | WalkingSpan.left, y, hy => exact Or.inl ⟨y, hy⟩
  | WalkingSpan.right, y, hy => exact Or.inr ⟨y, hy⟩

theorem push_eq (a : X) (b : Y) (h : pushout.inl f g a = pushout.inr f g b) :
    ∃ z, f z = a ∧ g z = b := by
  obtain ⟨i, fi, fj, x, h1, h2⟩ := (Scheme.IsLocallyDirected.ι_eq_ι_iff (span f g)
    (i := WalkingSpan.left) (j := WalkingSpan.right) (xi := a) (xj := b)).mp h
  match i, fi, fj, x, h1, h2 with
  | WalkingSpan.zero, WidePushoutShape.Hom.init _, WidePushoutShape.Hom.init _, x, h1, h2 =>
    exact ⟨x, h1, h2⟩

end Push

end OMA.Aux

namespace OMA.Aux

section Sec

variable {V : Scheme.{u}}

/-- Sections over an open set containing the image of an affine chart, read in the chart. -/
noncomputable def sec {R : CommRingCat.{u}} (j : Spec R ⟶ V) (A : V.Opens)
    (hA : ⊤ ≤ j ⁻¹ᵁ A) : Γ(V, A) →+* R :=
  (j.appLE A ⊤ hA ≫ (Scheme.ΓSpecIso R).hom).hom

lemma sec_res {R S : CommRingCat.{u}} (φ : R ⟶ S) (j : Spec R ⟶ V) (j' : Spec S ⟶ V)
    (hj : Spec.map φ ≫ j = j') {A B : V.Opens} (h : B ≤ A) (hA : ⊤ ≤ j ⁻¹ᵁ A)
    (hB : ⊤ ≤ j' ⁻¹ᵁ B) (a : Γ(V, A)) :
    sec j' B hB (V.presheaf.map (homOfLE h).op a) = φ.hom (sec j A hA a) := by
  subst hj
  have h1 : V.presheaf.map (homOfLE h).op ≫ (Spec.map φ ≫ j).appLE B ⊤ hB =
      j.appLE A ⊤ hA ≫ (Spec.map φ).appLE ⊤ ⊤ le_top :=
    (Scheme.Hom.map_appLE _ _ _).trans (Scheme.Hom.appLE_comp_appLE _ _ _ _ _ _ _).symm
  have h2 : (Spec.map φ).appLE ⊤ ⊤ le_top ≫ (Scheme.ΓSpecIso S).hom =
      (Scheme.ΓSpecIso R).hom ≫ φ := by
    rw [← Scheme.ΓSpecIso_naturality φ]
    congr 1
  have h3 : V.presheaf.map (homOfLE h).op ≫ (Spec.map φ ≫ j).appLE B ⊤ hB ≫
      (Scheme.ΓSpecIso S).hom = (j.appLE A ⊤ hA ≫ (Scheme.ΓSpecIso R).hom) ≫ φ := by
    rw [← Category.assoc, h1, Category.assoc, h2, Category.assoc]
  exact congr($h3 a)

lemma sec_res' {R : CommRingCat.{u}} (j : Spec R ⟶ V) {A B : V.Opens} (h : B ≤ A)
    (hA : ⊤ ≤ j ⁻¹ᵁ A) (hB : ⊤ ≤ j ⁻¹ᵁ B) (a : Γ(V, A)) :
    sec j B hB (V.presheaf.map (homOfLE h).op a) = sec j A hA a :=
  sec_res (𝟙 R) j j (by simp) h hA hB a

lemma sec_bij {R : CommRingCat.{u}} (j : Spec R ⟶ V) [IsOpenImmersion j] {A : V.Opens}
    (hA : ⊤ ≤ j ⁻¹ᵁ A) (hj : A ≤ j.opensRange) : Function.Bijective (sec j A hA) := by
  have h1 : IsIso (j.app A) := j.isIso_app A hj
  have h2 : j ⁻¹ᵁ A = ⊤ := top_le_iff.mp hA
  have h3 : IsIso (homOfLE hA) := by
    have : homOfLE hA = eqToHom h2.symm := rfl
    rw [this]
    infer_instance
  have h4 : IsIso (j.appLE A ⊤ hA) := by
    unfold Scheme.Hom.appLE
    infer_instance
  exact ConcreteCategory.bijective_of_isIso (j.appLE A ⊤ hA ≫ (Scheme.ΓSpecIso R).hom)

lemma sec_basicOpen {R : CommRingCat.{u}} (j : Spec R ⟶ V) {A : V.Opens} (hA : ⊤ ≤ j ⁻¹ᵁ A)
    (a : Γ(V, A)) : j ⁻¹ᵁ (V.basicOpen a) = PrimeSpectrum.basicOpen (sec j A hA a) := by
  have h1 := Scheme.basicOpen_appLE j ⊤ A hA a
  rw [top_inf_eq] at h1
  rw [← h1, basicOpen_eq_of_affine']
  rfl

/-- Gluing of two sections. -/
lemma glue_two {A B : V.Opens} (hAB : A ⊔ B = ⊤) (a : Γ(V, A)) (b : Γ(V, B)) {C : V.Opens}
    (hC : C = A ⊓ B) (h1 : C ≤ A) (h2 : C ≤ B)
    (h : V.presheaf.map (homOfLE h1).op a = V.presheaf.map (homOfLE h2).op b) :
    ∃ s : Γ(V, ⊤), V.presheaf.map (homOfLE (le_top (a := A))).op s = a ∧
      V.presheaf.map (homOfLE (le_top (a := B))).op s = b := by
  subst hC
  have h3 : ∀ (D : V.Opens) (hD : D = ⊤) (hA : A ≤ D) (hB : B ≤ D),
      (∃ s : Γ(V, D), V.presheaf.map (homOfLE hA).op s = a ∧
        V.presheaf.map (homOfLE hB).op s = b) →
      ∃ s : Γ(V, ⊤), V.presheaf.map (homOfLE (le_top (a := A))).op s = a ∧
      V.presheaf.map (homOfLE (le_top (a := B))).op s = b := by
    rintro _ rfl hA hB h
    exact h
  refine h3 (A ⊔ B) hAB le_sup_left le_sup_right ?_
  exact ⟨(V.sheaf.objSupIsoProdEqLocus A B).inv ⟨(a, b), h⟩,
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_fst V.sheaf A B ⟨(a, b), h⟩,
    TopCat.Sheaf.objSupIsoProdEqLocus_inv_snd V.sheaf A B ⟨(a, b), h⟩⟩

lemma ores_inj {A : V.Opens} (hA : IsAffineOpen A) (p : Γ(V, A))
    (hp : ∀ x y : Γ(V, A), x * p = y * p → x = y) {B : V.Opens} (hB : B ≤ A)
    (hpB : V.basicOpen p ≤ B) : Function.Injective (V.presheaf.map (homOfLE hB).op) := by
  have hL := hA.isLocalization_basicOpen p
  intro x y hxy
  have h1 := congr(V.presheaf.map (homOfLE hpB).op $hxy)
  rw [omap_map, omap_map] at h1
  have h2 : algebraMap Γ(V, A) Γ(V, V.basicOpen p) x = algebraMap Γ(V, A) Γ(V, V.basicOpen p) y := h1
  obtain ⟨⟨_, n, rfl⟩, hn⟩ := (IsLocalization.eq_iff_exists (.powers p) _).mp h2
  have hn' : p ^ n * x = p ^ n * y := hn
  have h3 : ∀ (n : ℕ) (x y : Γ(V, A)), p ^ n * x = p ^ n * y → x = y := by
    intro n
    induction n with
    | zero => intro x y h; simpa using h
    | succ n ih =>
      intro x y h
      apply ih
      apply hp
      rw [pow_succ] at h
      linear_combination h
  exact h3 n x y hn'

theorem hartogs {A : V.Opens} (hA : IsAffineOpen A) (p q : Γ(V, A))
    (hp : ∀ x y : Γ(V, A), x * p = y * p → x = y) (hq : ∀ x y : Γ(V, A), x * q = y * q → x = y)
    (hco : ∀ (a b : Γ(V, A)) (n m : ℕ), a * q ^ m = b * p ^ n → ∃ c, a = c * p ^ n)
    {B : V.Opens} (hBA : B ≤ A) (hB : B = V.basicOpen p ⊔ V.basicOpen q) :
    Function.Bijective (V.presheaf.map (homOfLE hBA).op) := by
  have hpB : V.basicOpen p ≤ B := by rw [hB]; exact le_sup_left
  have hqB : V.basicOpen q ≤ B := by rw [hB]; exact le_sup_right
  refine ⟨ores_inj hA p hp hBA hpB, fun s ↦ ?_⟩
  have hLp := hA.isLocalization_basicOpen p
  have hLq := hA.isLocalization_basicOpen q
  have up : IsUnit (V.presheaf.map (homOfLE (V.basicOpen_le p)).op p) :=
    RingedSpace.isUnit_res_basicOpen _ p
  have uq : IsUnit (V.presheaf.map (homOfLE (V.basicOpen_le q)).op q) :=
    RingedSpace.isUnit_res_basicOpen _ q
  obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj p (V.presheaf.map (homOfLE hpB).op s)
  obtain ⟨m, b, hb⟩ := IsLocalization.Away.surj q (V.presheaf.map (homOfLE hqB).op s)
  have ha' : V.presheaf.map (homOfLE hpB).op s * V.presheaf.map (homOfLE (V.basicOpen_le p)).op p ^ n =
      V.presheaf.map (homOfLE (V.basicOpen_le p)).op a := ha
  have hb' : V.presheaf.map (homOfLE hqB).op s * V.presheaf.map (homOfLE (V.basicOpen_le q)).op q ^ m =
      V.presheaf.map (homOfLE (V.basicOpen_le q)).op b := hb
  have hpq : ∀ x y : Γ(V, A), x * (p * q) = y * (p * q) → x = y := by
    intro x y h
    apply hp
    apply hq
    rw [mul_assoc, mul_assoc, h]
  have hle1 : V.basicOpen (p * q) ≤ V.basicOpen p := by rw [V.basicOpen_mul]; exact inf_le_left
  have hle2 : V.basicOpen (p * q) ≤ V.basicOpen q := by rw [V.basicOpen_mul]; exact inf_le_right
  have hab : a * q ^ m = b * p ^ n := by
    apply ores_inj hA (p * q) hpq (V.basicOpen_le (p * q)) le_rfl
    have e1 := congr(V.presheaf.map (homOfLE hle1).op $ha')
    have e2 := congr(V.presheaf.map (homOfLE hle2).op $hb')
    rw [map_mul, map_pow, omap_map, omap_map, omap_map] at e1 e2
    rw [map_mul, map_mul, map_pow, map_pow, ← e1, ← e2]
    ring
  obtain ⟨c, rfl⟩ := hco a b n m hab
  have hb2 : b = c * q ^ m := by
    have h3 : ∀ (n : ℕ) (x y : Γ(V, A)), x * p ^ n = y * p ^ n → x = y := by
      intro n
      induction n with
      | zero => intro x y h; simpa using h
      | succ n ih =>
        intro x y h
        apply ih
        apply hp
        rw [pow_succ] at h
        linear_combination h
    apply h3 n
    rw [← hab]
    ring
  subst hb2
  refine ⟨c, ?_⟩
  refine V.sheaf.eq_of_locally_eq₂ (homOfLE hpB) (homOfLE hqB) hB.le _ _ ?_ ?_
  · change V.presheaf.map (homOfLE hpB).op (V.presheaf.map (homOfLE hBA).op c) =
      V.presheaf.map (homOfLE hpB).op s
    rw [omap_map]
    apply (up.pow n).mul_right_cancel
    rw [ha', map_mul, map_pow]
  · change V.presheaf.map (homOfLE hqB).op (V.presheaf.map (homOfLE hBA).op c) =
      V.presheaf.map (homOfLE hqB).op s
    rw [omap_map]
    apply (uq.pow m).mul_right_cancel
    rw [hb', map_mul, map_pow]

end Sec

end OMA.Aux

namespace OMA.Aux

theorem open_imm_basic {V : Scheme.{u}} [CompactSpace V] [QuasiSeparatedSpace V] (g : Γ(V, ⊤))
    (hg : IsAffineOpen (V.basicOpen g)) : IsOpenImmersion ((V.basicOpen g).ι ≫ V.toSpecΓ) := by
  rw [← Scheme.Opens.toSpecΓ_SpecMap_presheaf_map_top]
  have := isLocalization_basicOpen_of_qcqs isCompact_univ isQuasiSeparated_univ g
  exact MorphismProperty.comp_mem _ hg.isoSpec.hom _ inferInstance (.of_isLocalization g)

theorem open_imm {V : Scheme.{u}} [CompactSpace V] [QuasiSeparatedSpace V] {ι : Type*}
    (g : ι → Γ(V, ⊤)) (hg : ∀ i, IsAffineOpen (V.basicOpen (g i))) (W : V.Opens)
    (hW : W = ⨆ i, V.basicOpen (g i)) : IsOpenImmersion (W.ι ≫ V.toSpecΓ) := by
  refine IsZariskiLocalAtTarget.of_forall_source_exists_preimage _ fun x ↦ ?_
  have hx : W.ι x ∈ W := x.2
  have hx' : W.ι x ∈ ⨆ i, V.basicOpen (g i) := by rw [← hW]; exact hx
  obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hx'
  have h1 : (W.ι ≫ V.toSpecΓ) ⁻¹ᵁ PrimeSpectrum.basicOpen (g i) =
      W.ι ⁻¹ᵁ (V.basicOpen (g i)) :=
    congrArg (fun D : V.Opens ↦ W.ι ⁻¹ᵁ D) (V.toSpecΓ_preimage_basicOpen (g i))
  refine ⟨PrimeSpectrum.basicOpen (g i), ?_, ?_⟩
  · have h2 : x ∈ W.ι ⁻¹ᵁ (V.basicOpen (g i)) := hi
    rw [← h1] at h2
    exact h2
  · rw [h1]
    let B := V.basicOpen (g i)
    have h3 := open_imm_basic (g i) (hg i)
    let l : (W.ι ⁻¹ᵁ B).toScheme ⟶ B.toScheme :=
      IsOpenImmersion.lift B.ι ((W.ι ⁻¹ᵁ B).ι ≫ W.ι) (by
        rintro _ ⟨y, rfl⟩
        rw [Scheme.Opens.range_ι]
        exact y.2)
    have hl : l ≫ B.ι = (W.ι ⁻¹ᵁ B).ι ≫ W.ι := IsOpenImmersion.lift_fac _ _ _
    have hl2 : IsOpenImmersion l := by
      have : IsOpenImmersion (l ≫ B.ι) := by rw [hl]; infer_instance
      exact IsOpenImmersion.of_comp l B.ι
    have h4 : (W.ι ⁻¹ᵁ B).ι ≫ W.ι ≫ V.toSpecΓ = l ≫ B.ι ≫ V.toSpecΓ := by
      rw [← Category.assoc, ← hl, Category.assoc]
    change IsOpenImmersion ((W.ι ⁻¹ᵁ B).ι ≫ W.ι ≫ V.toSpecΓ)
    rw [h4]
    infer_instance

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

section Transport

variable {X V : Scheme.{u}} (i : V ⟶ X) [IsOpenImmersion i]

lemma app_conj {A B : V.Opens} (h : B ≤ A) (s : Γ(X, i ''ᵁ A)) :
    (i.appIso B).hom (X.presheaf.map (homOfLE (i.image_mono h)).op s) =
      V.presheaf.map (homOfLE h).op ((i.appIso A).hom s) := by
  have h1 := i.appIso_hom_naturality (homOfLE h).op
  exact congr($h1 s)

lemma app_conj' {A B : V.Opens} (h : B ≤ A) {D : X.Opens} (hD : D = i ''ᵁ B) (h' : D ≤ i ''ᵁ A) :
    ∃ e : Γ(X, D) ≃+* Γ(V, B), ∀ s : Γ(X, i ''ᵁ A),
      e (X.presheaf.map (homOfLE h').op s) =
        V.presheaf.map (homOfLE h).op ((i.appIso A).hom s) := by
  subst hD
  exact ⟨(i.appIso B).commRingCatIsoToRingEquiv, fun s ↦ app_conj i h s⟩

lemma bij_transport {A B : V.Opens} (h : B ≤ A) {D : X.Opens} (hD : D = i ''ᵁ B)
    (h' : D ≤ i ''ᵁ A) (hb : Function.Bijective (V.presheaf.map (homOfLE h).op)) :
    Function.Bijective (X.presheaf.map (homOfLE h').op) := by
  obtain ⟨e, he⟩ := app_conj' i h hD h'
  have h1 : Function.Bijective (e ∘ X.presheaf.map (homOfLE h').op) := by
    have h2 : e ∘ X.presheaf.map (homOfLE h').op =
        V.presheaf.map (homOfLE h).op ∘ (i.appIso A).hom := funext he
    rw [h2]
    exact hb.comp (i.appIso A).commRingCatIsoToRingEquiv.bijective
  exact (Function.Bijective.of_comp_iff' e.bijective _).mp h1

lemma inj_transport {A B : V.Opens} (h : B ≤ A) {D : X.Opens} (hD : D = i ''ᵁ B)
    (h' : D ≤ i ''ᵁ A) (hb : Function.Injective (V.presheaf.map (homOfLE h).op)) :
    Function.Injective (X.presheaf.map (homOfLE h').op) := by
  obtain ⟨e, he⟩ := app_conj' i h hD h'
  have h1 : Function.Injective (e ∘ X.presheaf.map (homOfLE h').op) := by
    have h2 : e ∘ X.presheaf.map (homOfLE h').op =
        V.presheaf.map (homOfLE h).op ∘ (i.appIso A).hom := funext he
    rw [h2]
    exact hb.comp (i.appIso A).commRingCatIsoToRingEquiv.injective
  exact Function.Injective.of_comp h1

end Transport

section Glue

variable {V U0 : Scheme.{u}} (W : V.Opens) (j : W.toScheme ⟶ U0) [IsOpenImmersion j]

lemma image_inter (A : V.Opens) :
    (pushout.inl W.ι j) ''ᵁ A ⊓ (pushout.inr W.ι j).opensRange =
      (pushout.inl W.ι j) ''ᵁ (A ⊓ W) := by
  ext x
  constructor
  · rintro ⟨⟨a, ha, rfl⟩, ⟨b, hb⟩⟩
    obtain ⟨z, hz, _⟩ := push_eq W.ι j a b hb.symm
    refine ⟨a, ⟨ha, ?_⟩, rfl⟩
    rw [← hz]
    exact z.2
  · rintro ⟨a, ⟨ha, hw⟩, rfl⟩
    refine ⟨⟨a, ha, rfl⟩, ⟨j ⟨a, hw⟩, ?_⟩⟩
    have h1 : W.ι ≫ pushout.inl W.ι j = j ≫ pushout.inr W.ι j := pushout.condition
    exact congr($h1 ⟨a, hw⟩).symm

end Glue

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

theorem key1 {X V U0 : Scheme.{u}} (hmain : IsNoetherian X → Generated X = {F : X.Modules | Coherent F})
    [IsAffine U0] (W : V.Opens) (i : V ⟶ X) (w : U0 ⟶ X) [IsOpenImmersion i] [IsOpenImmersion w]
    (hint : ∀ A : V.Opens, i ''ᵁ A ⊓ w.opensRange = i ''ᵁ (A ⊓ W))
    (hsurj : i.opensRange ⊔ w.opensRange = ⊤)
    (nU : IsNoetherianRing Γ(U0, ⊤))
    {V1 V2 V12 : V.Opens} (hV1 : IsAffineOpen V1) (hV2 : IsAffineOpen V2) (hcov : V1 ⊔ V2 = ⊤)
    (n1 : IsNoetherianRing Γ(V, V1)) (n2 : IsNoetherianRing Γ(V, V2))
    (h1 : V12 ≤ V1) (h2 : V12 ≤ V2) (h12 : V1 ⊓ V2 ≤ V12)
    (t : Γ(V, V1)) (ht : V.basicOpen t = V12)
    (hO : ∀ c : Γ(V, V12), ∃ (a : Γ(V, V1)) (b : Γ(V, V2)),
      c = V.presheaf.map (homOfLE h1).op a + V.presheaf.map (homOfLE h2).op b)
    (hr1 : Function.Bijective (V.presheaf.map (homOfLE (inf_le_left : V1 ⊓ W ≤ V1)).op))
    (hr2 : Function.Bijective (V.presheaf.map (homOfLE (inf_le_left : V2 ⊓ W ≤ V2)).op))
    (hr12 : Function.Injective (V.presheaf.map (homOfLE (inf_le_left : V12 ⊓ W ≤ V12)).op))
    (m : Ideal Γ(V, V1)) (htm : t ∈ m) (hWm : ∀ x ∈ V1 ⊓ W, ∃ f ∈ m, x ∈ V.basicOpen f)
    (m2 : Ideal Γ(V, V2)) (hm2 : m2 ≠ ⊤)
    (hm12 : ∀ a ∈ m, ∀ b : Γ(V, V2),
      V.presheaf.map (homOfLE h1).op a = V.presheaf.map (homOfLE h2).op b → b ∈ m2) : False := by
  have aU : IsAffineOpen w.opensRange := isAffineOpen_opensRange w
  have a1 : IsAffineOpen (i ''ᵁ V1) := hV1.image_of_isOpenImmersion i
  have a2 : IsAffineOpen (i ''ᵁ V2) := hV2.image_of_isOpenImmersion i
  have mU : IsNoetherianRing Γ(X, w.opensRange) :=
    isNoetherianRing_of_ringEquiv _ (IsOpenImmersion.ΓIsoTop w).commRingCatIsoToRingEquiv
  let e1 : Γ(X, i ''ᵁ V1) ≃+* Γ(V, V1) := (i.appIso V1).commRingCatIsoToRingEquiv
  let e2 : Γ(X, i ''ᵁ V2) ≃+* Γ(V, V2) := (i.appIso V2).commRingCatIsoToRingEquiv
  let e12 : Γ(X, i ''ᵁ V12) ≃+* Γ(V, V12) := (i.appIso V12).commRingCatIsoToRingEquiv
  have m1 : IsNoetherianRing Γ(X, i ''ᵁ V1) := isNoetherianRing_of_ringEquiv _ e1.symm
  have m2' : IsNoetherianRing Γ(X, i ''ᵁ V2) := isNoetherianRing_of_ringEquiv _ e2.symm
  have cov : w.opensRange ⊔ i ''ᵁ V1 ⊔ i ''ᵁ V2 = ⊤ := by
    have h3 : i ''ᵁ V1 ⊔ i ''ᵁ V2 = i.opensRange := by
      rw [← i.image_top_eq_opensRange, ← hcov]
      ext x
      simp only [Opens.coe_sup, Scheme.Hom.coe_image, Set.image_union]
    rw [sup_assoc, h3, sup_comm, hsurj]
  have nX : IsNoetherian X := by
    let S : Fin 3 → X.affineOpens := ![⟨w.opensRange, aU⟩, ⟨i ''ᵁ V1, a1⟩, ⟨i ''ᵁ V2, a2⟩]
    have hS : (⨆ k, (S k : X.Opens)) = ⊤ := by
      apply top_le_iff.mp
      rw [← cov]
      exact sup_le (sup_le (le_iSup (fun k ↦ (S k : X.Opens)) 0)
        (le_iSup (fun k ↦ (S k : X.Opens)) 1)) (le_iSup (fun k ↦ (S k : X.Opens)) 2)
    refine (isNoetherian_iff_of_finite_iSup_eq_top hS).mpr ?_
    intro k
    match k with
    | 0 => exact mU
    | 1 => exact m1
    | 2 => exact m2'
  have c1 : ∀ s : Γ(X, i ''ᵁ V1), e12 (X.presheaf.map (homOfLE (i.image_mono h1)).op s) =
      V.presheaf.map (homOfLE h1).op (e1 s) := fun s ↦ app_conj i h1 s
  have c2 : ∀ s : Γ(X, i ''ᵁ V2), e12 (X.presheaf.map (homOfLE (i.image_mono h2)).op s) =
      V.presheaf.map (homOfLE h2).op (e2 s) := fun s ↦ app_conj i h2 s
  have b1 : ∀ s : Γ(V, V1), i ''ᵁ V.basicOpen s = X.basicOpen (e1.symm s) :=
    fun s ↦ Scheme.image_basicOpen i s
  refine key (hmain nX) (U := w.opensRange) (V1 := i ''ᵁ V1) (V2 := i ''ᵁ V2) (V12 := i ''ᵁ V12)
    aU a1 a2 cov mU m1 m2' (i.image_mono h1) (i.image_mono h2) ?_ (e1.symm t) ?_ ?_ ?_ ?_ ?_
    (m.comap e1.toRingHom) ?_ ?_ (m2.comap e2.toRingHom) ?_ ?_
  · rintro x ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
    have : b = a := i.isOpenEmbedding.injective hab
    subst this
    exact ⟨b, h12 ⟨ha, hb⟩, rfl⟩
  · rw [← b1, ht]
  · intro c
    obtain ⟨a, b, hab⟩ := hO (e12 c)
    refine ⟨e1.symm a, e2.symm b, e12.injective ?_⟩
    rw [map_add, c1, c2, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hab]
  · exact bij_transport i inf_le_left (hint V1) inf_le_left hr1
  · exact bij_transport i inf_le_left (hint V2) inf_le_left hr2
  · exact inj_transport i inf_le_left (hint V12) inf_le_left hr12
  · change e1 (e1.symm t) ∈ m
    rw [RingEquiv.apply_symm_apply]
    exact htm
  · intro x hx
    have h3 : x ∈ i ''ᵁ (V1 ⊓ W) := by
      rw [← hint V1]
      exact ⟨hx.2, hx.1⟩
    obtain ⟨a, ha, rfl⟩ := h3
    obtain ⟨f, hf, haf⟩ := hWm a ha
    refine ⟨e1.symm f, ?_, ?_⟩
    · change e1 (e1.symm f) ∈ m
      rw [RingEquiv.apply_symm_apply]
      exact hf
    · rw [← b1]
      exact ⟨a, haf, rfl⟩
  · exact fun h ↦ hm2 (by
      rw [Ideal.eq_top_iff_one] at h ⊢
      have h4 : e2 1 ∈ m2 := h
      rwa [map_one] at h4)
  · intro a ha b hab
    change e2 b ∈ m2
    refine hm12 (e1 a) ha (e2 b) ?_
    rw [← c1, ← c2, hab]

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

theorem key2 (hmain : ∀ (X : Scheme.{u}) [IsNoetherian X], Generated X = {F : X.Modules | Coherent F})
    {V U0 : Scheme.{u}} [IsAffine U0] (W : V.Opens) (j : W.toScheme ⟶ U0) [IsOpenImmersion j]
    (nU : IsNoetherianRing Γ(U0, ⊤))
    {V1 V2 V12 : V.Opens} (hV1 : IsAffineOpen V1) (hV2 : IsAffineOpen V2) (hcov : V1 ⊔ V2 = ⊤)
    (n1 : IsNoetherianRing Γ(V, V1)) (n2 : IsNoetherianRing Γ(V, V2))
    (h1 : V12 ≤ V1) (h2 : V12 ≤ V2) (h12 : V1 ⊓ V2 ≤ V12)
    (t : Γ(V, V1)) (ht : V.basicOpen t = V12)
    (hO : ∀ c : Γ(V, V12), ∃ (a : Γ(V, V1)) (b : Γ(V, V2)),
      c = V.presheaf.map (homOfLE h1).op a + V.presheaf.map (homOfLE h2).op b)
    (hr1 : Function.Bijective (V.presheaf.map (homOfLE (inf_le_left : V1 ⊓ W ≤ V1)).op))
    (hr2 : Function.Bijective (V.presheaf.map (homOfLE (inf_le_left : V2 ⊓ W ≤ V2)).op))
    (hr12 : Function.Injective (V.presheaf.map (homOfLE (inf_le_left : V12 ⊓ W ≤ V12)).op))
    (m : Ideal Γ(V, V1)) (htm : t ∈ m) (hWm : ∀ x ∈ V1 ⊓ W, ∃ f ∈ m, x ∈ V.basicOpen f)
    (m2 : Ideal Γ(V, V2)) (hm2 : m2 ≠ ⊤)
    (hm12 : ∀ a ∈ m, ∀ b : Γ(V, V2),
      V.presheaf.map (homOfLE h1).op a = V.presheaf.map (homOfLE h2).op b → b ∈ m2) : False := by
  refine key1 (X := pushout W.ι j) (fun _ ↦ hmain _) W (pushout.inl W.ι j) (pushout.inr W.ι j)
    (image_inter W j) ?_ nU hV1 hV2 hcov n1 n2 h1 h2 h12 t ht hO hr1 hr2 hr12 m htm hWm m2 hm2 hm12
  apply top_le_iff.mp
  intro x _
  rcases push_surj W.ι j x with h | h
  · exact Or.inl h
  · exact Or.inr h

variable {k : Type u} [Field k]

lemma th_glue (f : MvPolynomial (Fin 4) k) : io k (th f).1 = ta k (io k (th f).2) := by
  have h : ((io k).comp (RingHom.fst _ _)).comp (th (k := k)) =
      (((ta k).toRingHom.comp (io k)).comp (RingHom.snd _ _)).comp (th (k := k)) := by
    have h4 : ∀ x, th (k := k) (MvPolynomial.X x) = gens x := fun x ↦ MvPolynomial.aeval_X _ _
    have h5 : ∀ r : k, th (k := k) (MvPolynomial.C r) =
      (AddMonoidAlgebra.single 0 r, AddMonoidAlgebra.single 0 r) := fun r ↦
        MvPolynomial.aeval_C _ _
    apply MvPolynomial.ringHom_ext
    · intro r
      change io k (th (k := k) (MvPolynomial.C r)).1 = ta k (io k (th (k := k) (MvPolynomial.C r)).2)
      rw [h5, io_single, ta_single]
      congr 1
    · intro i
      change io k (th (k := k) (MvPolynomial.X i)).1 = ta k (io k (th (k := k) (MvPolynomial.X i)).2)
      rw [h4]
      match i with
      | 0 => exact glue_P
      | 1 => exact glue_Q
      | 2 => exact glue_P'
      | 3 => exact glue_Q'
  exact congr($h f)

variable (k)

noncomputable abbrev fa : Spec (CommRingCat.of (LL k)) ⟶ Spec (CommRingCat.of (RR k)) :=
  Spec.map (CommRingCat.ofHom (io k))

noncomputable abbrev fb : Spec (CommRingCat.of (LL k)) ⟶ Spec (CommRingCat.of (RR k)) :=
  Spec.map (CommRingCat.ofHom ((ta k).toRingHom.comp (io k)))

noncomputable abbrev fta : Spec (CommRingCat.of (LL k)) ⟶ Spec (CommRingCat.of (LL k)) :=
  Spec.map (ta k).toCommRingCatIso.hom

lemma fb_eq : fb k = fta k ≫ fa k := by
  rw [fb, fta, fa, ← Spec.map_comp]
  rfl

instance fa_open : IsOpenImmersion (fa k) := by
  let _ := (io k).toAlgebra
  have := io_away (k := k)
  exact IsOpenImmersion.of_isLocalization (eT k)

instance fb_open : IsOpenImmersion (fb k) := by
  rw [fb_eq]
  infer_instance

lemma fa_range : (fa k).opensRange = PrimeSpectrum.basicOpen (eT k) := by
  let _ := (io k).toAlgebra
  have := io_away (k := k)
  ext1
  exact PrimeSpectrum.localization_away_comap_range (LL k) (eT k)

lemma fb_range : (fb k).opensRange = PrimeSpectrum.basicOpen (eT k) := by
  have h : (fta k ≫ fa k).opensRange = (fa k).opensRange :=
    Scheme.Hom.opensRange_comp_of_isIso (fta k) (fa k)
  rw [← fa_range, ← h]
  congr 1
  exact fb_eq k

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

variable {k : Type u} [Field k]

lemma iso_hp {A : Type*} [CommRing A] (σ : A ≃+* RR k) (g : M3) (x y : A)
    (h : x * σ.symm (AddMonoidAlgebra.single g 1) = y * σ.symm (AddMonoidAlgebra.single g 1)) :
    x = y := by
  apply σ.injective
  apply mul_mono_inj g
  have h1 := congr(σ $h)
  rwa [map_mul, map_mul, RingEquiv.apply_symm_apply] at h1

lemma iso_hp' {A : Type*} [CommRing A] (σ : A ≃+* LL k) (g : ML) (p : A)
    (hp : σ p = AddMonoidAlgebra.single g 1) (x y : A) (h : x * p = y * p) : x = y := by
  apply σ.injective
  apply mul_mono_inj' g
  have h1 := congr(σ $h)
  rwa [map_mul, map_mul, hp] at h1

lemma iso_co {A : Type*} [CommRing A] (σ : A ≃+* RR k) (a b : A) (n m : ℕ)
    (h : a * σ.symm (eQ k) ^ m = b * σ.symm (eP k) ^ n) : ∃ c, a = c * σ.symm (eP k) ^ n := by
  have h1 := congr(σ $h)
  rw [map_mul, map_mul, map_pow, map_pow, RingEquiv.apply_symm_apply,
    RingEquiv.apply_symm_apply] at h1
  obtain ⟨c, hc⟩ := coprime_PQ (σ a) (σ b) n m h1
  refine ⟨σ.symm c, σ.injective ?_⟩
  rw [map_mul, map_pow, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hc]

theorem final_core {V : Scheme.{u}}
    (hmain : ∀ (X : Scheme.{u}) [IsNoetherian X], Generated X = {F : X.Modules | Coherent F})
    {V1 V2 V12 : V.Opens} (hV1 : IsAffineOpen V1) (hV2 : IsAffineOpen V2) (hcov : V1 ⊔ V2 = ⊤)
    (h12 : V12 = V1 ⊓ V2) (h1 : V12 ≤ V1) (h2 : V12 ≤ V2)
    (σ1 : Γ(V, V1) ≃+* RR k) (σ2 : Γ(V, V2) ≃+* RR k) (σ12 : Γ(V, V12) ≃+* LL k)
    (r1 : ∀ a, σ12 (V.presheaf.map (homOfLE h1).op a) = io k (σ1 a))
    (r2 : ∀ b, σ12 (V.presheaf.map (homOfLE h2).op b) = ta k (io k (σ2 b)))
    (b1 : V.basicOpen (σ1.symm (eT k)) = V12) (b2 : V.basicOpen (σ2.symm (eT k)) = V12) :
    False := by
  have n1 : IsNoetherianRing Γ(V, V1) := isNoetherianRing_of_ringEquiv _ σ1.symm
  have n2 : IsNoetherianRing Γ(V, V2) := isNoetherianRing_of_ringEquiv _ σ2.symm
  have hV12 : IsAffineOpen V12 := by
    rw [← b1]
    exact hV1.basicOpen _
  have nV : IsNoetherian V := by
    let S : Fin 2 → V.affineOpens := ![⟨V1, hV1⟩, ⟨V2, hV2⟩]
    have hS : (⨆ k, (S k : V.Opens)) = ⊤ := by
      apply top_le_iff.mp
      rw [← hcov]
      exact sup_le (le_iSup (fun k ↦ (S k : V.Opens)) 0) (le_iSup (fun k ↦ (S k : V.Opens)) 1)
    refine (isNoetherian_iff_of_finite_iSup_eq_top hS).mpr ?_
    intro k
    match k with
    | 0 => exact n1
    | 1 => exact n2
  have glob : ∀ a b : RR k, io k a = ta k (io k b) → ∃ s : Γ(V, ⊤),
      V.presheaf.map (homOfLE (le_top (a := V1))).op s = σ1.symm a ∧
      V.presheaf.map (homOfLE (le_top (a := V2))).op s = σ2.symm b := by
    intro a b hab
    refine glue_two hcov _ _ h12 h1 h2 (σ12.injective ?_)
    rw [r1, r2, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hab]
  have nG : IsNoetherianRing Γ(V, ⊤) := by
    let ρ : Γ(V, ⊤) →+* RR k × RR k := RingHom.prod
      (σ1.toRingHom.comp (V.presheaf.map (homOfLE (le_top (a := V1))).op).hom)
      (σ2.toRingHom.comp (V.presheaf.map (homOfLE (le_top (a := V2))).op).hom)
    have hρ : ∀ s, ρ s = (σ1 (V.presheaf.map (homOfLE (le_top (a := V1))).op s),
      σ2 (V.presheaf.map (homOfLE (le_top (a := V2))).op s)) := fun s ↦ rfl
    have hi : Function.Injective ρ := by
      intro s s' h
      rw [hρ, hρ, Prod.mk.injEq] at h
      exact V.sheaf.eq_of_locally_eq₂ (homOfLE (le_top (a := V1))) (homOfLE (le_top (a := V2)))
        hcov.ge _ _ (σ1.injective h.1) (σ2.injective h.2)
    have hr : ρ.range = (th (k := k)).range := by
      ext c
      constructor
      · rintro ⟨s, rfl⟩
        rw [hρ]
        apply glue_range
        rw [← r1, ← r2, omap_map, omap_map]
      · rintro ⟨f, rfl⟩
        obtain ⟨s, hs1, hs2⟩ := glob _ _ (th_glue f)
        refine ⟨s, ?_⟩
        rw [hρ, hs1, hs2, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply]
    have n3 : IsNoetherianRing (th (k := k)).range := inferInstance
    have n4 : IsNoetherianRing ρ.range := by
      rw [hr]
      exact n3
    let e : Γ(V, ⊤) ≃+* ρ.range := RingEquiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h ↦ hi congr(($h).1), ρ.rangeRestrict_surjective⟩
    exact isNoetherianRing_of_ringEquiv _ e.symm
  obtain ⟨x, hx1, hx2⟩ := glob _ _ (glue_P (k := k))
  obtain ⟨y, hy1, hy2⟩ := glob _ _ (glue_Q (k := k))
  obtain ⟨z, hz1, hz2⟩ := glob _ _ (glue_P' (k := k))
  obtain ⟨w, hw1, hw2⟩ := glob _ _ (glue_Q' (k := k))
  have res : ∀ (A : V.Opens) (s : Γ(V, ⊤)),
      V.basicOpen (V.presheaf.map (homOfLE (le_top (a := A))).op s) = A ⊓ V.basicOpen s :=
    fun A s ↦ V.basicOpen_res s _
  have sub1 : ∀ (s : Γ(V, ⊤)) (c : RR k),
      V.presheaf.map (homOfLE (le_top (a := V2))).op s = σ2.symm (c * eT k) →
      V.basicOpen s ≤ V1 := by
    intro s c hs v hv
    have h3 : v ∈ V1 ⊔ V2 := by rw [hcov]; trivial
    rcases h3 with h3 | h3
    · exact h3
    · have h4 : v ∈ V2 ⊓ V.basicOpen s := ⟨h3, hv⟩
      rw [← res, hs, map_mul, V.basicOpen_mul, b2] at h4
      exact h1 h4.2
  have sub2 : ∀ (s : Γ(V, ⊤)) (c : RR k),
      V.presheaf.map (homOfLE (le_top (a := V1))).op s = σ1.symm (c * eT k) →
      V.basicOpen s ≤ V2 := by
    intro s c hs v hv
    have h3 : v ∈ V1 ⊔ V2 := by rw [hcov]; trivial
    rcases h3 with h3 | h3
    · have h4 : v ∈ V1 ⊓ V.basicOpen s := ⟨h3, hv⟩
      rw [← res, hs, map_mul, V.basicOpen_mul, b1] at h4
      exact h2 h4.2
    · exact h3
  have aff1 : ∀ s : Γ(V, ⊤), V.basicOpen s ≤ V1 → IsAffineOpen (V.basicOpen s) := by
    intro s hs
    have h3 : V.basicOpen s = V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op s) := by
      rw [res, inf_eq_right.mpr hs]
    rw [h3]
    exact hV1.basicOpen _
  have aff2 : ∀ s : Γ(V, ⊤), V.basicOpen s ≤ V2 → IsAffineOpen (V.basicOpen s) := by
    intro s hs
    have h3 : V.basicOpen s = V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op s) := by
      rw [res, inf_eq_right.mpr hs]
    rw [h3]
    exact hV2.basicOpen _
  let g : Fin 4 → Γ(V, ⊤) := ![x, y, z, w]
  have hg : ∀ i, IsAffineOpen (V.basicOpen (g i)) := by
    intro i
    match i with
    | 0 => exact aff1 x (sub1 x _ hx2)
    | 1 => exact aff1 y (sub1 y _ hy2)
    | 2 => exact aff2 z (sub2 z _ hz1)
    | 3 => exact aff2 w (sub2 w _ hw1)
  obtain ⟨W, hW⟩ : ∃ W : V.Opens, W = ⨆ i, V.basicOpen (g i) := ⟨_, rfl⟩
  have hgW : ∀ i, V.basicOpen (g i) ≤ W := by
    intro i
    rw [hW]
    exact le_iSup (fun i ↦ V.basicOpen (g i)) i
  have hj := open_imm g hg W hW
  have w1 : V1 ⊓ W = V.basicOpen (σ1.symm (eP k)) ⊔ V.basicOpen (σ1.symm (eQ k)) := by
    apply le_antisymm
    · rintro v ⟨hv1, hvW⟩
      have hvW' : v ∈ ⨆ i, V.basicOpen (g i) := by rw [← hW]; exact hvW
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hvW'
      have h3 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op (g i)) := by
        rw [res]
        exact ⟨hv1, hi⟩
      match i, h3 with
      | 0, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op x) := h3
        rw [hx1] at h4
        exact Or.inl h4
      | 1, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op y) := h3
        rw [hy1] at h4
        exact Or.inr h4
      | 2, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op z) := h3
        rw [hz1, map_mul, V.basicOpen_mul] at h4
        exact Or.inl h4.1
      | 3, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V1))).op w) := h3
        rw [hw1, map_mul, V.basicOpen_mul] at h4
        exact Or.inr h4.1
    · rw [← hx1, ← hy1, res, res]
      exact sup_le (inf_le_inf_left _ (hgW 0)) (inf_le_inf_left _ (hgW 1))
  have w2 : V2 ⊓ W = V.basicOpen (σ2.symm (eP k)) ⊔ V.basicOpen (σ2.symm (eQ k)) := by
    apply le_antisymm
    · rintro v ⟨hv1, hvW⟩
      have hvW' : v ∈ ⨆ i, V.basicOpen (g i) := by rw [← hW]; exact hvW
      obtain ⟨i, hi⟩ := Opens.mem_iSup.mp hvW'
      have h3 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op (g i)) := by
        rw [res]
        exact ⟨hv1, hi⟩
      match i, h3 with
      | 0, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op x) := h3
        rw [hx2, map_mul, V.basicOpen_mul] at h4
        exact Or.inl h4.1
      | 1, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op y) := h3
        rw [hy2, map_mul, V.basicOpen_mul] at h4
        exact Or.inr h4.1
      | 2, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op z) := h3
        rw [hz2] at h4
        exact Or.inl h4
      | 3, h3 =>
        have h4 : v ∈ V.basicOpen (V.presheaf.map (homOfLE (le_top (a := V2))).op w) := h3
        rw [hw2] at h4
        exact Or.inr h4
    · rw [← hz2, ← hw2, res, res]
      exact sup_le (inf_le_inf_left _ (hgW 2)) (inf_le_inf_left _ (hgW 3))
  have nU : IsNoetherianRing Γ(Spec Γ(V, ⊤), ⊤) :=
    isNoetherianRing_of_ringEquiv _ (Scheme.ΓSpecIso Γ(V, ⊤)).symm.commRingCatIsoToRingEquiv
  refine key2 hmain W (W.ι ≫ V.toSpecΓ) nU hV1 hV2 hcov n1 n2 h1 h2 h12.ge (σ1.symm (eT k)) b1
    ?_ ?_ ?_ ?_ ((orig k).comap σ1.toRingHom) ?_ ?_ ((orig k).comap σ2.toRingHom) ?_ ?_
  · intro c
    obtain ⟨a, b, hab⟩ := split_alg (σ12 c)
    refine ⟨σ1.symm a, σ2.symm b, σ12.injective ?_⟩
    rw [map_add, r1, r2, RingEquiv.apply_symm_apply, RingEquiv.apply_symm_apply, hab]
  · exact hartogs hV1 (σ1.symm (eP k)) (σ1.symm (eQ k)) (iso_hp σ1 _) (iso_hp σ1 _) (iso_co σ1)
      inf_le_left w1
  · exact hartogs hV2 (σ2.symm (eP k)) (σ2.symm (eQ k)) (iso_hp σ2 _) (iso_hp σ2 _) (iso_co σ2)
      inf_le_left w2
  · refine ores_inj hV12 (V.presheaf.map (homOfLE (le_top (a := V12))).op x)
      (iso_hp' σ12 (incl (1, 0, 0)) _ ?_) inf_le_left ?_
    · rw [← omap_map (le_top (a := V1)) h1, hx1, r1, RingEquiv.apply_symm_apply]
      exact io_single _ _
    · rw [res]
      exact inf_le_inf_left _ (hgW 0)
  · change σ1 (σ1.symm (eT k)) ∈ orig k
    rw [RingEquiv.apply_symm_apply]
    exact eT_mem
  · intro v hv
    rw [w1] at hv
    rcases hv with hv | hv
    · refine ⟨_, ?_, hv⟩
      change σ1 (σ1.symm (eP k)) ∈ orig k
      rw [RingEquiv.apply_symm_apply]
      exact eP_mem
    · refine ⟨_, ?_, hv⟩
      change σ1 (σ1.symm (eQ k)) ∈ orig k
      rw [RingEquiv.apply_symm_apply]
      exact eQ_mem
  · intro h
    rw [Ideal.eq_top_iff_one] at h
    have h3 : σ2 1 ∈ orig k := h
    rw [map_one] at h3
    exact orig_ne ((Ideal.eq_top_iff_one _).mpr h3)
  · intro a ha b hab
    have h3 := congr(σ12 $hab)
    rw [r1, r2] at h3
    have h4 := glue_zero h3
    have h5 : (σ1 a).coeff 0 = 0 := ha
    change (σ2 b).coeff 0 = 0
    rw [← h4, h5]

end OMA.Aux

namespace OMA.Aux

open OMA.S_mo_159648

lemma chart_basic {R : CommRingCat.{u}} {Z V : Scheme.{u}} (j : Spec R ⟶ V) [IsOpenImmersion j]
    (f : Z ⟶ Spec R) [IsOpenImmersion f] (hA : ⊤ ≤ j ⁻¹ᵁ j.opensRange) (a : Γ(V, j.opensRange))
    (h : f.opensRange = PrimeSpectrum.basicOpen (sec j j.opensRange hA a)) :
    V.basicOpen a = (f ≫ j).opensRange := by
  have h1 : f.opensRange = j ⁻¹ᵁ (V.basicOpen a) := h.trans (sec_basicOpen j hA a).symm
  rw [Scheme.Hom.opensRange_comp, h1, Scheme.Hom.image_preimage_eq_opensRange_inf]
  exact (inf_eq_right.mpr (V.basicOpen_le a)).symm

theorem final_charts {k : Type u} [Field k] {V : Scheme.{u}}
    (hmain : ∀ (X : Scheme.{u}) [IsNoetherian X], Generated X = {F : X.Modules | Coherent F})
    (j1 j2 : Spec (CommRingCat.of (RR k)) ⟶ V) (j12 : Spec (CommRingCat.of (LL k)) ⟶ V)
    [IsOpenImmersion j1] [IsOpenImmersion j2] [IsOpenImmersion j12]
    (e1 : fa k ≫ j1 = j12) (e2 : fb k ≫ j2 = j12)
    (hcov : j1.opensRange ⊔ j2.opensRange = ⊤)
    (h12 : j12.opensRange = j1.opensRange ⊓ j2.opensRange) : False := by
  have a1 : ⊤ ≤ j1 ⁻¹ᵁ j1.opensRange := (j1.preimage_opensRange).ge
  have a2 : ⊤ ≤ j2 ⁻¹ᵁ j2.opensRange := (j2.preimage_opensRange).ge
  have a12 : ⊤ ≤ j12 ⁻¹ᵁ j12.opensRange := (j12.preimage_opensRange).ge
  have l1 : j12.opensRange ≤ j1.opensRange := h12.trans_le inf_le_left
  have l2 : j12.opensRange ≤ j2.opensRange := h12.trans_le inf_le_right
  let σ1 : Γ(V, j1.opensRange) ≃+* RR k :=
    RingEquiv.ofBijective (sec j1 j1.opensRange a1) (sec_bij j1 a1 le_rfl)
  let σ2 : Γ(V, j2.opensRange) ≃+* RR k :=
    RingEquiv.ofBijective (sec j2 j2.opensRange a2) (sec_bij j2 a2 le_rfl)
  let σ12 : Γ(V, j12.opensRange) ≃+* LL k :=
    RingEquiv.ofBijective (sec j12 j12.opensRange a12) (sec_bij j12 a12 le_rfl)
  refine final_core hmain (isAffineOpen_opensRange j1) (isAffineOpen_opensRange j2) hcov h12 l1 l2
    σ1 σ2 σ12 ?_ ?_ ?_ ?_
  · intro a
    exact sec_res (CommRingCat.ofHom (io k)) j1 j12 e1 l1 a1 a12 a
  · intro b
    exact sec_res (CommRingCat.ofHom ((ta k).toRingHom.comp (io k))) j2 j12 e2 l2 a2 a12 b
  · have h3 : sec j1 j1.opensRange a1 (σ1.symm (eT k)) = eT k := σ1.apply_symm_apply (eT k)
    subst e1
    refine chart_basic j1 (fa k) a1 _ ?_
    rw [h3]
    exact fa_range k
  · have h3 : sec j2 j2.opensRange a2 (σ2.symm (eT k)) = eT k := σ2.apply_symm_apply (eT k)
    subst e2
    refine chart_basic j2 (fb k) a2 _ ?_
    rw [h3]
    exact fb_range k

theorem final (k : Type u) [Field k]
    (hmain : ∀ (X : Scheme.{u}) [IsNoetherian X], Generated X = {F : X.Modules | Coherent F}) :
    False := by
  have hc : fa k ≫ pushout.inl (fa k) (fb k) = fb k ≫ pushout.inr (fa k) (fb k) :=
    pushout.condition
  refine final_charts hmain (pushout.inl (fa k) (fb k)) (pushout.inr (fa k) (fb k))
    (fa k ≫ pushout.inl (fa k) (fb k)) rfl hc.symm ?_ ?_
  · apply top_le_iff.mp
    intro x _
    rcases push_surj (fa k) (fb k) x with h | h
    · exact Or.inl h
    · exact Or.inr h
  · apply le_antisymm
    · rintro _ ⟨z, rfl⟩
      exact ⟨⟨fa k z, rfl⟩, ⟨fb k z, congr($hc z).symm⟩⟩
    · rintro x ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
      obtain ⟨z, hz, _⟩ := push_eq (fa k) (fb k) a b (ha.trans hb.symm)
      refine ⟨z, ?_⟩
      rw [← ha, ← hz]
      rfl

end OMA.Aux

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_159648.main) := by
  intro h
  exact OMA.Aux.final (ULift ℚ) h

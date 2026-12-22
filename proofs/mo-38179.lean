import OMAStatements.S_mo_38179

namespace MO38179

open OMA.S_mo_38179
open scoped TensorProduct

section FrobeniusSetup

universe u

variable {R S : Type u} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S]
  [Algebra R S] (p : ℕ) [Fact p.Prime] [CharP R p]

omit [IsDomain R] [IsDomain S] [Fact p.Prime] in
lemma charP_of_firstRoot (hext : IsFirstRootExtension R S p) : CharP S p :=
  charP_of_injective_algebraMap hext.injective_algebraMap p

/-- The canonical ring isomorphism `ψ : S ≃+* R` satisfying `algebraMap R S (ψ x) = x ^ p`. -/
noncomputable def frobEquiv (hext : IsFirstRootExtension R S p) : S ≃+* R :=
  have : CharP S p := charP_of_firstRoot p hext
  let toFun : S → R := fun x => (hext.pow_mem_range x).choose
  have hspec : ∀ x : S, algebraMap R S (toFun x) = x ^ p :=
    fun x => (hext.pow_mem_range x).choose_spec
  have hmul : ∀ x y : S, toFun (x * y) = toFun x * toFun y := by
    intro x y
    apply hext.injective_algebraMap
    rw [map_mul, hspec, hspec, hspec, mul_pow]
  have hadd : ∀ x y : S, toFun (x + y) = toFun x + toFun y := by
    intro x y
    apply hext.injective_algebraMap
    rw [map_add, hspec, hspec, hspec, add_pow_char]
  have hbij : Function.Bijective toFun := by
    refine ⟨?_, ?_⟩
    · intro x y hxy
      have hp : x ^ p = y ^ p := by rw [← hspec x, ← hspec y, hxy]
      have hsub : (x - y) ^ p = 0 := by
        rw [sub_pow_char, hp, sub_self]
      exact sub_eq_zero.mp (eq_zero_of_pow_eq_zero hsub)
    · intro r
      rcases hext.exists_pow_eq_algebraMap r with ⟨x, hx⟩
      refine ⟨x, hext.injective_algebraMap ?_⟩
      rw [hspec, hx]
  let hom : S →+* R :=
    { toFun := toFun
      map_one' := by
        apply hext.injective_algebraMap
        rw [map_one, hspec, one_pow]
      map_mul' := hmul
      map_zero' := by
        apply hext.injective_algebraMap
        rw [map_zero, hspec, zero_pow (Fact.out : p.Prime).ne_zero]
      map_add' := hadd }
  RingEquiv.ofBijective hom hbij

omit [IsDomain R] in
lemma algebraMap_frobEquiv (hext : IsFirstRootExtension R S p) (x : S) :
    algebraMap R S (frobEquiv p hext x) = x ^ p :=
  (hext.pow_mem_range x).choose_spec

omit [IsDomain R] in
lemma frobEquiv_algebraMap (hext : IsFirstRootExtension R S p) (r : R) :
    frobEquiv p hext (algebraMap R S r) = r ^ p := by
  apply hext.injective_algebraMap
  rw [algebraMap_frobEquiv, map_pow]

omit [IsDomain R] in
lemma frobEquiv_comp_algebraMap (hext : IsFirstRootExtension R S p) :
    (frobEquiv p hext).toRingHom.comp (algebraMap R S) = frobenius R p := by
  ext r
  exact frobEquiv_algebraMap p hext r

omit [IsDomain R] in
lemma isLocalRing_of_firstRoot [IsLocalRing R] (hext : IsFirstRootExtension R S p) :
    IsLocalRing S := by
  let ψ := frobEquiv p hext
  refine IsLocalRing.of_isUnit_or_isUnit_one_sub_self (fun x => ?_)
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (ψ x) with h | h
  · left
    simpa [ψ] using h.map ψ.symm.toRingHom
  · right
    rw [← map_one ψ, ← map_sub ψ] at h
    simpa [ψ] using h.map ψ.symm.toRingHom

omit [IsDomain R] in
lemma isLocalHom_of_firstRoot [IsLocalRing R] (hext : IsFirstRootExtension R S p) :
    IsLocalHom (algebraMap R S) := by
  refine ⟨fun r hr => ?_⟩
  have h1 : IsUnit (frobEquiv p hext (algebraMap R S r)) := hr.map (frobEquiv p hext).toRingHom
  rw [frobEquiv_algebraMap] at h1
  exact (isUnit_pow_iff (Fact.out : p.Prime).ne_zero).mp h1

/-- Ring isomorphism between the residue fields induced by `frobEquiv`. -/
noncomputable def residueFrobEquiv [IsLocalRing R] (hext : IsFirstRootExtension R S p) :
    letI : IsLocalRing S := isLocalRing_of_firstRoot p hext
    IsLocalRing.ResidueField S ≃+* IsLocalRing.ResidueField R := by
  letI : IsLocalRing S := isLocalRing_of_firstRoot p hext
  let ψ := frobEquiv p hext
  haveI : IsLocalHom ψ.toRingHom := ⟨fun x hx => by simpa [ψ] using hx.map ψ.symm.toRingHom⟩
  haveI : IsLocalHom ψ.symm.toRingHom := ⟨fun x hx => by simpa [ψ] using hx.map ψ.toRingHom⟩
  let f := IsLocalRing.ResidueField.map ψ.toRingHom
  let g := IsLocalRing.ResidueField.map ψ.symm.toRingHom
  refine
    { toFun := f
      invFun := g
      left_inv := fun y => by
        rcases IsLocalRing.residue_surjective y with ⟨s, rfl⟩
        change g (f (IsLocalRing.residue S s)) = IsLocalRing.residue S s
        simp [f, g, IsLocalRing.ResidueField.map_residue, ψ]
      right_inv := fun y => by
        rcases IsLocalRing.residue_surjective y with ⟨r, rfl⟩
        simp [f, g, IsLocalRing.ResidueField.map_residue, ψ]
      map_mul' := f.map_mul
      map_add' := f.map_add }

lemma residueFrobEquiv_map_algebraMap [IsLocalRing R] (hext : IsFirstRootExtension R S p)
    [CharP (IsLocalRing.ResidueField R) p] (y : IsLocalRing.ResidueField R) :
    let : IsLocalRing S := isLocalRing_of_firstRoot p hext
    have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
    residueFrobEquiv p hext (IsLocalRing.ResidueField.map (algebraMap R S) y) =
      frobenius (IsLocalRing.ResidueField R) p y := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  let ψ := frobEquiv p hext
  have : IsLocalHom ψ.toRingHom := ⟨fun x hx => by simpa [ψ] using hx.map ψ.symm.toRingHom⟩
  rcases IsLocalRing.residue_surjective y with ⟨r, rfl⟩
  change IsLocalRing.ResidueField.map ψ.toRingHom
    (IsLocalRing.ResidueField.map (algebraMap R S) (IsLocalRing.residue R r)) = _
  rw [IsLocalRing.ResidueField.map_residue, IsLocalRing.ResidueField.map_residue]
  change IsLocalRing.residue R (frobEquiv p hext (algebraMap R S r)) = _
  rw [frobEquiv_algebraMap, map_pow, frobenius_def]

/-- `k ≃+* k^p` via the Frobenius endomorphism on a field `k` of characteristic `p`. -/
noncomputable def fieldFrobRangeEquiv (F : Type*) [Field F] (q : ℕ) [Fact q.Prime] [CharP F q] :
    F ≃+* frobeniusPowerSubfield F q :=
  RingEquiv.ofBijective
    ((frobenius F q).codRestrict (frobeniusPowerSubfield F q).toSubsemiring (fun x => ⟨x, rfl⟩))
    ⟨fun x y hxy => by
        have h : frobenius F q x = frobenius F q y := congrArg Subtype.val hxy
        exact frobenius_inj F q h,
     fun ⟨_, x, hx⟩ => ⟨x, Subtype.ext hx⟩⟩

lemma residueField_finite_of_finite [IsLocalRing R] [Module.Finite R S]
    (hext : IsFirstRootExtension R S p) :
    let : IsLocalRing S := isLocalRing_of_firstRoot p hext
    have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
    Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  have hfinR : Module.Finite R (IsLocalRing.ResidueField S) :=
    Module.Finite.of_surjective
      (IsScalarTower.toAlgHom R S (IsLocalRing.ResidueField S)).toLinearMap
      IsLocalRing.residue_surjective
  exact Module.Finite.of_restrictScalars_finite R (IsLocalRing.ResidueField R)
    (IsLocalRing.ResidueField S)

/-- Any additive equivalence intertwining scalar multiplication along a ring isomorphism
preserves `Module.length`. -/
lemma length_eq_of_semilinearEquiv {A B M N : Type*} [Ring A] [Ring B]
    [AddCommGroup M] [AddCommGroup N] [Module A M] [Module B N]
    (σ : A ≃+* B) (e : M ≃+ N) (hsmul : ∀ (a : A) (x : M), e (a • x) = σ a • e x) :
    Module.length A M = Module.length B N := by
  have hsmul_symm : ∀ (b : B) (y : N), e.symm (b • y) = σ.symm b • e.symm y := by
    intro b y
    apply e.injective
    rw [e.apply_symm_apply, hsmul, σ.apply_symm_apply, e.apply_symm_apply]
  let toSub : Submodule A M → Submodule B N := fun P =>
    { carrier := e '' (P : Set M)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, P.add_mem hx hy, e.map_add x y⟩
      zero_mem' := ⟨0, P.zero_mem, e.map_zero⟩
      smul_mem' := by
        rintro b _ ⟨x, hx, rfl⟩
        refine ⟨σ.symm b • x, P.smul_mem (σ.symm b) hx, ?_⟩
        rw [hsmul, σ.apply_symm_apply] }
  let invSub : Submodule B N → Submodule A M := fun Q =>
    { carrier := e.symm '' (Q : Set N)
      add_mem' := by
        rintro _ _ ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
        exact ⟨x + y, Q.add_mem hx hy, e.symm.map_add x y⟩
      zero_mem' := ⟨0, Q.zero_mem, e.symm.map_zero⟩
      smul_mem' := by
        rintro a _ ⟨y, hy, rfl⟩
        refine ⟨σ a • y, Q.smul_mem (σ a) hy, ?_⟩
        rw [hsmul_symm, σ.symm_apply_apply] }
  let iso : Submodule A M ≃o Submodule B N :=
    { toFun := toSub
      invFun := invSub
      left_inv := fun P => by
        ext x
        change x ∈ e.symm '' (e '' (P : Set M)) ↔ x ∈ P
        constructor
        · rintro ⟨_, ⟨x', hx', rfl⟩, hx⟩
          rw [e.symm_apply_apply] at hx
          exact hx ▸ hx'
        · intro hx
          exact ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩
      right_inv := fun Q => by
        ext y
        change y ∈ e '' (e.symm '' (Q : Set N)) ↔ y ∈ Q
        constructor
        · rintro ⟨_, ⟨y', hy', rfl⟩, hy⟩
          rw [e.apply_symm_apply] at hy
          exact hy ▸ hy'
        · intro hy
          exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩
      map_rel_iff' := fun {P₁ P₂} => by
        constructor
        · intro h x hx
          have hmem : e x ∈ toSub P₂ := h ⟨x, hx, rfl⟩
          rcases hmem with ⟨x', hx', hxx'⟩
          exact (e.injective hxx') ▸ hx'
        · intro h y hy
          rcases hy with ⟨x, hx, rfl⟩
          exact ⟨x, h hx, rfl⟩ }
  apply WithBot.coe_injective
  rw [Module.coe_length, Module.coe_length]
  apply le_antisymm
  · refine iSup_le fun s => le_iSup_of_le
      ⟨s.length, fun i => iso (s i), fun i => iso.lt_iff_lt.mpr (s.step i)⟩ le_rfl
  · refine iSup_le fun s => le_iSup_of_le
      ⟨s.length, fun i => iso.symm (s i), fun i => iso.symm.lt_iff_lt.mpr (s.step i)⟩ le_rfl

/-- Semilinear equivalence between vector spaces over isomorphic fields preserves finrank
when the domain is finite-dimensional. -/
lemma finrank_eq_of_semilinearEquiv {F₁ F₂ V₁ V₂ : Type*} [Field F₁] [Field F₂]
    [AddCommGroup V₁] [AddCommGroup V₂] [Module F₁ V₁] [Module F₂ V₂]
    [Module.Finite F₁ V₁]
    (σ : F₁ ≃+* F₂) (e : V₁ ≃+ V₂) (hsmul : ∀ (a : F₁) (x : V₁), e (a • x) = σ a • e x) :
    Module.finrank F₁ V₁ = Module.finrank F₂ V₂ := by
  have hfin₂ : Module.Finite F₂ V₂ := by
    classical
    rcases Module.Finite.fg_top (R := F₁) (M := V₁) with ⟨s, hs⟩
    rw [Module.finite_def]
    refine ⟨s.image e, ?_⟩
    rw [eq_top_iff]
    intro y _
    have hmem : e.symm y ∈ Submodule.span F₁ (s : Set V₁) := by
      rw [hs]; trivial
    have hmap : ∀ v ∈ Submodule.span F₁ (s : Set V₁),
        e v ∈ Submodule.span F₂ ((s.image e : Finset V₂) : Set V₂) := by
      intro v hv
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
      · intro x hx
        exact Submodule.subset_span (Finset.mem_coe.mpr (Finset.mem_image_of_mem e hx))
      · rw [map_zero]; exact Submodule.zero_mem _
      · intro x₁ x₂ _ _ h₁ h₂
        rw [map_add]; exact Submodule.add_mem _ h₁ h₂
      · intro a x _ hx
        rw [hsmul]; exact Submodule.smul_mem _ _ hx
    simpa using hmap (e.symm y) hmem
  have hlen := length_eq_of_semilinearEquiv σ e hsmul
  rw [Module.length_eq_finrank, Module.length_eq_finrank] at hlen
  exact Nat.cast_injective hlen

/-- `IsLocalRing.ResidueField S` over `k` has the same finrank as `k` over `k^p`. -/
lemma finrank_residueField_eq [IsLocalRing R] [Module.Finite R S]
    [CharP (IsLocalRing.ResidueField R) p] (hext : IsFirstRootExtension R S p) :
    let : IsLocalRing S := isLocalRing_of_firstRoot p hext
    have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
    Module.finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) =
      Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  set k := IsLocalRing.ResidueField R
  set kS := IsLocalRing.ResidueField S
  set kp := frobeniusPowerSubfield k p
  have : Module.Finite k kS := residueField_finite_of_finite p hext
  let eF : k ≃+* kp := fieldFrobRangeEquiv k p
  let eR : kS ≃+* k := residueFrobEquiv p hext
  refine finrank_eq_of_semilinearEquiv eF eR.toAddEquiv (fun c x => ?_)
  change eR (c • x) = eF c • eR x
  rw [Algebra.smul_def, Algebra.smul_def, map_mul]
  change eR (IsLocalRing.ResidueField.map (algebraMap R S) c) * eR x =
    (frobenius k p c) * eR x
  rw [residueFrobEquiv_map_algebraMap p hext c]

/-- `IsLocalRing.ResidueField S` over `k` has length equal to `[k : k^p] > 0`. -/
lemma length_residueField_eq [IsLocalRing R] [Module.Finite R S]
    [CharP (IsLocalRing.ResidueField R) p] (hext : IsFirstRootExtension R S p) :
    let : IsLocalRing S := isLocalRing_of_firstRoot p hext
    have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
    Module.length (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) =
      (Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) : ℕ∞) ∧
    0 < Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  set k := IsLocalRing.ResidueField R
  set kS := IsLocalRing.ResidueField S
  set kp := frobeniusPowerSubfield k p
  have : Module.Finite k kS := residueField_finite_of_finite p hext
  have hfr : Module.finrank k kS = Module.finrank kp k := finrank_residueField_eq p hext
  refine ⟨?_, ?_⟩
  · rw [Module.length_eq_finrank, hfr]
  · rw [← hfr]
    exact Module.finrank_pos

/-- Scaling of `Module.length` under `S ⧸ (I • ⊤)` vs `R ⧸ Ideal.map (frobenius R p) I`. -/
lemma length_S_quot_smul_top [IsLocalRing R] [Module.Finite R S]
    [CharP (IsLocalRing.ResidueField R) p] (hext : IsFirstRootExtension R S p) (I : Ideal R) :
    Module.length R (S ⧸ (I • (⊤ : Submodule R S))) =
      Module.length R (R ⧸ Ideal.map (frobenius R p) I) *
        (Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
          (IsLocalRing.ResidueField R) : ℕ∞) := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  set J : Ideal S := Ideal.map (algebraMap R S) I
  have hmul_mem : ∀ (s : S) {a : S}, a ∈ I • (⊤ : Submodule R S) →
      s * a ∈ I • (⊤ : Submodule R S) := by
    intro s a ha
    refine Submodule.smul_induction_on ha ?_ ?_
    · intro r hr t _
      have hcomm : s * (r • t) = r • (s * t) := by
        rw [Algebra.smul_def, Algebra.smul_def, mul_left_comm]
      rw [hcomm]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro x y hx hy
      rw [mul_add]
      exact Submodule.add_mem _ hx hy
  have hsub : (I • (⊤ : Submodule R S)) = Submodule.restrictScalars R J := by
    apply le_antisymm
    · rw [Submodule.smul_le]
      intro r hr s _
      rw [Algebra.smul_def]
      exact Ideal.mul_mem_right s J (Ideal.mem_map_of_mem _ hr)
    · intro x hx
      change x ∈ J at hx
      refine Submodule.span_induction (p := fun y _ => y ∈ I • (⊤ : Submodule R S)) ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨r, hr, rfl⟩
        have h1 : r • (1 : S) ∈ I • (⊤ : Submodule R S) :=
          Submodule.smul_mem_smul hr Submodule.mem_top
        simpa [Algebra.smul_def] using h1
      · exact Submodule.zero_mem _
      · intro a b _ _ ha hb; exact Submodule.add_mem _ ha hb
      · intro s a _ ha; exact hmul_mem s ha
  have hker : I • (⊤ : Submodule R S) ≤
      LinearMap.ker (IsScalarTower.toAlgHom R S (S ⧸ J)).toLinearMap := by
    intro x hx
    rw [LinearMap.mem_ker]
    change Ideal.Quotient.mk J x = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    have hx' : x ∈ Submodule.restrictScalars R J := hsub ▸ hx
    exact hx'
  let f : (S ⧸ (I • (⊤ : Submodule R S))) →ₗ[R] (S ⧸ J) :=
    Submodule.liftQ (I • (⊤ : Submodule R S))
      (IsScalarTower.toAlgHom R S (S ⧸ J)).toLinearMap hker
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      rcases Submodule.Quotient.mk_surjective _ z with ⟨x, rfl⟩
      rw [LinearMap.mem_ker] at hz
      have hxJ : x ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem]
        exact hz
      have hxI : x ∈ I • (⊤ : Submodule R S) := by
        rw [hsub]
        exact hxJ
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hxI
    · intro y
      rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
      exact ⟨Submodule.Quotient.mk x, rfl⟩
  let e1 : (S ⧸ (I • (⊤ : Submodule R S))) ≃ₗ[R] (S ⧸ J) := LinearEquiv.ofBijective f hf_bij
  rw [LinearEquiv.length_eq e1]
  rw [IsLocalRing.length_restrictScalars R S (S ⧸ J)]
  rw [(length_residueField_eq p hext).1]
  congr 1
  -- Show `Module.length S (S ⧸ J) = Module.length R (R ⧸ Ideal.map (frobenius R p) I)`
  let ψ := frobEquiv p hext
  set Ip : Ideal R := Ideal.map (frobenius R p) I
  have hmap : Ideal.map ψ.toRingHom J = Ip := by
    change Ideal.map ψ.toRingHom (Ideal.map (algebraMap R S) I) = Ideal.map (frobenius R p) I
    rw [Ideal.map_map, frobEquiv_comp_algebraMap]
  let eQ : (S ⧸ J) ≃+* (R ⧸ Ip) := Ideal.quotientEquiv J Ip ψ hmap.symm
  refine length_eq_of_semilinearEquiv ψ eQ.toAddEquiv (fun s x => ?_)
  rcases Ideal.Quotient.mk_surjective x with ⟨t, rfl⟩
  change eQ (Ideal.Quotient.mk J (s * t)) = Ideal.Quotient.mk Ip (ψ s * ψ t)
  rw [map_mul, ← map_mul ψ s t]
  rfl

/-- Base case `d = 0`: if `ringKrullDim R = 0`, then `R` is a field, so `R ≃+* K` and `R ≃+* k`. -/
lemma case_dim_zero [IsLocalRing R] [Module.Finite R S]
    {K : Type u} [Field K] [Algebra R K] [IsFractionRing R K]
    [CharP (IsLocalRing.ResidueField R) p]
    (hdim : ringKrullDim R = (0 : WithBot ℕ∞)) (hext : IsFirstRootExtension R S p) :
    Module.finrank K (K ⊗[R] S) =
      Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
        (IsLocalRing.ResidueField R) * p ^ 0 := by
  let : IsLocalRing S := isLocalRing_of_firstRoot p hext
  have : IsLocalHom (algebraMap R S) := isLocalHom_of_firstRoot p hext
  have hm_bot : IsLocalRing.maximalIdeal R = ⊥ := by
    by_contra hne
    have hlt : (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum R) <
        ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩ := by
      change (⊥ : Ideal R) < IsLocalRing.maximalIdeal R
      exact bot_lt_iff_ne_bot.mpr hne
    let s : LTSeries (PrimeSpectrum R) :=
      { length := 1
        toFun := fun i => if i.val = 0 then ⟨⊥, Ideal.isPrime_bot⟩
          else ⟨IsLocalRing.maximalIdeal R, (IsLocalRing.maximalIdeal.isMaximal R).isPrime⟩
        step := fun i => by
          fin_cases i
          exact hlt }
    have hle : (1 : WithBot ℕ∞) ≤ ringKrullDim R := by
      rw [ringKrullDim]
      exact le_iSup (fun t : LTSeries (PrimeSpectrum R) => (t.length : WithBot ℕ∞)) s
    rw [hdim] at hle
    exact absurd hle (by decide)
  have hunit_of_ne_zero : ∀ r : R, r ≠ 0 → IsUnit r := by
    intro r hr
    by_contra hnu
    have hm : r ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal r).mpr hnu
    rw [hm_bot, Submodule.mem_bot] at hm
    exact hr hm
  -- `R ≃+* K` via `algebraMap R K`
  have hRK_bij : Function.Bijective (algebraMap R K) := by
    refine ⟨IsFractionRing.injective R K, fun z => ?_⟩
    rcases IsLocalization.mk'_surjective (nonZeroDivisors R) z with ⟨⟨a, b⟩, rfl⟩
    have hb_ne : (b : R) ≠ 0 := nonZeroDivisors.ne_zero b.2
    rcases hunit_of_ne_zero b hb_ne with ⟨u, hu⟩
    refine ⟨a * (u⁻¹ : Rˣ), ?_⟩
    dsimp only
    rw [eq_comm, IsLocalization.mk'_eq_iff_eq_mul, ← map_mul, mul_assoc, ← hu]
    simp
  let eK : R ≃+* K := RingEquiv.ofBijective (algebraMap R K) hRK_bij
  -- `R ≃+* k` via `IsLocalRing.residue R`
  have hRk_bij : Function.Bijective (IsLocalRing.residue R) := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro r hr
    have hm : r ∈ IsLocalRing.maximalIdeal R := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem]
    rwa [hm_bot, Submodule.mem_bot] at hm
  let ek : R ≃+* IsLocalRing.ResidueField R :=
    RingEquiv.ofBijective (IsLocalRing.residue R) hRk_bij
  -- `S ≃+* kS` since `maximalIdeal S = ⊥` via `frobEquiv`
  have hmS_bot : IsLocalRing.maximalIdeal S = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [Submodule.mem_bot]
    by_contra hx0
    have hψ : frobEquiv p hext x ≠ 0 := fun h => hx0 ((frobEquiv p hext).injective (by simpa using h))
    have hu : IsUnit (frobEquiv p hext x) := hunit_of_ne_zero _ hψ
    have huS : IsUnit x := by simpa using hu.map (frobEquiv p hext).symm.toRingHom
    exact ((IsLocalRing.mem_maximalIdeal x).mp hx) huS
  have hSkS_bij : Function.Bijective (IsLocalRing.residue S) := by
    refine ⟨?_, IsLocalRing.residue_surjective⟩
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hm : x ∈ IsLocalRing.maximalIdeal S := by
      rwa [← Ideal.Quotient.eq_zero_iff_mem]
    rwa [hmS_bot, Submodule.mem_bot] at hm
  let eS : S ≃+* IsLocalRing.ResidueField S :=
    RingEquiv.ofBijective (IsLocalRing.residue S) hSkS_bij
  -- Semilinear equivalence `(K ⊗[R] S) ≃ₛₗ[(eK.symm.trans ek).toRingHom] kS`
  let σ : K ≃+* IsLocalRing.ResidueField R := eK.symm.trans ek
  let bil : K →ₗ[R] S →ₗ[R] IsLocalRing.ResidueField S :=
    { toFun := fun x =>
        { toFun := fun s => eS (eK.symm x • s)
          map_add' := fun s₁ s₂ => by rw [smul_add, map_add]
          map_smul' := fun r s => by
            simp only [RingHom.id_apply]
            conv_rhs => rw [← IsScalarTower.algebraMap_smul S r, Algebra.smul_def]
            change eS (eK.symm x • (r • s)) = eS (algebraMap R S r) * eS (eK.symm x • s)
            rw [← map_mul, smul_comm, Algebra.smul_def] }
      map_add' := fun x₁ x₂ => by
        ext s
        simp [map_add, add_smul]
      map_smul' := fun r x => by
        ext s
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
        conv_rhs => rw [← IsScalarTower.algebraMap_smul S r, Algebra.smul_def]
        change eS (eK.symm (r • x) • s) = eS (algebraMap R S r) * eS (eK.symm x • s)
        have h1 : eK.symm (r • x) = r * eK.symm x := by
          apply eK.injective
          rw [eK.apply_symm_apply, map_mul, eK.apply_symm_apply, Algebra.smul_def]
          rfl
        rw [h1, mul_smul, Algebra.smul_def, map_mul] }
  let fwd : (K ⊗[R] S) →ₗ[R] IsLocalRing.ResidueField S := TensorProduct.lift bil
  let inv : IsLocalRing.ResidueField S → (K ⊗[R] S) := fun y => (1 : K) ⊗ₜ[R] (eS.symm y)
  have hleft : ∀ z : K ⊗[R] S, inv (fwd z) = z := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero => simp [inv, fwd]
    | tmul x s =>
      change (1 : K) ⊗ₜ[R] (eS.symm (eS (eK.symm x • s))) = x ⊗ₜ[R] s
      rw [eS.symm_apply_apply, ← TensorProduct.smul_tmul]
      have h1 : eK.symm x • (1 : K) = x := by
        rw [Algebra.smul_def, mul_one]
        exact eK.apply_symm_apply x
      rw [h1]
    | add z₁ z₂ h₁ h₂ =>
      simp only [map_add]
      have hinv_add : ∀ a b, inv (a + b) = inv a + inv b := fun a b => by
        simp [inv, TensorProduct.tmul_add]
      rw [hinv_add, h₁, h₂]
  have hright : ∀ y : IsLocalRing.ResidueField S, fwd (inv y) = y := by
    intro y
    change eS (eK.symm 1 • eS.symm y) = y
    rw [map_one, one_smul, eS.apply_symm_apply]
  let eAdd : (K ⊗[R] S) ≃+ IsLocalRing.ResidueField S :=
    { toFun := fwd
      invFun := inv
      left_inv := hleft
      right_inv := hright
      map_add' := fwd.map_add }
  have hsmul : ∀ (c : K) (z : K ⊗[R] S), eAdd (c • z) = σ c • eAdd z := by
    intro c z
    induction z using TensorProduct.induction_on with
    | zero => simp [eAdd, fwd]
    | tmul x s =>
      change fwd (c • (x ⊗ₜ[R] s)) = σ c • fwd (x ⊗ₜ[R] s)
      rw [TensorProduct.smul_tmul', smul_eq_mul, TensorProduct.lift.tmul, TensorProduct.lift.tmul]
      change eS (eK.symm (c * x) • s) = σ c • eS (eK.symm x • s)
      rw [map_mul, mul_smul, Algebra.smul_def, map_mul]
      conv_rhs => rw [Algebra.smul_def]
      congr 1
    | add z₁ z₂ h₁ h₂ =>
      rw [smul_add, map_add, map_add, smul_add, h₁, h₂]
  rw [pow_zero, mul_one, finrank_eq_of_semilinearEquiv σ eAdd hsmul]
  exact finrank_residueField_eq p hext

end FrobeniusSetup

end MO38179

namespace MO38179

section LengthBounds

universe u

/-- The ideal `I^{[q]} = (x^q : x ∈ s)` generated by `q`-th powers of elements of `s`. -/
def powSpan {A : Type*} [CommRing A] (s : Finset A) (q : ℕ) : Ideal A :=
  ⨆ x ∈ s, Ideal.span {x ^ q}

lemma powSpan_one {A : Type*} [CommRing A] (s : Finset A) :
    powSpan s 1 = Ideal.span (s : Set A) := by
  unfold powSpan
  apply le_antisymm
  · refine iSup₂_le fun x hx => ?_
    rw [pow_one, Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span hx
  · rw [Ideal.span_le]
    intro x hx
    have hmem : x ∈ Ideal.span ({x ^ 1} : Set A) := by
      rw [pow_one]
      exact Ideal.subset_span (Set.mem_singleton x)
    exact le_iSup₂ (f := fun y (_ : y ∈ s) => Ideal.span ({y ^ 1} : Set A)) x hx hmem

lemma map_frobenius_powSpan {A : Type*} [CommRing A] (p : ℕ) [Fact p.Prime] [CharP A p]
    (s : Finset A) (q : ℕ) :
    Ideal.map (frobenius A p) (powSpan s q) = powSpan s (q * p) := by
  unfold powSpan
  rw [Ideal.map_iSup]
  refine iSup_congr fun x => ?_
  rw [Ideal.map_iSup]
  refine iSup_congr fun _ => ?_
  rw [Ideal.map_span, Set.image_singleton, frobenius_def, ← pow_mul]

lemma powSpan_le_pow {A : Type*} [CommRing A] {s : Finset A} {I : Ideal A}
    (hs : ∀ x ∈ s, x ∈ I) (q : ℕ) :
    powSpan s q ≤ I ^ q := by
  unfold powSpan
  refine iSup₂_le fun x hx => ?_
  rw [Ideal.span_singleton_le_iff_mem]
  exact Ideal.pow_mem_pow (hs x hx) q

/-- Any quotient by an ideal whose minimal primes include the maximal ideal has finite length. -/
lemma length_quot_ne_top_of_mem_minimalPrimes {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] {I : Ideal A} (hmin : IsLocalRing.maximalIdeal A ∈ I.minimalPrimes) :
    Module.length A (A ⧸ I) ≠ ⊤ := by
  have : IsArtinianRing (A ⧸ I) :=
    IsLocalRing.quotient_artinian_of_mem_minimalPrimes_of_isLocalRing I hmin
  rw [Module.length_eq_of_surjective (R := A ⧸ I) (S := A) Ideal.Quotient.mk_surjective]
  exact Module.length_ne_top

lemma length_quot_maximal_pow_ne_top {A : Type*} [CommRing A] [IsLocalRing A]
    [IsNoetherianRing A] (n : ℕ) :
    Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) ≠ ⊤ := by
  cases n with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top]
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.length_eq_zero]
    simp
  | succ k =>
    apply length_quot_ne_top_of_mem_minimalPrimes
    refine ⟨⟨(IsLocalRing.maximalIdeal.isMaximal A).isPrime, Ideal.pow_le_self (Nat.succ_ne_zero k)⟩, ?_⟩
    rintro P ⟨hP, hle⟩ _
    intro x hx
    exact hP.mem_of_pow_mem (k + 1) (hle (Ideal.pow_mem_pow hx (k + 1)))

/-- 1-generator-at-a-time upper bound on colength under raising one generator to the `q`-th power. -/
lemma length_quot_sup_span_pow_le {A : Type*} [CommRing A] (J : Ideal A) (y : A) (q : ℕ) :
    Module.length A (A ⧸ (J ⊔ Ideal.span {y ^ q})) ≤
      (q : ℕ∞) * Module.length A (A ⧸ (J ⊔ Ideal.span {y})) := by
  induction q with
  | zero =>
    have htop : J ⊔ Ideal.span ({y ^ 0} : Set A) = ⊤ := by
      rw [pow_zero, Ideal.span_singleton_one, sup_top_eq]
    rw [htop]
    have : Subsingleton (A ⧸ (⊤ : Ideal A)) := Submodule.Quotient.subsingleton_iff.mpr rfl
    rw [Module.length_eq_zero]
    exact bot_le
  | succ n ih =>
    set I₁ : Ideal A := J ⊔ Ideal.span {y ^ (n + 1)}
    set I₂ : Ideal A := J ⊔ Ideal.span {y ^ n}
    set I₀ : Ideal A := J ⊔ Ideal.span {y}
    have hle : I₁ ≤ I₂ := by
      refine sup_le le_sup_left ?_
      rw [Ideal.span_singleton_le_iff_mem]
      refine Ideal.mem_sup_right ?_
      rw [pow_succ']
      exact Ideal.mul_mem_left _ y (Ideal.subset_span (Set.mem_singleton _))
    let g : (A ⧸ I₁) →ₗ[A] (A ⧸ I₂) := Submodule.factor hle
    have hg_surj : Function.Surjective g := Submodule.factor_surjective hle
    have hexact : Function.Exact (LinearMap.ker g).subtype g := by
      intro x
      simp [LinearMap.mem_ker]
    have hadd := Module.length_eq_add_of_exact (LinearMap.ker g).subtype g
      Subtype.val_injective hg_surj hexact
    -- Surjection `(A ⧸ I₀) →ₗ[A] LinearMap.ker g` via `r ↦ mk (r * y ^ n)`.
    let mulYn : A →ₗ[A] LinearMap.ker g :=
      { toFun := fun r => ⟨Submodule.Quotient.mk (r * y ^ n), by
          rw [LinearMap.mem_ker]
          change Submodule.Quotient.mk (p := I₂) (r * y ^ n) = 0
          rw [Submodule.Quotient.mk_eq_zero]
          exact Ideal.mem_sup_right (Ideal.mul_mem_left _ r (Ideal.subset_span (Set.mem_singleton _)))⟩
        map_add' := fun r₁ r₂ => by
          ext
          change Submodule.Quotient.mk ((r₁ + r₂) * y ^ n) =
            Submodule.Quotient.mk (r₁ * y ^ n) + Submodule.Quotient.mk (r₂ * y ^ n)
          rw [add_mul, Submodule.Quotient.mk_add]
        map_smul' := fun c r => by
          ext
          change Submodule.Quotient.mk ((c * r) * y ^ n) =
            c • Submodule.Quotient.mk (r * y ^ n)
          rw [mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul] }
    have hker_mulYn : I₀ ≤ LinearMap.ker mulYn := by
      intro r hr
      rw [LinearMap.mem_ker]
      ext
      change Submodule.Quotient.mk (p := I₁) (r * y ^ n) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      rcases Submodule.mem_sup.mp hr with ⟨j, hj, b, hb, rfl⟩
      rw [add_mul]
      refine Ideal.add_mem _ (Ideal.mem_sup_left (Ideal.mul_mem_right _ _ hj)) ?_
      rcases Ideal.mem_span_singleton.mp hb with ⟨c, rfl⟩
      rw [mul_right_comm, ← pow_succ']
      exact Ideal.mem_sup_right (Ideal.mul_mem_right c _ (Ideal.subset_span (Set.mem_singleton _)))
    let φ : (A ⧸ I₀) →ₗ[A] LinearMap.ker g := Submodule.liftQ I₀ mulYn hker_mulYn
    have hφ_surj : Function.Surjective φ := by
      rintro ⟨z, hz⟩
      rcases Submodule.Quotient.mk_surjective I₁ z with ⟨a, rfl⟩
      rw [LinearMap.mem_ker] at hz
      have haI₂ : a ∈ I₂ := (Submodule.Quotient.mk_eq_zero I₂).mp hz
      rcases Submodule.mem_sup.mp haI₂ with ⟨j, hj, b, hb, rfl⟩
      rcases Ideal.mem_span_singleton.mp hb with ⟨r, rfl⟩
      refine ⟨Submodule.Quotient.mk r, ?_⟩
      ext
      change Submodule.Quotient.mk (p := I₁) (r * y ^ n) =
        Submodule.Quotient.mk (p := I₁) (j + y ^ n * r)
      rw [Submodule.Quotient.eq]
      have hdiff : r * y ^ n - (j + y ^ n * r) = -j := by ring
      rw [hdiff]
      exact show -j ∈ I₁ from Ideal.mem_sup_left (J.neg_mem hj)
    have hker_le : Module.length A (LinearMap.ker g) ≤ Module.length A (A ⧸ I₀) :=
      Module.length_le_of_surjective φ hφ_surj
    calc
      Module.length A (A ⧸ I₁)
          = Module.length A (LinearMap.ker g) + Module.length A (A ⧸ I₂) := hadd
      _ ≤ Module.length A (A ⧸ I₀) + (n : ℕ∞) * Module.length A (A ⧸ I₀) := add_le_add hker_le ih
      _ = ((n + 1 : ℕ) : ℕ∞) * Module.length A (A ⧸ I₀) := by
          rw [Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

/-- Iterating the 1-generator upper bound over a `Finset` of generators. -/
lemma length_quot_sup_powSpan_le {A : Type*} [CommRing A] [DecidableEq A]
    (J : Ideal A) (s : Finset A) (q : ℕ) :
    Module.length A (A ⧸ (J ⊔ powSpan s q)) ≤
      ((q ^ s.card : ℕ) : ℕ∞) * Module.length A (A ⧸ (J ⊔ powSpan s 1)) := by
  induction s using Finset.induction_on generalizing J with
  | empty =>
    have hemp : ∀ r, powSpan (∅ : Finset A) r = ⊥ := fun r => by unfold powSpan; simp
    rw [hemp, hemp, Finset.card_empty, pow_zero, Nat.cast_one, one_mul]
  | @insert a s ha ih =>
    have hq : J ⊔ powSpan (insert a s) q = (J ⊔ powSpan s q) ⊔ Ideal.span {a ^ q} := by
      unfold powSpan
      rw [Finset.iSup_insert, sup_left_comm, sup_comm (Ideal.span {a ^ q})]
    have h1 : J ⊔ powSpan (insert a s) 1 = (J ⊔ Ideal.span {a}) ⊔ powSpan s 1 := by
      unfold powSpan
      rw [Finset.iSup_insert, pow_one, sup_assoc]
    have hmid : (J ⊔ powSpan s q) ⊔ Ideal.span {a} = (J ⊔ Ideal.span {a}) ⊔ powSpan s q := by
      rw [sup_right_comm]
    calc
      Module.length A (A ⧸ (J ⊔ powSpan (insert a s) q))
          = Module.length A (A ⧸ ((J ⊔ powSpan s q) ⊔ Ideal.span {a ^ q})) := by rw [hq]
      _ ≤ (q : ℕ∞) * Module.length A (A ⧸ ((J ⊔ powSpan s q) ⊔ Ideal.span {a})) :=
          length_quot_sup_span_pow_le (J ⊔ powSpan s q) a q
      _ = (q : ℕ∞) * Module.length A (A ⧸ ((J ⊔ Ideal.span {a}) ⊔ powSpan s q)) := by rw [hmid]
      _ ≤ (q : ℕ∞) * (((q ^ s.card : ℕ) : ℕ∞) *
            Module.length A (A ⧸ ((J ⊔ Ideal.span {a}) ⊔ powSpan s 1))) := by
          gcongr
          exact ih (J ⊔ Ideal.span {a})
      _ = ((q ^ (insert a s).card : ℕ) : ℕ∞) *
            Module.length A (A ⧸ (J ⊔ powSpan (insert a s) 1)) := by
          rw [h1, Finset.card_insert_of_notMem ha, pow_succ', Nat.cast_mul, mul_assoc]

lemma length_quot_powSpan_le {A : Type*} [CommRing A] (s : Finset A) (q : ℕ) :
    Module.length A (A ⧸ powSpan s q) ≤
      ((q ^ s.card : ℕ) : ℕ∞) * Module.length A (A ⧸ Ideal.span (s : Set A)) := by
  classical
  have h := length_quot_sup_powSpan_le (⊥ : Ideal A) s q
  rw [bot_sup_eq, bot_sup_eq, powSpan_one] at h
  exact h

/-- Existence of a system of parameters `s` of cardinality `m` in a local Noetherian ring
of Krull dimension `m`. -/
lemma exists_sop (A : Type*) [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {m : ℕ} (hdim : ringKrullDim A = (m : WithBot ℕ∞)) :
    ∃ s : Finset A,
      s.card = m ∧
      (∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal A) ∧
      (Ideal.span (s : Set A)).radical = IsLocalRing.maximalIdeal A ∧
      Module.length A (A ⧸ Ideal.span (s : Set A)) ≠ ⊤ := by
  have : (IsLocalRing.maximalIdeal A).IsPrime := (IsLocalRing.maximalIdeal.isMaximal A).isPrime
  have hht : (IsLocalRing.maximalIdeal A).height = (m : ℕ∞) := by
    have h := IsLocalRing.maximalIdeal_height_eq_ringKrullDim (R := A)
    rw [hdim] at h
    exact WithBot.coe_injective h
  rcases Ideal.exists_finset_card_eq_height_of_isNoetherianRing (IsLocalRing.maximalIdeal A) with
    ⟨s, hmin, hcard⟩
  have hscard : s.card = m := by
    rw [hht] at hcard
    exact Nat.cast_injective hcard
  have hs_le : Ideal.span (s : Set A) ≤ IsLocalRing.maximalIdeal A := hmin.1.2
  have hs_mem : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal A := fun x hx => hs_le (Ideal.subset_span hx)
  have hrad : (Ideal.span (s : Set A)).radical = IsLocalRing.maximalIdeal A := by
    rw [Ideal.radical_eq_sInf]
    apply le_antisymm
    · exact sInf_le ⟨hs_le, inferInstance⟩
    · refine le_sInf ?_
      rintro P ⟨hIP, hP⟩
      have hPm : P ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hP.ne_top
      exact hmin.2 ⟨hP, hIP⟩ hPm
  exact ⟨s, hscard, hs_mem, hrad, length_quot_ne_top_of_mem_minimalPrimes hmin⟩

lemma nontrivial_quotient_of_ne_top {A : Type*} [CommRing A] {P : Ideal A}
    (hP : P ≠ ⊤) : Nontrivial (A ⧸ P) := by
  refine ⟨⟨0, 1, ?_⟩⟩
  intro h01
  apply hP
  rw [Ideal.eq_top_iff_one]
  exact (Ideal.Quotient.eq_zero_iff_mem).mp h01.symm

/-- Quotient of a local ring by a proper ideal is local, and the image of the maximal ideal
is the maximal ideal of the quotient. -/
lemma isLocalRing_quotient {A : Type*} [CommRing A] [IsLocalRing A] {P : Ideal A}
    (hP : P ≠ ⊤) : IsLocalRing (A ⧸ P) := by
  have : Nontrivial (A ⧸ P) := nontrivial_quotient_of_ne_top hP
  exact IsLocalRing.of_surjective' (Ideal.Quotient.mk P) Ideal.Quotient.mk_surjective

lemma map_maximalIdeal_quotient {A : Type*} [CommRing A] [IsLocalRing A] {P : Ideal A}
    (hP : P ≠ ⊤) :
    let : IsLocalRing (A ⧸ P) := isLocalRing_quotient hP
    Ideal.map (Ideal.Quotient.mk P) (IsLocalRing.maximalIdeal A) =
      IsLocalRing.maximalIdeal (A ⧸ P) := by
  let : IsLocalRing (A ⧸ P) := isLocalRing_quotient hP
  have hPle : P ≤ IsLocalRing.maximalIdeal A := IsLocalRing.le_maximalIdeal hP
  have hloc : ∀ a : A, IsUnit (Ideal.Quotient.mk P a) → IsUnit a := by
    intro a hu
    rcases hu with ⟨u, hu⟩
    rcases Ideal.Quotient.mk_surjective (u⁻¹ : (A ⧸ P)ˣ).val with ⟨b, hb⟩
    have hab : Ideal.Quotient.mk P (a * b - 1) = 0 := by
      rw [map_sub, map_mul, map_one, ← hu, hb]
      simp
    have hmem : a * b - 1 ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp hab
    by_contra hna
    have ha_m : a ∈ IsLocalRing.maximalIdeal A := (IsLocalRing.mem_maximalIdeal a).mpr hna
    have h1_m : a * b - (a * b - 1) ∈ IsLocalRing.maximalIdeal A :=
      Submodule.sub_mem _ (Ideal.mul_mem_right b _ ha_m) (hPle hmem)
    simp at h1_m
  apply le_antisymm
  · rw [Ideal.map_le_iff_le_comap]
    intro a ha
    change Ideal.Quotient.mk P a ∈ IsLocalRing.maximalIdeal (A ⧸ P)
    rw [IsLocalRing.mem_maximalIdeal]
    intro hu
    exact ((IsLocalRing.mem_maximalIdeal a).mp ha) (hloc a hu)
  · intro y hy
    rcases Ideal.Quotient.mk_surjective y with ⟨a, rfl⟩
    have hna : ¬ IsUnit a := fun hu =>
      ((IsLocalRing.mem_maximalIdeal _).mp hy) (hu.map (Ideal.Quotient.mk P))
    exact Ideal.mem_map_of_mem _ ((IsLocalRing.mem_maximalIdeal a).mpr hna)

/-- Every element of `I • Ideal.span {z}` is of the form `w * z` with `w ∈ I`. -/
lemma mem_smul_span_singleton {A : Type*} [CommRing A] {I : Ideal A} {z u : A}
    (hu : u ∈ I • Ideal.span ({z} : Set A)) : ∃ w ∈ I, u = w * z := by
  refine Submodule.smul_induction_on hu ?_ ?_
  · intro a ha b hb
    rcases Ideal.mem_span_singleton.mp hb with ⟨r, rfl⟩
    refine ⟨a * r, I.mul_mem_right r ha, ?_⟩
    rw [smul_eq_mul]
    ring
  · rintro _ _ ⟨w₁, hw₁, rfl⟩ ⟨w₂, hw₂, rfl⟩
    exact ⟨w₁ + w₂, I.add_mem hw₁ hw₂, by ring⟩

/-- Artin–Rees polynomial lower bound on `Module.length A (A ⧸ 𝔪_A ^ n)`. -/
lemma exists_length_pow_maximal_lower_bound :
    ∀ (m : ℕ) {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A],
      (m : WithBot ℕ∞) ≤ ringKrullDim A →
      ∃ C : ℕ, 0 < C ∧ ∃ N₀ : ℕ, ∀ n ≥ N₀,
        n ^ m ≤ C * (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n)).toNat := by
  intro m
  induction m with
  | zero =>
    intro A _ _ _ _
    refine ⟨1, Nat.zero_lt_one, 1, fun n hn => ?_⟩
    rw [pow_zero, one_mul]
    have hpow_ne : (IsLocalRing.maximalIdeal A) ^ n ≠ ⊤ := by
      intro htop
      have hle : (⊤ : Ideal A) ≤ IsLocalRing.maximalIdeal A :=
        htop ▸ Ideal.pow_le_self (by omega)
      exact (IsLocalRing.maximalIdeal.isMaximal A).ne_top (top_le_iff.mp hle)
    have : Nontrivial (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) :=
      nontrivial_quotient_of_ne_top hpow_ne
    have hpos : 0 < Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) := Module.length_pos
    have hfin : Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) ≠ ⊤ :=
      length_quot_maximal_pow_ne_top n
    have htoNat : 0 < (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n)).toNat := by
      rw [← ENat.natCast_toNat hfin] at hpos
      exact Nat.cast_pos.mp hpos
    omega
  | succ m ih =>
    intro A _ _ _ hdim
    -- Step A: extract a strict chain of primes of length ≥ m + 1.
    have hex_ch : ∃ ch : LTSeries (PrimeSpectrum A), m + 1 ≤ ch.length := by
      by_contra h
      push Not at h
      have hle : ringKrullDim A ≤ (m : WithBot ℕ∞) := by
        rw [ringKrullDim]
        refine iSup_le fun s => ?_
        have hs : s.length ≤ m := Nat.lt_succ_iff.mp (h s)
        exact WithBot.coe_le_coe.mpr (Nat.cast_le.mpr hs)
      have hlt : (m : WithBot ℕ∞) < ((m + 1 : ℕ) : WithBot ℕ∞) :=
        WithBot.coe_lt_coe.mpr (Nat.cast_lt.mpr (Nat.lt_succ_self m))
      exact not_lt_of_ge (le_trans hdim hle) hlt
    rcases hex_ch with ⟨ch, hch⟩
    -- Step B: pass to the local Noetherian domain `A' = A ⧸ P₀`.
    let P₀ : Ideal A := (ch 0).asIdeal
    have : P₀.IsPrime := (ch 0).isPrime
    let A' := A ⧸ P₀
    have : IsLocalRing A' := isLocalRing_quotient (P := P₀) (ch 0).isPrime.ne_top
    have hmap_m : Ideal.map (Ideal.Quotient.mk P₀) (IsLocalRing.maximalIdeal A) =
        IsLocalRing.maximalIdeal A' := map_maximalIdeal_quotient (ch 0).isPrime.ne_top
    have hlen_le_A : ∀ n : ℕ,
        (Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n)).toNat ≤
          (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n)).toNat := by
      intro n
      have hmap_pow : Ideal.map (Ideal.Quotient.mk P₀) ((IsLocalRing.maximalIdeal A) ^ n) =
          (IsLocalRing.maximalIdeal A') ^ n := by
        rw [Ideal.map_pow, hmap_m]
      let fA : A →ₗ[A] (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n) :=
        (Algebra.ofId A (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n)).toLinearMap
      have hker_fA : (IsLocalRing.maximalIdeal A) ^ n ≤ LinearMap.ker fA := by
        intro a ha
        rw [LinearMap.mem_ker]
        change Ideal.Quotient.mk ((IsLocalRing.maximalIdeal A') ^ n) (Ideal.Quotient.mk P₀ a) = 0
        rw [Ideal.Quotient.eq_zero_iff_mem, ← hmap_pow]
        exact Ideal.mem_map_of_mem _ ha
      let qA : (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) →ₗ[A]
          (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n) :=
        Submodule.liftQ ((IsLocalRing.maximalIdeal A) ^ n) fA hker_fA
      have hqA_surj : Function.Surjective qA := by
        intro y
        rcases Ideal.Quotient.mk_surjective y with ⟨x, rfl⟩
        rcases Ideal.Quotient.mk_surjective x with ⟨a, rfl⟩
        exact ⟨Submodule.Quotient.mk a, rfl⟩
      have hle_enat : Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n) ≤
          Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n) := by
        rw [← Module.length_eq_of_surjective (S := A) (R := A') Ideal.Quotient.mk_surjective]
        exact Module.length_le_of_surjective qA hqA_surj
      exact ENat.toNat_le_toNat hle_enat (length_quot_maximal_pow_ne_top n)
    -- Step C: pick nonzero `z` in `ch 1 / P₀` and pass to `B = A' ⧸ (z)`.
    have h0lt1 : (⟨0, by omega⟩ : Fin (ch.length + 1)) < ⟨1, by omega⟩ := by
      simp [Fin.lt_def]
    have hP0_lt_P1 : P₀ < (ch ⟨1, by omega⟩).asIdeal := ch.strictMono h0lt1
    have hex_a : ∃ a ∈ (ch ⟨1, by omega⟩).asIdeal, a ∉ P₀ := by
      by_contra h
      push Not at h
      exact not_le_of_gt hP0_lt_P1 h
    rcases hex_a with ⟨a, ha1, ha0⟩
    let z : A' := Ideal.Quotient.mk P₀ a
    have hz_ne : z ≠ 0 := by
      intro h0
      exact ha0 ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
    have hz_m : z ∈ IsLocalRing.maximalIdeal A' := by
      rw [← hmap_m]
      have ha_m : a ∈ IsLocalRing.maximalIdeal A :=
        IsLocalRing.le_maximalIdeal (ch ⟨1, by omega⟩).isPrime.ne_top ha1
      exact Ideal.mem_map_of_mem _ ha_m
    have hspanz_ne : Ideal.span ({z} : Set A') ≠ ⊤ := by
      intro htop
      have hle_z : Ideal.span ({z} : Set A') ≤ IsLocalRing.maximalIdeal A' :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hz_m)
      have : (⊤ : Ideal A') ≤ IsLocalRing.maximalIdeal A' := htop ▸ hle_z
      exact (IsLocalRing.maximalIdeal.isMaximal A').ne_top (top_le_iff.mp this)
    let B := A' ⧸ Ideal.span ({z} : Set A')
    have : IsLocalRing B := isLocalRing_quotient hspanz_ne
    have hmap_mB : Ideal.map (Ideal.Quotient.mk (Ideal.span ({z} : Set A')))
        (IsLocalRing.maximalIdeal A') = IsLocalRing.maximalIdeal B :=
      map_maximalIdeal_quotient hspanz_ne
    -- Build prime chain of length `m` in `B` from `ch (i + 1)`.
    let φ : A →+* B := (Ideal.Quotient.mk (Ideal.span ({z} : Set A'))).comp (Ideal.Quotient.mk P₀)
    have hφ_surj : Function.Surjective φ :=
      Ideal.Quotient.mk_surjective.comp Ideal.Quotient.mk_surjective
    have hker_φ : RingHom.ker φ ≤ (ch ⟨1, by omega⟩).asIdeal := by
      intro x hx
      rw [RingHom.mem_ker] at hx
      change Ideal.Quotient.mk (Ideal.span ({z} : Set A')) (Ideal.Quotient.mk P₀ x) = 0 at hx
      rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at hx
      rcases hx with ⟨r', hr'⟩
      rcases Ideal.Quotient.mk_surjective r' with ⟨r, rfl⟩
      have hdiff : Ideal.Quotient.mk P₀ (x - a * r) = 0 := by
        rw [map_sub, map_mul, hr', sub_self]
      have hmemP0 : x - a * r ∈ P₀ := (Ideal.Quotient.eq_zero_iff_mem).mp hdiff
      have hmem1 : x - a * r ∈ (ch ⟨1, by omega⟩).asIdeal := hP0_lt_P1.le hmemP0
      have har1 : a * r ∈ (ch ⟨1, by omega⟩).asIdeal :=
        Ideal.mul_mem_right r _ ha1
      have : (x - a * r) + a * r ∈ (ch ⟨1, by omega⟩).asIdeal :=
        Ideal.add_mem _ hmem1 har1
      simpa using this
    have hdimB : (m : WithBot ℕ∞) ≤ ringKrullDim B := by
      let mkPrime : Fin (m + 1) → PrimeSpectrum B := fun i =>
        let idx : Fin (ch.length + 1) := ⟨i.val + 1, by omega⟩
        have hker_le : RingHom.ker φ ≤ (ch idx).asIdeal := by
          refine le_trans hker_φ ?_
          exact ch.monotone (show (⟨1, by omega⟩ : Fin (ch.length + 1)) ≤ idx by
            simp [idx, Fin.le_iff_val_le_val])
        have hP_prime : (Ideal.map φ (ch idx).asIdeal).IsPrime :=
          Ideal.map_isPrime_of_surjective hφ_surj hker_le
        ⟨Ideal.map φ (ch idx).asIdeal, hP_prime⟩
      let chB : LTSeries (PrimeSpectrum B) :=
        { length := m
          toFun := mkPrime
          step := fun i => by
            let idx1 : Fin (ch.length + 1) := ⟨i.val + 1, by omega⟩
            let idx2 : Fin (ch.length + 1) := ⟨i.val + 2, by omega⟩
            have hlt_ch : (ch idx1).asIdeal < (ch idx2).asIdeal :=
              ch.strictMono (show idx1 < idx2 by simp [idx1, idx2, Fin.lt_def])
            have hle_map : Ideal.map φ (ch idx1).asIdeal ≤ Ideal.map φ (ch idx2).asIdeal :=
              Ideal.map_mono hlt_ch.le
            refine lt_of_le_of_ne hle_map ?_
            intro heq
            have hker1 : RingHom.ker φ ≤ (ch idx1).asIdeal :=
              le_trans hker_φ (ch.monotone (by simp [idx1, Fin.le_iff_val_le_val]))
            have hker2 : RingHom.ker φ ≤ (ch idx2).asIdeal :=
              le_trans hker_φ (ch.monotone (by simp [idx2, Fin.le_iff_val_le_val]))
            have hc1 := Ideal.comap_map_of_surjective φ hφ_surj (ch idx1).asIdeal
            have hc2 := Ideal.comap_map_of_surjective φ hφ_surj (ch idx2).asIdeal
            have hker_eq : Ideal.comap φ ⊥ = RingHom.ker φ := rfl
            rw [hker_eq, sup_eq_left.mpr hker1] at hc1
            rw [hker_eq, sup_eq_left.mpr hker2] at hc2
            have heq_ch : (ch idx1).asIdeal = (ch idx2).asIdeal := by
              rw [← hc1, heq, hc2]
            exact hlt_ch.ne heq_ch }
      rw [ringKrullDim]
      exact le_iSup_of_le chB le_rfl
    -- Step D: apply IH to `B`.
    rcases ih hdimB with ⟨C_B, hC_B_pos, N_B, hB_bound⟩
    -- Identify `length B (B ⧸ 𝔪_B ^ n)` with `length A' (A' ⧸ (span {z} ⊔ 𝔪_{A'} ^ n))`.
    have hB_len_eq : ∀ n : ℕ,
        Module.length B (B ⧸ (IsLocalRing.maximalIdeal B) ^ n) =
          Module.length A' (A' ⧸ (Ideal.span ({z} : Set A') ⊔ (IsLocalRing.maximalIdeal A') ^ n)) := by
      intro n
      rw [← Module.length_eq_of_surjective (S := A') (R := B) Ideal.Quotient.mk_surjective]
      let g : A' →ₗ[A'] (B ⧸ (IsLocalRing.maximalIdeal B) ^ n) :=
        (Algebra.ofId A' (B ⧸ (IsLocalRing.maximalIdeal B) ^ n)).toLinearMap
      have hker_g : LinearMap.ker g = Ideal.span ({z} : Set A') ⊔ (IsLocalRing.maximalIdeal A') ^ n := by
        have hmap_pow : Ideal.map (Ideal.Quotient.mk (Ideal.span ({z} : Set A')))
            ((IsLocalRing.maximalIdeal A') ^ n) = (IsLocalRing.maximalIdeal B) ^ n := by
          rw [Ideal.map_pow, hmap_mB]
        have hcomap := Ideal.comap_map_of_surjective
          (Ideal.Quotient.mk (Ideal.span ({z} : Set A'))) Ideal.Quotient.mk_surjective
          ((IsLocalRing.maximalIdeal A') ^ n)
        have hcomap_bot : Ideal.comap (Ideal.Quotient.mk (Ideal.span ({z} : Set A'))) ⊥ =
            Ideal.span ({z} : Set A') := Ideal.mk_ker
        rw [hmap_pow, hcomap_bot, sup_comm] at hcomap
        ext x
        rw [LinearMap.mem_ker, ← hcomap]
        change Ideal.Quotient.mk ((IsLocalRing.maximalIdeal B) ^ n)
          (Ideal.Quotient.mk (Ideal.span ({z} : Set A')) x) = 0 ↔ _
        rw [Ideal.Quotient.eq_zero_iff_mem]
        rfl
      have hg_surj : Function.Surjective g := by
        intro y
        rcases Ideal.Quotient.mk_surjective y with ⟨b, rfl⟩
        rcases Ideal.Quotient.mk_surjective b with ⟨x, rfl⟩
        exact ⟨x, rfl⟩
      let e1 : (A' ⧸ LinearMap.ker g) ≃ₗ[A'] (B ⧸ (IsLocalRing.maximalIdeal B) ^ n) :=
        LinearEquiv.ofBijective (Submodule.liftQ (LinearMap.ker g) g le_rfl)
          ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ le_rfl),
           fun y => by rcases hg_surj y with ⟨x, rfl⟩; exact ⟨Submodule.Quotient.mk x, rfl⟩⟩
      let e2 : (A' ⧸ (Ideal.span ({z} : Set A') ⊔ (IsLocalRing.maximalIdeal A') ^ n)) ≃ₗ[A']
          (A' ⧸ LinearMap.ker g) := Submodule.quotEquivOfEq _ _ hker_g.symm
      exact (LinearEquiv.length_eq (e2.trans e1)).symm
    -- Step E: Artin–Rees on `A'` with `I = 𝔪_{A'}` and `N = Ideal.span {z}`.
    rcases Ideal.exists_pow_inf_eq_pow_smul (IsLocalRing.maximalIdeal A')
      (Ideal.span ({z} : Set A')) with ⟨k₀, hk₀⟩
    set k : ℕ := k₀ + 1
    have hk_pos : 0 < k := Nat.succ_pos k₀
    have hAR : ∀ n ≥ k, ∀ x : A', x * z ∈ (IsLocalRing.maximalIdeal A') ^ n →
        x ∈ (IsLocalRing.maximalIdeal A') ^ (n - k) := by
      intro n hn x hxz
      have hn0 : k₀ ≤ n := by omega
      have hmem_inf : x * z ∈ (IsLocalRing.maximalIdeal A') ^ n • (⊤ : Submodule A' A') ⊓
          Ideal.span ({z} : Set A') := by
        refine ⟨?_, Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton z))⟩
        simpa [smul_eq_mul, Ideal.mul_top] using hxz
      rw [hk₀ n hn0] at hmem_inf
      have hle_smul : (IsLocalRing.maximalIdeal A') ^ (n - k₀) •
          ((IsLocalRing.maximalIdeal A') ^ k₀ • (⊤ : Submodule A' A') ⊓
            Ideal.span ({z} : Set A')) ≤
          (IsLocalRing.maximalIdeal A') ^ (n - k) • Ideal.span ({z} : Set A') := by
        refine Submodule.smul_mono ?_ inf_le_right
        exact Ideal.pow_le_pow_right (by omega)
      rcases mem_smul_span_singleton (hle_smul hmem_inf) with ⟨w, hw, hxw⟩
      have hxeq : x = w := mul_right_cancel₀ hz_ne hxw
      exact hxeq ▸ hw
    -- Step F: exact sequence step inequality `L (n - k) + B_len n ≤ L n` for `n ≥ k`.
    let LA : ℕ → ℕ := fun n => (Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ n)).toNat
    let LB : ℕ → ℕ := fun n => (Module.length B (B ⧸ (IsLocalRing.maximalIdeal B) ^ n)).toNat
    have hstep : ∀ n ≥ k, LA (n - k) + LB n ≤ LA n := by
      intro n hn
      set I_n : Ideal A' := (IsLocalRing.maximalIdeal A') ^ n
      set J_n : Ideal A' := Ideal.span ({z} : Set A') ⊔ I_n
      let mulz : A' →ₗ[A'] (A' ⧸ I_n) :=
        { toFun := fun x => Submodule.Quotient.mk (x * z)
          map_add' := fun x y => by rw [add_mul, Submodule.Quotient.mk_add]
          map_smul' := fun r x => by
            simp only [RingHom.id_apply, smul_eq_mul]
            rw [mul_assoc, ← smul_eq_mul, Submodule.Quotient.mk_smul] }
      let g : (A' ⧸ I_n) →ₗ[A'] (A' ⧸ J_n) := Submodule.factor le_sup_right
      have hg_surj : Function.Surjective g := Submodule.factor_surjective le_sup_right
      have hrange_eq_ker : LinearMap.range mulz = LinearMap.ker g := by
        ext u
        rcases Submodule.Quotient.mk_surjective I_n u with ⟨a', rfl⟩
        rw [LinearMap.mem_range, LinearMap.mem_ker]
        change (∃ x : A', Submodule.Quotient.mk (p := I_n) (x * z) =
            Submodule.Quotient.mk (p := I_n) a') ↔
          Submodule.Quotient.mk (p := J_n) a' = 0
        rw [Submodule.Quotient.mk_eq_zero]
        constructor
        · rintro ⟨x, hx⟩
          have hdiff : x * z - a' ∈ I_n := (Submodule.Quotient.eq I_n).mp hx
          have hxz : x * z ∈ J_n :=
            Ideal.mem_sup_left (Ideal.mul_mem_left _ x (Ideal.subset_span (Set.mem_singleton z)))
          have hsub : x * z - (x * z - a') ∈ J_n :=
            Submodule.sub_mem _ hxz (Ideal.mem_sup_right hdiff)
          simpa using hsub
        · intro ha'
          rcases Submodule.mem_sup.mp ha' with ⟨b, hb, c, hc, rfl⟩
          rcases Ideal.mem_span_singleton.mp hb with ⟨x, rfl⟩
          refine ⟨x, ?_⟩
          rw [Submodule.Quotient.eq]
          have : x * z - (z * x + c) = -c := by ring
          rw [this]
          exact I_n.neg_mem hc
      have hexact : Function.Exact (LinearMap.range mulz).subtype g := by
        intro u
        have hmem : u ∈ Set.range ⇑(LinearMap.range mulz).subtype ↔ u ∈ LinearMap.range mulz := by
          constructor
          · rintro ⟨⟨v, hv⟩, rfl⟩; exact hv
          · intro hu; exact ⟨⟨u, hu⟩, rfl⟩
        rw [hmem, hrange_eq_ker, LinearMap.mem_ker]
      have hadd := Module.length_eq_add_of_exact (LinearMap.range mulz).subtype g
        Subtype.val_injective hg_surj hexact
      have hker_le : LinearMap.ker mulz ≤ (IsLocalRing.maximalIdeal A') ^ (n - k) := by
        intro x hx
        rw [LinearMap.mem_ker] at hx
        have hxz : x * z ∈ I_n := (Submodule.Quotient.mk_eq_zero I_n).mp hx
        exact hAR n hn x hxz
      have hrange_ge : Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ (n - k)) ≤
          Module.length A' (LinearMap.range mulz) := by
        rw [← LinearEquiv.length_eq mulz.quotKerEquivRange]
        exact Module.length_le_of_surjective (Submodule.factor hker_le)
          (Submodule.factor_surjective hker_le)
      have hle_enat : Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ (n - k)) +
          Module.length B (B ⧸ (IsLocalRing.maximalIdeal B) ^ n) ≤
          Module.length A' (A' ⧸ I_n) := by
        rw [hB_len_eq n, hadd]
        gcongr
      have hfin_n : Module.length A' (A' ⧸ I_n) ≠ ⊤ := length_quot_maximal_pow_ne_top n
      have hfin_nk : Module.length A' (A' ⧸ (IsLocalRing.maximalIdeal A') ^ (n - k)) ≠ ⊤ :=
        length_quot_maximal_pow_ne_top (n - k)
      have hfin_B : Module.length B (B ⧸ (IsLocalRing.maximalIdeal B) ^ n) ≠ ⊤ :=
        length_quot_maximal_pow_ne_top n
      have htoNat := ENat.toNat_le_toNat hle_enat hfin_n
      rwa [ENat.toNat_add hfin_nk hfin_B] at htoNat
    -- Telescope in steps of `k`.
    have htelescope : ∀ (h n : ℕ), h * k ≤ n →
        ∑ j ∈ Finset.range h, LB (n - j * k) ≤ LA n := by
      intro h
      induction h with
      | zero =>
        intro n _
        simp
      | succ h ih_h =>
        intro n hn
        rw [Finset.sum_range_succ']
        simp only [Nat.zero_mul, Nat.sub_zero]
        have hnk : k ≤ n := by nlinarith
        have hrem : h * k ≤ n - k := by
          have hexp : (h + 1) * k = h * k + k := by ring
          omega
        have hih := ih_h (n - k) hrem
        have hsum_eq : ∑ j ∈ Finset.range h, LB (n - (j + 1) * k) =
            ∑ j ∈ Finset.range h, LB (n - k - j * k) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Nat.sub_sub, show (j + 1) * k = k + j * k by ring]
        rw [hsum_eq]
        have hs := hstep n hnk
        omega
    -- Combine telescoping with IH lower bound.
    set M : ℕ := max N_B k
    refine ⟨4 * k * 3 ^ m * C_B, by positivity, 4 * (M + k) + 2, fun n hn => ?_⟩
    set h : ℕ := n / (2 * k)
    have h2k_pos : 0 < 2 * k := by omega
    have hhk_le : h * k ≤ n / 2 := by
      have hmul : 2 * k * h ≤ n := Nat.mul_div_le n (2 * k)
      have hexp : 2 * k * h = 2 * (h * k) := by ring
      omega
    have hhk_le_n : h * k ≤ n := le_trans hhk_le (Nat.div_le_self n 2)
    have hterm : ∀ j ∈ Finset.range h, (n / 2) ^ m ≤ C_B * LB (n - j * k) := by
      intro j hj
      rw [Finset.mem_range] at hj
      have hge_half : n / 2 ≤ n - j * k := by
        have : j * k ≤ h * k := Nat.mul_le_mul_right k (le_of_lt hj)
        omega
      have hge_NB : N_B ≤ n - j * k := by
        have : M ≤ n / 2 := by omega
        have : N_B ≤ M := le_max_left _ _
        omega
      exact le_trans (Nat.pow_le_pow_left hge_half m) (hB_bound (n - j * k) hge_NB)
    have hsum_lb : h * (n / 2) ^ m ≤ C_B * LA n := by
      calc
        h * (n / 2) ^ m = ∑ _j ∈ Finset.range h, (n / 2) ^ m := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul]
        _ ≤ ∑ j ∈ Finset.range h, C_B * LB (n - j * k) := Finset.sum_le_sum hterm
        _ = C_B * ∑ j ∈ Finset.range h, LB (n - j * k) := (Finset.mul_sum _ _ _).symm
        _ ≤ C_B * LA n := Nat.mul_le_mul_left C_B (htelescope h n hhk_le_n)
    have hn_le_4kh : n ≤ 4 * k * h := by
      have hdiv_lt : n < 2 * k * (h + 1) := Nat.lt_mul_div_succ n h2k_pos
      have hh_ge : 2 ≤ h := by
        rw [Nat.le_div_iff_mul_le h2k_pos]
        omega
      nlinarith
    have hn_le_3half : n ≤ 3 * (n / 2) := by omega
    have hLA_le : LA n ≤ (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n)).toNat :=
      hlen_le_A n
    calc
      n ^ (m + 1) = n * n ^ m := pow_succ' n m
      _ ≤ (4 * k * h) * (3 * (n / 2)) ^ m :=
          Nat.mul_le_mul hn_le_4kh (Nat.pow_le_pow_left hn_le_3half m)
      _ = 4 * k * 3 ^ m * (h * (n / 2) ^ m) := by rw [mul_pow]; ring
      _ ≤ 4 * k * 3 ^ m * (C_B * LA n) := Nat.mul_le_mul_left _ hsum_lb
      _ = (4 * k * 3 ^ m * C_B) * LA n := by ring
      _ ≤ (4 * k * 3 ^ m * C_B) *
            (Module.length A (A ⧸ (IsLocalRing.maximalIdeal A) ^ n)).toNat :=
          Nat.mul_le_mul_left _ hLA_le

end LengthBounds

end MO38179

namespace MO38179

open OMA.S_mo_38179
open scoped TensorProduct

section GenericRank

universe u

lemma map_mem_smul_top {R X Y : Type*} [CommRing R]
    [AddCommGroup X] [AddCommGroup Y] [Module R X] [Module R Y]
    (J : Ideal R) (h : X →ₗ[R] Y) {x : X} (hx : x ∈ J • (⊤ : Submodule R X)) :
    h x ∈ J • (⊤ : Submodule R Y) := by
  refine Submodule.smul_induction_on hx ?_ ?_
  · intro r hr x' _
    rw [map_smul]
    exact Submodule.smul_mem_smul hr Submodule.mem_top
  · intro x₁ x₂ h₁ h₂
    rw [map_add]
    exact Submodule.add_mem _ h₁ h₂

/-- Modding out a right-exact sequence `M → N → P → 0` by `J • ⊤` yields subadditivity of length. -/
lemma length_quot_smul_le_add {R M N P : Type*} [CommRing R]
    [AddCommGroup M] [AddCommGroup N] [AddCommGroup P]
    [Module R M] [Module R N] [Module R P]
    (J : Ideal R) (f : M →ₗ[R] N) (g : N →ₗ[R] P)
    (hg : Function.Surjective g) (hex : Function.Exact f g) :
    Module.length R (N ⧸ (J • (⊤ : Submodule R N))) ≤
      Module.length R (M ⧸ (J • (⊤ : Submodule R M))) +
        Module.length R (P ⧸ (J • (⊤ : Submodule R P))) := by
  have hker_g : J • (⊤ : Submodule R N) ≤
      LinearMap.ker ((Submodule.mkQ (J • (⊤ : Submodule R P))).comp g) := by
    intro n hn
    rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero]
    exact map_mem_smul_top J g hn
  let g' : (N ⧸ (J • (⊤ : Submodule R N))) →ₗ[R] (P ⧸ (J • (⊤ : Submodule R P))) :=
    Submodule.liftQ (J • (⊤ : Submodule R N))
      ((Submodule.mkQ (J • (⊤ : Submodule R P))).comp g) hker_g
  have hg'_surj : Function.Surjective g' := by
    intro z
    rcases Submodule.Quotient.mk_surjective _ z with ⟨p, rfl⟩
    rcases hg p with ⟨n, rfl⟩
    exact ⟨Submodule.Quotient.mk n, rfl⟩
  have hex_g' : Function.Exact (LinearMap.ker g').subtype g' := by
    intro z
    simp [LinearMap.mem_ker]
  have hadd := Module.length_eq_add_of_exact (LinearMap.ker g').subtype g'
    Subtype.val_injective hg'_surj hex_g'
  let f0 : M →ₗ[R] LinearMap.ker g' :=
    { toFun := fun m => ⟨Submodule.Quotient.mk (f m), by
        rw [LinearMap.mem_ker]
        change Submodule.Quotient.mk (p := J • (⊤ : Submodule R P)) (g (f m)) = 0
        have hgf : g (f m) = 0 := hex.apply_apply_eq_zero m
        rw [hgf, Submodule.Quotient.mk_zero]⟩
      map_add' := fun m₁ m₂ => by
        ext
        change Submodule.Quotient.mk (f (m₁ + m₂)) =
          Submodule.Quotient.mk (f m₁) + Submodule.Quotient.mk (f m₂)
        rw [map_add, Submodule.Quotient.mk_add]
      map_smul' := fun r m => by
        ext
        change Submodule.Quotient.mk (f (r • m)) = r • Submodule.Quotient.mk (f m)
        rw [map_smul, Submodule.Quotient.mk_smul] }
  have hker_f0 : J • (⊤ : Submodule R M) ≤ LinearMap.ker f0 := by
    intro m hm
    rw [LinearMap.mem_ker]
    ext
    change Submodule.Quotient.mk (p := J • (⊤ : Submodule R N)) (f m) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    exact map_mem_smul_top J f hm
  let f' : (M ⧸ (J • (⊤ : Submodule R M))) →ₗ[R] LinearMap.ker g' :=
    Submodule.liftQ (J • (⊤ : Submodule R M)) f0 hker_f0
  have hlift_smul : ∀ p ∈ J • (⊤ : Submodule R P),
      ∃ n₁ ∈ J • (⊤ : Submodule R N), g n₁ = p := by
    intro p hp
    refine Submodule.smul_induction_on hp ?_ ?_
    · intro r hr p' _
      rcases hg p' with ⟨n₀, rfl⟩
      exact ⟨r • n₀, Submodule.smul_mem_smul hr Submodule.mem_top, map_smul g r n₀⟩
    · rintro _ _ ⟨n₁, hn₁, rfl⟩ ⟨n₂, hn₂, rfl⟩
      exact ⟨n₁ + n₂, Submodule.add_mem _ hn₁ hn₂, map_add g n₁ n₂⟩
  have hf'_surj : Function.Surjective f' := by
    rintro ⟨z, hz⟩
    rcases Submodule.Quotient.mk_surjective _ z with ⟨n, rfl⟩
    rw [LinearMap.mem_ker] at hz
    have hgn : g n ∈ J • (⊤ : Submodule R P) :=
      (Submodule.Quotient.mk_eq_zero _).mp hz
    rcases hlift_smul (g n) hgn with ⟨n₁, hn₁, hgn₁⟩
    have hdiff0 : g (n - n₁) = 0 := by rw [map_sub, hgn₁, sub_self]
    rcases (hex (n - n₁)).mp hdiff0 with ⟨m, hm⟩
    refine ⟨Submodule.Quotient.mk m, ?_⟩
    ext
    change Submodule.Quotient.mk (p := J • (⊤ : Submodule R N)) (f m) =
      Submodule.Quotient.mk (p := J • (⊤ : Submodule R N)) n
    rw [hm, Submodule.Quotient.eq]
    have hsub : (n - n₁) - n = -n₁ := by abel
    rw [hsub]
    exact Submodule.neg_mem _ hn₁
  rw [hadd]
  have hf_le := Module.length_le_of_surjective f' hf'_surj
  gcongr

/-- `length R ((Fin r → R) ⧸ (J • ⊤)) = r * length R (R ⧸ J)`. -/
lemma length_pi_quot_smul_eq {R : Type*} [CommRing R] (J : Ideal R) (r : ℕ) :
    Module.length R ((Fin r → R) ⧸ (J • (⊤ : Submodule R (Fin r → R)))) =
      (r : ℕ∞) * Module.length R (R ⧸ J) := by
  let proj : (Fin r → R) →ₗ[R] (Fin r → (R ⧸ J)) :=
    { toFun := fun v i => Submodule.Quotient.mk (v i)
      map_add' := fun v w => by ext i; exact Submodule.Quotient.mk_add J
      map_smul' := fun c v => by ext i; exact Submodule.Quotient.mk_smul J c (v i) }
  have hker_proj : J • (⊤ : Submodule R (Fin r → R)) ≤ LinearMap.ker proj := by
    intro v hv
    rw [LinearMap.mem_ker]
    refine Submodule.smul_induction_on hv ?_ ?_
    · intro c hc w _
      ext i
      change Submodule.Quotient.mk (p := J) (c * w i) = 0
      rw [Submodule.Quotient.mk_eq_zero]
      exact Ideal.mul_mem_right (w i) J hc
    · intro v₁ v₂ h₁ h₂
      rw [map_add, h₁, h₂, add_zero]
  let f : ((Fin r → R) ⧸ (J • (⊤ : Submodule R (Fin r → R)))) →ₗ[R] (Fin r → (R ⧸ J)) :=
    Submodule.liftQ (J • (⊤ : Submodule R (Fin r → R))) proj hker_proj
  have hf_bij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro z hz
      rcases Submodule.Quotient.mk_surjective _ z with ⟨v, rfl⟩
      rw [LinearMap.mem_ker] at hz
      have hvi : ∀ i : Fin r, v i ∈ J := fun i => by
        have hi : proj v i = 0 := congrFun hz i
        exact (Submodule.Quotient.mk_eq_zero J).mp hi
      have hv_eq : v = ∑ i : Fin r, (v i) • Pi.single i (1 : R) := by
        ext j
        simp [Finset.sum_apply, Pi.single_apply]
      have hv_mem : v ∈ J • (⊤ : Submodule R (Fin r → R)) := by
        rw [hv_eq]
        refine Submodule.sum_mem _ fun i _ => ?_
        exact Submodule.smul_mem_smul (hvi i) Submodule.mem_top
      rw [Submodule.mem_bot, Submodule.Quotient.mk_eq_zero]
      exact hv_mem
    · intro w
      choose v hv using fun i => Submodule.Quotient.mk_surjective J (w i)
      refine ⟨Submodule.Quotient.mk v, ?_⟩
      ext i
      exact hv i
  let e : ((Fin r → R) ⧸ (J • (⊤ : Submodule R (Fin r → R)))) ≃ₗ[R] (Fin r → (R ⧸ J)) :=
    LinearEquiv.ofBijective f hf_bij
  rw [LinearEquiv.length_eq e, Module.length_pi]
  simp

/-- Two-sided sandwich `R^r ↪ S ↪ R^r` whose cokernels are killed by some nonzero `a ∈ R`. -/
lemma exists_two_sided_sandwich {R S K : Type u} [CommRing R] [IsDomain R]
    [CommRing S] [IsDomain S] [Algebra R S] [Module.Finite R S]
    [Field K] [Algebra R K] [IsFractionRing R K]
    (hinjRS : Function.Injective (algebraMap R S)) :
    let r := Module.finrank K (K ⊗[R] S)
    ∃ (a : R) (_ : a ≠ 0) (ι : (Fin r → R) →ₗ[R] S) (κ : S →ₗ[R] (Fin r → R)),
      Function.Injective ι ∧
      Function.Injective κ ∧
      (∀ y : S, a • y ∈ LinearMap.range ι) ∧
      (∀ v : Fin r → R, a • v ∈ LinearMap.range κ) := by
  intro r
  have htf : ∀ (c : R) (s : S), c ≠ 0 → c • s = 0 → s = 0 := by
    intro c s hc hcs
    rw [Algebra.smul_def] at hcs
    have hcS : algebraMap R S c ≠ 0 := fun h => hc (hinjRS (by simpa using h))
    exact (mul_eq_zero.mp hcs).resolve_left hcS
  -- Canonical map `j : S →ₗ[R] K ⊗[R] S`, `s ↦ 1 ⊗ₜ s`, is injective (via `FractionRing S`).
  let j : S →ₗ[R] (K ⊗[R] S) :=
    { toFun := fun s => (1 : K) ⊗ₜ[R] s
      map_add' := fun s₁ s₂ => TensorProduct.tmul_add (1 : K) s₁ s₂
      map_smul' := fun c s => by
        simp only [RingHom.id_apply, TensorProduct.tmul_smul] }
  have hj_inj : Function.Injective j := by
    let L := FractionRing S
    let fRL : R →+* L := (algebraMap S L).comp (algebraMap R S)
    have hfRL_inj : Function.Injective fRL := (IsFractionRing.injective S L).comp hinjRS
    have hunit : ∀ x : nonZeroDivisors R, IsUnit (fRL x) := by
      intro x
      refine isUnit_iff_ne_zero.mpr ?_
      intro h0
      have hx0 : (x : R) = 0 := hfRL_inj (by simpa using h0)
      exact nonZeroDivisors.ne_zero x.2 hx0
    let φ : K →+* L := IsLocalization.lift (M := nonZeroDivisors R) (g := fRL) hunit
    let bil : K →ₗ[R] S →ₗ[R] L :=
      { toFun := fun x =>
          { toFun := fun s => φ x * algebraMap S L s
            map_add' := fun s₁ s₂ => by rw [map_add, mul_add]
            map_smul' := fun c s => by
              simp only [RingHom.id_apply]
              rw [Algebra.smul_def, map_mul]
              change φ x * (fRL c * algebraMap S L s) = c • (φ x * algebraMap S L s)
              rw [← IsScalarTower.algebraMap_smul S c, Algebra.smul_def]
              change φ x * (fRL c * algebraMap S L s) = fRL c * (φ x * algebraMap S L s)
              ring }
        map_add' := fun x₁ x₂ => by
          ext s
          simp [map_add, add_mul]
        map_smul' := fun c x => by
          ext s
          simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply]
          rw [Algebra.smul_def, map_mul]
          have hφc : φ (algebraMap R K c) = fRL c := IsLocalization.lift_eq hunit c
          rw [hφc]
          conv_rhs => rw [← IsScalarTower.algebraMap_smul S c, Algebra.smul_def]
          change fRL c * φ x * algebraMap S L s = fRL c * (φ x * algebraMap S L s)
          ring }
    let ψ : (K ⊗[R] S) →ₗ[R] L := TensorProduct.lift bil
    intro s₁ s₂ h12
    have hL : ψ (j s₁) = ψ (j s₂) := congrArg ψ h12
    change φ 1 * algebraMap S L s₁ = φ 1 * algebraMap S L s₂ at hL
    rw [map_one, one_mul, one_mul] at hL
    exact IsFractionRing.injective S L hL
  -- Clear denominators of any element of `K ⊗[R] S`.
  have hclear : ∀ z : K ⊗[R] S, ∃ d : R, d ≠ 0 ∧ ∃ s : S,
      (algebraMap R K d) • z = j s := by
    intro z
    induction z using TensorProduct.induction_on with
    | zero =>
      exact ⟨1, one_ne_zero, 0, by simp [j]⟩
    | tmul x s =>
      rcases IsLocalization.mk'_surjective (nonZeroDivisors R) x with ⟨⟨num, den⟩, rfl⟩
      refine ⟨den.1, nonZeroDivisors.ne_zero den.2, num • s, ?_⟩
      change (algebraMap R K den.1) • (IsLocalization.mk' K num den ⊗ₜ[R] s) =
        (1 : K) ⊗ₜ[R] (num • s)
      rw [TensorProduct.smul_tmul', smul_eq_mul, IsLocalization.mk'_spec' K num den]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def, mul_one]
    | add z₁ z₂ h₁ h₂ =>
      rcases h₁ with ⟨d₁, hd₁, s₁, hs₁⟩
      rcases h₂ with ⟨d₂, hd₂, s₂, hs₂⟩
      refine ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, d₂ • s₁ + d₁ • s₂, ?_⟩
      rw [map_mul, smul_add, map_add]
      have h1' : (algebraMap R K d₁ * algebraMap R K d₂) • z₁ = j (d₂ • s₁) := by
        rw [mul_comm, mul_smul, hs₁, map_smul]
        change (algebraMap R K d₂) • ((1 : K) ⊗ₜ[R] s₁) = d₂ • ((1 : K) ⊗ₜ[R] s₁)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          Algebra.smul_def, mul_one]
      have h2' : (algebraMap R K d₁ * algebraMap R K d₂) • z₂ = j (d₁ • s₂) := by
        rw [mul_smul, hs₂, map_smul]
        change (algebraMap R K d₁) • ((1 : K) ⊗ₜ[R] s₂) = d₁ • ((1 : K) ⊗ₜ[R] s₂)
        rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
          Algebra.smul_def, mul_one]
      rw [h1', h2']
  -- Choose a `K`-basis `b : Fin r → K ⊗[R] S` and clear denominators.
  let b := Module.finBasis K (K ⊗[R] S)
  choose d hd t ht using fun i : Fin r => hclear (b i)
  let ι : (Fin r → R) →ₗ[R] S :=
    { toFun := fun v => ∑ i : Fin r, v i • t i
      map_add' := fun v w => by simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c v => by
        simp [Finset.smul_sum, mul_smul] }
  have hι_inj : Function.Injective ι := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    have hj0 : j (ι v) = 0 := by rw [hv, map_zero]
    have hsum0 : ∑ i : Fin r, (algebraMap R K (v i * d i)) • b i = 0 := by
      rw [← hj0]
      change ∑ i : Fin r, (algebraMap R K (v i * d i)) • b i = j (∑ i : Fin r, v i • t i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, mul_smul, ht i, map_smul]
      change (algebraMap R K (v i)) • ((1 : K) ⊗ₜ[R] t i) = v i • ((1 : K) ⊗ₜ[R] t i)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.smul_def, mul_one]
    have hlin := Fintype.linearIndependent_iff.mp b.linearIndependent
      (fun i => algebraMap R K (v i * d i)) hsum0
    ext i
    have hi0 : v i * d i = 0 := IsFractionRing.injective R K (by simpa using hlin i)
    exact (mul_eq_zero.mp hi0).resolve_right (hd i)
  -- Every element `y : S` has a nonzero `R`-multiple in `range ι`.
  have hkill_elem : ∀ y : S, ∃ c : R, c ≠ 0 ∧ c • y ∈ LinearMap.range ι := by
    intro y
    have hcoeff : ∀ i : Fin r, ∃ (p_i q_i : R), q_i ≠ 0 ∧
        algebraMap R K q_i * ((b.repr (j y) i) * (algebraMap R K (d i))⁻¹) =
          algebraMap R K p_i := by
      intro i
      set x_i : K := b.repr (j y) i * (algebraMap R K (d i))⁻¹
      rcases IsLocalization.mk'_surjective (nonZeroDivisors R) x_i with ⟨⟨p_i, q_i⟩, hxi⟩
      dsimp only at hxi
      refine ⟨p_i, q_i.1, nonZeroDivisors.ne_zero q_i.2, ?_⟩
      rw [← hxi, IsLocalization.mk'_spec' K p_i q_i]
    choose p_c q_c hq_ne hpq using hcoeff
    let Q : R := ∏ i : Fin r, q_c i
    have hQ_ne : Q ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq_ne i
    have hdiv_Q : ∀ i : Fin r, ∃ w_i : R,
        algebraMap R K Q * (b.repr (j y) i * (algebraMap R K (d i))⁻¹) =
          algebraMap R K w_i := by
      intro i
      classical
      let rest : R := ∏ k ∈ Finset.univ.erase i, q_c k
      refine ⟨rest * p_c i, ?_⟩
      have hQeq : Q = rest * q_c i := by
        simpa [Q, rest] using (Finset.prod_erase_mul Finset.univ q_c (Finset.mem_univ i)).symm
      rw [hQeq, map_mul, mul_assoc, hpq i, map_mul]
    choose w hw using hdiv_Q
    refine ⟨Q, hQ_ne, w, ?_⟩
    apply hj_inj
    have hj_lhs : j (ι w) = ∑ i : Fin r, (algebraMap R K (w i)) • j (t i) := by
      change j (∑ i : Fin r, w i • t i) = ∑ i : Fin r, (algebraMap R K (w i)) • j (t i)
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul]
      change w i • ((1 : K) ⊗ₜ[R] t i) = (algebraMap R K (w i)) • ((1 : K) ⊗ₜ[R] t i)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.smul_def, mul_one]
    have hj_rhs : j (Q • y) = (algebraMap R K Q) • j y := by
      rw [map_smul]
      change Q • ((1 : K) ⊗ₜ[R] y) = (algebraMap R K Q) • ((1 : K) ⊗ₜ[R] y)
      rw [TensorProduct.smul_tmul', TensorProduct.smul_tmul', smul_eq_mul, mul_one,
        Algebra.smul_def, mul_one]
    rw [hj_lhs, hj_rhs]
    have hrepr : j y = ∑ i : Fin r, (b.repr (j y) i) • b i := (b.sum_repr (j y)).symm
    conv_rhs => rw [hrepr]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← hw i, ← ht i, smul_smul, smul_smul]
    congr 1
    have hdK : algebraMap R K (d i) ≠ 0 := fun h => hd i (IsFractionRing.injective R K (by simpa using h))
    rw [mul_assoc, mul_assoc, inv_mul_cancel₀ hdK, mul_one]
  -- Pick a single `a ≠ 0` killing all generators of `S`.
  classical
  rcases Module.Finite.fg_top (R := R) (M := S) with ⟨G, hG⟩
  choose ag hag_ne hag_mem using fun g : G => hkill_elem g.1
  let a : R := ∏ g ∈ G.attach, ag g
  have ha_ne : a ≠ 0 := Finset.prod_ne_zero_iff.mpr fun g _ => hag_ne g
  have ha_kill : ∀ y : S, a • y ∈ LinearMap.range ι := by
    intro y
    have hy : y ∈ Submodule.span R (G : Set S) := by rw [hG]; trivial
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hy
    · intro x hx
      let g : G := ⟨x, hx⟩
      let rest : R := ∏ h ∈ G.attach.erase g, ag h
      have haeq : a = rest * ag g := by
        simpa [a, rest] using (Finset.prod_erase_mul G.attach ag (Finset.mem_attach G g)).symm
      rw [haeq, mul_smul]
      exact (LinearMap.range ι).smul_mem rest (hag_mem g)
    · rw [smul_zero]; exact Submodule.zero_mem _
    · intro x₁ x₂ _ _ h₁ h₂
      rw [smul_add]; exact Submodule.add_mem _ h₁ h₂
    · intro c x _ hx
      rw [smul_comm]; exact (LinearMap.range ι).smul_mem c hx
  -- Construct `κ : S →ₗ[R] (Fin r → R)` satisfying `ι (κ y) = a • y`.
  choose κFun hκSpec using ha_kill
  let κ : S →ₗ[R] (Fin r → R) :=
    { toFun := κFun
      map_add' := fun y₁ y₂ => by
        apply hι_inj
        rw [map_add, hκSpec, hκSpec, hκSpec, smul_add]
      map_smul' := fun c y => by
        apply hι_inj
        simp only [RingHom.id_apply]
        rw [map_smul, hκSpec, hκSpec, smul_comm] }
  have hκ_inj : Function.Injective κ := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h0 : a • y = 0 := by rw [← hκSpec y, show κFun y = 0 from hy, map_zero]
    exact htf a y ha_ne h0
  have ha_kill_v : ∀ v : Fin r → R, a • v ∈ LinearMap.range κ := by
    intro v
    refine ⟨ι v, ?_⟩
    apply hι_inj
    change ι (κFun (ι v)) = ι (a • v)
    rw [hκSpec, map_smul]
  exact ⟨a, ha_ne, ι, κ, hι_inj, hκ_inj, fun y => ⟨κFun y, hκSpec y⟩, ha_kill_v⟩

/-- Freshman's Dream for `powSpan`: `u ∈ Ideal.span s → u ^ (p ^ e) ∈ powSpan s (p ^ e)`. -/
lemma pow_char_pow_mem_powSpan {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (s : Finset R) (e : ℕ) {u : R} (hu : u ∈ Ideal.span (s : Set R)) :
    u ^ (p ^ e) ∈ powSpan s (p ^ e) := by
  have hpe_ne : p ^ e ≠ 0 := pow_ne_zero e (Fact.out : p.Prime).ne_zero
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
  · intro x hx
    exact le_iSup₂ (f := fun y (_ : y ∈ s) => Ideal.span ({y ^ (p ^ e)} : Set R))
      x hx (Ideal.subset_span (Set.mem_singleton _))
  · rw [zero_pow hpe_ne]
    exact Submodule.zero_mem _
  · intro x y _ _ hx hy
    have hadd_pow : ∀ k : ℕ, (x + y) ^ (p ^ k) = x ^ (p ^ k) + y ^ (p ^ k) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [pow_succ, pow_mul, ih, add_pow_char, ← pow_mul, ← pow_mul]
    rw [hadd_pow e]
    exact Submodule.add_mem _ hx hy
  · intro c x _ hx
    rw [smul_eq_mul, mul_pow]
    exact Ideal.mul_mem_left _ (c ^ (p ^ e)) hx

/-- Lower-degree `O((p^e)^(d-1))` bound for any f.g. `R`-module annihilated by a nonzero `a ∈ R`. -/
lemma exists_killed_module_bound {R M : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
    [IsNoetherianRing R] [AddCommGroup M] [Module R M] [Module.Finite R M]
    (p d : ℕ) [Fact p.Prime] [CharP R p]
    (hdim : ringKrullDim R = (d : WithBot ℕ∞)) (hd : 1 ≤ d)
    (s : Finset R) (hs_rad : (Ideal.span (s : Set R)).radical = IsLocalRing.maximalIdeal R)
    (a : R) (ha : a ≠ 0) (hann : ∀ m : M, a • m = 0) :
    ∃ C : ℕ, ∀ e : ℕ,
      Module.length R (M ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R M))) ≤
        ((C * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
  by_cases hau : IsUnit a
  · rcases hau with ⟨u, rfl⟩
    have hsubM : Subsingleton M := by
      refine ⟨fun m₁ m₂ => ?_⟩
      have hm0 : ∀ m : M, m = 0 := fun m => by
        have h1 : (u⁻¹ : Rˣ) • ((u : R) • m) = 0 := by rw [hann m, smul_zero]
        simpa [Units.smul_def, smul_smul] using h1
      rw [hm0 m₁, hm0 m₂]
    refine ⟨0, fun e => ?_⟩
    have : Subsingleton (M ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R M))) := by
      refine ⟨fun x y => ?_⟩
      rcases Submodule.Quotient.mk_surjective _ x with ⟨m₁, rfl⟩
      rcases Submodule.Quotient.mk_surjective _ y with ⟨m₂, rfl⟩
      rw [Subsingleton.elim m₁ m₂]
    rw [Module.length_eq_zero]
    exact bot_le
  · have hspan_ne : Ideal.span ({a} : Set R) ≠ ⊤ := by
      intro htop
      have ha_m : a ∈ IsLocalRing.maximalIdeal R := (IsLocalRing.mem_maximalIdeal a).mpr hau
      have hle_a : Ideal.span ({a} : Set R) ≤ IsLocalRing.maximalIdeal R :=
        Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ha_m)
      have hle : (⊤ : Ideal R) ≤ IsLocalRing.maximalIdeal R := htop ▸ hle_a
      exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)
    let A := R ⧸ Ideal.span ({a} : Set R)
    have : IsLocalRing A := isLocalRing_quotient hspan_ne
    have ha_nzd : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_of_ne_zero ha
    have hdimA_le : ringKrullDim A + 1 ≤ (d : WithBot ℕ∞) := by
      rw [← hdim]
      exact ringKrullDim_quotient_succ_le_of_nonZeroDivisor ha_nzd
    have hdimA_nonneg : (0 : WithBot ℕ∞) ≤ ringKrullDim A := by
      rw [ringKrullDim]
      let P : PrimeSpectrum A := ⟨IsLocalRing.maximalIdeal A,
        (IsLocalRing.maximalIdeal.isMaximal A).isPrime⟩
      let ch0 : LTSeries (PrimeSpectrum A) := ⟨0, fun _ => P, fun i => Fin.elim0 i⟩
      exact le_iSup_of_le ch0 (by simp [ch0])
    have hex_d' : ∃ d' : ℕ, ringKrullDim A = (d' : WithBot ℕ∞) ∧ d' ≤ d - 1 := by
      cases hA : ringKrullDim A with
      | bot =>
        rw [hA] at hdimA_nonneg
        exact absurd hdimA_nonneg (by decide)
      | coe v =>
        cases v with
        | top =>
          rw [hA] at hdimA_le
          have htop : ((⊤ : ℕ∞) : WithBot ℕ∞) + 1 = ((⊤ : ℕ∞) : WithBot ℕ∞) := by rfl
          rw [htop] at hdimA_le
          exact absurd hdimA_le (by
            intro h
            have h' : (⊤ : ℕ∞) ≤ (d : ℕ∞) := WithBot.coe_le_coe.mp h
            exact ENat.natCast_ne_top d (top_unique h'))
        | coe d' =>
          refine ⟨d', rfl, ?_⟩
          rw [hA] at hdimA_le
          have h1 : ((d' + 1 : ℕ) : WithBot ℕ∞) ≤ (d : WithBot ℕ∞) := by
            simpa using hdimA_le
          have h2 : d' + 1 ≤ d := Nat.cast_le.mp (WithBot.coe_le_coe.mp h1)
          omega
    rcases hex_d' with ⟨d', hdimA, hd'_le⟩
    rcases exists_sop A hdimA with ⟨t, ht_card, ht_mem, _, ht_fin⟩
    let q : R →+* A := Ideal.Quotient.mk (Ideal.span ({a} : Set R))
    have hmap_m : Ideal.map q (IsLocalRing.maximalIdeal R) = IsLocalRing.maximalIdeal A :=
      map_maximalIdeal_quotient hspan_ne
    -- For each `y ∈ t`, find `k_y` with `y ^ k_y ∈ Ideal.map q (Ideal.span s)`.
    have hpow_y : ∀ y ∈ t, ∃ k : ℕ, ∃ r : R, q r = y ∧ r ^ k ∈ Ideal.span (s : Set R) := by
      intro y hy
      have hym : y ∈ IsLocalRing.maximalIdeal A := ht_mem y hy
      rcases Ideal.Quotient.mk_surjective y with ⟨r, rfl⟩
      have hrm : r ∈ IsLocalRing.maximalIdeal R := by
        by_contra hrn
        have hru : IsUnit r := by
          by_contra hnu
          exact hrn ((IsLocalRing.mem_maximalIdeal r).mpr hnu)
        exact ((IsLocalRing.mem_maximalIdeal _).mp hym) (hru.map q)
      rw [← hs_rad] at hrm
      rcases hrm with ⟨k, hk⟩
      exact ⟨k, r, rfl, hk⟩
    classical
    choose ky ry hry_eq hry_mem using fun y : t => hpow_y y.1 y.2
    let M₁ : ℕ := t.attach.sup ky + 1
    have hM₁_pow : ∀ y : t, (ry y) ^ M₁ ∈ Ideal.span (s : Set R) := by
      intro y
      have hle : ky y ≤ M₁ := Nat.le_succ_of_le (Finset.le_sup (Finset.mem_attach t y))
      rw [← Nat.add_sub_of_le hle, pow_add]
      exact Ideal.mul_mem_right _ _ (hry_mem y)
    have hpowSpan_le : ∀ e : ℕ, powSpan t (M₁ * p ^ e) ≤ Ideal.map q (powSpan s (p ^ e)) := by
      intro e
      unfold powSpan
      refine iSup₂_le fun y hy => ?_
      rw [Ideal.span_singleton_le_iff_mem]
      let y' : t := ⟨y, hy⟩
      have hmemR : ((ry y') ^ M₁) ^ (p ^ e) ∈ powSpan s (p ^ e) :=
        pow_char_pow_mem_powSpan p s e (hM₁_pow y')
      have hq_eq : q (((ry y') ^ M₁) ^ (p ^ e)) = y ^ (M₁ * p ^ e) := by
        rw [map_pow, map_pow, hry_eq y', ← pow_mul]
      rw [← hq_eq]
      exact Ideal.mem_map_of_mem q hmemR
    set L_t : ℕ := (Module.length A (A ⧸ Ideal.span (t : Set A))).toNat
    have hLt_eq : Module.length A (A ⧸ Ideal.span (t : Set A)) = (L_t : ℕ∞) :=
      (ENat.natCast_toNat ht_fin).symm
    have hA_bound : ∀ e : ℕ,
        Module.length A (A ⧸ Ideal.map q (powSpan s (p ^ e))) ≤
          ((M₁ ^ d' * L_t * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
      intro e
      have hsurj : Module.length A (A ⧸ Ideal.map q (powSpan s (p ^ e))) ≤
          Module.length A (A ⧸ powSpan t (M₁ * p ^ e)) :=
        Module.length_le_of_surjective (Submodule.factor (hpowSpan_le e))
          (Submodule.factor_surjective (hpowSpan_le e))
      have hup := length_quot_powSpan_le t (M₁ * p ^ e)
      rw [ht_card, hLt_eq] at hup
      have hpe_pos : 1 ≤ p ^ e := Nat.one_le_pow e p (Fact.out : p.Prime).pos
      have hpow_le : (p ^ e) ^ d' ≤ (p ^ e) ^ (d - 1) :=
        Nat.pow_le_pow_right hpe_pos hd'_le
      calc
        Module.length A (A ⧸ Ideal.map q (powSpan s (p ^ e)))
            ≤ Module.length A (A ⧸ powSpan t (M₁ * p ^ e)) := hsurj
        _ ≤ (((M₁ * p ^ e) ^ d' : ℕ) : ℕ∞) * (L_t : ℕ∞) := hup
        _ = (((M₁ * p ^ e) ^ d' * L_t : ℕ) : ℕ∞) := (Nat.cast_mul _ _).symm
        _ ≤ ((M₁ ^ d' * L_t * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
            rw [Nat.cast_le, mul_pow]
            calc
              M₁ ^ d' * (p ^ e) ^ d' * L_t = M₁ ^ d' * L_t * (p ^ e) ^ d' := by ring
              _ ≤ M₁ ^ d' * L_t * (p ^ e) ^ (d - 1) := Nat.mul_le_mul_left _ hpow_le
    -- Cover `M ⧸ powSpan s (p^e) • ⊤` by `G.card` copies of `A ⧸ Ideal.map q (powSpan s (p^e))`.
    rcases Module.Finite.fg_top (R := R) (M := M) with ⟨G, hG⟩
    refine ⟨G.card * (M₁ ^ d' * L_t), fun e => ?_⟩
    set Ie : Ideal R := powSpan s (p ^ e)
    set QA := A ⧸ Ideal.map q Ie
    have hcomp_ker : ∀ m₀ : M,
        Ideal.comap q (Ideal.map q Ie) ≤
          LinearMap.ker ((Submodule.mkQ (Ie • (⊤ : Submodule R M))).comp
            (LinearMap.toSpanSingleton R M m₀)) := by
      intro m₀ r hr
      have hcomap : Ideal.comap q (Ideal.map q Ie) = Ie ⊔ Ideal.span ({a} : Set R) := by
        have h := Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective Ie
        have hbot : Ideal.comap q ⊥ = Ideal.span ({a} : Set R) := Ideal.mk_ker
        rw [hbot] at h
        exact h
      rw [hcomap] at hr
      rw [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.mkQ_apply,
        LinearMap.toSpanSingleton_apply, Submodule.Quotient.mk_eq_zero]
      rcases Submodule.mem_sup.mp hr with ⟨r₁, hr₁, r₂, hr₂, rfl⟩
      rw [add_smul]
      refine Submodule.add_mem _ (Submodule.smul_mem_smul hr₁ Submodule.mem_top) ?_
      rcases Ideal.mem_span_singleton.mp hr₂ with ⟨c, rfl⟩
      rw [mul_comm, mul_smul, hann m₀, smul_zero]
      exact Submodule.zero_mem _
    have hmk_surj : Function.Surjective
        (Algebra.ofId R QA).toLinearMap := by
      intro z
      rcases Ideal.Quotient.mk_surjective z with ⟨x, rfl⟩
      rcases Ideal.Quotient.mk_surjective x with ⟨r, rfl⟩
      exact ⟨r, rfl⟩
    have hmk_ker : LinearMap.ker (Algebra.ofId R QA).toLinearMap =
        Ideal.comap q (Ideal.map q Ie) := by
      ext r
      rw [LinearMap.mem_ker]
      change Ideal.Quotient.mk (Ideal.map q Ie) (q r) = 0 ↔ q r ∈ Ideal.map q Ie
      exact Ideal.Quotient.eq_zero_iff_mem
    let toQA : (R ⧸ Ideal.comap q (Ideal.map q Ie)) ≃ₗ[R] QA :=
      LinearEquiv.ofBijective
        (Submodule.liftQ (Ideal.comap q (Ideal.map q Ie))
          (Algebra.ofId R QA).toLinearMap (le_of_eq hmk_ker.symm))
        ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _ (le_of_eq hmk_ker)),
         fun z => by rcases hmk_surj z with ⟨r, rfl⟩; exact ⟨Submodule.Quotient.mk r, rfl⟩⟩
    let compMap : G → QA →ₗ[R] (M ⧸ (Ie • (⊤ : Submodule R M))) := fun g =>
      (Submodule.liftQ (Ideal.comap q (Ideal.map q Ie))
        ((Submodule.mkQ (Ie • (⊤ : Submodule R M))).comp
          (LinearMap.toSpanSingleton R M g.1)) (hcomp_ker g.1)).comp toQA.symm.toLinearMap
    let surjMap : (G → QA) →ₗ[R] (M ⧸ (Ie • (⊤ : Submodule R M))) :=
      { toFun := fun f => ∑ g ∈ G.attach, compMap g (f g)
        map_add' := fun f₁ f₂ => by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun r f => by simp [map_smul, Finset.smul_sum] }
    have hsurj : Function.Surjective surjMap := by
      intro z
      rcases Submodule.Quotient.mk_surjective _ z with ⟨m, rfl⟩
      have hm : m ∈ Submodule.span R (G : Set M) := by rw [hG]; trivial
      have hex_f : ∃ f : G → QA, surjMap f = Submodule.Quotient.mk m := by
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hm
        · intro x hx
          let g0 : G := ⟨x, hx⟩
          refine ⟨fun g => if g = g0 then (1 : QA) else 0, ?_⟩
          change ∑ g ∈ G.attach, compMap g (if g = g0 then (1 : QA) else 0) =
            Submodule.Quotient.mk x
          rw [Finset.sum_eq_single g0]
          · simp only [↓reduceIte, compMap, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
            have h1 : toQA.symm (1 : QA) = Submodule.Quotient.mk (1 : R) := by
              apply toQA.injective
              rw [toQA.apply_symm_apply]
              rfl
            rw [h1]
            change Submodule.Quotient.mk ((1 : R) • x) = Submodule.Quotient.mk x
            rw [one_smul]
          · intro g _ hne; simp [hne]
          · intro hna; exact absurd (Finset.mem_attach G g0) hna
        · exact ⟨0, map_zero surjMap⟩
        · rintro x₁ x₂ _ _ ⟨f₁, hf₁⟩ ⟨f₂, hf₂⟩
          exact ⟨f₁ + f₂, by rw [map_add, hf₁, hf₂, Submodule.Quotient.mk_add]⟩
        · rintro r x _ ⟨f, hf⟩
          exact ⟨r • f, by rw [map_smul, hf, Submodule.Quotient.mk_smul]⟩
      exact hex_f
    have hlen_QA : Module.length R QA = Module.length A QA :=
      Module.length_eq_of_surjective (S := R) (R := A) Ideal.Quotient.mk_surjective
    calc
      Module.length R (M ⧸ (Ie • (⊤ : Submodule R M)))
          ≤ Module.length R (G → QA) := Module.length_le_of_surjective surjMap hsurj
      _ = ENat.card G * Module.length R QA := Module.length_pi
      _ = (G.card : ℕ∞) * Module.length A QA := by
          rw [hlen_QA, ENat.card_eq_coe_fintype_card, Fintype.card_coe]
      _ ≤ (G.card : ℕ∞) * ((M₁ ^ d' * L_t * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
          have hb := hA_bound e
          gcongr
      _ = ((G.card * (M₁ ^ d' * L_t) * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
          rw [← Nat.cast_mul]
          congr 1
          ring

/-- Elementary pure-`ℕ` Bernoulli helper: `n * B ^ n ≤ (B + 1) ^ n * B`. -/
lemma nat_mul_pow_le_succ_pow_mul (n B : ℕ) : n * B ^ n ≤ (B + 1) ^ n * B := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hle : B ^ k ≤ (B + 1) ^ k := Nat.pow_le_pow_left (Nat.le_succ B) k
    calc
      (k + 1) * B ^ (k + 1) = k * B ^ k * B + B ^ k * B := by rw [pow_succ]; ring
      _ ≤ ((B + 1) ^ k * B) * B + (B + 1) ^ k * B :=
          Nat.add_le_add (Nat.mul_le_mul_right B ih) (Nat.mul_le_mul_right B hle)
      _ = (B + 1) ^ (k + 1) * B := by rw [pow_succ]; ring

/-- Pure-`ℕ` asymptotic squeeze forcing `r = c * p ^ d`. -/
lemma arithmetic_squeeze (p d c r C_low C_high C_err E₀ : ℕ) (L : ℕ → ℕ)
    (hp : 2 ≤ p) (hd : 1 ≤ d) (hc : 1 ≤ c) (_hClow : 1 ≤ C_low)
    (hlow : ∀ e ≥ E₀, (p ^ e) ^ d ≤ C_low * L e)
    (hhigh : ∀ e : ℕ, L e ≤ C_high * (p ^ e) ^ d)
    (hup : ∀ e : ℕ, c * L (e + 1) ≤ r * L e + C_err * (p ^ e) ^ (d - 1))
    (hdn : ∀ e : ℕ, r * L e ≤ c * L (e + 1) + C_err * (p ^ e) ^ (d - 1)) :
    r = c * p ^ d := by
  set Q : ℕ := p ^ d
  have hQ_pos : 0 < Q := Nat.pow_pos (by omega)
  have hpow_step : ∀ e : ℕ, (p ^ e) ^ d = Q ^ e := fun e => by
    simp only [Q, ← pow_mul, mul_comm]
  -- Find `E₁ ≥ E₀` with `2 * C_err * C_low ≤ p ^ E₁`.
  set E₁ : ℕ := max E₀ (2 * C_err * C_low)
  have herr_small : ∀ e ≥ E₁, 2 * C_err * (p ^ e) ^ (d - 1) ≤ L e := by
    intro e he
    have he0 : E₀ ≤ e := le_trans (le_max_left _ _) he
    have hpe_ge : 2 * C_err * C_low ≤ p ^ e := by
      have h1 : 2 * C_err * C_low ≤ e := le_trans (le_max_right _ _) he
      have h2 : e < 2 ^ e := Nat.lt_two_pow_self
      have h3 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp e
      omega
    have hpe_pos : 0 < p ^ e := Nat.pow_pos (by omega)
    have hpow_split : (p ^ e) ^ (d - 1) * p ^ e = (p ^ e) ^ d := by
      rw [← pow_succ, Nat.sub_add_cancel hd]
    have hmul : (2 * C_err * (p ^ e) ^ (d - 1)) * p ^ e ≤ L e * p ^ e := by
      calc
        (2 * C_err * (p ^ e) ^ (d - 1)) * p ^ e
            = 2 * C_err * ((p ^ e) ^ (d - 1) * p ^ e) := by ring
        _ = 2 * C_err * (p ^ e) ^ d := by rw [hpow_split]
        _ ≤ 2 * C_err * (C_low * L e) := Nat.mul_le_mul_left _ (hlow e he0)
        _ = L e * (2 * C_err * C_low) := by ring
        _ ≤ L e * p ^ e := Nat.mul_le_mul_left _ hpe_ge
    exact Nat.le_of_mul_le_mul_right hmul hpe_pos
  rcases lt_trichotomy r (c * Q) with hlt | heq | hgt
  · -- Case `r < c * Q`: `L (E₁ + n) / Q ^ n` decays exponentially, contradicting `hlow`.
    exfalso
    set A : ℕ := 2 * c * Q
    set B : ℕ := 2 * r + 1
    have hBA : B + 1 ≤ A := by
      have : A = 2 * (c * Q) := by simp only [A]; ring
      omega
    have hrec : ∀ n : ℕ, (2 * c) ^ n * L (E₁ + n) ≤ B ^ n * L E₁ := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hk : E₁ ≤ E₁ + k := Nat.le_add_right E₁ k
        have h1 : 2 * c * L (E₁ + k + 1) ≤ B * L (E₁ + k) := by
          have hu := hup (E₁ + k)
          have he := herr_small (E₁ + k) hk
          have h2 : 2 * c * L (E₁ + k + 1) ≤ 2 * r * L (E₁ + k) + 2 * C_err * (p ^ (E₁ + k)) ^ (d - 1) := by
            linarith
          have h3 : 2 * r * L (E₁ + k) + L (E₁ + k) = B * L (E₁ + k) := by
            simp only [B]; ring
          linarith
        calc
          (2 * c) ^ (k + 1) * L (E₁ + (k + 1))
              = (2 * c) ^ k * (2 * c * L (E₁ + k + 1)) := by rw [pow_succ, ← add_assoc]; ring
          _ ≤ (2 * c) ^ k * (B * L (E₁ + k)) := Nat.mul_le_mul_left _ h1
          _ = B * ((2 * c) ^ k * L (E₁ + k)) := by ring
          _ ≤ B * (B ^ k * L E₁) := Nat.mul_le_mul_left B ih
          _ = B ^ (k + 1) * L E₁ := by rw [pow_succ']; ring
    have hbound : ∀ n : ℕ, A ^ n ≤ C_low * L E₁ * B ^ n := by
      intro n
      have hQ1 : 1 ≤ Q ^ E₁ := Nat.one_le_pow E₁ Q hQ_pos
      have hlo := hlow (E₁ + n) (le_trans (le_max_left _ _) (Nat.le_add_right E₁ n))
      rw [hpow_step, pow_add] at hlo
      calc
        A ^ n = (2 * c) ^ n * Q ^ n := by simp only [A, mul_pow]
        _ ≤ (2 * c) ^ n * (Q ^ E₁ * Q ^ n) :=
            Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hQ1)
        _ ≤ (2 * c) ^ n * (C_low * L (E₁ + n)) := Nat.mul_le_mul_left _ hlo
        _ = C_low * ((2 * c) ^ n * L (E₁ + n)) := by ring
        _ ≤ C_low * (B ^ n * L E₁) := Nat.mul_le_mul_left _ (hrec n)
        _ = C_low * L E₁ * B ^ n := by ring
    set n : ℕ := C_low * L E₁ * B + 1
    have hB_pos : 0 < B := by omega
    have hBn_pos : 0 < B ^ n := Nat.pow_pos hB_pos
    have h1 : n * B ^ n ≤ (B + 1) ^ n * B := nat_mul_pow_le_succ_pow_mul n B
    have h2 : (B + 1) ^ n * B ≤ A ^ n * B :=
      Nat.mul_le_mul_right B (Nat.pow_le_pow_left hBA n)
    have h3 : A ^ n * B ≤ (C_low * L E₁ * B) * B ^ n := by
      calc
        A ^ n * B ≤ (C_low * L E₁ * B ^ n) * B := Nat.mul_le_mul_right B (hbound n)
        _ = (C_low * L E₁ * B) * B ^ n := by ring
    have hcontra : n ≤ C_low * L E₁ * B :=
      Nat.le_of_mul_le_mul_right (le_trans (le_trans h1 h2) h3) hBn_pos
    omega
  · exact heq
  · -- Case `r > c * Q`: `L (E₁ + n) / Q ^ n` grows exponentially, contradicting `hhigh`.
    exfalso
    set A : ℕ := 2 * r - 1
    set B : ℕ := 2 * c * Q
    have hBA : B + 1 ≤ A := by
      have : B = 2 * (c * Q) := by simp only [B]; ring
      omega
    have hrec : ∀ n : ℕ, A ^ n * L E₁ ≤ (2 * c) ^ n * L (E₁ + n) := by
      intro n
      induction n with
      | zero => simp
      | succ k ih =>
        have hk : E₁ ≤ E₁ + k := Nat.le_add_right E₁ k
        have h1 : A * L (E₁ + k) ≤ 2 * c * L (E₁ + k + 1) := by
          have hd_k := hdn (E₁ + k)
          have he := herr_small (E₁ + k) hk
          have hr_pos : 1 ≤ 2 * r := by omega
          have hAeq : A * L (E₁ + k) + L (E₁ + k) = 2 * r * L (E₁ + k) := by
            have : A + 1 = 2 * r := by omega
            calc
              A * L (E₁ + k) + L (E₁ + k) = (A + 1) * L (E₁ + k) := by ring
              _ = 2 * r * L (E₁ + k) := by rw [this]
          linarith
        calc
          A ^ (k + 1) * L E₁ = A * (A ^ k * L E₁) := by rw [pow_succ']; ring
          _ ≤ A * ((2 * c) ^ k * L (E₁ + k)) := Nat.mul_le_mul_left A ih
          _ = (2 * c) ^ k * (A * L (E₁ + k)) := by ring
          _ ≤ (2 * c) ^ k * (2 * c * L (E₁ + k + 1)) := Nat.mul_le_mul_left _ h1
          _ = (2 * c) ^ (k + 1) * L (E₁ + (k + 1)) := by rw [pow_succ, ← add_assoc]; ring
    have hLE1_pos : 1 ≤ L E₁ := by
      have hlo := hlow E₁ (le_max_left _ _)
      have hpos : 0 < (p ^ E₁) ^ d := Nat.pow_pos (Nat.pow_pos (by omega))
      by_contra h0
      have hEq : L E₁ = 0 := by omega
      rw [hEq, mul_zero] at hlo
      omega
    have hbound : ∀ n : ℕ, A ^ n ≤ C_high * Q ^ E₁ * B ^ n := by
      intro n
      have hhi := hhigh (E₁ + n)
      rw [hpow_step, pow_add] at hhi
      calc
        A ^ n ≤ A ^ n * L E₁ := Nat.le_mul_of_pos_right _ hLE1_pos
        _ ≤ (2 * c) ^ n * L (E₁ + n) := hrec n
        _ ≤ (2 * c) ^ n * (C_high * (Q ^ E₁ * Q ^ n)) := Nat.mul_le_mul_left _ hhi
        _ = C_high * Q ^ E₁ * ((2 * c) ^ n * Q ^ n) := by ring
        _ = C_high * Q ^ E₁ * B ^ n := by simp only [B, mul_pow]
    set n : ℕ := C_high * Q ^ E₁ * B + 1
    have hB_pos : 0 < B := by positivity
    have hBn_pos : 0 < B ^ n := Nat.pow_pos hB_pos
    have h1 : n * B ^ n ≤ (B + 1) ^ n * B := nat_mul_pow_le_succ_pow_mul n B
    have h2 : (B + 1) ^ n * B ≤ A ^ n * B :=
      Nat.mul_le_mul_right B (Nat.pow_le_pow_left hBA n)
    have h3 : A ^ n * B ≤ (C_high * Q ^ E₁ * B) * B ^ n := by
      calc
        A ^ n * B ≤ (C_high * Q ^ E₁ * B ^ n) * B := Nat.mul_le_mul_right B (hbound n)
        _ = (C_high * Q ^ E₁ * B) * B ^ n := by ring
    have hcontra : n ≤ C_high * Q ^ E₁ * B :=
      Nat.le_of_mul_le_mul_right (le_trans (le_trans h1 h2) h3) hBn_pos
    omega

/-- Main theorem for `mo-38179`: Kunz's formula `finrank K (K ⊗[R] S) = [k : k^p] * p ^ d`. -/
theorem genericRankFormulaHolds_proof : GenericRankFormulaHolds.{u} := by
  intro R S K _ _ _ _ _ _ _ _ _ _ _ p d _ _ _ hdim hext
  cases d with
  | zero =>
    exact case_dim_zero p hdim hext
  | succ d₀ =>
    set d : ℕ := d₀ + 1
    have hd : 1 ≤ d := Nat.succ_pos d₀
    have hp2 : 2 ≤ p := (Fact.out : p.Prime).two_le
    set c : ℕ := Module.finrank (frobeniusPowerSubfield (IsLocalRing.ResidueField R) p)
      (IsLocalRing.ResidueField R)
    have hc_pos : 0 < c := (length_residueField_eq p hext).2
    set r : ℕ := Module.finrank K (K ⊗[R] S)
    -- Step 1: System of parameters `s` on `R`.
    rcases exists_sop R hdim with ⟨s, hs_card, hs_mem, hs_rad, hs_fin⟩
    let L : ℕ → ℕ := fun e => (Module.length R (R ⧸ powSpan s (p ^ e))).toNat
    have hL_fin : ∀ e : ℕ, Module.length R (R ⧸ powSpan s (p ^ e)) ≠ ⊤ := by
      intro e
      have hup := length_quot_powSpan_le s (p ^ e)
      rw [hs_card] at hup
      have hne : (((p ^ e) ^ d : ℕ) : ℕ∞) * Module.length R (R ⧸ Ideal.span (s : Set R)) ≠ ⊤ := by
        rw [← ENat.natCast_toNat hs_fin, ← Nat.cast_mul]
        exact ENat.natCast_ne_top _
      exact ne_top_of_le_ne_top hne hup
    have hL_coe : ∀ e : ℕ, Module.length R (R ⧸ powSpan s (p ^ e)) = (L e : ℕ∞) :=
      fun e => (ENat.natCast_toNat (hL_fin e)).symm
    -- Upper bound on `L e`.
    set C_high : ℕ := (Module.length R (R ⧸ Ideal.span (s : Set R))).toNat
    have hL_high : ∀ e : ℕ, L e ≤ C_high * (p ^ e) ^ d := by
      intro e
      have hup := length_quot_powSpan_le s (p ^ e)
      rw [hs_card, hL_coe e, ← ENat.natCast_toNat hs_fin, ← Nat.cast_mul] at hup
      have hnat := Nat.cast_le.mp hup
      linarith
    -- Lower bound on `L e` via Artin–Rees.
    rcases exists_length_pow_maximal_lower_bound d (le_of_eq hdim.symm) with
      ⟨C_low, hClow_pos, N₀, hAR_low⟩
    have hL_low : ∀ e ≥ N₀, (p ^ e) ^ d ≤ C_low * L e := by
      intro e he
      have hpe_ge : N₀ ≤ p ^ e := by
        have h1 : e < 2 ^ e := Nat.lt_two_pow_self
        have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp2 e
        omega
      have hle_m : powSpan s (p ^ e) ≤ (IsLocalRing.maximalIdeal R) ^ (p ^ e) :=
        powSpan_le_pow hs_mem (p ^ e)
      have hsurj : Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ (p ^ e)) ≤
          Module.length R (R ⧸ powSpan s (p ^ e)) :=
        Module.length_le_of_surjective (Submodule.factor hle_m) (Submodule.factor_surjective hle_m)
      have htoNat : (Module.length R (R ⧸ (IsLocalRing.maximalIdeal R) ^ (p ^ e))).toNat ≤ L e :=
        ENat.toNat_le_toNat hsurj (hL_fin e)
      exact le_trans (hAR_low (p ^ e) hpe_ge) (Nat.mul_le_mul_left C_low htoNat)
    -- Step 2: Two-sided sandwich `R^r ↪ S ↪ R^r`.
    rcases exists_two_sided_sandwich (R := R) (S := S) (K := K) hext.injective_algebraMap with
      ⟨a, ha_ne, ι, κ, hι_inj, hκ_inj, hι_kill, hκ_kill⟩
    -- Cokernels `T = S ⧸ range ι` and `U = R^r ⧸ range κ` are f.g. and killed by `a`.
    set T := S ⧸ LinearMap.range ι
    set U := (Fin r → R) ⧸ LinearMap.range κ
    have : Module.Finite R T :=
      Module.Finite.of_surjective (Submodule.mkQ (LinearMap.range ι))
        (Submodule.Quotient.mk_surjective _)
    have : Module.Finite R U :=
      Module.Finite.of_surjective (Submodule.mkQ (LinearMap.range κ))
        (Submodule.Quotient.mk_surjective _)
    have hT_ann : ∀ t : T, a • t = 0 := by
      intro t
      rcases Submodule.Quotient.mk_surjective _ t with ⟨y, rfl⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hι_kill y
    have hU_ann : ∀ u : U, a • u = 0 := by
      intro u
      rcases Submodule.Quotient.mk_surjective _ u with ⟨v, rfl⟩
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]
      exact hκ_kill v
    rcases exists_killed_module_bound p d hdim hd s hs_rad a ha_ne hT_ann with ⟨C_T, hCT⟩
    rcases exists_killed_module_bound p d hdim hd s hs_rad a ha_ne hU_ann with ⟨C_U, hCU⟩
    set C_err : ℕ := max C_T C_U
    -- Step 3: Exact-sequence inequalities relating `c * L (e + 1)` and `r * L e`.
    have hS_len : ∀ e : ℕ,
        Module.length R (S ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R S))) =
          ((c * L (e + 1) : ℕ) : ℕ∞) := by
      intro e
      rw [length_S_quot_smul_top p hext (powSpan s (p ^ e)),
        map_frobenius_powSpan p s (p ^ e), ← pow_succ, hL_coe (e + 1), ← Nat.cast_mul, mul_comm]
    have hR_len : ∀ e : ℕ,
        Module.length R ((Fin r → R) ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R (Fin r → R)))) =
          ((r * L e : ℕ) : ℕ∞) := by
      intro e
      rw [length_pi_quot_smul_eq (powSpan s (p ^ e)) r, hL_coe e, ← Nat.cast_mul]
    have hup : ∀ e : ℕ, c * L (e + 1) ≤ r * L e + C_err * (p ^ e) ^ (d - 1) := by
      intro e
      have hex : Function.Exact ι (Submodule.mkQ (LinearMap.range ι)) := by
        intro y
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      have hle := length_quot_smul_le_add (powSpan s (p ^ e)) ι
        (Submodule.mkQ (LinearMap.range ι)) (Submodule.Quotient.mk_surjective _) hex
      rw [hS_len e, hR_len e] at hle
      have hT_le : Module.length R (T ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R T))) ≤
          ((C_err * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
        refine le_trans (hCT e) ?_
        exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_left _ _))
      have htot : ((c * L (e + 1) : ℕ) : ℕ∞) ≤
          ((r * L e : ℕ) : ℕ∞) + ((C_err * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) :=
        le_trans hle (add_le_add le_rfl hT_le)
      rw [← Nat.cast_add] at htot
      exact Nat.cast_le.mp htot
    have hdn : ∀ e : ℕ, r * L e ≤ c * L (e + 1) + C_err * (p ^ e) ^ (d - 1) := by
      intro e
      have hex : Function.Exact κ (Submodule.mkQ (LinearMap.range κ)) := by
        intro v
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        rfl
      have hle := length_quot_smul_le_add (powSpan s (p ^ e)) κ
        (Submodule.mkQ (LinearMap.range κ)) (Submodule.Quotient.mk_surjective _) hex
      rw [hS_len e, hR_len e] at hle
      have hU_le : Module.length R (U ⧸ (powSpan s (p ^ e) • (⊤ : Submodule R U))) ≤
          ((C_err * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) := by
        refine le_trans (hCU e) ?_
        exact Nat.cast_le.mpr (Nat.mul_le_mul_right _ (le_max_right _ _))
      have htot : ((r * L e : ℕ) : ℕ∞) ≤
          ((c * L (e + 1) : ℕ) : ℕ∞) + ((C_err * (p ^ e) ^ (d - 1) : ℕ) : ℕ∞) :=
        le_trans hle (add_le_add le_rfl hU_le)
      rw [← Nat.cast_add] at htot
      exact Nat.cast_le.mp htot
    exact arithmetic_squeeze p d c r C_low C_high C_err N₀ L hp2 hd hc_pos hClow_pos
      hL_low hL_high hup hdn

end GenericRank

end MO38179

theorem OMA.solution : type_of% @OMA.S_mo_38179.main :=
  MO38179.genericRankFormulaHolds_proof

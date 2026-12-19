import OMAStatements.S_mo_445386

namespace OMA.S_mo_445386

open NumberField

/-! ### Section 1: Linear Trace Additivity & Trace on `𝒪 ⧸ P^k` -/

/-- If `W` is an `f`-invariant subspace of a finite-dimensional vector space `V` over a field `K`,
then `trace f = trace (f|_W) + trace (f|_{V/W})`. -/
private lemma trace_eq_trace_restrict_add_trace_mapQ
    {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [Module.Finite K V]
    (W : Submodule K V) (f : V →ₗ[K] V) (hf : ∀ w ∈ W, f w ∈ W) :
    LinearMap.trace K V f =
      LinearMap.trace K W (f.restrict hf) +
      LinearMap.trace K (V ⧸ W) (W.mapQ W f (fun w hw => hf w hw)) := by
  obtain ⟨U, hU⟩ := Submodule.exists_isCompl W
  -- Direct sum equivalence e : W × U ≃ₗ[K] V
  let e : (W × U) ≃ₗ[K] V :=
    LinearEquiv.ofBijective (W.subtype.coprod U.subtype)
      ⟨by
        intro x y hxy
        have hsub : (x.1 : V) - (y.1 : V) = (y.2 : V) - (x.2 : V) := by
          simp only [LinearMap.coprod_apply, Submodule.coe_subtype] at hxy
          exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm (y.2 : V), hxy, add_comm])
        have hmemW : (x.1 : V) - (y.1 : V) ∈ W := W.sub_mem x.1.2 y.1.2
        have hmemU : (x.1 : V) - (y.1 : V) ∈ U := by rw [hsub]; exact U.sub_mem y.2.2 x.2.2
        have hzero : (x.1 : V) - (y.1 : V) = 0 :=
          (Submodule.mem_bot K).mp (hU.disjoint.le_bot ⟨hmemW, hmemU⟩)
        have h1 : x.1 = y.1 := Subtype.ext (sub_eq_zero.mp hzero)
        have h2 : x.2 = y.2 := Subtype.ext (sub_eq_zero.mp (hsub.symm.trans hzero)).symm
        exact Prod.ext h1 h2,
       by
        intro v
        have hmem : v ∈ W ⊔ U := by rw [hU.sup_eq_top]; trivial
        obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hmem
        exact ⟨(⟨w, hw⟩, ⟨u, hu⟩), rfl⟩⟩
  -- Equivalence q : U ≃ₗ[K] V ⧸ W
  let q : U ≃ₗ[K] (V ⧸ W) :=
    LinearEquiv.ofBijective (W.mkQ.comp U.subtype)
      ⟨by
        intro u₁ u₂ h
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply] at h
        have hmemW : (u₁ : V) - (u₂ : V) ∈ W :=
          (Submodule.Quotient.eq W).mp h
        have hmemU : (u₁ : V) - (u₂ : V) ∈ U := U.sub_mem u₁.2 u₂.2
        have hzero : (u₁ : V) - (u₂ : V) = 0 :=
          (Submodule.mem_bot K).mp (hU.disjoint.le_bot ⟨hmemW, hmemU⟩)
        exact Subtype.ext (sub_eq_zero.mp hzero),
       by
        intro z
        obtain ⟨v, rfl⟩ := Submodule.Quotient.mk_surjective W z
        have hmem : v ∈ W ⊔ U := by rw [hU.sup_eq_top]; trivial
        obtain ⟨w, hw, u, hu, rfl⟩ := Submodule.mem_sup.mp hmem
        refine ⟨⟨u, hu⟩, ?_⟩
        simp only [LinearMap.comp_apply, Submodule.coe_subtype, Submodule.mkQ_apply,
          Submodule.Quotient.mk_add]
        rw [(Submodule.Quotient.mk_eq_zero W).mpr hw, zero_add]⟩
  -- Conjugate f by e⁻¹ to get block upper triangular map g : W × U →ₗ[K] W × U
  let g : (W × U) →ₗ[K] (W × U) := e.symm.conj f
  have htr : LinearMap.trace K V f = LinearMap.trace K (W × U) g :=
    (LinearMap.trace_conj' f e.symm).symm
  -- Decompose g = (g11, 0) + (0, g22) + (g12, 0) where g12 : U →ₗ[K] W is strictly upper triangular
  let g11 : W →ₗ[K] W := (LinearMap.fst K W U).comp (g.comp (LinearMap.inl K W U))
  let g22 : U →ₗ[K] U := (LinearMap.snd K W U).comp (g.comp (LinearMap.inr K W U))
  let g12 : U →ₗ[K] W := (LinearMap.fst K W U).comp (g.comp (LinearMap.inr K W U))
  have hsymm_w : ∀ w : W, e.symm (f (e (w, 0))) = (⟨f w, hf w w.2⟩, 0) := by
    intro w
    have hew : e (w, 0) = (w : V) := by change (w : V) + (0 : V) = (w : V); simp
    have hefw : e (⟨f w, hf w w.2⟩, 0) = f w := by change f w + (0 : V) = f w; simp
    apply e.injective
    rw [LinearEquiv.apply_symm_apply, hew, hefw]
  have hg21 : (LinearMap.snd K W U).comp (g.comp (LinearMap.inl K W U)) = 0 := by
    apply LinearMap.ext; intro w
    change (e.symm (f (e (w, 0)))).2 = 0
    rw [hsymm_w w]
  have hg_decomp : g = LinearMap.prodMap g11 g22 +
      (LinearMap.inl K W U).comp (g12.comp (LinearMap.snd K W U)) := by
    apply LinearMap.ext; rintro ⟨w, u⟩
    apply Prod.ext
    · have hsplit : (w, u) = (w, 0) + (0, u) := by ext <;> simp
      change (g (w, u)).1 = (g (w, 0)).1 + (g (0, u)).1
      conv_lhs => rw [hsplit, map_add]
      rfl
    · have hsplit : (w, u) = (w, 0) + (0, u) := by ext <;> simp
      change (g (w, u)).2 = (g (0, u)).2 + 0
      conv_lhs => rw [hsplit, map_add]
      have h0 : (g (w, 0)).2 = 0 := by
        have := congr_arg (fun L => L w) hg21
        simpa using this
      change (g (w, 0)).2 + (g (0, u)).2 = (g (0, u)).2 + 0
      rw [h0, zero_add, add_zero]
  have htr_nilp : LinearMap.trace K (W × U)
      ((LinearMap.inl K W U).comp (g12.comp (LinearMap.snd K W U))) = 0 := by
    have hcomm := congr_arg (fun L => (L (LinearMap.inl K W U)) (g12.comp (LinearMap.snd K W U)))
      (LinearMap.trace_comp_comm K (W × U) W)
    simp only [LinearMap.compr₂_apply, LinearMap.flip_apply] at hcomm
    change LinearMap.trace K (W × U)
      (((LinearMap.llcomp K (W × U) W (W × U)) (LinearMap.inl K W U))
        (g12.comp (LinearMap.snd K W U))) = 0
    rw [hcomm]
    have hzero : (g12.comp (LinearMap.snd K W U)).comp (LinearMap.inl K W U) = 0 := by
      apply LinearMap.ext; intro w; simp
    change LinearMap.trace K W ((g12.comp (LinearMap.snd K W U)).comp (LinearMap.inl K W U)) = 0
    rw [hzero, map_zero]
  have htr_prod : LinearMap.trace K (W × U) (LinearMap.prodMap g11 g22) =
      LinearMap.trace K W g11 + LinearMap.trace K U g22 := by
    have h := congr_arg (fun L => L (g11, g22)) (LinearMap.trace_prodMap K W U)
    simpa using h
  have hg11_eq : g11 = f.restrict hf := by
    apply LinearMap.ext; intro w
    change (e.symm (f (e (w, 0)))).1 = ⟨f w, hf w w.2⟩
    rw [hsymm_w w]
  have hg22_eq : q.conj g22 = W.mapQ W f (fun w hw => hf w hw) := by
    apply LinearMap.ext; intro z
    obtain ⟨u, rfl⟩ := q.surjective z
    have heu : e (0, u) = (u : V) := by change (0 : V) + (u : V) = (u : V); simp
    have hfu : f u = ((e.symm (f u)).1 : V) + ((e.symm (f u)).2 : V) := by
      have := e.apply_symm_apply (f u)
      change ((e.symm (f u)).1 : V) + ((e.symm (f u)).2 : V) = f u at this
      exact this.symm
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.symm_apply_apply]
    change q (e.symm (f (e (0, u)))).2 = W.mapQ W f (fun w hw => hf w hw) (q u)
    rw [heu]
    have hqu : q u = Submodule.Quotient.mk (u : V) := rfl
    rw [hqu, Submodule.mapQ_apply, hfu, Submodule.Quotient.mk_add,
      (Submodule.Quotient.mk_eq_zero W).mpr (e.symm (f u)).1.2, zero_add, ← hfu]
    rfl
  rw [htr, hg_decomp, map_add, htr_prod, htr_nilp, add_zero, hg11_eq,
    ← LinearMap.trace_conj' g22 q, hg22_eq]

/-- In a Dedekind domain `B`, for any nonzero prime ideal `P` and `k : ℕ`, the ideal `P^(k+1)`
is strictly contained in `P^k`. -/
private lemma pow_succ_lt_pow_of_prime {B : Type*} [CommRing B] [IsDedekindDomain B]
    {P : Ideal B} (hP : P.IsPrime) (hP0 : P ≠ ⊥) (k : ℕ) :
    P ^ (k + 1) < P ^ k := by
  refine lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ k)) ?_
  intro heq
  have hPk0 : P ^ k ≠ ⊥ := pow_ne_zero k hP0
  have h1 : P ^ k * P = P ^ k * 1 := by rw [← pow_succ, mul_one, heq]
  have hP1 : P = 1 := mul_left_cancel₀ hPk0 h1
  exact hP.ne_top ((Ideal.one_eq_top (R := B)) ▸ hP1)

/-- For a Dedekind domain `B` over `A` with maximal ideal `p` of `A` and maximal ideal `P` of `B`
lying over `p`, if `P^k` contains `pB`, then for any `x ∈ B` the trace of multiplication by `x`
on `B ⧸ P^k` over `A ⧸ p` equals `k • Algebra.trace (A ⧸ p) (B ⧸ P) (mk x)`. -/
private lemma trace_quot_pow_eq_nsmul
    {A B : Type*} [CommRing A] [CommRing B] [IsDedekindDomain B] [Algebra A B]
    [Module.Finite A B]
    (p : Ideal A) [p.IsMaximal] (P : Ideal B) [P.IsMaximal] [P.LiesOver p] (hP0 : P ≠ ⊥)
    (k : ℕ) (hk : Ideal.map (algebraMap A B) p ≤ P ^ k) (x : B) :
    letI : Algebra (A ⧸ p) (B ⧸ P ^ k) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hk)
    letI : Algebra (A ⧸ p) (B ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (Ideal.LiesOver.over (p := p) (P := P)))
    Algebra.trace (A ⧸ p) (B ⧸ P ^ k) (Ideal.Quotient.mk (P ^ k) x) =
      k • Algebra.trace (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk P x) := by
  induction k with
  | zero =>
    let : Algebra (A ⧸ p) (B ⧸ P ^ 0) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hk)
    have hsub : Subsingleton (B ⧸ P ^ 0) := by
      rw [pow_zero, Ideal.one_eq_top]
      exact Ideal.Quotient.subsingleton_iff.mpr rfl
    rw [zero_smul, Algebra.trace_apply]
    have h0 : Algebra.lmul (A ⧸ p) (B ⧸ P ^ 0) (Ideal.Quotient.mk (P ^ 0) x) = 0 :=
      Subsingleton.elim _ _
    rw [h0, map_zero]
  | succ m ih =>
    have hkm : Ideal.map (algebraMap A B) p ≤ P ^ m :=
      hk.trans (Ideal.pow_le_pow_right (Nat.le_succ m))
    let : Field (A ⧸ p) := Ideal.Quotient.field p
    let : Algebra (A ⧸ p) (B ⧸ P ^ (m + 1)) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hk)
    let : Algebra (A ⧸ p) (B ⧸ P ^ m) :=
      Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hkm)
    let : Algebra (A ⧸ p) (B ⧸ P) :=
      Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (Ideal.LiesOver.over (p := p) (P := P)))
    have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ (m + 1)) := .of_algebraMap_eq' rfl
    have : IsScalarTower A (A ⧸ p) (B ⧸ P ^ m) := .of_algebraMap_eq' rfl
    have : IsScalarTower A (A ⧸ p) (B ⧸ P) := .of_algebraMap_eq' rfl
    have : Module.Finite (A ⧸ p) (B ⧸ P ^ (m + 1)) :=
      Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P ^ (m + 1))
    have : Module.Finite (A ⧸ p) (B ⧸ P ^ m) :=
      Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P ^ m)
    have : Module.Finite (A ⧸ p) (B ⧸ P) :=
      Module.Finite.of_restrictScalars_finite A (A ⧸ p) (B ⧸ P)
    -- Subspace W = P^m / P^(m+1) inside B / P^(m+1)
    let f : (B ⧸ P ^ (m + 1)) →ₗ[A ⧸ p] (B ⧸ P ^ (m + 1)) :=
      Algebra.lmul (A ⧸ p) (B ⧸ P ^ (m + 1)) (Ideal.Quotient.mk (P ^ (m + 1)) x)
    let W : Submodule (A ⧸ p) (B ⧸ P ^ (m + 1)) :=
      ((P ^ m).map (Ideal.Quotient.mk (P ^ (m + 1)))).restrictScalars (A ⧸ p)
    have hmemW : ∀ w : B ⧸ P ^ (m + 1), w ∈ W ↔ ∃ y ∈ P ^ m, Ideal.Quotient.mk (P ^ (m + 1)) y = w :=
      fun w => Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective
    have hfW : ∀ w ∈ W, f w ∈ W := by
      intro w hw
      obtain ⟨y, hy, rfl⟩ := (hmemW w).mp hw
      refine (hmemW _).mpr ⟨x * y, Ideal.mul_mem_left _ x hy, ?_⟩
      simp [f, map_mul]
    have hsplit := trace_eq_trace_restrict_add_trace_mapQ W f hfW
    -- Step A: Quotient (B / P^(m+1)) / W ≃ₗ[A/p] B / P^m
    let π : (B ⧸ P ^ (m + 1)) →ₗ[A ⧸ p] (B ⧸ P ^ m) :=
      { toFun := Ideal.Quotient.factor (Ideal.pow_le_pow_right (Nat.le_succ m))
        map_add' := fun a b => map_add _ a b
        map_smul' := fun r a => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          rfl }
    have hkerπ : LinearMap.ker π = W := by
      ext z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      simp only [LinearMap.mem_ker, π, LinearMap.coe_mk, AddHom.coe_mk,
        Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
      rw [hmemW]
      constructor
      · intro hb
        exact ⟨b, hb, rfl⟩
      · rintro ⟨y, hy, hyb⟩
        have hsub : b - y ∈ P ^ (m + 1) := Ideal.Quotient.eq.mp hyb.symm
        have hsub' : b - y ∈ P ^ m := Ideal.pow_le_pow_right (Nat.le_succ m) hsub
        simpa using (P ^ m).add_mem hsub' hy
    have hsurjπ : Function.Surjective π := fun z => by
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      exact ⟨Ideal.Quotient.mk (P ^ (m + 1)) b, rfl⟩
    let eQ : ((B ⧸ P ^ (m + 1)) ⧸ W) ≃ₗ[A ⧸ p] (B ⧸ P ^ m) :=
      (Submodule.quotEquivOfEq W (LinearMap.ker π) hkerπ.symm).trans
        (LinearMap.quotKerEquivOfSurjective π hsurjπ)
    have heQ_mk : ∀ b : B, eQ (Submodule.Quotient.mk (Ideal.Quotient.mk (P ^ (m + 1)) b)) =
        Ideal.Quotient.mk (P ^ m) b := fun b => by
      simp only [eQ, LinearEquiv.trans_apply, Submodule.quotEquivOfEq_mk,
        LinearMap.quotKerEquivOfSurjective_apply_mk]
      rfl
    have heQ_conj : eQ.conj (W.mapQ W f (fun w hw => hfW w hw)) =
        Algebra.lmul (A ⧸ p) (B ⧸ P ^ m) (Ideal.Quotient.mk (P ^ m) x) := by
      apply LinearMap.ext; intro z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      have hpre : eQ.symm (Ideal.Quotient.mk (P ^ m) b) =
          Submodule.Quotient.mk (Ideal.Quotient.mk (P ^ (m + 1)) b) := by
        apply eQ.injective
        rw [LinearEquiv.apply_symm_apply, heQ_mk]
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        hpre, Submodule.mapQ_apply]
      have hfb : f (Ideal.Quotient.mk (P ^ (m + 1)) b) = Ideal.Quotient.mk (P ^ (m + 1)) (x * b) := by
        simp [f, map_mul]
      rw [hfb, heQ_mk]
      simp [map_mul]
    have htrQ : LinearMap.trace (A ⧸ p) ((B ⧸ P ^ (m + 1)) ⧸ W)
        (W.mapQ W f (fun w hw => hfW w hw)) =
        Algebra.trace (A ⧸ p) (B ⧸ P ^ m) (Ideal.Quotient.mk (P ^ m) x) := by
      rw [← LinearMap.trace_conj' _ eQ, heQ_conj]
      rfl
    -- Step B: W = P^m / P^(m+1) ≃ₗ[A/p] B / P via multiplication by a uniformizer π₀ ∈ P^m \ P^(m+1)
    have hlt : P ^ (m + 1) < P ^ m := pow_succ_lt_pow_of_prime inferInstance hP0 m
    obtain ⟨π₀, hπ₀_in, hπ₀_not⟩ := SetLike.exists_of_lt hlt
    have hspan_eq : Ideal.span {π₀} ⊔ P ^ (m + 1) = P ^ m := by
      have hle : Ideal.span {π₀} ⊔ P ^ (m + 1) ≤ P ^ m :=
        sup_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ₀_in))
          (Ideal.pow_le_pow_right (Nat.le_succ m))
      have hdvd : P ^ m ∣ Ideal.span {π₀} ⊔ P ^ (m + 1) := Ideal.dvd_iff_le.mpr hle
      obtain ⟨J, hJ⟩ := hdvd
      have hJtop : J = ⊤ := by
        have hP_le_J : P ≤ J := by
          have h1 : P ^ m * J ∣ P ^ m * P := by
            rw [← hJ, ← pow_succ]
            exact Ideal.dvd_iff_le.mpr le_sup_right
          exact Ideal.dvd_iff_le.mp ((mul_dvd_mul_iff_left (pow_ne_zero m hP0)).mp h1)
        by_contra hne
        have hPJ : P = J := ‹P.IsMaximal›.eq_of_le hne hP_le_J
        rw [← hPJ, ← pow_succ] at hJ
        have : π₀ ∈ P ^ (m + 1) := hJ ▸ Ideal.mem_sup_left (Ideal.subset_span rfl)
        exact hπ₀_not this
      rw [hJ, hJtop, ← Ideal.one_eq_top, mul_one]
    -- Map ψ : B / P →ₗ[A/p] W sending mk b ↦ mk (b * π₀)
    have hψ_wd : ∀ b ∈ P, b * π₀ ∈ P ^ (m + 1) := fun b hb => by
      rw [pow_succ']
      exact Ideal.mul_mem_mul hb hπ₀_in
    let ψ_fun : B → W := fun b => ⟨Ideal.Quotient.mk (P ^ (m + 1)) (b * π₀),
      (hmemW _).mpr ⟨b * π₀, Ideal.mul_mem_left _ b hπ₀_in, rfl⟩⟩
    let ψ : (B ⧸ P) →ₗ[A ⧸ p] W :=
      { toFun := Quotient.lift ψ_fun (fun a b hab => by
          have hsub : a - b ∈ P := (Submodule.quotientRel_def P).mp hab
          ext
          exact Ideal.Quotient.eq.mpr (by simpa [sub_mul] using hψ_wd (a - b) hsub))
        map_add' := fun a b => by
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
          ext
          change Ideal.Quotient.mk (P ^ (m + 1)) ((a + b) * π₀) =
            Ideal.Quotient.mk (P ^ (m + 1)) (a * π₀) + Ideal.Quotient.mk (P ^ (m + 1)) (b * π₀)
          rw [add_mul, map_add]
        map_smul' := fun r a => by
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
          ext
          rw [RingHom.id_apply, SetLike.val_smul, Algebra.smul_def, Algebra.smul_def]
          change Ideal.Quotient.mk (P ^ (m + 1)) ((algebraMap A B r * a) * π₀) =
            Ideal.Quotient.mk (P ^ (m + 1)) (algebraMap A B r) *
              Ideal.Quotient.mk (P ^ (m + 1)) (a * π₀)
          rw [← map_mul, mul_assoc] }
    have hψ_bij : Function.Bijective ψ := by
      constructor
      · intro a b hab
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
        obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective b
        have hmem : (a - b) * π₀ ∈ P ^ (m + 1) := by
          have := congr_arg Subtype.val hab
          simpa [ψ, ψ_fun, sub_mul] using Ideal.Quotient.eq.mp this
        have hdvd_prod : P ^ (m + 1) ∣ Ideal.span {a - b} * Ideal.span {π₀} := by
          rw [Ideal.span_singleton_mul_span_singleton]
          exact Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hmem))
        have hP_dvd_ab : P ∣ Ideal.span {a - b} := by
          have hdvd_π : P ^ m ∣ Ideal.span {π₀} :=
            Ideal.dvd_iff_le.mpr (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hπ₀_in))
          obtain ⟨K, hK⟩ := hdvd_π
          rw [hK, pow_succ, mul_left_comm] at hdvd_prod
          have hP_dvd_aK : P ∣ Ideal.span {a - b} * K :=
            (mul_dvd_mul_iff_left (pow_ne_zero m hP0)).mp hdvd_prod
          rcases (Ideal.prime_iff_isPrime hP0).mpr inferInstance |>.dvd_or_dvd hP_dvd_aK with h1 | h2
          · exact h1
          · exfalso
            have : P ^ (m + 1) ∣ Ideal.span {π₀} := by
              rw [hK, pow_succ]
              exact mul_dvd_mul_left (P ^ m) h2
            exact hπ₀_not ((Ideal.dvd_iff_le.mp this) (Ideal.subset_span rfl))
        have habP : a - b ∈ P := (Ideal.dvd_iff_le.mp hP_dvd_ab) (Ideal.subset_span rfl)
        exact Ideal.Quotient.eq.mpr habP
      · intro ⟨z, hz⟩
        obtain ⟨y, hy, rfl⟩ := (hmemW z).mp hz
        rw [← hspan_eq] at hy
        obtain ⟨s, hs, t, ht, rfl⟩ := Submodule.mem_sup.mp hy
        obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp hs
        refine ⟨Ideal.Quotient.mk P b, ?_⟩
        ext
        change Ideal.Quotient.mk (P ^ (m + 1)) (b * π₀) =
          Ideal.Quotient.mk (P ^ (m + 1)) (π₀ * b + t)
        rw [mul_comm b π₀, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr ht, add_zero]
    let eW : (B ⧸ P) ≃ₗ[A ⧸ p] W := LinearEquiv.ofBijective ψ hψ_bij
    have heW_conj : eW.symm.conj (f.restrict hfW) =
        Algebra.lmul (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk P x) := by
      apply LinearMap.ext; intro z
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      apply eW.injective
      simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
        LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply]
      ext
      change Ideal.Quotient.mk (P ^ (m + 1)) x * Ideal.Quotient.mk (P ^ (m + 1)) (b * π₀) =
        Ideal.Quotient.mk (P ^ (m + 1)) ((x * b) * π₀)
      rw [← map_mul, mul_assoc]
    have htrW : LinearMap.trace (A ⧸ p) W (f.restrict hfW) =
        Algebra.trace (A ⧸ p) (B ⧸ P) (Ideal.Quotient.mk P x) := by
      rw [← LinearMap.trace_conj' _ eW.symm, heW_conj]
      rfl
    have htr_tot : Algebra.trace (A ⧸ p) (B ⧸ P ^ (m + 1)) (Ideal.Quotient.mk (P ^ (m + 1)) x) =
        LinearMap.trace (A ⧸ p) (B ⧸ P ^ (m + 1)) f := rfl
    rw [htr_tot, hsplit, htrW, htrQ, ih hkm, succ_nsmul, add_comm]

/-! ### Section 2: Part 1 — Dedekind's Exact Tame Different & Discriminant Formula -/

/-- Exact tame different valuation: if `L/ℚ` is a number field and `P` is a prime of `𝒪_L`
lying over a rational prime `p` with ramification index `e` satisfying `p ∤ e`, then
`P^e ∤ differentIdeal ℤ (𝒪 L)`. -/
private lemma not_pow_ramificationIdx_dvd_differentIdeal
    (L : Type) [Field L] [NumberField L] (p : ℕ) (hp : p.Prime)
    (P : Ideal (𝓞 L)) [P.IsPrime] [P.LiesOver (Ideal.span {(p : ℤ)})]
    (htame : ¬ p ∣ P.ramificationIdx ℤ) :
    ¬ P ^ (P.ramificationIdx ℤ) ∣ differentIdeal ℤ (𝓞 L) := by
  classical
  set pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hinj : Function.Injective (algebraMap ℤ (𝓞 L)) := FaithfulSMul.algebraMap_injective ℤ (𝓞 L)
  have hmap0 : pZ.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    intro h
    have hmem : algebraMap ℤ (𝓞 L) (p : ℤ) ∈ (⊥ : Ideal (𝓞 L)) :=
      h ▸ Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 L)) (Ideal.subset_span rfl)
    have hp0 : (p : ℤ) = 0 := hinj (by rw [Ideal.mem_bot.mp hmem, map_zero])
    exact hp.ne_zero (Int.natCast_eq_zero.mp hp0)
  have hP0 : P ≠ ⊥ := by
    intro h
    have hmem : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 L)) P :=
      (le_of_eq (Ideal.LiesOver.over (p := pZ) (P := P))) (Ideal.subset_span rfl)
    rw [Ideal.mem_comap, h, Ideal.mem_bot] at hmem
    exact hp.ne_zero (Int.natCast_eq_zero.mp (hinj (by rw [hmem, map_zero])))
  have : P.IsMaximal := ‹P.IsPrime›.isMaximal hP0
  set e := P.ramificationIdx ℤ
  -- Factor pZ.map = P^e * Q with P, Q coprime
  have he_cnt : e = Multiset.count P
      (UniqueFactorizationMonoid.normalizedFactors (pZ.map (algebraMap ℤ (𝓞 L)))) :=
    Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pZ P hmap0
  set S := UniqueFactorizationMonoid.normalizedFactors (pZ.map (algebraMap ℤ (𝓞 L)))
  have hS_prod : S.prod = pZ.map (algebraMap ℤ (𝓞 L)) :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hmap0)
  set Q : Ideal (𝓞 L) := (S.filter (· ≠ P)).prod
  have hPeQ : P ^ e * Q = pZ.map (algebraMap ℤ (𝓞 L)) := by
    have hsplit : S = Multiset.replicate (Multiset.count P S) P + S.filter (· ≠ P) := by
      ext R
      by_cases hRP : R = P
      · subst hRP; simp
      · simp [Multiset.count_replicate, hRP, Ne.symm hRP]
    calc P ^ e * Q
        = (Multiset.replicate (Multiset.count P S) P).prod * (S.filter (· ≠ P)).prod := by
          rw [he_cnt, Multiset.prod_replicate]
      _ = (Multiset.replicate (Multiset.count P S) P + S.filter (· ≠ P)).prod := by
          rw [Multiset.prod_add]
      _ = S.prod := by rw [← hsplit]
      _ = pZ.map (algebraMap ℤ (𝓞 L)) := hS_prod
  have hP_ndvd_Q : ¬ P ∣ Q := by
    intro hPQ
    have hPprime : Prime P := (Ideal.prime_iff_isPrime hP0).mpr inferInstance
    obtain ⟨R, hRmem, hPR⟩ := hPprime.exists_mem_multiset_dvd hPQ
    have hR_in_S : R ∈ S := (Multiset.mem_filter.mp hRmem).1
    have hR_ne_P : R ≠ P := (Multiset.mem_filter.mp hRmem).2
    have hR_prime : Prime R := UniqueFactorizationMonoid.prime_of_normalized_factor R hR_in_S
    have hR_isPrime : R.IsPrime := (Ideal.prime_iff_isPrime hR_prime.ne_zero).mp hR_prime
    have hR_max : R.IsMaximal := hR_isPrime.isMaximal hR_prime.ne_zero
    have hRleP : R ≤ P := Ideal.dvd_iff_le.mp hPR
    exact hR_ne_P (hR_max.eq_of_le ‹P.IsMaximal›.ne_top hRleP)
  have hcop_PQ : IsCoprime P Q := by
    rw [Ideal.isCoprime_iff_sup_eq]
    by_contra hne
    have hPQ : P = P ⊔ Q := ‹P.IsMaximal›.eq_of_le hne le_sup_left
    have hQleP : Q ≤ P := le_sup_right.trans hPQ.symm.le
    exact hP_ndvd_Q (Ideal.dvd_iff_le.mpr hQleP)
  have hcop : IsCoprime (P ^ e) Q := hcop_PQ.pow_left
  -- Algebras over ℤ ⧸ pZ
  have hPe_ge : pZ.map (algebraMap ℤ (𝓞 L)) ≤ P ^ e := by
    rw [← hPeQ]; exact Ideal.mul_le_left
  have hQ_ge : pZ.map (algebraMap ℤ (𝓞 L)) ≤ Q := by
    rw [← hPeQ]; exact Ideal.mul_le_right
  let : Algebra (ℤ ⧸ pZ) (𝓞 L ⧸ P ^ e) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hPe_ge)
  let : Algebra (ℤ ⧸ pZ) (𝓞 L ⧸ Q) :=
    Ideal.Quotient.algebraQuotientOfLEComap (Ideal.map_le_iff_le_comap.mp hQ_ge)
  let : Algebra (ℤ ⧸ pZ) (𝓞 L ⧸ P) :=
    Ideal.Quotient.algebraQuotientOfLEComap (le_of_eq (Ideal.LiesOver.over (p := pZ) (P := P)))
  have : IsScalarTower ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P ^ e) := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ Q) := .of_algebraMap_eq' rfl
  have : IsScalarTower ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P) := .of_algebraMap_eq' rfl
  have : Module.Finite (ℤ ⧸ pZ) (𝓞 L ⧸ P ^ e) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P ^ e)
  have : Module.Finite (ℤ ⧸ pZ) (𝓞 L ⧸ Q) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ Q)
  have : Module.Finite (ℤ ⧸ pZ) (𝓞 L ⧸ P) :=
    Module.Finite.of_restrictScalars_finite ℤ (ℤ ⧸ pZ) (𝓞 L ⧸ P)
  let : Field (ℤ ⧸ pZ) := Ideal.Quotient.field pZ
  let : Field (𝓞 L ⧸ P) := Ideal.Quotient.field P
  have : NeZero p := ⟨hp.ne_zero⟩
  have : Finite (ℤ ⧸ pZ) :=
    Finite.of_equiv (ZMod p) (Int.quotientSpanNatEquivZMod p).symm.toEquiv
  -- Pick a ∈ 𝓞 L with non-zero residue trace over ℤ ⧸ pZ
  obtain ⟨a_bar, ha_bar⟩ : ∃ a : 𝓞 L ⧸ P, Algebra.trace (ℤ ⧸ pZ) (𝓞 L ⧸ P) a ≠ 0 := by
    simpa [LinearMap.ext_iff] using Algebra.trace_ne_zero (ℤ ⧸ pZ) (𝓞 L ⧸ P)
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a_bar
  -- CRT equivalence: 𝓞 L ⧸ pZ.map ≃ₐ[ℤ ⧸ pZ] (𝓞 L ⧸ P^e) × (𝓞 L ⧸ Q)
  let crt : (𝓞 L ⧸ pZ.map (algebraMap ℤ (𝓞 L))) ≃ₐ[ℤ ⧸ pZ] ((𝓞 L ⧸ P ^ e) × (𝓞 L ⧸ Q)) :=
    { __ := (Ideal.quotEquivOfEq hPeQ.symm).trans (Ideal.quotientMulEquivQuotientProd (P ^ e) Q hcop)
      commutes' := Quotient.ind fun _ => rfl }
  obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (crt.symm (Ideal.Quotient.mk (P ^ e) a, 0))
  have hcrt_x : crt (Ideal.Quotient.mk (pZ.map (algebraMap ℤ (𝓞 L))) x) =
      (Ideal.Quotient.mk (P ^ e) a, 0) := by
    rw [hx, AlgEquiv.apply_symm_apply]
  have hxQ : x ∈ Q := by
    have h2 := congr_arg Prod.snd hcrt_x
    exact Ideal.Quotient.eq_zero_iff_mem.mp h2
  have hxPe : Ideal.Quotient.mk (P ^ e) x = Ideal.Quotient.mk (P ^ e) a :=
    congr_arg Prod.fst hcrt_x
  have hxP : Ideal.Quotient.mk P x = Ideal.Quotient.mk P a := by
    have hsub : x - a ∈ P ^ e := Ideal.Quotient.eq.mp hxPe
    have he1 : 1 ≤ e := by
      by_contra h0
      have he0 : e = 0 := by omega
      exact htame (he0 ▸ dvd_zero p)
    have hle : P ^ e ≤ P := by
      calc P ^ e ≤ P ^ 1 := Ideal.pow_le_pow_right he1
        _ = P := pow_one P
    exact Ideal.Quotient.eq.mpr (hle hsub)
  -- Show Algebra.intTrace ℤ (𝓞 L) x ∉ pZ
  have htr_ne : Algebra.intTrace ℤ (𝓞 L) x ∉ pZ := by
    intro hmem
    have hq0 : Ideal.Quotient.mk pZ (Algebra.intTrace ℤ (𝓞 L) x) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr hmem
    rw [← Algebra.trace_quotient_eq_of_isDedekindDomain (𝓞 L) pZ x] at hq0
    rw [← Algebra.trace_eq_of_algEquiv crt, hcrt_x, Algebra.trace_prod_apply,
      map_zero, add_zero, ← hxPe] at hq0
    rw [trace_quot_pow_eq_nsmul pZ P hP0 e hPe_ge x, hxP] at hq0
    have he_ne : (e : ℤ ⧸ pZ) ≠ 0 := by
      intro he0
      have hdvdZ : (p : ℤ) ∣ (e : ℤ) :=
        Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp (by simpa using he0))
      exact htame (Int.ofNat_dvd.mp hdvdZ)
    rw [nsmul_eq_mul] at hq0
    exact (mul_ne_zero he_ne ha_bar) hq0
  exact not_dvd_differentIdeal_of_intTrace_not_mem ℤ (P ^ e) Q hPeQ x hxQ htr_ne

/-- Part 1: Dedekind's exact tame discriminant valuation formula for Galois number fields. -/
private lemma part1_tame_discr
    (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (p : ℕ) (hp : p.Prime)
    (htame : ¬ p ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L)) :
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) ∣ Module.finrank ℚ L ∧
    (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) *
        (NumberField.discr L).natAbs.factorization p =
      ((Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) - 1) * Module.finrank ℚ L := by
  classical
  set pZ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have : pZ.IsMaximal := PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  have hinj : Function.Injective (algebraMap ℤ (𝓞 L)) := FaithfulSMul.algebraMap_injective ℤ (𝓞 L)
  have hpZ0 : pZ ≠ ⊥ := by
    intro h
    have : (p : ℤ) ∈ (⊥ : Ideal ℤ) := h ▸ Ideal.subset_span rfl
    exact hp.ne_zero (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp this))
  have hmap0 : pZ.map (algebraMap ℤ (𝓞 L)) ≠ ⊥ := by
    intro h
    have hmem : algebraMap ℤ (𝓞 L) (p : ℤ) ∈ (⊥ : Ideal (𝓞 L)) :=
      h ▸ Ideal.mem_map_of_mem (algebraMap ℤ (𝓞 L)) (Ideal.subset_span rfl)
    have hp0 : (p : ℤ) = 0 := hinj (by rw [Ideal.mem_bot.mp hmem, map_zero])
    exact hp.ne_zero (Int.natCast_eq_zero.mp hp0)
  set e := pZ.ramificationIdxIn (𝓞 L)
  set f := pZ.inertiaDegIn (𝓞 L)
  have hgef : (pZ.primesOver (𝓞 L)).ncard * (e * f) = Module.finrank ℚ L := by
    rw [Ideal.ncard_primesOver_mul_ramificationIdxIn_mul_inertiaDegIn pZ (𝓞 L) (L ≃ₐ[ℚ] L),
      IsGalois.card_aut_eq_finrank ℚ L]
  have he_dvd : e ∣ Module.finrank ℚ L := by
    rw [← hgef]
    exact ⟨(pZ.primesOver (𝓞 L)).ncard * f, by ring⟩
  refine ⟨he_dvd, ?_⟩
  -- Factor differentIdeal ℤ (𝓞 L) into normalizedFactors
  have hdiff0 : differentIdeal ℤ (𝓞 L) ≠ ⊥ := differentIdeal_ne_bot
  set S := UniqueFactorizationMonoid.normalizedFactors (differentIdeal ℤ (𝓞 L))
  have hS_prod : S.prod = differentIdeal ℤ (𝓞 L) :=
    associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hdiff0)
  have habs_diff : (NumberField.discr L).natAbs = (S.map Ideal.absNorm).prod := by
    rw [← NumberField.absNorm_differentIdeal L (𝓞 L), ← hS_prod, map_multiset_prod]
  -- Every Q ∈ S has absNorm Q ≠ 0
  have hdiscr0 : (NumberField.discr L).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L)
  have hQ_ne0 : ∀ n ∈ S.map Ideal.absNorm, n ≠ 0 := by
    intro n hn h0
    subst h0
    have hprod0 : (S.map Ideal.absNorm).prod = 0 := Multiset.prod_eq_zero hn
    exact hdiscr0 (habs_diff.trans hprod0)
  have hfact_sum : (NumberField.discr L).natAbs.factorization p =
      (S.map (fun Q => (Ideal.absNorm Q).factorization p)).sum := by
    rw [habs_diff]
    have hgen : ∀ M : Multiset (Ideal (𝓞 L)), (∀ n ∈ M.map Ideal.absNorm, n ≠ 0) →
        (M.map Ideal.absNorm).prod.factorization p =
          (M.map (fun Q => (Ideal.absNorm Q).factorization p)).sum := by
      intro M
      induction M using Multiset.induction_on with
      | empty => intro _; simp
      | cons Q T ih =>
        intro hM
        simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
        have hQ0 : Ideal.absNorm Q ≠ 0 :=
          hM _ (Multiset.mem_map_of_mem _ (Multiset.mem_cons_self Q T))
        have hT0 : (T.map Ideal.absNorm).prod ≠ 0 :=
          Multiset.prod_ne_zero fun h =>
            hM 0 (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem h) rfl
        rw [Nat.factorization_mul hQ0 hT0, Finsupp.add_apply,
          ih (fun n hn => hM n (by rw [Multiset.map_cons]; exact Multiset.mem_cons_of_mem hn))]
    exact hgen S hQ_ne0
  -- For any prime Q ∈ S, (absNorm Q).factorization p = f if Q ∈ primesOver pZ (𝓞 L), else 0
  have hQ_val : ∀ Q ∈ S, (Ideal.absNorm Q).factorization p =
      if Q ∈ pZ.primesOver (𝓞 L) then f else 0 := by
    intro Q hQ
    have hQprime := UniqueFactorizationMonoid.prime_of_normalized_factor Q hQ
    have hQ_isPrime : Q.IsPrime := (Ideal.prime_iff_isPrime hQprime.ne_zero).mp hQprime
    have hQ_max : Q.IsMaximal := hQ_isPrime.isMaximal hQprime.ne_zero
    -- Q lies over a unique nonzero prime ideal (q) of ℤ
    set qZ : Ideal ℤ := Ideal.comap (algebraMap ℤ (𝓞 L)) Q
    have : qZ.IsPrime := Ideal.IsPrime.comap _
    have : Q.LiesOver qZ := ⟨rfl⟩
    have hqZ0 : qZ ≠ ⊥ := by
      have habs0 : Ideal.absNorm Q ≠ 0 := hQ_ne0 _ (Multiset.mem_map_of_mem _ hQ)
      have hfin : Finite (𝓞 L ⧸ Q) := (Ideal.absNorm_ne_zero_iff Q).mp habs0
      let : Fintype (𝓞 L ⧸ Q) := Fintype.ofFinite (𝓞 L ⧸ Q)
      have hcard_eq : Fintype.card (𝓞 L ⧸ Q) = Ideal.absNorm Q := by
        rw [Ideal.absNorm_apply, Submodule.cardQuot_apply, Nat.card_eq_fintype_card]
      have hzero : (Ideal.absNorm Q : 𝓞 L ⧸ Q) = 0 := by
        rw [← hcard_eq, ← nsmul_one, ← addOrderOf_dvd_iff_nsmul_eq_zero]
        exact addOrderOf_dvd_card
      have hmemQ : ((Ideal.absNorm Q : ℤ) : 𝓞 L) ∈ Q := by
        have : Ideal.Quotient.mk Q ((Ideal.absNorm Q : ℕ) : 𝓞 L) = 0 := by
          simpa using hzero
        simpa using Ideal.Quotient.eq_zero_iff_mem.mp this
      intro hbot
      have hmem : (Ideal.absNorm Q : ℤ) ∈ (⊥ : Ideal ℤ) := by
        rw [← hbot, Ideal.mem_comap]
        simpa using hmemQ
      exact habs0 (Int.natCast_eq_zero.mp (Ideal.mem_bot.mp hmem))
    obtain ⟨q_int, hq_gen⟩ := IsPrincipalIdealRing.principal qZ
    change qZ = Ideal.span {q_int} at hq_gen
    have hq_irred : Irreducible q_int := by
      have hq_pr : Prime q_int := by
        rw [← Ideal.span_singleton_prime (by
          intro h0; subst h0; exact hqZ0 (by rw [hq_gen, Ideal.span_singleton_zero]))]
        rw [← hq_gen]; exact inferInstance
      exact hq_pr.irreducible
    set q : ℕ := q_int.natAbs
    have hq_prime : q.Prime := Int.prime_iff_natAbs_prime.mp hq_irred.prime
    have hqZ_eq : qZ = Ideal.span {(q : ℤ)} := by
      rw [hq_gen, Ideal.span_singleton_eq_span_singleton]
      exact Int.associated_natAbs q_int
    have : Q.LiesOver (Ideal.span {(q : ℤ)}) := by rw [← hqZ_eq]; infer_instance
    have habsQ : Ideal.absNorm Q = q ^ (Ideal.span {(q : ℤ)}).inertiaDeg' Q :=
      Ideal.absNorm_eq_pow_inertiaDeg' Q hq_prime
    split_ifs with hmem
    · have : Q.LiesOver pZ := hmem.2
      have hqp : q = p := by
        have heq : Ideal.span {(q : ℤ)} = Ideal.span {(p : ℤ)} := by
          rw [← hqZ_eq]; exact (Ideal.LiesOver.over (p := pZ) (P := Q)).symm
        have hassoc := Ideal.span_singleton_eq_span_singleton.mp heq
        simpa using Int.associated_iff_natAbs.mp hassoc
      subst hqp
      rw [habsQ, hq_prime.factorization_pow, Finsupp.single_eq_same,
        Ideal.inertiaDeg'_eq_inertiaDeg pZ Q, ← Ideal.inertiaDegIn_eq_inertiaDeg pZ Q (L ≃ₐ[ℚ] L)]
    · have hqp : q ≠ p := by
        intro heq; subst heq
        apply hmem
        exact ⟨hQ_isPrime, ⟨by change pZ = qZ; rw [hqZ_eq]⟩⟩
      rw [habsQ, hq_prime.factorization_pow, Finsupp.single_eq_of_ne hqp.symm]
  -- Count of each P ∈ primesOver pZ (𝓞 L) in S is exactly e - 1
  have hP_count : ∀ P ∈ pZ.primesOver (𝓞 L), Multiset.count P S = e - 1 := by
    intro P hP
    have : P.IsPrime := hP.1
    have : P.LiesOver pZ := hP.2
    have hP0 : P ≠ ⊥ := by
      intro h
      have hmem : (p : ℤ) ∈ Ideal.comap (algebraMap ℤ (𝓞 L)) P :=
        (le_of_eq (Ideal.LiesOver.over (p := pZ) (P := P))) (Ideal.subset_span rfl)
      rw [Ideal.mem_comap, h, Ideal.mem_bot] at hmem
      exact hp.ne_zero (Int.natCast_eq_zero.mp (hinj (by rw [hmem, map_zero])))
    have hPe_eq : P.ramificationIdx ℤ = e :=
      (Ideal.ramificationIdxIn_eq_ramificationIdx pZ P (L ≃ₐ[ℚ] L)).symm
    have hPe_dvd_map : P ^ e ∣ pZ.map (algebraMap ℤ (𝓞 L)) := by
      have hcnt := Ideal.IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count pZ P hmap0
      rw [hPe_eq] at hcnt
      set T := UniqueFactorizationMonoid.normalizedFactors (pZ.map (algebraMap ℤ (𝓞 L)))
      have hTprod : T.prod = pZ.map (algebraMap ℤ (𝓞 L)) :=
        associated_iff_eq.mp (UniqueFactorizationMonoid.prod_normalizedFactors hmap0)
      rw [← hTprod]
      have hrep : Multiset.replicate e P ≤ T := by
        rw [hcnt]; exact Multiset.le_count_iff_replicate_le.mp le_rfl
      rw [← Multiset.prod_replicate]
      exact Multiset.prod_dvd_prod_of_le hrep
    have hdvd_lo : P ^ (e - 1) ∣ differentIdeal ℤ (𝓞 L) :=
      pow_sub_one_dvd_differentIdeal ℤ P e hpZ0 hPe_dvd_map
    have hndvd_hi : ¬ P ^ e ∣ differentIdeal ℤ (𝓞 L) := by
      rw [← hPe_eq]
      exact not_pow_ramificationIdx_dvd_differentIdeal L p hp P (by rw [hPe_eq]; exact htame)
    have hPprime : Prime P := (Ideal.prime_iff_isPrime hP0).mpr inferInstance
    have hcount_iff : ∀ k : ℕ, P ^ k ∣ differentIdeal ℤ (𝓞 L) ↔ k ≤ Multiset.count P S := by
      intro k
      rw [← hS_prod]
      constructor
      · intro hdvd
        obtain ⟨J, hJ⟩ := hdvd
        have hJ0 : J ≠ 0 := by
          intro h0; rw [h0, mul_zero] at hJ; exact hdiff0 (hS_prod ▸ hJ)
        have hrel : Multiset.replicate k P ≤ S := by
          rw [hS_prod] at hJ
          have hnf := UniqueFactorizationMonoid.normalizedFactors_mul (pow_ne_zero k hP0) hJ0
          have hnf_eq : S = UniqueFactorizationMonoid.normalizedFactors (P ^ k) +
              UniqueFactorizationMonoid.normalizedFactors J := by
            simpa [S, ← hJ] using hnf
          rw [hnf_eq]
          have hPnorm : UniqueFactorizationMonoid.normalizedFactors (P ^ k) =
              Multiset.replicate k P := by
            rw [UniqueFactorizationMonoid.normalizedFactors_pow,
              UniqueFactorizationMonoid.normalizedFactors_irreducible hPprime.irreducible]
            simp [normalize_eq, Multiset.nsmul_singleton]
          rw [hPnorm]
          exact Multiset.le_add_right _ _
        exact Multiset.le_count_iff_replicate_le.mpr hrel
      · intro hle
        have hrep : Multiset.replicate k P ≤ S := Multiset.le_count_iff_replicate_le.mp hle
        rw [← Multiset.prod_replicate]
        exact Multiset.prod_dvd_prod_of_le hrep
    have hlo : e - 1 ≤ Multiset.count P S := (hcount_iff (e - 1)).mp hdvd_lo
    have hhi : ¬ e ≤ Multiset.count P S := fun h => hndvd_hi ((hcount_iff e).mpr h)
    omega
  -- Sum over primesOver pZ (𝓞 L)
  have hfin_po : (pZ.primesOver (𝓞 L)).Finite := by
    apply Set.finite_of_ncard_ne_zero
    intro h0
    rw [h0, zero_mul] at hgef
    exact (Module.finrank_pos (R := ℚ) (M := L)).ne hgef
  set F : Finset (Ideal (𝓞 L)) := hfin_po.toFinset
  have hsum_eq : (S.map (fun Q => (Ideal.absNorm Q).factorization p)).sum =
      ∑ P ∈ F, Multiset.count P S * f := by
    have hstep1 : (S.map (fun Q => (Ideal.absNorm Q).factorization p)).sum =
        (S.map (fun Q => if Q ∈ pZ.primesOver (𝓞 L) then f else 0)).sum := by
      congr 1
      exact Multiset.map_congr rfl hQ_val
    rw [hstep1]
    have hstep2 : (S.map (fun Q => if Q ∈ pZ.primesOver (𝓞 L) then f else 0)).sum =
        (S.filter (fun Q => Q ∈ pZ.primesOver (𝓞 L))).card * f := by
      clear hstep1 hQ_val hP_count hfact_sum habs_diff hS_prod
      induction S using Multiset.induction_on with
      | empty => simp
      | cons Q T ih =>
        by_cases hQ : Q ∈ pZ.primesOver (𝓞 L)
        · simp only [Multiset.map_cons, Multiset.sum_cons, if_pos hQ,
            Multiset.filter_cons_of_pos _ hQ, Multiset.card_cons, ih, add_mul, one_mul, add_comm]
        · simp only [Multiset.map_cons, Multiset.sum_cons, if_neg hQ,
            Multiset.filter_cons_of_neg _ hQ, ih, zero_add]
    rw [hstep2]
    have hcard_eq : (S.filter (fun Q => Q ∈ pZ.primesOver (𝓞 L))).card =
        ∑ P ∈ F, Multiset.count P S := by
      clear hstep1 hstep2 hQ_val hP_count hfact_sum habs_diff hS_prod
      induction S using Multiset.induction_on with
      | empty => simp
      | cons Q T ih =>
        by_cases hQ : Q ∈ pZ.primesOver (𝓞 L)
        · have hQF : Q ∈ F := hfin_po.mem_toFinset.mpr hQ
          rw [Multiset.filter_cons_of_pos _ hQ, Multiset.card_cons, ih]
          have hsum : ∑ P ∈ F, Multiset.count P (Q ::ₘ T) =
              (∑ P ∈ F, Multiset.count P T) + ∑ P ∈ F, if P = Q then 1 else 0 := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun P _ => ?_
            by_cases hPQ : P = Q
            · subst hPQ; simp [Multiset.count_cons_self]
            · simp [Multiset.count_cons_of_ne hPQ, hPQ]
          rw [hsum, Finset.sum_ite_eq' F Q (fun _ => 1), if_pos hQF]
        · have hQF : Q ∉ F := fun h => hQ (hfin_po.mem_toFinset.mp h)
          rw [Multiset.filter_cons_of_neg _ hQ, ih]
          refine Finset.sum_congr rfl fun P hP => ?_
          have hne : P ≠ Q := fun h => hQF (h ▸ hP)
          rw [Multiset.count_cons_of_ne hne]
    rw [hcard_eq, Finset.sum_mul]
  rw [hfact_sum, hsum_eq]
  have hsum_const : ∑ P ∈ F, Multiset.count P S * f = F.card * ((e - 1) * f) := by
    have : ∀ P ∈ F, Multiset.count P S * f = (e - 1) * f := fun P hP => by
      rw [hP_count P (hfin_po.mem_toFinset.mp hP)]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
  rw [hsum_const]
  have hFcard : F.card = (pZ.primesOver (𝓞 L)).ncard := by
    rw [Set.ncard_eq_toFinset_card _ hfin_po]
  rw [hFcard]
  calc e * ((pZ.primesOver (𝓞 L)).ncard * ((e - 1) * f))
      = (e - 1) * ((pZ.primesOver (𝓞 L)).ncard * (e * f)) := by ring
    _ = (e - 1) * Module.finrank ℚ L := by rw [hgef]

/-! ### Section 3: Part 2 — Exact Order of `GL_2(F_ℓ)` & Unipotent Inertia -/

/-- Exact cardinality of `GL (Fin 2) (ZMod ℓ)` for a prime `ℓ`: `ℓ * (ℓ - 1)^2 * (ℓ + 1)`. -/
private lemma card_gl2_zmod (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card (GL (Fin 2) (ZMod ℓ)) = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) := by
  have hℓ : ℓ.Prime := Fact.out
  have hℓ2 : 2 ≤ ℓ := hℓ.two_le
  -- Biject GL (Fin 2) (ZMod ℓ) with { M : Matrix (Fin 2) (Fin 2) (ZMod ℓ) | M.det ≠ 0 }
  let S : Finset (Matrix (Fin 2) (Fin 2) (ZMod ℓ)) :=
    Finset.univ.filter (fun M => M.det ≠ 0)
  have hcard_eq : Nat.card (GL (Fin 2) (ZMod ℓ)) = S.card := by
    rw [Nat.card_eq_fintype_card, ← Fintype.card_coe S]
    refine Fintype.card_congr
      { toFun := fun g => ⟨g.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          ((Matrix.isUnit_iff_isUnit_det g.val).mp g.isUnit).ne_zero⟩⟩
        invFun := fun M => Matrix.GeneralLinearGroup.mkOfDetNeZero M.1
          (Finset.mem_filter.mp M.2).2
        left_inv := fun g => by ext i j; rfl
        right_inv := fun M => by ext i j; rfl }
  rw [hcard_eq]
  -- Count matrices [[a, b], [c, d]] with a * d - b * c ≠ 0
  -- Biject S with tuples ((a, c), (b, d)) where (a, c) ≠ (0, 0) and a * d - b * c ≠ 0
  let T : Finset ((ZMod ℓ × ZMod ℓ) × (ZMod ℓ × ZMod ℓ)) :=
    Finset.univ.filter (fun p => p.1.1 * p.2.2 - p.2.1 * p.1.2 ≠ 0)
  have hST : S.card = T.card := by
    refine Finset.card_bij (fun M _ => ((M 0 0, M 1 0), (M 0 1, M 1 1))) ?_ ?_ ?_
    · intro M hM
      simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.det_fin_two] at hM ⊢
      exact hM
    · intro M₁ _ M₂ _ heq
      simp only [Prod.mk.injEq] at heq
      ext i j
      fin_cases i <;> fin_cases j <;> simp [heq]
    · intro p hp
      refine ⟨!![p.1.1, p.2.1; p.1.2, p.2.2], ?_, ?_⟩
      · simp only [S, T, Finset.mem_filter, Finset.mem_univ, true_and, Matrix.det_fin_two] at hp ⊢
        simpa using hp
      · simp
  rw [hST]
  -- Split T by first column v = (a, c)
  have hT_card : T.card = (ℓ ^ 2 - 1) * (ℓ ^ 2 - ℓ) := by
    let V : Finset (ZMod ℓ × ZMod ℓ) := Finset.univ.filter (fun v => v ≠ (0, 0))
    have hVcard : V.card = ℓ ^ 2 - 1 := by
      have h1 : V = Finset.univ.erase (0, 0) := by
        ext v; simp [V]
      rw [h1, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ,
        Fintype.card_prod, ZMod.card, sq]
    have hT_fiber : T.card = ∑ v ∈ V,
        (Finset.univ.filter (fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 ≠ 0)).card := by
      have hT_eq : T = (V.sigma (fun v =>
          Finset.univ.filter (fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 ≠ 0))).map
          ⟨fun x => (x.1, x.2), fun x y h => by cases x; cases y; cases h; rfl⟩ := by
        ext ⟨v, w⟩
        simp only [T, V, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_sigma]
        constructor
        · intro hdet
          refine ⟨⟨v, w⟩, ⟨?_, hdet⟩, rfl⟩
          intro hv0
          dsimp only at hv0
          rw [hv0] at hdet
          simp at hdet
        · rintro ⟨⟨v', w'⟩, ⟨_, hdet⟩, h⟩
          cases h; exact hdet
      rw [hT_eq, Finset.card_map, Finset.card_sigma]
    rw [hT_fiber]
    have hfiber : ∀ v ∈ V,
        (Finset.univ.filter (fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 ≠ 0)).card =
          ℓ ^ 2 - ℓ := by
      intro v hv
      have hv0 : v ≠ (0, 0) := (Finset.mem_filter.mp hv).2
      have hcomp : (Finset.univ.filter (fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 = 0)).card = ℓ := by
        by_cases ha : v.1 ≠ 0
        · -- w.2 = v.1⁻¹ * v.2 * w.1 uniquely determined by w.1
          refine Finset.card_eq_of_bijective
            (fun (t : ℕ) (ht : t < ℓ) => ((t : ZMod ℓ), v.1⁻¹ * ((t : ZMod ℓ) * v.2))) ?_ ?_ ?_
          · intro w hw
            have h0 := (Finset.mem_filter.mp hw).2
            refine ⟨w.1.val, ZMod.val_lt w.1, ?_⟩
            ext
            · exact ZMod.natCast_zmod_val w.1
            · rw [ZMod.natCast_zmod_val]
              have heq : v.1 * w.2 = w.1 * v.2 := sub_eq_zero.mp h0
              rw [← heq, inv_mul_cancel_left₀ ha]
          · intro t ht
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
            rw [mul_inv_cancel_left₀ ha, sub_self]
          · intro t₁ t₂ ht₁ ht₂ heq
            have h1 := congr_arg Prod.fst heq
            have h2 := congr_arg ZMod.val h1
            rwa [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at h2
        · push Not at ha
          have hc : v.2 ≠ 0 := by
            intro hc0; exact hv0 (Prod.ext ha hc0)
          refine Finset.card_eq_of_bijective
            (fun (t : ℕ) (ht : t < ℓ) => (0, (t : ZMod ℓ))) ?_ ?_ ?_
          · intro w hw
            have h0 := (Finset.mem_filter.mp hw).2
            rw [ha, zero_mul, zero_sub, neg_eq_zero, mul_eq_zero] at h0
            have hw1 : w.1 = 0 := h0.resolve_right hc
            refine ⟨w.2.val, ZMod.val_lt w.2, ?_⟩
            ext
            · exact hw1.symm
            · exact ZMod.natCast_zmod_val w.2
          · intro t ht
            simp [ha]
          · intro t₁ t₂ ht₁ ht₂ heq
            have h1 := congr_arg Prod.snd heq
            have h2 := congr_arg ZMod.val h1
            rwa [ZMod.val_natCast_of_lt ht₁, ZMod.val_natCast_of_lt ht₂] at h2
      have htot := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (ZMod ℓ × ZMod ℓ)))
        (p := fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 = 0)
      have huniv : (Finset.univ : Finset (ZMod ℓ × ZMod ℓ)).card = ℓ ^ 2 := by
        rw [Finset.card_univ, Fintype.card_prod, ZMod.card, sq]
      simp only [hcomp, huniv] at htot
      change ℓ + (Finset.univ.filter (fun w : ZMod ℓ × ZMod ℓ => v.1 * w.2 - w.1 * v.2 ≠ 0)).card = ℓ ^ 2 at htot
      omega
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, smul_eq_mul, hVcard]
  rw [hT_card]
  have h1 : ℓ ^ 2 - 1 = (ℓ - 1) * (ℓ + 1) := by
    zify [show 1 ≤ ℓ by omega, show 1 ≤ ℓ ^ 2 by nlinarith]
    ring
  have h2 : ℓ ^ 2 - ℓ = ℓ * (ℓ - 1) := by
    zify [show 1 ≤ ℓ by omega, show ℓ ≤ ℓ ^ 2 by nlinarith]
    ring
  rw [h1, h2]
  ring

/-- Part 2: Exact order of `GL_2(F_ℓ)` and unipotent inertia subgroup divisibility. -/
private lemma part2_gl2 (ℓ : ℕ) [Fact ℓ.Prime] :
    Nat.card (GL (Fin 2) (ZMod ℓ)) = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
    ∃ u : GL (Fin 2) (ZMod ℓ),
      orderOf u = ℓ ∧
      ∀ (G : Subgroup (GL (Fin 2) (ZMod ℓ))) (g : GL (Fin 2) (ZMod ℓ)),
        g * u * g⁻¹ ∈ G →
        ℓ ∣ Nat.card G ∧ (Nat.card G / ℓ) * (ℓ - 1) ∣ (ℓ - 1) ^ 3 * (ℓ + 1) := by
  have hℓ : ℓ.Prime := Fact.out
  have hcard := card_gl2_zmod ℓ
  refine ⟨hcard, ?_⟩
  -- Construct u = [[1, 1], [0, 1]] ∈ GL_2(F_ℓ)
  let uMat : Matrix (Fin 2) (Fin 2) (ZMod ℓ) := !![1, 1; 0, 1]
  have huDet : uMat.det ≠ 0 := by
    simp [uMat, Matrix.det_fin_two]
  let u : GL (Fin 2) (ZMod ℓ) := Matrix.GeneralLinearGroup.mkOfDetNeZero uMat huDet
  have hu_pow : ∀ k : ℕ, (u ^ k : GL (Fin 2) (ZMod ℓ)).val = !![1, (k : ZMod ℓ); 0, 1] := by
    intro k
    induction k with
    | zero =>
      ext i j; fin_cases i <;> fin_cases j <;> simp
    | succ n ih =>
      rw [pow_succ, Units.val_mul, ih]
      ext i j
      fin_cases i <;> fin_cases j <;> simp [u, uMat, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
  have hu_ord : orderOf u = ℓ := by
    refine orderOf_eq_prime ?_ ?_
    · ext i j
      rw [hu_pow ℓ, ZMod.natCast_self]
      fin_cases i <;> fin_cases j <;> simp
    · intro h1
      have h01 := congr_arg (fun g : GL (Fin 2) (ZMod ℓ) => g.val 0 1) h1
      simp [u, uMat] at h01
  refine ⟨u, hu_ord, fun G g hg => ?_⟩
  have hconj_ord : orderOf (g * u * g⁻¹) = ℓ := by
    have : MulAut.conj g u = g * u * g⁻¹ := rfl
    rw [← this, MulEquiv.orderOf_eq, hu_ord]
  have hsub_ord : orderOf (⟨g * u * g⁻¹, hg⟩ : G) = ℓ := by
    rw [Subgroup.orderOf_mk, hconj_ord]
  have hℓ_dvd_G : ℓ ∣ Nat.card G := by
    have h1 := orderOf_dvd_natCard (⟨g * u * g⁻¹, hg⟩ : G)
    rwa [hsub_ord] at h1
  have hG_dvd : Nat.card G ∣ ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) := by
    rw [← hcard]
    exact Subgroup.card_subgroup_dvd_card G
  refine ⟨hℓ_dvd_G, ?_⟩
  have hdiv_dvd : Nat.card G / ℓ ∣ (ℓ - 1) ^ 2 * (ℓ + 1) := by
    obtain ⟨m, hm⟩ := hℓ_dvd_G
    rw [hm, Nat.mul_div_cancel_left _ hℓ.pos]
    rw [hm, mul_assoc ℓ] at hG_dvd
    exact (Nat.mul_dvd_mul_iff_left hℓ.pos).mp hG_dvd
  have hmul_dvd := Nat.mul_dvd_mul_right hdiv_dvd (ℓ - 1)
  simpa [pow_succ, mul_assoc, mul_left_comm, mul_comm] using hmul_dvd

/-! ### Section 4: Part 3 — Exact Prime-to-`ℓ` Discriminant Formula & Sharp Bound -/

/-- Prime factorization of `primeToPart n ℓ` at any prime `p`. -/
private lemma factorization_primeToPart (n ℓ p : ℕ) (hn : n ≠ 0) :
    (primeToPart n ℓ).factorization p = if p = ℓ then 0 else n.factorization p := by
  unfold primeToPart
  have hne : ∀ q ∈ n.primeFactors.erase ℓ, q ^ (n.factorization q) ≠ 0 := fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors.erase ℓ,
      (q ^ (n.factorization q)).factorization p =
        if q = p then n.factorization p else 0 := fun q hq => by
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)
    rw [hqp.factorization_pow, Finsupp.single_apply]
    split_ifs with h
    · subst h; rfl
    · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  by_cases hpeq : p = ℓ
  · rw [if_pos hpeq, if_neg (by simp [hpeq])]
  · rw [if_neg hpeq]
    by_cases hmem : p ∈ n.primeFactors.erase ℓ
    · rw [if_pos hmem]
    · rw [if_neg hmem]
      by_cases hp : p.Prime
      · by_cases hdvd : p ∣ n
        · exfalso
          exact hmem (Finset.mem_erase.mpr ⟨hpeq, Nat.mem_primeFactors.mpr ⟨hp, hdvd, hn⟩⟩)
        · exact (Nat.factorization_eq_zero_of_not_dvd hdvd).symm
      · exact (Nat.factorization_eq_zero_of_not_prime n hp).symm

/-- `primeToPart n ℓ` is nonzero whenever `n ≠ 0`. -/
private lemma primeToPart_ne_zero (n ℓ : ℕ) : primeToPart n ℓ ≠ 0 := by
  unfold primeToPart
  exact Finset.prod_ne_zero_iff.mpr fun q hq =>
    pow_ne_zero _ (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hq)).ne_zero

/-- `semistableArtinConductor Δ_E ℓ` is nonzero. -/
private lemma semistableArtinConductor_ne_zero (Δ_E : ℤ) (ℓ : ℕ) :
    semistableArtinConductor Δ_E ℓ ≠ 0 := by
  unfold semistableArtinConductor
  exact Finset.prod_ne_zero_iff.mpr fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero

/-- Prime factorization of `semistableArtinConductor Δ_E ℓ` at any prime `p`. -/
private lemma factorization_semistableArtinConductor (Δ_E : ℤ) (hΔE : Δ_E ≠ 0) (ℓ p : ℕ) :
    (semistableArtinConductor Δ_E ℓ).factorization p =
      if p.Prime ∧ p ≠ ℓ ∧ p ∣ Δ_E.natAbs ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization p then 1 else 0 := by
  unfold semistableArtinConductor
  set F := Δ_E.natAbs.primeFactors.filter (fun q => q ≠ ℓ ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization q)
  have hne : ∀ q ∈ F, q ≠ 0 := fun q hq =>
    (Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ F, q.factorization p = if q = p then 1 else 0 := fun q hq => by
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors (Finset.mem_filter.mp hq).1
    rw [hqp.factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hiff : p ∈ F ↔ p.Prime ∧ p ≠ ℓ ∧ p ∣ Δ_E.natAbs ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization p := by
    have hna0 : Δ_E.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔE
    simp only [F, Finset.mem_filter, Nat.mem_primeFactors]
    tauto
  by_cases h : p ∈ F
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun hc => h (hiff.mpr hc))]

/-- `radical n` is nonzero and `radical n ∣ n`. -/
private lemma radical_ne_zero (n : ℕ) : radical n ≠ 0 := by
  unfold radical
  exact Finset.prod_ne_zero_iff.mpr fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero

private lemma radical_dvd (n : ℕ) (hn : n ≠ 0) : radical n ∣ n := by
  have hrad0 : radical n ≠ 0 := radical_ne_zero n
  rw [← Nat.factorization_le_iff_dvd hrad0 hn]
  intro p
  unfold radical
  have hne : ∀ q ∈ n.primeFactors, q ≠ 0 := fun q hq => (Nat.prime_of_mem_primeFactors hq).ne_zero
  rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
  have hterm : ∀ q ∈ n.primeFactors, q.factorization p = if q = p then 1 else 0 := fun q hq => by
    rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  split_ifs with hmem
  · exact Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hmem) hn
      (Nat.dvd_of_mem_primeFactors hmem)
  · exact Nat.zero_le _

private lemma primeToPart_dvd (n ℓ : ℕ) (hn : n ≠ 0) : primeToPart n ℓ ∣ n := by
  rw [← Nat.factorization_le_iff_dvd (primeToPart_ne_zero n ℓ) hn]
  intro p
  rw [factorization_primeToPart n ℓ p hn]
  split_ifs <;> simp

private lemma semistableArtinConductor_dvd_radical_primeToPart (Δ_E : ℤ) (hΔE : Δ_E ≠ 0) (ℓ : ℕ) :
    semistableArtinConductor Δ_E ℓ ∣ radical (primeToPart Δ_E.natAbs ℓ) := by
  have hna0 : Δ_E.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔE
  have hpt0 : primeToPart Δ_E.natAbs ℓ ≠ 0 := primeToPart_ne_zero Δ_E.natAbs ℓ
  rw [← Nat.factorization_le_iff_dvd (semistableArtinConductor_ne_zero Δ_E ℓ) (radical_ne_zero _)]
  intro p
  rw [factorization_semistableArtinConductor Δ_E hΔE ℓ p]
  split_ifs with hp
  · rcases hp with ⟨hp_prime, hp_ne, hp_dvd, _⟩
    have hp_mem : p ∈ (primeToPart Δ_E.natAbs ℓ).primeFactors := by
      refine Nat.mem_primeFactors.mpr ⟨hp_prime, ?_, hpt0⟩
      have hpos : 0 < (primeToPart Δ_E.natAbs ℓ).factorization p := by
        rw [factorization_primeToPart Δ_E.natAbs ℓ p hna0, if_neg hp_ne]
        exact hp_prime.factorization_pos_of_dvd hna0 hp_dvd
      exact (hp_prime.dvd_iff_one_le_factorization hpt0).mpr hpos
    unfold radical
    have hne : ∀ q ∈ (primeToPart Δ_E.natAbs ℓ).primeFactors, q ≠ 0 := fun q hq =>
      (Nat.prime_of_mem_primeFactors hq).ne_zero
    rw [Nat.factorization_prod hne, Finsupp.finsetSum_apply]
    have hterm : ∀ q ∈ (primeToPart Δ_E.natAbs ℓ).primeFactors,
        q.factorization p = if q = p then 1 else 0 := fun q hq => by
      rw [(Nat.prime_of_mem_primeFactors hq).factorization, Finsupp.single_apply]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq', if_pos hp_mem]
  · exact Nat.zero_le _

/-- Part 3: Exact prime-to-`ℓ` discriminant formula and sharp polynomial bound for
the `ℓ`-division field of a semistable elliptic curve. -/
private lemma part3_division_field_discr
    (ℓ : ℕ) [Fact ℓ.Prime] (L : Type) [Field L] [NumberField L] [IsGalois ℚ L]
    (ρ : (L ≃ₐ[ℚ] L) →* GL (Fin 2) (ZMod ℓ)) (hρ : Function.Injective ρ)
    (Δ_E : ℤ) (hΔE : Δ_E ≠ 0)
    (htate : ∀ p : ℕ, p.Prime → p ≠ ℓ →
      (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) =
        if p ∣ Δ_E.natAbs ∧ ¬ ℓ ∣ Δ_E.natAbs.factorization p then ℓ else 1) :
    let Δ := primeToPart (NumberField.discr L).natAbs ℓ
    let N_ρ := semistableArtinConductor Δ_E ℓ
    let Δ_E_primeTo := primeToPart Δ_E.natAbs ℓ
    let d := Module.finrank ℚ L
    d ∣ ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
    (N_ρ ≠ 1 → ℓ ∣ d) ∧
    Δ ^ ℓ = N_ρ ^ ((ℓ - 1) * d) ∧
    Δ ∣ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
    (∀ X : ℕ, Δ_E.natAbs ≤ X →
      Δ ≤ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
      (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤
        Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
      Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤ X ^ ((ℓ - 1) ^ 3 * (ℓ + 1))) ∧
    (Function.Surjective ρ →
      d = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧
      Δ = N_ρ ^ ((ℓ - 1) ^ 3 * (ℓ + 1))) := by
  intro Δ N_ρ Δ_E_primeTo d
  have hℓ : ℓ.Prime := Fact.out
  have hdiscr0 : (NumberField.discr L).natAbs ≠ 0 :=
    Int.natAbs_ne_zero.mpr (NumberField.discr_ne_zero L)
  have hΔ0 : Δ ≠ 0 := primeToPart_ne_zero _ ℓ
  have hNρ0 : N_ρ ≠ 0 := semistableArtinConductor_ne_zero Δ_E ℓ
  have hna0 : Δ_E.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hΔE
  -- 1. d ∣ |GL_2(F_ℓ)| = ℓ * (ℓ - 1)^2 * (ℓ + 1)
  have hd_eq_range : d = Nat.card ρ.range := by
    have hcard_gal : Nat.card (L ≃ₐ[ℚ] L) = d := IsGalois.card_aut_eq_finrank ℚ L
    rw [← hcard_gal]
    exact Nat.card_congr (Equiv.ofBijective ρ.rangeRestrict
      ⟨fun a b h => hρ (congr_arg Subtype.val h), ρ.rangeRestrict_surjective⟩)
  have hd_dvd : d ∣ ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) := by
    rw [hd_eq_range, ← card_gl2_zmod ℓ]
    exact Subgroup.card_subgroup_dvd_card ρ.range
  -- 2. N_ρ ≠ 1 → ℓ ∣ d
  have hNρ_dvd_d : N_ρ ≠ 1 → ℓ ∣ d := by
    intro hne1
    obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hne1
    have hp_pos : 0 < N_ρ.factorization p := hp_prime.factorization_pos_of_dvd hNρ0 hp_dvd
    rw [factorization_semistableArtinConductor Δ_E hΔE ℓ p] at hp_pos
    split_ifs at hp_pos with hcond
    · rcases hcond with ⟨_, hp_ne, hp_dvdE, hp_ndvd⟩
      have he_eq : (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) = ℓ := by
        rw [htate p hp_prime hp_ne, if_pos ⟨hp_dvdE, hp_ndvd⟩]
      have htame : ¬ p ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) := by
        rw [he_eq]
        intro hdvd
        exact hp_ne ((Nat.prime_dvd_prime_iff_eq hp_prime hℓ).mp hdvd)
      have h1 := (part1_tame_discr L p hp_prime htame).1
      rwa [he_eq] at h1
    · omega
  -- 3. Δ ^ ℓ = N_ρ ^ ((ℓ - 1) * d) via prime factorization equality
  have hpow_eq : Δ ^ ℓ = N_ρ ^ ((ℓ - 1) * d) := by
    apply Nat.eq_of_factorization_eq (pow_ne_zero ℓ hΔ0) (pow_ne_zero _ hNρ0)
    intro p
    rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul]
    rw [factorization_primeToPart _ ℓ p hdiscr0,
      factorization_semistableArtinConductor Δ_E hΔE ℓ p]
    by_cases hp_prime : p.Prime
    · by_cases hp_eq : p = ℓ
      · simp [hp_eq]
      · rw [if_neg hp_eq]
        have he_eq := htate p hp_prime hp_eq
        split_ifs at he_eq with hcond
        · have htame : ¬ p ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) := by
            rw [he_eq]
            intro hdvd
            exact hp_eq ((Nat.prime_dvd_prime_iff_eq hp_prime hℓ).mp hdvd)
          have h1 := (part1_tame_discr L p hp_prime htame).2
          rw [he_eq] at h1
          rw [if_pos ⟨hp_prime, hp_eq, hcond.1, hcond.2⟩, mul_one]
          exact h1
        · have htame : ¬ p ∣ (Ideal.span {(p : ℤ)}).ramificationIdxIn (𝓞 L) := by
            rw [he_eq]; exact hp_prime.not_dvd_one
          have h1 := (part1_tame_discr L p hp_prime htame).2
          rw [he_eq, Nat.sub_self, one_mul, zero_mul] at h1
          rw [if_neg (fun hc => hcond ⟨hc.2.2.1, hc.2.2.2⟩), h1, mul_zero, mul_zero]
    · have h0 : (NumberField.discr L).natAbs.factorization p = 0 :=
        Nat.factorization_eq_zero_of_not_prime _ hp_prime
      simp [hp_prime, h0]
  -- 4. Δ ∣ (radical Δ_E_primeTo) ^ ((ℓ - 1)^3 * (ℓ + 1))
  have hΔ_dvd_rad : Δ ∣ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) := by
    by_cases hN1 : N_ρ = 1
    · rw [hN1, one_pow] at hpow_eq
      have hΔ1 : Δ = 1 := by
        by_contra hne
        have hgt : 1 < Δ := by omega
        have : 1 < Δ ^ ℓ := one_lt_pow₀ hgt hℓ.ne_zero
        omega
      rw [hΔ1]; exact one_dvd _
    · have hℓd : ℓ ∣ d := hNρ_dvd_d hN1
      have hΔ_eq : Δ = N_ρ ^ ((d / ℓ) * (ℓ - 1)) := by
        apply Nat.pow_left_injective hℓ.ne_zero
        dsimp only
        rw [hpow_eq, ← pow_mul]
        congr 1
        have hm := Nat.mul_div_cancel' hℓd
        calc (ℓ - 1) * d = (ℓ - 1) * (ℓ * (d / ℓ)) := by rw [hm]
          _ = (d / ℓ) * (ℓ - 1) * ℓ := by ring
      have hexp_le : (d / ℓ) * (ℓ - 1) ≤ (ℓ - 1) ^ 3 * (ℓ + 1) := by
        have hdiv_dvd : d / ℓ ∣ (ℓ - 1) ^ 2 * (ℓ + 1) := by
          obtain ⟨m, hm⟩ := hℓd
          rw [hm, Nat.mul_div_cancel_left _ hℓ.pos]
          rw [hm, mul_assoc ℓ] at hd_dvd
          exact (Nat.mul_dvd_mul_iff_left hℓ.pos).mp hd_dvd
        have hpos : 0 < (ℓ - 1) ^ 2 * (ℓ + 1) := by
          have := hℓ.two_le
          exact Nat.mul_pos (pow_pos (by omega) 2) (by omega)
        have hle := Nat.le_of_dvd hpos hdiv_dvd
        calc (d / ℓ) * (ℓ - 1) ≤ ((ℓ - 1) ^ 2 * (ℓ + 1)) * (ℓ - 1) :=
              Nat.mul_le_mul_right _ hle
          _ = (ℓ - 1) ^ 3 * (ℓ + 1) := by ring
      rw [hΔ_eq]
      have h1 : N_ρ ^ ((d / ℓ) * (ℓ - 1)) ∣ N_ρ ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) :=
        pow_dvd_pow N_ρ hexp_le
      have h2 : N_ρ ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∣ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) :=
        pow_dvd_pow_of_dvd (semistableArtinConductor_dvd_radical_primeToPart Δ_E hΔE ℓ) _
      exact h1.trans h2
  -- 5. Chain of inequalities for any X ≥ Δ_E.natAbs
  have hineq : ∀ X : ℕ, Δ_E.natAbs ≤ X →
      Δ ≤ (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
      (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤
        Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ∧
      Δ_E_primeTo ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) ≤ X ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) := by
    intro X hX
    have hrad_pos : 0 < (radical Δ_E_primeTo) ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) :=
      Nat.pos_of_ne_zero (pow_ne_zero _ (radical_ne_zero _))
    have hpt_pos : 0 < Δ_E_primeTo := Nat.pos_of_ne_zero (primeToPart_ne_zero _ ℓ)
    have hrad_le_pt : radical Δ_E_primeTo ≤ Δ_E_primeTo :=
      Nat.le_of_dvd hpt_pos (radical_dvd _ (primeToPart_ne_zero _ ℓ))
    have hpt_le_na : Δ_E_primeTo ≤ Δ_E.natAbs :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero hna0) (primeToPart_dvd _ ℓ hna0)
    exact ⟨Nat.le_of_dvd hrad_pos hΔ_dvd_rad,
      Nat.pow_le_pow_left hrad_le_pt _,
      Nat.pow_le_pow_left (hpt_le_na.trans hX) _⟩
  -- 6. Sharpness when ρ is surjective
  have hsurj : Function.Surjective ρ →
      d = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) ∧ Δ = N_ρ ^ ((ℓ - 1) ^ 3 * (ℓ + 1)) := by
    intro hsurjρ
    have hd_full : d = ℓ * (ℓ - 1) ^ 2 * (ℓ + 1) := by
      have hcard_gal : Nat.card (L ≃ₐ[ℚ] L) = d := IsGalois.card_aut_eq_finrank ℚ L
      rw [← hcard_gal, ← card_gl2_zmod ℓ]
      exact Nat.card_congr (Equiv.ofBijective ρ ⟨hρ, hsurjρ⟩)
    refine ⟨hd_full, ?_⟩
    apply Nat.pow_left_injective hℓ.ne_zero
    dsimp only
    rw [hpow_eq, hd_full, ← pow_mul]
    congr 1
    ring
  exact ⟨hd_dvd, hNρ_dvd_d, hpow_eq, hΔ_dvd_rad, hineq, hsurj⟩

end OMA.S_mo_445386

theorem OMA.solution : type_of% @OMA.S_mo_445386.main :=
  ⟨OMA.S_mo_445386.part1_tame_discr,
    OMA.S_mo_445386.part2_gl2,
    OMA.S_mo_445386.part3_division_field_discr⟩

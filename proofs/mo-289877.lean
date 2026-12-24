import OMAStatements.S_mo_289877

section Proof

open CategoryTheory OMA.S_mo_289877

/-- A nonzero element spans a nonzero submodule. -/
private lemma span_singleton_ne_bot {R M : Type} [Ring R] [AddCommGroup M] [Module R M]
    {x : M} (hx : x ≠ 0) : R ∙ x ≠ ⊥ := by
  intro h
  have : x ∈ (⊥ : Submodule R M) := h ▸ Submodule.mem_span_singleton_self x
  exact hx ((Submodule.mem_bot R).mp this)

/-- Retract of an injective module is injective. -/
private lemma injective_of_retract {R : Type} [Ring R] {M E : Type}
    [AddCommGroup M] [Module R M] [AddCommGroup E] [Module R E]
    [Module.Injective R E] (i : M →ₗ[R] E) (r : E →ₗ[R] M) (hr : ∀ x, r (i x) = x) :
    Module.Injective R M := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h, hh⟩ := Module.Injective.out f hf (i.comp g)
  refine ⟨r.comp h, fun x => ?_⟩
  simp only [LinearMap.comp_apply, hh x, hr]

/-- Product of two injective modules is injective. -/
private lemma injective_prod {R : Type} [Ring R] {E₁ E₂ : Type}
    [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
    [Module.Injective R E₁] [Module.Injective R E₂] :
    Module.Injective R (E₁ × E₂) := by
  constructor
  intro X Y _ _ _ _ f hf g
  obtain ⟨h₁, hh₁⟩ := Module.Injective.out f hf ((LinearMap.fst R E₁ E₂).comp g)
  obtain ⟨h₂, hh₂⟩ := Module.Injective.out f hf ((LinearMap.snd R E₁ E₂).comp g)
  refine ⟨h₁.prod h₂, fun x => ?_⟩
  ext
  · exact hh₁ x
  · exact hh₂ x

/-- Inside an injective module `E`, every submodule `T` extends to an injective submodule `I`
containing `T` as an essential submodule (proved via Zorn's lemma + retraction). -/
private lemma exists_essential_injective_submodule {R : Type} [Ring R] {E : Type}
    [AddCommGroup E] [Module R E] [Module.Injective R E] (T : Submodule R E) :
    ∃ I : Submodule R E, T ≤ I ∧
      (∀ N : Submodule R E, N ≤ I → N ≠ ⊥ → N ⊓ T ≠ ⊥) ∧
      Module.Injective R I := by
  let S : Set (Submodule R E) :=
    {K | T ≤ K ∧ ∀ N : Submodule R E, N ≤ K → N ≠ ⊥ → N ⊓ T ≠ ⊥}
  have hT_mem : T ∈ S := by
    refine ⟨le_rfl, fun N hN hN0 => ?_⟩
    rwa [inf_eq_left.mpr hN]
  have hchain : ∀ c ⊆ S, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ S, ∀ K ∈ c, K ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ⟨(hc hy).1.trans (le_sSup hy), ?_⟩, fun K hK => le_sSup hK⟩
    intro N hN hN0
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hN0
    have hxU : x ∈ sSup c := hN hxN
    rw [Submodule.mem_sSup_of_directed hne hch.directedOn] at hxU
    obtain ⟨K, hKc, hxK⟩ := hxU
    have hspan_le : R ∙ x ≤ K := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxK)
    have hspan_ne : R ∙ x ≠ ⊥ := span_singleton_ne_bot hx0
    have hhit := (hc hKc).2 (R ∙ x) hspan_le hspan_ne
    intro hbot
    apply hhit
    have hle : R ∙ x ≤ N := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hxN)
    exact le_bot_iff.mp (hbot ▸ inf_le_inf_right T hle)
  obtain ⟨I, _, hImax⟩ := zorn_le_nonempty₀ S hchain T hT_mem
  have hIS : I ∈ S := hImax.prop
  -- Pick a maximal complement C with I ⊓ C = ⊥
  let Scomp : Set (Submodule R E) := {C | I ⊓ C = ⊥}
  have hbot_mem : (⊥ : Submodule R E) ∈ Scomp := inf_bot_eq I
  have hchainC : ∀ c ⊆ Scomp, IsChain (· ≤ ·) c → ∀ y ∈ c, ∃ ub ∈ Scomp, ∀ C ∈ c, C ≤ ub := by
    intro c hc hch y hy
    have hne : c.Nonempty := ⟨y, hy⟩
    refine ⟨sSup c, ?_, fun C hC => le_sSup hC⟩
    show I ⊓ sSup c = ⊥
    rw [eq_bot_iff]
    intro x ⟨hxI, hxU⟩
    change x ∈ sSup c at hxU
    rw [Submodule.mem_sSup_of_directed hne hch.directedOn] at hxU
    obtain ⟨C, hCc, hxC⟩ := hxU
    have hmem : x ∈ I ⊓ C := ⟨hxI, hxC⟩
    have hIC : I ⊓ C = ⊥ := hc hCc
    rwa [hIC] at hmem
  obtain ⟨C, _, hCmax⟩ := zorn_le_nonempty₀ Scomp hchainC ⊥ hbot_mem
  have hCS : I ⊓ C = ⊥ := hCmax.prop
  let q : I →ₗ[R] (E ⧸ C) := C.mkQ.comp I.subtype
  have hq_inj : Function.Injective q := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro x hx
    change C.mkQ x.1 = 0 at hx
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at hx
    have hmem : x.1 ∈ I ⊓ C := ⟨x.2, hx⟩
    rw [hCS] at hmem
    exact Subtype.ext hmem
  have hq_ess : ∀ M : Submodule R (E ⧸ C), M ≠ ⊥ → M ⊓ LinearMap.range q ≠ ⊥ := by
    intro M hM
    let M' : Submodule R E := M.comap C.mkQ
    have hC_le : C ≤ M' := by
      intro x hx
      show C.mkQ x ∈ M
      rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero C).mpr hx]
      exact M.zero_mem
    have hC_lt : C < M' := by
      refine lt_of_le_of_ne hC_le ?_
      intro heq
      apply hM
      rw [eq_bot_iff]
      intro y hy
      obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective C y
      have hxM' : x ∈ M' := hy
      rw [← heq] at hxM'
      exact (Submodule.Quotient.mk_eq_zero C).mpr hxM'
    have hIC_ne : I ⊓ M' ≠ ⊥ := by
      intro hbot
      exact ne_of_lt hC_lt (hCmax.eq_of_le hbot hC_le)
    obtain ⟨x, ⟨hxI, hxM'⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp hIC_ne
    rw [Submodule.ne_bot_iff]
    refine ⟨C.mkQ x, ⟨hxM', ⟨⟨x, hxI⟩, rfl⟩⟩, ?_⟩
    intro h0
    have hxC : x ∈ C := (Submodule.Quotient.mk_eq_zero C).mp h0
    have hmem : x ∈ I ⊓ C := ⟨hxI, hxC⟩
    rw [hCS] at hmem
    exact hx0 hmem
  obtain ⟨g, hg⟩ := Module.Injective.out q hq_inj I.subtype
  have hI_le_g : I ≤ LinearMap.range g := by
    intro x hx
    exact ⟨q ⟨x, hx⟩, hg ⟨x, hx⟩⟩
  have hg_mem : LinearMap.range g ∈ S := by
    refine ⟨hIS.1.trans hI_le_g, fun N hN hN0 => ?_⟩
    have hNc : N.comap g ≠ ⊥ := by
      obtain ⟨y, hyN, hy0⟩ := (Submodule.ne_bot_iff N).mp hN0
      obtain ⟨z, rfl⟩ := hN hyN
      rw [Submodule.ne_bot_iff]
      exact ⟨z, hyN, fun hz => hy0 (by rw [hz, map_zero])⟩
    obtain ⟨w, ⟨hwN, ⟨x, rfl⟩⟩, hw0⟩ := (Submodule.ne_bot_iff _).mp (hq_ess (N.comap g) hNc)
    have hgx : g (q x) = x.1 := hg x
    have hxN : x.1 ∈ N := by
      change g (q x) ∈ N at hwN
      rwa [hgx] at hwN
    have hx0 : x.1 ≠ 0 := fun h => hw0 (by
      have : x = 0 := Subtype.ext h
      rw [this, map_zero])
    have hNI_ne : N ⊓ I ≠ ⊥ := by
      rw [Submodule.ne_bot_iff]
      exact ⟨x.1, ⟨hxN, x.2⟩, hx0⟩
    have hhit := hIS.2 (N ⊓ I) inf_le_right hNI_ne
    intro hbot
    apply hhit
    rw [inf_assoc, inf_eq_right.mpr hIS.1]
    exact hbot
  have hI_eq_g : I = LinearMap.range g := hImax.eq_of_le hg_mem hI_le_g
  let r : E →ₗ[R] I :=
    { toFun := fun x => ⟨g (C.mkQ x), hI_eq_g ▸ ⟨C.mkQ x, rfl⟩⟩
      map_add' := fun x y => Subtype.ext (by simp [map_add])
      map_smul' := fun a x => Subtype.ext (by simp [map_smul]) }
  have hr : ∀ x : I, r (I.subtype x) = x := fun x => Subtype.ext (hg x)
  exact ⟨I, hIS.1, hIS.2, injective_of_retract I.subtype r hr⟩

/-- Over a commutative Artinian ring `R`, the injective hull of a simple module `R ⧸ m` is
finitely generated over `R`. -/
private lemma exists_fg_injective_hull_comm {R : Type} [CommRing R] [IsArtinianRing R]
    (m : Ideal R) [m.IsMaximal] :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module R E),
      Module.Finite R E ∧ Module.Injective R E ∧
        ∃ e₀ : E, e₀ ≠ 0 ∧ ∀ x ∈ m, x • e₀ = 0 := by
  have : IsNoetherianRing R := inferInstance
  obtain ⟨pres⟩ := EnoughInjectives.presentation (ModuleCat.of R (R ⧸ m))
  have : Module.Injective R pres.J :=
    (Module.injective_iff_injective_object R pres.J).mpr pres.injective
  have hf_inj : Function.Injective pres.f.hom :=
    (ModuleCat.mono_iff_injective pres.f).mp pres.mono
  let e₀ : pres.J := pres.f.hom (Ideal.Quotient.mk m 1)
  have he₀_ne : e₀ ≠ 0 := by
    intro h
    have h1 : (Ideal.Quotient.mk m 1 : R ⧸ m) = 0 := hf_inj (by simpa [e₀] using h)
    rw [Ideal.Quotient.eq_zero_iff_mem] at h1
    exact (inferInstance : m.IsMaximal).ne_top (Ideal.eq_top_of_isUnit_mem m h1 isUnit_one)
  have hm_e₀ : ∀ x ∈ m, x • e₀ = 0 := by
    intro x hx
    change x • pres.f.hom (Ideal.Quotient.mk m 1) = 0
    rw [← map_smul]
    have hmk : x • (Ideal.Quotient.mk m 1 : R ⧸ m) = Ideal.Quotient.mk m x := by
      rw [Algebra.smul_def, map_one, mul_one]; rfl
    rw [hmk, (Ideal.Quotient.eq_zero_iff_mem).mpr hx, map_zero]
  let T : Submodule R pres.J := R ∙ e₀
  obtain ⟨I, hTI, hIess, hIinj⟩ := exists_essential_injective_submodule T
  -- Show m^n stabilizes and annihilates I
  have hstab : ∃ n : ℕ, m ^ (n + 1) = m ^ n := by
    let S_pows : Set (Submodule R R) := Set.range (fun n : ℕ => (m ^ n : Submodule R R))
    have hne : S_pows.Nonempty := ⟨m ^ 0, 0, rfl⟩
    obtain ⟨J, ⟨n, rfl⟩, hJmin⟩ := IsArtinian.set_has_minimal S_pows hne
    refine ⟨n, le_antisymm (Ideal.pow_le_pow_right (Nat.le_succ n)) ?_⟩
    by_contra hnot
    have hlt : m ^ (n + 1) < m ^ n := lt_of_le_of_ne (Ideal.pow_le_pow_right (Nat.le_succ n))
      (fun h => hnot (le_of_eq h.symm))
    exact hJmin (m ^ (n + 1)) ⟨n + 1, rfl⟩ hlt
  obtain ⟨n, hn⟩ := hstab
  have hn_pos : 1 ≤ n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    rw [hn0, pow_one, pow_zero] at hn
    exact (inferInstance : m.IsMaximal).ne_top (by simpa [Ideal.one_eq_top] using hn)
  have hpow_const : ∀ k : ℕ, m ^ (n + k) = m ^ n := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [← Nat.add_assoc, pow_succ, ih, ← pow_succ, hn]
  have hle_mul : m ^ n ≤ (m ^ n) • (m ^ n) := by
    rw [smul_eq_mul, ← pow_add, hpow_const n]
  have hfg_mn : (m ^ n : Submodule R R).FG := IsNoetherian.noetherian (m ^ n)
  obtain ⟨r, hr_sub, hr_ann⟩ :=
    Submodule.exists_sub_one_mem_and_smul_eq_zero_of_fg_of_le_smul (m ^ n) (m ^ n) hfg_mn hle_mul
  let u : R := 1 - r
  have hu_mem : u ∈ m ^ n := by
    have : -(r - 1) ∈ m ^ n := (m ^ n).neg_mem hr_sub
    simpa [u] using this
  have hu_mul : ∀ a ∈ m ^ n, u * a = a := by
    intro a ha
    have hra : r * a = 0 := hr_ann a ha
    calc u * a = (1 - r) * a := rfl
      _ = a - r * a := by ring
      _ = a := by rw [hra, sub_zero]
  have hu_idem : u * u = u := hu_mul u hu_mem
  have hu_in_m : u ∈ m := Ideal.pow_le_self (by omega : n ≠ 0) hu_mem
  have he₀_in_N : ∀ N : Submodule R pres.J, N ≤ I → N ≠ ⊥ → e₀ ∈ N := by
    intro N hNI hN0
    obtain ⟨y, ⟨hyN, hyT⟩, hy0⟩ := (Submodule.ne_bot_iff _).mp (hIess N hNI hN0)
    change y ∈ R ∙ e₀ at hyT
    rw [Submodule.mem_span_singleton] at hyT
    obtain ⟨c, rfl⟩ := hyT
    have hc : c ∉ m := fun hcm => hy0 (hm_e₀ c hcm)
    obtain ⟨a, i, hi, hai⟩ := Ideal.IsMaximal.exists_inv (inferInstance : m.IsMaximal) hc
    have hsub : 1 - a * c ∈ m := by
      have : 1 - a * c = i := by rw [← hai]; ring
      rwa [this]
    have heq : a • (c • e₀) = e₀ := by
      have h0 := hm_e₀ (1 - a * c) hsub
      rw [sub_smul, one_smul, mul_smul] at h0
      exact (sub_eq_zero.mp h0).symm
    rw [← heq]
    exact N.smul_mem a hyN
  have hu_ann_I : ∀ x : I, u • x = 0 := by
    intro x
    apply Subtype.ext
    change u • x.1 = 0
    by_contra hux
    have hspan_le : R ∙ (u • x.1) ≤ I :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (I.smul_mem u x.2))
    have hspan_ne : R ∙ (u • x.1) ≠ ⊥ := span_singleton_ne_bot hux
    have he₀_mem : e₀ ∈ R ∙ (u • x.1) := he₀_in_N _ hspan_le hspan_ne
    rw [Submodule.mem_span_singleton] at he₀_mem
    obtain ⟨a, ha⟩ := he₀_mem
    have h1 : u • e₀ = 0 := hm_e₀ u hu_in_m
    have h2 : u • e₀ = e₀ := by
      rw [← ha, smul_comm u a, ← mul_smul u u, hu_idem]
    exact he₀_ne (h2.symm.trans h1)
  have hmn_ann_I : ∀ a ∈ m ^ n, ∀ x : I, a • x = 0 := by
    intro a ha x
    rw [← hu_mul a ha, mul_comm, mul_smul, hu_ann_I x, smul_zero]
  let F : ℕ → Submodule R I := fun k =>
    { carrier := {x | ∀ a ∈ m ^ k, a • x = 0}
      add_mem' := fun hx hy a ha => by rw [smul_add, hx a ha, hy a ha, add_zero]
      zero_mem' := fun a _ => smul_zero a
      smul_mem' := fun c x hx a ha => by rw [smul_comm, hx a ha, smul_zero] }
  let e₀I : I := ⟨e₀, hTI (Submodule.mem_span_singleton_self e₀)⟩
  have hF1_fg : (F 1).FG := by
    have hle : F 1 ≤ R ∙ e₀I := by
      intro x hx
      by_cases hx0 : x = 0
      · rw [hx0]; exact Submodule.zero_mem _
      · have hspan_le : R ∙ x.1 ≤ I := Submodule.span_le.mpr (Set.singleton_subset_iff.mpr x.2)
        have hx1 : x.1 ≠ 0 := fun h => hx0 (Subtype.ext h)
        have hspan_ne : R ∙ x.1 ≠ ⊥ := span_singleton_ne_bot hx1
        have he₀_mem := he₀_in_N _ hspan_le hspan_ne
        rw [Submodule.mem_span_singleton] at he₀_mem
        obtain ⟨c, hc⟩ := he₀_mem
        have hcm : c ∉ m := by
          intro hcm
          have hcx : c • x = 0 := hx c (by simpa using hcm)
          have : c • x.1 = 0 := congrArg Subtype.val hcx
          exact he₀_ne (hc.symm.trans this)
        obtain ⟨a, i, hi, hai⟩ := Ideal.IsMaximal.exists_inv (inferInstance : m.IsMaximal) hcm
        have hsub : 1 - a * c ∈ m := by
          have : 1 - a * c = i := by rw [← hai]; ring
          rwa [this]
        have hx_eq : x = a • e₀I := by
          apply Subtype.ext
          have h0 : (1 - a * c) • x = 0 := hx (1 - a * c) (by simpa using hsub)
          rw [sub_smul, one_smul, mul_smul] at h0
          have hx1 := congrArg Subtype.val (sub_eq_zero.mp h0)
          simpa [e₀I, hc] using hx1
        rw [hx_eq]
        exact Submodule.smul_mem _ a (Submodule.mem_span_singleton_self e₀I)
    have : IsNoetherian R (R ∙ e₀I) :=
      isNoetherian_of_fg_of_noetherian _ (Submodule.fg_span_singleton e₀I)
    have hfg_sub : ((F 1).comap (R ∙ e₀I).subtype).FG := IsNoetherian.noetherian _
    have hmap : ((F 1).comap (R ∙ e₀I).subtype).map (R ∙ e₀I).subtype = F 1 :=
      Submodule.map_comap_eq_self (by simpa using hle)
    rw [← hmap]
    exact hfg_sub.map _
  have hF_fg : ∀ k : ℕ, (F k).FG := by
    intro k
    induction k with
    | zero =>
      have : F 0 = ⊥ := by
        rw [eq_bot_iff]
        intro x hx
        have := hx 1 (by simp)
        simpa using this
      rw [this]
      exact Submodule.fg_bot
    | succ k ih =>
      classical
      obtain ⟨s, hs⟩ := IsNoetherian.noetherian m
      let Φ : F (k + 1) →ₗ[R] (s → F k) :=
        { toFun := fun x a => ⟨a.1 • x.1, fun b hb => by
            rw [← mul_smul]
            have hab : b * a.1 ∈ m ^ (k + 1) := by
              rw [pow_succ]
              exact Ideal.mul_mem_mul hb (hs ▸ Ideal.subset_span a.2)
            exact x.2 (b * a.1) hab⟩
          map_add' := fun x y => funext fun a => Subtype.ext (by
            change a.1 • (x.1 + y.1) = a.1 • x.1 + a.1 • y.1
            exact smul_add a.1 x.1 y.1)
          map_smul' := fun c x => funext fun a => Subtype.ext (by
            change a.1 • (c • x.1) = c • (a.1 • x.1)
            exact smul_comm a.1 c x.1) }
      have : Module.Finite R (F k) := Module.Finite.iff_fg.mpr ih
      have : IsNoetherian R (s → F k) := inferInstance
      have hrange_fg : (LinearMap.range Φ).FG := IsNoetherian.noetherian _
      have hker_le : (LinearMap.ker Φ).map (F (k + 1)).subtype ≤ F 1 := by
        rintro x ⟨y, hyk, rfl⟩ a ha
        rw [pow_one, ← hs] at ha
        refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
        · intro b hb
          have := congrArg (fun f : s → F k => (f ⟨b, hb⟩).1) hyk
          simpa [Φ] using this
        · exact zero_smul R _
        · intro b c _ _ hb hc; rw [add_smul, hb, hc, add_zero]
        · intro c b _ hb; rw [smul_eq_mul, mul_smul, hb, smul_zero]
      have : IsNoetherian R (F 1) := isNoetherian_of_fg_of_noetherian _ hF1_fg
      have hker_map_fg : ((LinearMap.ker Φ).map (F (k + 1)).subtype).FG := by
        have h := IsNoetherian.noetherian
          (((LinearMap.ker Φ).map (F (k + 1)).subtype).comap (F 1).subtype)
        have hmap :
            ((((LinearMap.ker Φ).map (F (k + 1)).subtype).comap (F 1).subtype).map
              (F 1).subtype) = (LinearMap.ker Φ).map (F (k + 1)).subtype :=
          Submodule.map_comap_eq_self (by simpa using hker_le)
        rw [← hmap]
        exact h.map _
      have hker_fg : (LinearMap.ker Φ).FG := by
        let e : LinearMap.ker Φ ≃ₗ[R] (LinearMap.ker Φ).map (F (k + 1)).subtype :=
          LinearEquiv.ofBijective
            (((F (k + 1)).subtype.comp (LinearMap.ker Φ).subtype).codRestrict
              ((LinearMap.ker Φ).map (F (k + 1)).subtype) (fun z => ⟨z.1, z.2, rfl⟩))
            ⟨fun a b hab => by
               have h1 : (a.1.1 : I) = b.1.1 :=
                 congrArg (fun z : ((LinearMap.ker Φ).map (F (k + 1)).subtype) => z.1) hab
               exact Subtype.ext (Subtype.ext h1),
             fun ⟨x, ⟨y, hyk, hyx⟩⟩ => ⟨⟨y, hyk⟩, Subtype.ext hyx⟩⟩
        have : Module.Finite R ((LinearMap.ker Φ).map (F (k + 1)).subtype) :=
          Module.Finite.iff_fg.mpr hker_map_fg
        have : Module.Finite R (LinearMap.ker Φ) := Module.Finite.equiv e.symm
        simpa using (Module.Finite.fg_top (R := R) (M := LinearMap.ker Φ)).map
          (LinearMap.ker Φ).subtype
      have htop_fg : (⊤ : Submodule R (F (k + 1))).FG := by
        obtain ⟨s₁, hs₁⟩ := hker_fg
        obtain ⟨s₂, hs₂⟩ := hrange_fg
        have hlift : ∀ y : s₂, ∃ x : F (k + 1), Φ x = y.1 := fun y =>
          show y.1 ∈ LinearMap.range Φ from hs₂ ▸ Submodule.subset_span y.2
        choose g hg using hlift
        refine ⟨s₁ ∪ Finset.univ.image g, eq_top_iff.mpr fun x _ => ?_⟩
        have hΦx : Φ x ∈ Submodule.span R (s₂ : Set (s → F k)) := hs₂.symm ▸ ⟨x, rfl⟩
        rw [Finsupp.mem_span_iff_linearCombination] at hΦx
        obtain ⟨c, hc⟩ := hΦx
        let x' : F (k + 1) := x - ∑ y : s₂, c y • g y
        have hx'k : x' ∈ LinearMap.ker Φ := by
          change Φ (x - ∑ y : s₂, c y • g y) = 0
          rw [map_sub, map_sum, sub_eq_zero]
          have hsum : ∑ y : s₂, Φ (c y • g y) =
              (Finsupp.linearCombination R (Subtype.val : s₂ → _)) c := by
            rw [Finsupp.linearCombination_apply]
            simp only [map_smul, hg]
            exact (Finsupp.sum_fintype c (fun i a => a • i.1) (fun _ => zero_smul R _)).symm
          rw [hsum]
          exact hc.symm
        have hx'_mem : x' ∈ Submodule.span R ((s₁ ∪ Finset.univ.image g : Finset _) : Set _) :=
          Submodule.span_mono (by simp) (hs₁.symm ▸ hx'k)
        have hsum_mem : (∑ y : s₂, c y • g y) ∈
            Submodule.span R ((s₁ ∪ Finset.univ.image g : Finset _) : Set _) :=
          Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ (c y)
            (Submodule.subset_span (by simp))
        have : x = x' + ∑ y : s₂, c y • g y := (sub_add_cancel x _).symm
        rw [this]
        exact Submodule.add_mem _ hx'_mem hsum_mem
      have hmap : (⊤ : Submodule R (F (k + 1))).map (F (k + 1)).subtype = F (k + 1) := by simp
      rw [← hmap]
      exact htop_fg.map _
  have hFn_top : F n = ⊤ := eq_top_iff.mpr fun x _ a ha => hmn_ann_I a ha x
  have hI_fin : Module.Finite R I := ⟨hFn_top ▸ hF_fg n⟩
  exact ⟨I, inferInstance, inferInstance, hI_fin, hIinj, e₀I,
    fun h => he₀_ne (congrArg Subtype.val h),
    fun x hx => Subtype.ext (hm_e₀ x hx)⟩

/-- Coinduced left `A`-module `Hom_R(A, E)` with `(a • f)(b) = f(b * a)`. -/
private def Coind (R A E : Type) [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] : Type :=
  A →ₗ[R] E

private def Coind.toLinear {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] (f : Coind R A E) : A →ₗ[R] E := f

private def Coind.ofLinear {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] (f : A →ₗ[R] E) : Coind R A E := f

private lemma Coind.ext {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] {f g : Coind R A E}
    (h : ∀ b, f.toLinear b = g.toLinear b) : f = g :=
  LinearMap.ext h

private instance coindAddCommGroup {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] : AddCommGroup (Coind R A E) :=
  inferInstanceAs (AddCommGroup (A →ₗ[R] E))

private instance coindModuleA {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] : Module A (Coind R A E) where
  smul a f := Coind.ofLinear
    { toFun := fun b => f.toLinear (b * a)
      map_add' := fun b c => by rw [add_mul, map_add]
      map_smul' := fun r b => by rw [Algebra.smul_mul_assoc, map_smul]; rfl }
  one_smul f := Coind.ext fun b => by change f.toLinear (b * 1) = f.toLinear b; rw [mul_one]
  mul_smul a₁ a₂ f := Coind.ext fun b => by
    change f.toLinear (b * (a₁ * a₂)) = f.toLinear ((b * a₁) * a₂)
    rw [mul_assoc]
  smul_zero a := Coind.ext fun b => by change (0 : A →ₗ[R] E) (b * a) = 0; simp
  smul_add a f g := Coind.ext fun b => rfl
  add_smul a₁ a₂ f := Coind.ext fun b => by
    change f.toLinear (b * (a₁ + a₂)) = f.toLinear (b * a₁) + f.toLinear (b * a₂)
    rw [mul_add, map_add]
  zero_smul f := Coind.ext fun b => by
    change f.toLinear (b * 0) = 0
    rw [mul_zero, map_zero]

private lemma coind_injective {R A E : Type} [CommRing R] [Ring A] [Algebra R A]
    [AddCommGroup E] [Module R E] [Module.Injective R E] :
    Module.Injective A (Coind R A E) := by
  apply Module.Baer.injective
  intro L g
  let gR : L →ₗ[R] E :=
    { toFun := fun x => (g x).toLinear 1
      map_add' := fun x y => by
        change (g (x + y)).toLinear 1 = (g x).toLinear 1 + (g y).toLinear 1
        rw [map_add]; rfl
      map_smul' := fun r x => by
        have hrx : r • x = (algebraMap R A r) • x :=
          Subtype.ext (Algebra.smul_def r x.1)
        change (g (r • x)).toLinear 1 = r • (g x).toLinear 1
        rw [hrx, map_smul]
        change (g x).toLinear (1 * algebraMap R A r) = r • (g x).toLinear 1
        have h1 : (1 : A) * algebraMap R A r = r • (1 : A) := by
          rw [one_mul, Algebra.smul_def, mul_one]
        rw [h1, map_smul] }
  let inclR : L →ₗ[R] A :=
    { toFun := fun x => x.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  obtain ⟨hR, hhR⟩ := Module.Injective.out inclR Subtype.val_injective gR
  let H : A →ₗ[A] Coind R A E :=
    { toFun := fun x => Coind.ofLinear
        { toFun := fun b => hR (b * x)
          map_add' := fun b c => by rw [add_mul, map_add]
          map_smul' := fun r b => by rw [Algebra.smul_mul_assoc, map_smul]; rfl }
      map_add' := fun x y => Coind.ext fun b => by
        change hR (b * (x + y)) = hR (b * x) + hR (b * y)
        rw [mul_add, map_add]
      map_smul' := fun a x => Coind.ext fun b => by
        change hR (b * (a * x)) = hR ((b * a) * x)
        rw [mul_assoc] }
  refine ⟨H, fun x hx => Coind.ext fun b => ?_⟩
  change hR (b * x) = (g ⟨x, hx⟩).toLinear b
  have hbx : b * x ∈ L := L.smul_mem b hx
  have h1 : hR (b * x) = (g ⟨b * x, hbx⟩).toLinear 1 := hhR ⟨b * x, hbx⟩
  have h2 : g ⟨b * x, hbx⟩ = b • g ⟨x, hx⟩ := by
    have : (⟨b * x, hbx⟩ : L) = b • ⟨x, hx⟩ := rfl
    rw [this, map_smul]
  rw [h1, h2]
  change (g ⟨x, hx⟩).toLinear (1 * b) = (g ⟨x, hx⟩).toLinear b
  rw [one_mul]

private lemma coind_finite {R A E : Type} [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A]
    [AddCommGroup E] [Module R E] [Module.Finite R E] :
    Module.Finite A (Coind R A E) := by
  classical
  have : IsNoetherianRing R := inferInstance
  obtain ⟨s, hs⟩ := Module.Finite.fg_top (R := R) (M := A)
  let evalMap : (A →ₗ[R] E) →ₗ[R] (s → E) :=
    { toFun := fun f a => f a.1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have heval_inj : Function.Injective evalMap := by
    intro f₁ f₂ h
    ext a
    have ha : a ∈ Submodule.span R (s : Set A) := hs.symm ▸ Submodule.mem_top
    refine Submodule.span_induction ?_ ?_ ?_ ?_ ha
    · intro b hb; exact congrFun h ⟨b, hb⟩
    · simp
    · intro b c _ _ hb hc; simp [hb, hc]
    · intro r b _ hb; simp [hb]
  have : IsNoetherian R (s → E) := inferInstance
  have hrange_fg : (LinearMap.range evalMap).FG := IsNoetherian.noetherian _
  obtain ⟨t, ht⟩ := hrange_fg
  have hlift : ∀ y : t, ∃ f : A →ₗ[R] E, evalMap f = y.1 := fun y =>
    show y.1 ∈ LinearMap.range evalMap from ht ▸ Submodule.subset_span y.2
  choose liftF hliftF using hlift
  refine ⟨⟨Finset.univ.image (fun y : t => Coind.ofLinear (liftF y)), ?_⟩⟩
  rw [eq_top_iff]
  intro f _
  have hf_mem : evalMap f.toLinear ∈ Submodule.span R (t : Set (s → E)) :=
    ht.symm ▸ ⟨f.toLinear, rfl⟩
  rw [Finsupp.mem_span_iff_linearCombination] at hf_mem
  obtain ⟨c, hc⟩ := hf_mem
  have hfn_eq : f.toLinear = ∑ y : t, c y • liftF y := by
    apply heval_inj
    rw [map_sum]
    have hsum : ∑ y : t, evalMap (c y • liftF y) =
        (Finsupp.linearCombination R (Subtype.val : t → _)) c := by
      rw [Finsupp.linearCombination_apply]
      simp only [map_smul, hliftF]
      exact (Finsupp.sum_fintype c (fun i a => a • i.1) (fun _ => zero_smul R _)).symm
    rw [hsum]
    exact hc.symm
  have hf_eq : f = ∑ y : t, (algebraMap R A (c y)) • Coind.ofLinear (liftF y) := by
    apply Coind.ext
    intro b
    have h1 : f.toLinear b = ∑ y : t, (c y) • liftF y b := by
      rw [hfn_eq, LinearMap.sum_apply]
      rfl
    let toLinAdd : Coind R A E →+ (A →ₗ[R] E) :=
      { toFun := Coind.toLinear, map_zero' := rfl, map_add' := fun _ _ => rfl }
    have h2 : (∑ y : t, (algebraMap R A (c y)) • Coind.ofLinear (liftF y)).toLinear b =
        ∑ y : t, liftF y (b * algebraMap R A (c y)) := by
      change toLinAdd (∑ y : t, (algebraMap R A (c y)) • Coind.ofLinear (liftF y)) b = _
      rw [map_sum, LinearMap.sum_apply]
      rfl
    rw [h1, h2]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [← Algebra.commutes, ← Algebra.smul_def, map_smul]
  rw [hf_eq]
  refine Submodule.sum_mem _ fun y _ => Submodule.smul_mem _ _ ?_
  exact Submodule.subset_span (by simp)

/-- For any Artin algebra `A` over `R` and any minimal nonzero left ideal `S` of `A`, there exists
a finitely generated injective left `A`-module `I` containing `S` as an essential submodule. -/
private lemma exists_fg_injective_hull_simple {R A : Type} [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] (S : Submodule A A) (hS : IsAtom S) :
    ∃ (I : Type) (_ : AddCommGroup I) (_ : Module A I),
      Module.Finite A I ∧ Module.Injective A I ∧
        ∃ ι : S →ₗ[A] I, Function.Injective ι ∧
          ∀ N : Submodule A I, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥ := by
  have : IsNoetherianRing R := inferInstance
  have : IsArtinian R A := inferInstance
  have : IsArtinian R S := inferInstance
  let nzSet : Set (Submodule R S) := {K | K ≠ ⊥}
  have hnz : nzSet.Nonempty := ⟨⊤, fun h => hS.1 (by
    rw [eq_bot_iff]; intro x hx
    have : (⟨x, hx⟩ : S) ∈ (⊥ : Submodule R S) := h ▸ Submodule.mem_top
    exact congrArg Subtype.val this)⟩
  obtain ⟨T, hT_ne, hT_min'⟩ := IsArtinian.set_has_minimal nzSet hnz
  have hT_min : ∀ K : Submodule R S, K < T → K = ⊥ := fun K hK => by
    by_contra hK0; exact hT_min' K hK0 hK
  obtain ⟨t₀, ht₀T, ht₀_ne⟩ := (Submodule.ne_bot_iff T).mp hT_ne
  let m : Ideal R := LinearMap.ker (LinearMap.toSpanSingleton R S t₀)
  have hm_max : m.IsMaximal := by
    rw [Ideal.isMaximal_iff]
    refine ⟨fun h1 => ht₀_ne (by simpa [m] using h1), fun J x hmJ hxm hxJ => ?_⟩
    have hxt : x • t₀ ≠ 0 := hxm
    have hspan_le : R ∙ (x • t₀) ≤ T :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (T.smul_mem x ht₀T))
    have hspan_ne : R ∙ (x • t₀) ≠ ⊥ := span_singleton_ne_bot hxt
    have hspan_eq : R ∙ (x • t₀) = T :=
      eq_of_le_of_not_lt hspan_le fun hlt => hspan_ne (hT_min _ hlt)
    have ht₀_mem : t₀ ∈ R ∙ (x • t₀) := hspan_eq ▸ ht₀T
    rw [Submodule.mem_span_singleton] at ht₀_mem
    obtain ⟨a, ha⟩ := ht₀_mem
    have hsub : 1 - a * x ∈ m := by
      change (1 - a * x) • t₀ = 0
      rw [sub_smul, one_smul, mul_smul, ha, sub_self]
    have h1 : (1 - a * x) + a * x ∈ J := J.add_mem (hmJ hsub) (J.mul_mem_left a hxJ)
    simpa using h1
  have : m.IsMaximal := hm_max
  obtain ⟨ER, _, _, hER_fin, hER_inj, e₀, he₀_ne, hm_e₀⟩ := exists_fg_injective_hull_comm m
  let psi0 : R →ₗ[R] ER := LinearMap.toSpanSingleton R ER e₀
  have hker_le : m ≤ LinearMap.ker psi0 := fun r hr => hm_e₀ r hr
  let qR : (R ⧸ m) →ₗ[R] S := m.liftQ (LinearMap.toSpanSingleton R S t₀) (le_refl m)
  have hqR_inj : Function.Injective qR := by
    rw [← LinearMap.ker_eq_bot, Submodule.ker_liftQ_eq_bot']
    rfl
  let psiQ : (R ⧸ m) →ₗ[R] ER := m.liftQ psi0 hker_le
  obtain ⟨φ, hφ⟩ := Module.Injective.out qR hqR_inj psiQ
  have hφ_t₀ : φ t₀ = e₀ := by
    have h1 := hφ (Submodule.Quotient.mk 1)
    change φ (m.liftQ (LinearMap.toSpanSingleton R S t₀) (le_refl m) (Submodule.Quotient.mk 1)) =
      m.liftQ psi0 hker_le (Submodule.Quotient.mk 1) at h1
    rw [Submodule.liftQ_apply, Submodule.liftQ_apply] at h1
    simpa [psi0] using h1
  have : Module.Injective A (Coind R A ER) := coind_injective
  have : Module.Finite A (Coind R A ER) := coind_finite
  let ι₀ : S →ₗ[A] Coind R A ER :=
    { toFun := fun s => Coind.ofLinear
        { toFun := fun a => φ (a • s)
          map_add' := fun a b => by simp [add_smul]
          map_smul' := fun r a => by
            have : (r • a) • s = r • (a • s) := by
              apply Subtype.ext
              change (r • a) * s.1 = r • (a * s.1)
              rw [Algebra.smul_mul_assoc]
            rw [this, map_smul]; rfl }
      map_add' := fun s₁ s₂ => Coind.ext fun a => by
        change φ (a • (s₁ + s₂)) = φ (a • s₁) + φ (a • s₂)
        rw [smul_add, map_add]
      map_smul' := fun b s => Coind.ext fun a => by
        change φ (a • (b • s)) = φ ((a * b) • s)
        rw [mul_smul] }
  have hι₀_ne : ι₀ t₀ ≠ 0 := by
    intro h
    have h1 : (ι₀ t₀).toLinear 1 = 0 := by rw [h]; rfl
    change φ ((1 : A) • t₀) = 0 at h1
    rw [one_smul, hφ_t₀] at h1
    exact he₀_ne h1
  have hι₀_inj : Function.Injective ι₀ := by
    rw [← LinearMap.ker_eq_bot]
    let K : Submodule A A := (LinearMap.ker ι₀).map S.subtype
    have hK_le : K ≤ S := Submodule.map_subtype_le S _
    have hK_lt : K < S := by
      refine lt_of_le_of_ne hK_le fun heq => hι₀_ne ?_
      have ht0K : t₀.1 ∈ K := by rw [heq]; exact t₀.2
      obtain ⟨y, hyk, hy⟩ := ht0K
      have : y = t₀ := Subtype.ext hy
      exact this ▸ hyk
    have hK_bot : K = ⊥ := hS.2 K hK_lt
    rw [eq_bot_iff]
    intro x hx
    have : x.1 ∈ K := ⟨x, hx, rfl⟩
    rw [hK_bot] at this
    exact Subtype.ext this
  obtain ⟨I, hTI, hIess, hIinj⟩ := exists_essential_injective_submodule (LinearMap.range ι₀)
  have : IsNoetherian R A := inferInstance
  have : IsNoetherianRing A := isNoetherian_of_tower R (inferInstance : IsNoetherian R A)
  have : IsNoetherian A (Coind R A ER) := inferInstance
  have hI_fin : Module.Finite A I := Module.Finite.iff_fg.mpr (IsNoetherian.noetherian I)
  let ι : S →ₗ[A] I := ι₀.codRestrict I fun s => hTI ⟨s, rfl⟩
  have hι_inj : Function.Injective ι := fun x y h => hι₀_inj (congrArg Subtype.val h)
  refine ⟨I, inferInstance, inferInstance, hI_fin, hIinj, ι, hι_inj, fun N hN0 => ?_⟩
  have hNm_le : N.map I.subtype ≤ I := Submodule.map_subtype_le I N
  have hNm_ne : N.map I.subtype ≠ ⊥ := by
    obtain ⟨x, hxN, hx0⟩ := (Submodule.ne_bot_iff N).mp hN0
    rw [Submodule.ne_bot_iff]
    exact ⟨x.1, ⟨x, hxN, rfl⟩, fun h => hx0 (Subtype.ext h)⟩
  obtain ⟨y, ⟨⟨x, hxN, rfl⟩, ⟨s, hs⟩⟩, hy0⟩ :=
    (Submodule.ne_bot_iff _).mp (hIess (N.map I.subtype) hNm_le hNm_ne)
  rw [Submodule.ne_bot_iff]
  refine ⟨x, ⟨hxN, ⟨s, Subtype.ext hs⟩⟩, fun h => hy0 (congrArg Subtype.val h)⟩

/-- From `HasDomDimZero A`, there exists a simple left ideal `S` of `A` whose finitely generated
injective hull `I` is NOT projective. -/
private lemma exists_simple_nonproj_hull {R A : Type} [CommRing R] [IsArtinianRing R]
    [Ring A] [Algebra R A] [Module.Finite R A] (hdom : HasDomDimZero A) :
    ∃ (S : Submodule A A) (_ : IsAtom S) (I : Type) (_ : AddCommGroup I) (_ : Module A I),
      Module.Finite A I ∧ Module.Injective A I ∧ ¬ Module.Projective A I ∧
        ∃ ι : S →ₗ[A] I, Function.Injective ι ∧
          ∀ N : Submodule A I, N ≠ ⊥ → N ⊓ LinearMap.range ι ≠ ⊥ := by
  by_contra hall
  have : IsNoetherianRing R := inferInstance
  have : IsNoetherian A A := isNoetherian_of_tower R (inferInstance : IsNoetherian R A)
  have : IsArtinian A A := isArtinian_of_tower R (inferInstance : IsArtinian R A)
  let P : Submodule A A → Prop := fun K =>
    ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module A Q),
      Module.Finite A Q ∧ Module.Projective A Q ∧ Module.Injective A Q ∧
        ∃ j : K →ₗ[A] Q, Function.Injective j
  have hPbot : P ⊥ := by
    refine ⟨PUnit, inferInstance, inferInstance, inferInstance, inferInstance, ?_, 0, ?_⟩
    · constructor; intro X Y _ _ _ _ _ _ _; exact ⟨0, fun _ => rfl⟩
    · intro x y _; apply Subtype.ext; have hx := x.2; have hy := y.2
      simp only [Submodule.mem_bot] at hx hy; rw [hx, hy]
  obtain ⟨K, hPK, hKmax⟩ :=
    set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian A A) {K | P K} ⟨⊥, hPbot⟩
  obtain ⟨Q, _, _, hQfin, hQproj, hQinj, j, hj⟩ := hPK
  have hKess : ∀ L : Submodule A A, L ≠ ⊥ → L ⊓ K ≠ ⊥ := by
    intro L hL0
    by_contra hdisj
    let SL : Set (Submodule A A) := {N | N ≤ L ∧ N ≠ ⊥}
    have hSLne : SL.Nonempty := ⟨L, le_rfl, hL0⟩
    obtain ⟨S, hSmem, hSmin⟩ := IsArtinian.set_has_minimal SL hSLne
    have hSatom : IsAtom S := ⟨hSmem.2, fun N hNS => by
      by_contra hN0
      exact hSmin N ⟨le_trans (le_of_lt hNS) hSmem.1, hN0⟩ hNS⟩
    obtain ⟨I, _, _, hIfin, hIinj, ι, hι, hIess⟩ :=
      exists_fg_injective_hull_simple (R := R) (A := A) S hSatom
    have hIproj : Module.Projective A I := by
      by_contra hnp
      exact hall ⟨S, hSatom, I, inferInstance, inferInstance, hIfin, hIinj, hnp, ι, hι, hIess⟩
    have hSK : K ⊓ S = ⊥ := by
      rw [eq_bot_iff]
      intro x ⟨hxK, hxS⟩
      have : x ∈ L ⊓ K := ⟨hSmem.1 hxS, hxK⟩
      rw [hdisj] at this
      exact this
    have : Module.Injective A (Q × I) := injective_prod
    have : Module.Projective A (Q × I) := inferInstance
    have : Module.Finite A (Q × I) := inferInstance
    have hKS_eq : ∀ x : (K ⊔ S : Submodule A A), ∃! p : K × S, p.1.1 + p.2.1 = x.1 := by
      intro x
      obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp x.2
      refine ⟨(⟨a, ha⟩, ⟨b, hb⟩), hab, fun ⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩ h' => ?_⟩
      have hdiff : a' - a = b - b' := by
        have : a' + b' = a + b := h'.trans hab.symm
        exact sub_eq_sub_iff_add_eq_add.mpr (by rw [add_comm b a, this])
      have hmem : a' - a ∈ K ⊓ S := ⟨K.sub_mem ha' ha, hdiff ▸ S.sub_mem hb hb'⟩
      rw [hSK] at hmem
      have ha_eq : a' = a := sub_eq_zero.mp hmem
      have hb_eq : b' = b := (sub_eq_zero.mp (by rw [← hdiff, hmem] : b - b' = 0)).symm
      exact Prod.ext (Subtype.ext ha_eq) (Subtype.ext hb_eq)
    let e : (K × S) ≃ₗ[A] (K ⊔ S : Submodule A A) :=
      LinearEquiv.ofBijective
        { toFun := fun p => ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩
          map_add' := fun p q => Subtype.ext (by simp [add_add_add_comm])
          map_smul' := fun r p => Subtype.ext (mul_add r p.1.1 p.2.1).symm }
        ⟨fun p q hpq =>
          (hKS_eq ⟨p.1.1 + p.2.1, Submodule.add_mem_sup p.1.2 p.2.2⟩).unique
            rfl (congrArg Subtype.val hpq).symm,
         fun x => let ⟨p, hp, _⟩ := hKS_eq x; ⟨p, Subtype.ext hp⟩⟩
    let j' : (K ⊔ S : Submodule A A) →ₗ[A] Q × I :=
      (LinearMap.prodMap j ι).comp e.symm.toLinearMap
    have hj' : Function.Injective j' :=
      (Function.Injective.prodMap hj hι).comp e.symm.injective
    have hPKS : P (K ⊔ S) := ⟨Q × I, inferInstance, inferInstance, inferInstance,
      inferInstance, injective_prod, j', hj'⟩
    have hK_lt : K < K ⊔ S := lt_of_le_of_ne le_sup_left fun heq => by
      have hS_le : S ≤ K := heq ▸ le_sup_right
      have : S = ⊥ := by rw [← inf_eq_right.mpr hS_le, hSK]
      exact hSatom.1 this
    exact hKmax (K ⊔ S) hPKS hK_lt
  obtain ⟨J, hJ⟩ := Module.Injective.out K.subtype Subtype.val_injective j
  have hJ_inj : Function.Injective J := by
    rw [← LinearMap.ker_eq_bot]
    by_contra hker
    obtain ⟨x, ⟨hxk, hxK⟩, hx0⟩ := (Submodule.ne_bot_iff _).mp (hKess (LinearMap.ker J) hker)
    have hjx : j ⟨x, hxK⟩ = 0 := by rw [← hJ ⟨x, hxK⟩]; exact hxk
    have : (⟨x, hxK⟩ : K) = 0 := hj (by simpa using hjx)
    exact hx0 (congrArg Subtype.val this)
  exact hdom ⟨Q, inferInstance, inferInstance, hQfin, hQproj, hQinj, J, hJ_inj⟩

/-- `stableRel A` is a categorical congruence on `FGMod A`. -/
private lemma stableRel_congruence (A : Type) [Ring A] : Congruence (stableRel A) where
  equivalence {X Y} :=
    { refl := fun f => by
        let Q0 : FGMod A := ⟨ModuleCat.of A PUnit, inferInstance⟩
        have hP0 : Module.Projective A Q0.obj := inferInstance
        refine ⟨Q0, hP0, ⟨ModuleCat.ofHom 0⟩, ⟨ModuleCat.ofHom 0⟩, ?_⟩
        ext x; simp
      symm := fun {f g} ⟨Q, hQ, u, v, huv⟩ => by
        refine ⟨Q, hQ, u, ⟨ModuleCat.ofHom (-v.hom.hom)⟩, ?_⟩
        ext x
        have hx := congrArg (fun φ : X.obj →ₗ[A] Y.obj => φ x) huv
        simp only [LinearMap.sub_apply] at hx ⊢
        change f.hom.hom x - g.hom.hom x = v.hom.hom (u.hom.hom x) at hx
        change g.hom.hom x - f.hom.hom x = -(v.hom.hom (u.hom.hom x))
        rw [← hx, neg_sub]
      trans := fun {f g h} ⟨Q₁, hQ₁, u₁, v₁, h₁⟩ ⟨Q₂, hQ₂, u₂, v₂, h₂⟩ => by
        have : Module.Finite A Q₁.obj := Q₁.property
        have : Module.Finite A Q₂.obj := Q₂.property
        have : Module.Projective A Q₁.obj := hQ₁
        have : Module.Projective A Q₂.obj := hQ₂
        let Q : FGMod A := ⟨ModuleCat.of A (Q₁.obj × Q₂.obj), inferInstance⟩
        let u : X ⟶ Q := ⟨ModuleCat.ofHom (u₁.hom.hom.prod u₂.hom.hom)⟩
        let v : Q ⟶ Y := ⟨ModuleCat.ofHom
          (v₁.hom.hom.comp (LinearMap.fst A Q₁.obj Q₂.obj) +
           v₂.hom.hom.comp (LinearMap.snd A Q₁.obj Q₂.obj))⟩
        refine ⟨Q, inferInstance, u, v, ?_⟩
        ext x
        have hx1 := congrArg (fun φ : X.obj →ₗ[A] Y.obj => φ x) h₁
        have hx2 := congrArg (fun φ : X.obj →ₗ[A] Y.obj => φ x) h₂
        simp only [LinearMap.sub_apply] at hx1 hx2 ⊢
        change f.hom.hom x - g.hom.hom x = v₁.hom.hom (u₁.hom.hom x) at hx1
        change g.hom.hom x - h.hom.hom x = v₂.hom.hom (u₂.hom.hom x) at hx2
        change f.hom.hom x - h.hom.hom x = v₁.hom.hom (u₁.hom.hom x) + v₂.hom.hom (u₂.hom.hom x)
        rw [← hx1, ← hx2]; abel }
  comp_left := fun {X Y Z} k {f g} ⟨Q, hQ, u, v, huv⟩ => by
    refine ⟨Q, hQ, k ≫ u, v, ?_⟩
    ext x
    have hx := congrArg (fun φ : Y.obj →ₗ[A] Z.obj => φ (k.hom.hom x)) huv
    simpa [LinearMap.sub_apply] using hx
  comp_right := fun {X Y Z} {f g} k ⟨Q, hQ, u, v, huv⟩ => by
    refine ⟨Q, hQ, u, v ≫ k, ?_⟩
    ext x
    have hx := congrArg (fun φ : X.obj →ₗ[A] Y.obj => k.hom.hom (φ x)) huv
    simpa [LinearMap.sub_apply, map_sub] using hx

/-- Main disproof: no Artin algebra of dominant dimension zero has an abelian stable module
category. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_289877.main) := by
  rintro ⟨R, A, _, _, _, _, hfin, hdom, ⟨hAb⟩⟩
  have : Congruence (stableRel A) := stableRel_congruence A
  obtain ⟨S, hS, I, _, _, hIfin, hIinj, hInonproj, ι, hι, hIess⟩ :=
    exists_simple_nonproj_hull (R := R) (A := A) hdom
  let SI : Submodule A I := LinearMap.range ι
  let objI : FGMod A := ⟨ModuleCat.of A I, hIfin⟩
  let objQ : FGMod A := ⟨ModuleCat.of A (I ⧸ SI), inferInstance⟩
  let qHom : objI ⟶ objQ := ⟨ModuleCat.ofHom SI.mkQ⟩
  let qSt : (Quotient.functor (stableRel A)).obj objI ⟶
            (Quotient.functor (stableRel A)).obj objQ :=
    (Quotient.functor (stableRel A)).map qHom
  have hkill : ∀ (Q : Type) [AddCommGroup Q] [Module A Q] [Module.Projective A Q]
      (u : I →ₗ[A] Q) (x : I), x ∈ SI → u x = 0 := by
    intro Q _ _ _ u x hxSI
    by_contra hux
    have hker_inf : LinearMap.ker u ⊓ SI = ⊥ := by
      have hsub : (LinearMap.ker u ⊓ SI).comap ι < ⊤ := by
        rw [lt_top_iff_ne_top]
        intro htop
        obtain ⟨s, rfl⟩ := hxSI
        have hs : s ∈ (LinearMap.ker u ⊓ SI).comap ι := htop ▸ Submodule.mem_top
        exact hux hs.1
      have hmap_lt : ((LinearMap.ker u ⊓ SI).comap ι).map S.subtype < S := by
        refine lt_of_le_of_ne (Submodule.map_subtype_le S _) fun heq => ?_
        apply ne_of_lt hsub
        rw [eq_top_iff]
        intro s _
        have hs_mem : s.1 ∈ ((LinearMap.ker u ⊓ SI).comap ι).map S.subtype := by
          rw [heq]; exact s.2
        obtain ⟨s', hs', hss'⟩ := hs_mem
        exact (Subtype.ext hss') ▸ hs'
      have hbot := hS.2 _ hmap_lt
      rw [eq_bot_iff]
      rintro y ⟨hyu, s, rfl⟩
      have hs_mem : s.1 ∈ ((LinearMap.ker u ⊓ SI).comap ι).map S.subtype :=
        ⟨s, ⟨hyu, ⟨s, rfl⟩⟩, rfl⟩
      rw [hbot] at hs_mem
      have hs0 : s = 0 := Subtype.ext hs_mem
      rw [hs0, map_zero]
      exact Submodule.zero_mem _
    have hker_bot : LinearMap.ker u = ⊥ := by
      by_contra hne
      exact hIess (LinearMap.ker u) hne hker_inf
    have hu_inj : Function.Injective u := LinearMap.ker_eq_bot.mp hker_bot
    obtain ⟨r, hr⟩ := Module.Injective.out u hu_inj LinearMap.id
    have hIproj : Module.Projective A I :=
      Module.Projective.of_split u r (LinearMap.ext hr)
    exact hInonproj hIproj
  -- 1. Mono qSt
  have hMono : Mono qSt := by
    constructor
    intro X f₁ f₂ hfeq
    rcases X with ⟨X₀⟩
    obtain ⟨g₁, rfl⟩ := (Quotient.functor (stableRel A)).map_surjective f₁
    obtain ⟨g₂, rfl⟩ := (Quotient.functor (stableRel A)).map_surjective f₂
    rw [← Functor.map_comp, ← Functor.map_comp, Quotient.functor_map_eq_iff] at hfeq
    rw [Quotient.functor_map_eq_iff]
    obtain ⟨Q, hQproj, u, v, huv⟩ := hfeq
    have : Module.Finite A Q.obj := Q.property
    have : Module.Projective A Q.obj := hQproj
    obtain ⟨vLift, hvLift⟩ :=
      Module.projective_lifting_property SI.mkQ v.hom.hom (Submodule.mkQ_surjective SI)
    let diff : X₀.obj →ₗ[A] I := g₁.hom.hom - g₂.hom.hom - vLift.comp u.hom.hom
    have hdiff_SI : ∀ x : X₀.obj, diff x ∈ SI := by
      intro x
      rw [← Submodule.ker_mkQ SI, LinearMap.mem_ker]
      have hx := congrArg (fun φ : X₀.obj →ₗ[A] (I ⧸ SI) => φ x) huv
      have hvx := congrArg (fun φ : Q.obj →ₗ[A] (I ⧸ SI) => φ (u.hom.hom x)) hvLift
      simp only [diff, LinearMap.sub_apply, LinearMap.comp_apply, map_sub] at hx hvx ⊢
      change SI.mkQ (g₁.hom.hom x) - SI.mkQ (g₂.hom.hom x) - SI.mkQ (vLift (u.hom.hom x)) = 0
      rw [hvx]
      have hx' : SI.mkQ (g₁.hom.hom x) - SI.mkQ (g₂.hom.hom x) = v.hom.hom (u.hom.hom x) := hx
      rw [hx', sub_self]
    obtain ⟨w, hw⟩ := Module.Injective.out S.subtype Subtype.val_injective ι
    let eS : S ≃ₗ[A] SI := LinearEquiv.ofInjective ι hι
    let diffA : X₀.obj →ₗ[A] A :=
      S.subtype.comp (eS.symm.toLinearMap.comp (diff.codRestrict SI hdiff_SI))
    have hwd : ∀ x : X₀.obj, w (diffA x) = diff x := by
      intro x
      change w (S.subtype (eS.symm ⟨diff x, hdiff_SI x⟩)) = diff x
      rw [hw]
      have := eS.apply_symm_apply ⟨diff x, hdiff_SI x⟩
      exact congrArg Subtype.val this
    let QA : FGMod A := ⟨ModuleCat.of A (Q.obj × A), inferInstance⟩
    let U : X₀ ⟶ QA := ⟨ModuleCat.ofHom (u.hom.hom.prod diffA)⟩
    let V : QA ⟶ objI := ⟨ModuleCat.ofHom
      (vLift.comp (LinearMap.fst A Q.obj A) + w.comp (LinearMap.snd A Q.obj A))⟩
    refine ⟨QA, inferInstance, U, V, ?_⟩
    ext x
    change g₁.hom.hom x - g₂.hom.hom x = vLift (u.hom.hom x) + w (diffA x)
    rw [hwd x]
    simp [diff]
  -- 2. Epi qSt
  have hEpi : Epi qSt := by
    constructor
    intro Y f₁ f₂ hfeq
    rcases Y with ⟨Y₀⟩
    obtain ⟨h₁, rfl⟩ := (Quotient.functor (stableRel A)).map_surjective f₁
    obtain ⟨h₂, rfl⟩ := (Quotient.functor (stableRel A)).map_surjective f₂
    rw [← Functor.map_comp, ← Functor.map_comp, Quotient.functor_map_eq_iff] at hfeq
    rw [Quotient.functor_map_eq_iff]
    obtain ⟨Q, hQproj, u, v, huv⟩ := hfeq
    have : Module.Projective A Q.obj := hQproj
    have hSI_le : SI ≤ LinearMap.ker u.hom.hom := fun x hx => hkill Q.obj u.hom.hom x hx
    let uBar : (I ⧸ SI) →ₗ[A] Q.obj := SI.liftQ u.hom.hom hSI_le
    refine ⟨Q, hQproj, ⟨ModuleCat.ofHom uBar⟩, v, ?_⟩
    apply LinearMap.ext
    intro z
    obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective SI z
    have hy : h₁.hom.hom (SI.mkQ y) - h₂.hom.hom (SI.mkQ y) = v.hom.hom (u.hom.hom y) :=
      congrArg (fun φ : I →ₗ[A] Y₀.obj => φ y) huv
    change h₁.hom.hom (SI.mkQ y) - h₂.hom.hom (SI.mkQ y) = v.hom.hom (uBar (SI.mkQ y))
    have hu : uBar (SI.mkQ y) = u.hom.hom y := rfl
    rw [hu]
    exact hy
  -- 3. ¬ IsIso qSt, contradicting isIso_of_mono_of_epi
  have : Mono qSt := hMono
  have : Epi qSt := hEpi
  have : IsIso qSt := isIso_of_mono_of_epi qSt
  let invQ := inv qSt
  obtain ⟨ρ, hρ⟩ := (Quotient.functor (stableRel A)).map_surjective invQ
  have hcomp : (Quotient.functor (stableRel A)).map (qHom ≫ ρ) =
      (Quotient.functor (stableRel A)).map (𝟙 objI) := by
    rw [CategoryTheory.Functor.map_comp, hρ, IsIso.hom_inv_id, CategoryTheory.Functor.map_id]
  rw [Quotient.functor_map_eq_iff] at hcomp
  obtain ⟨Q, hQproj, u, v, huv⟩ := hcomp
  have : Module.Projective A Q.obj := hQproj
  obtain ⟨s, hsS, hs0⟩ := (Submodule.ne_bot_iff S).mp hS.1
  let x₀ : I := ι ⟨s, hsS⟩
  have hx₀_ne : x₀ ≠ 0 := fun h =>
    hs0 (congrArg Subtype.val (hι (h.trans (map_zero ι).symm)))
  have hx₀_SI : x₀ ∈ SI := ⟨⟨s, hsS⟩, rfl⟩
  have h1 := congrArg (fun φ : I →ₗ[A] I => φ x₀) huv
  have hq0 : SI.mkQ x₀ = 0 := (Submodule.Quotient.mk_eq_zero SI).mpr hx₀_SI
  have hu0 : u.hom.hom x₀ = 0 := hkill Q.obj u.hom.hom x₀ hx₀_SI
  simp only [LinearMap.sub_apply] at h1
  change ρ.hom.hom (SI.mkQ x₀) - x₀ = v.hom.hom (u.hom.hom x₀) at h1
  rw [hq0, hu0, map_zero, map_zero, zero_sub] at h1
  exact hx₀_ne (neg_eq_zero.mp h1)

end Proof

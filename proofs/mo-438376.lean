import OMAStatements.S_mo_438376

open CategoryTheory OMA.S_mo_438376

private abbrev adic {R : Type} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (I : Ideal R) (n : ℕ) : Submodule R V := (I ^ n) • ⊤

private lemma adic_mono {R : Type} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    {I P : Ideal R} {n m : ℕ} (h : I ≤ P) (hn : n ≤ m) :
    (adic I m : Submodule R V) ≤ adic P n :=
  Submodule.smul_mono_left ((Ideal.pow_le_pow_right hn).trans (pow_le_pow_left' h n))

/-- Clearing denominators converts vanishing in a localized quotient to membership in a submodule. -/
private lemma fraction_zero {R : Type} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (S : Submonoid R) (D : Submodule R V) (x : V) (s : S) :
    LocalizedModule.mk (D.mkQ x) s = 0 ↔ ∃ t : S, (t : R) • x ∈ D := by
  rw [IsLocalizedModule.mk_eq_mk' s (D.mkQ x), IsLocalizedModule.mk'_eq_zero' _ _]
  refine exists_congr fun t => ?_
  change (t : R) • D.mkQ x = 0 ↔ (t : R) • x ∈ D
  rw [← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]

private lemma fraction_map {R : Type} [CommRing R] (I : Ideal R) (S : Submonoid R)
    {m n : ℕ} (h : n ≤ m) {M N : ModuleCat R} (f : M ⟶ N) (x : M) (s : S) :
    localizedMap I S h f (LocalizedModule.mk ((adic I m).mkQ x) s) =
      LocalizedModule.mk ((adic I n).mkQ (f.hom x)) s := by
  simp only [localizedMap, IsLocalizedModule.mk_eq_mk', IsLocalizedModule.map_mk']
  rfl

private lemma fraction_induction {R : Type} {V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (S : Submonoid R) (D : Submodule R V) {p : LocalizedModule S (V ⧸ D) → Prop}
    (h : ∀ (x : V) (s : S), p (LocalizedModule.mk (D.mkQ x) s)) : ∀ z, p z := by
  intro z
  induction z using LocalizedModule.induction_on with
  | _ q s =>
    obtain ⟨x, rfl⟩ := D.mkQ_surjective q
    exact h x s

private lemma fraction_range {R : Type} {U V : Type*} [CommRing R] [AddCommGroup U]
    [AddCommGroup V] [Module R U] [Module R V] (S : Submonoid R) (D : Submodule R V)
    (g : U →ₗ[R] V) (y : V) (s : S) :
    (∃ (x : U) (t : S), LocalizedModule.mk (D.mkQ (g x)) t =
      LocalizedModule.mk (D.mkQ y) s) ↔
      ∃ r : S, (r : R) • y ∈ LinearMap.range g ⊔ D := by
  constructor
  · rintro ⟨x, t, he⟩
    obtain ⟨u, hu⟩ := LocalizedModule.mk_eq.mp he
    have hmem : (u : R) • (t : R) • y - (u : R) • (s : R) • g x ∈ D := by
      apply (Submodule.Quotient.mk_eq_zero _).mp
      change (u : R) • (s : R) • D.mkQ (g x) = (u : R) • (t : R) • D.mkQ y at hu
      simpa only [← Submodule.mkQ_apply, map_sub, map_smul] using sub_eq_zero.mpr hu.symm
    refine ⟨u * t, Submodule.mem_sup.mpr ⟨(u : R) • (s : R) • g x, ?_, _, hmem, ?_⟩⟩
    · exact (LinearMap.range g).smul_mem _ ((LinearMap.range g).smul_mem _ ⟨x, rfl⟩)
    · simp [mul_smul]
  · rintro ⟨r, hr⟩
    obtain ⟨_, ⟨x, rfl⟩, d, hd, he⟩ := Submodule.mem_sup.mp hr
    refine ⟨x, r * s, LocalizedModule.mk_eq.mpr ⟨1, ?_⟩⟩
    have hq := congrArg D.mkQ he
    rw [map_add, show D.mkQ d = 0 from (Submodule.Quotient.mk_eq_zero _).mpr hd,
      add_zero, map_smul] at hq
    simp only [one_smul]
    change (s : R) • D.mkQ (g x) = ((r * s : S) : R) • D.mkQ y
    simpa only [Submonoid.coe_mul, mul_smul, smul_comm (s : R) (r : R)]
      using congrArg (fun z => (s : R) • z) hq

/-- A primary component either disappears after inverting a scalar or is detected modulo
a power of its radical prime. -/
private lemma primary_detection {R T : Type} {V : Type*} [CommRing R] [IsNoetherianRing R]
    [AddCommGroup V] [Module R V] [Module.Finite R V] [Nonempty T]
    (I : Ideal R) (S : Submonoid R) (n : ℕ) (D : Submodule R V) (hD : adic I n ≤ D)
    (B : T → Set V) (hdir : Directed (· ⊇ ·) B)
    (hlocal : ∀ (P : Ideal R) [P.IsPrime], I ≤ P →
      Disjoint (P : Set R) (S : Set R) → ∀ k : ℕ, ∃ i : T, ∀ x ∈ B i,
        ∃ s : P.primeCompl, (s : R) • x ∈ adic P k ⊔ D) :
    ∃ i : T, ∃ s : S, ∀ x ∈ B i, (s : R) • x ∈ D := by
  classical
  obtain ⟨F, hF, hprimary⟩ := Submodule.isLasker R V D
  have oneComponent (Q : Submodule R V) (hQ : Q ∈ F) :
      ∃ i : T, ∃ s : S, ∀ x ∈ B i, (s : R) • x ∈ Q := by
    have hDQ : D ≤ Q := by
      rw [← hF]
      exact Finset.inf_le (f := id) hQ
    have hQp := hprimary hQ
    let A : Ideal R := Q.colon Set.univ
    let P : Ideal R := A.radical
    let _ : P.IsPrime := hQp.isPrime_radical_colon
    have hIP : I ≤ P := by
      intro r hr
      apply Ideal.mem_radical_iff.mpr
      refine ⟨n, Submodule.mem_colon.mpr fun x _ => ?_⟩
      exact hDQ (hD (Submodule.smul_mem_smul (Ideal.pow_mem_pow hr n) Submodule.mem_top))
    by_cases hPS : Disjoint (P : Set R) (S : Set R)
    · obtain ⟨k, hk⟩ := Ideal.exists_pow_le_of_le_radical_of_fg (I := P) (J := A)
        (le_refl P) (IsNoetherian.noetherian P)
      have hkQ : (adic P k : Submodule R V) ≤ Q :=
        Submodule.smul_le.mpr fun r hr x _ => Submodule.mem_colon.mp (hk hr) x (Set.mem_univ _)
      obtain ⟨i, hi⟩ := hlocal P hIP hPS k
      refine ⟨i, 1, fun x hx => ?_⟩
      obtain ⟨s, hs⟩ := hi x hx
      simpa only [Submonoid.coe_one, one_smul] using
        (hQp.mem_or_mem ((sup_le hkQ hDQ) hs)).resolve_right s.property
    · obtain ⟨r, hrP, hrS⟩ := Set.not_disjoint_iff.mp hPS
      obtain ⟨k, hk⟩ := Ideal.mem_radical_iff.mp hrP
      exact ⟨Classical.choice ‹Nonempty T›, ⟨r ^ k, S.pow_mem hrS k⟩,
        fun x _ => Submodule.mem_colon.mp hk x (Set.mem_univ _)⟩
  have combine (G : Finset (Submodule R V)) (hGF : G ⊆ F) :
      ∃ i : T, ∃ s : S, ∀ x ∈ B i, (s : R) • x ∈ G.inf id := by
    induction G using Finset.induction_on with
    | empty => exact ⟨Classical.choice ‹Nonempty T›, 1, by simp⟩
    | @insert Q G hQ IH =>
      obtain ⟨i, s, hi⟩ := oneComponent Q (hGF (Finset.mem_insert_self _ _))
      obtain ⟨i', s', hi'⟩ := IH (fun _ hx => hGF (Finset.mem_insert_of_mem hx))
      obtain ⟨w, hw, hw'⟩ := hdir i i'
      refine ⟨w, s * s', fun x hx => ?_⟩
      rw [Finset.inf_insert, id_eq, Submodule.mem_inf, Submonoid.coe_mul, mul_smul]
      exact ⟨by rw [smul_comm]; exact Q.smul_mem _ (hi x (hw hx)),
        (G.inf id).smul_mem _ (hi' x (hw' hx))⟩
  rw [← hF]
  exact combine F (fun _ h => h)

private structure Stage {J : Type} [Category J] (j : J) where
  obj : J
  hom : obj ⟶ j
  level : ℕ

private def Stage.Refines {J : Type} [Category J] {j : J} (b a : Stage j) : Prop :=
  ∃ v : b.obj ⟶ a.obj, b.hom = v ≫ a.hom ∧ a.level ≤ b.level

private lemma Stage.common {J : Type} [Category J] [IsCofiltered J] {j : J}
    (a b : Stage j) : ∃ c : Stage j, c.Refines a ∧ c.Refines b := by
  obtain ⟨i, u, v, huv⟩ := IsCofiltered.cospan a.hom b.hom
  exact ⟨⟨i, u ≫ a.hom, max a.level b.level⟩,
    ⟨u, rfl, le_max_left _ _⟩, ⟨v, huv, le_max_right _ _⟩⟩

private lemma functor_comp_apply {R J : Type} [CommRing R] [Category J]
    (F : J ⥤ ModuleCat R) {i j k : J} (u : i ⟶ j) (v : j ⟶ k) (x : F.obj i) :
    (F.map (u ≫ v)).hom x = (F.map v).hom ((F.map u).hom x) := by
  rw [F.map_comp]
  rfl

private lemma naturality_apply {R J : Type} [CommRing R] [Category J]
    {M N : J ⥤ ModuleCat R} (f : M ⟶ N) {i j : J} (u : i ⟶ j) (x : M.obj i) :
    (f.app j).hom ((M.map u).hom x) = (N.map u).hom ((f.app i).hom x) := by
  exact congrArg (fun g : M.obj i ⟶ N.obj j => g.hom x) (f.naturality u)

theorem OMA.solution : type_of% @OMA.S_mo_438376.main := by
  intro R _ _ I S J _ _ M N f hfinite hlocal j n
  let _ : Module.Finite R (M.obj j) := (hfinite j).1
  let _ : Module.Finite R (N.obj j) := (hfinite j).2
  let a₀ : Stage j := ⟨j, 𝟙 j, n⟩
  let _ : Nonempty (Stage j) := ⟨a₀⟩
  let D : Submodule R (M.obj j) := adic I n
  let E : Submodule R (N.obj j) := LinearMap.range (f.app j).hom ⊔ adic I n
  let K (a : Stage j) : Set (M.obj j) :=
    {z | ∃ x : M.obj a.obj, (f.app a.obj).hom x ∈ adic I a.level ∧ (M.map a.hom).hom x = z}
  let C (a : Stage j) : Set (N.obj j) := Set.range (N.map a.hom).hom
  have K_refines {a b : Stage j} (h : b.Refines a) : K b ⊆ K a := by
    obtain ⟨v, hv, hl⟩ := h
    rintro z ⟨x, hx, rfl⟩
    refine ⟨(M.map v).hom x, ?_, ?_⟩
    · rw [naturality_apply f]
      exact Submodule.smul_top_le_comap_smul_top (I ^ a.level) (N.map v).hom
        (adic_mono le_rfl hl hx)
    · rw [hv, functor_comp_apply]
  have C_refines {a b : Stage j} (h : b.Refines a) : C b ⊆ C a := by
    obtain ⟨v, hv, _⟩ := h
    rintro z ⟨y, rfl⟩
    exact ⟨(N.map v).hom y, by rw [hv, functor_comp_apply]⟩
  obtain ⟨aK, sK, hK⟩ := primary_detection I S n D le_rfl K
    (fun a b => by
      obtain ⟨c, ha, hb⟩ := a.common b
      exact ⟨c, K_refines ha, K_refines hb⟩) (by
    intro P _ hIP hPS k
    obtain ⟨i, u, m, hm, hker, _⟩ := hlocal P hIP hPS j k
    refine ⟨⟨i, u, m⟩, ?_⟩
    rintro z ⟨x, hx, rfl⟩
    have hz : localizedMap P P.primeCompl (le_refl m) (f.app i)
        (LocalizedModule.mk ((adic P m).mkQ x) 1) = 0 := by
      rw [fraction_map]
      exact (fraction_zero _ _ _ _).mpr ⟨1, by simpa using adic_mono hIP (le_refl m) hx⟩
    have ht := hker _ hz
    rw [fraction_map] at ht
    obtain ⟨s, hs⟩ := (fraction_zero _ _ _ _).mp ht
    exact ⟨s, show (s : R) • (M.map u).hom x ∈ adic P k ⊔ D from
      (le_sup_left : adic P k ≤ adic P k ⊔ D) hs⟩)
  obtain ⟨aC, sC, hC⟩ := primary_detection I S n E le_sup_right C
    (fun a b => by
      obtain ⟨c, ha, hb⟩ := a.common b
      exact ⟨c, C_refines ha, C_refines hb⟩) (by
    intro P _ hIP hPS k
    obtain ⟨i, u, m, hm, _, hcoker⟩ := hlocal P hIP hPS j k
    refine ⟨⟨i, u, m⟩, ?_⟩
    rintro z ⟨y, rfl⟩
    obtain ⟨x, hx⟩ := hcoker (LocalizedModule.mk ((adic P m).mkQ y) 1)
    rw [fraction_map] at hx
    induction x using fraction_induction P.primeCompl (adic P k) with
    | _ x t =>
      rw [fraction_map] at hx
      obtain ⟨s, hs⟩ := (fraction_range P.primeCompl (adic P k) (f.app j).hom _ 1).mp
        ⟨x, t, hx⟩
      have hE : LinearMap.range (f.app j).hom ≤ E := le_sup_left
      have hle : LinearMap.range (f.app j).hom ⊔ adic P k ≤ adic P k ⊔ E :=
        sup_le (hE.trans le_sup_right) le_sup_left
      exact ⟨s, hle hs⟩)
  obtain ⟨b, hbK, hbC⟩ := aK.common aC
  obtain ⟨a, hab, han⟩ := b.common a₀
  obtain ⟨_, _, hn⟩ := han
  refine ⟨a.obj, a.hom, a.level, hn, ?_, ?_⟩
  · intro z
    induction z using fraction_induction S (adic I a.level) with
    | _ x t =>
      rw [fraction_map, fraction_map, fraction_zero, fraction_zero]
      rintro ⟨s, hs⟩
      have hk : (M.map a.hom).hom ((s : R) • x) ∈ K a :=
        ⟨(s : R) • x, by rwa [map_smul], rfl⟩
      exact ⟨sK * s, by
        simpa only [map_smul, Submonoid.coe_mul, mul_smul] using hK _ (K_refines hbK (K_refines hab hk))⟩
  · intro z
    induction z using fraction_induction S (adic I a.level) with
    | _ y t =>
      rw [fraction_map]
      obtain ⟨x, s, hx⟩ := (fraction_range S (adic I n) (f.app j).hom _ t).mpr
        ⟨sC, hC _ (C_refines hbC (C_refines hab ⟨y, rfl⟩))⟩
      exact ⟨LocalizedModule.mk ((adic I n).mkQ x) s, (fraction_map _ _ _ _ _ _).trans hx⟩

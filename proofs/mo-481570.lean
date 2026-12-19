import OMAStatements.S_mo_481570

open OMA.S_mo_481570
open Set Function AlgebraicGeometry CategoryTheory
open scoped AlgebraicGeometry TensorProduct

namespace OMA.P_mo_481570
noncomputable section

lemma base_apply (a : A) : base a = a.fst := rfl

lemma gen_apply (a : A) : gen a = (a.fst : ℚ) := rfl

lemma mem_eta_iff (a : A) : a ∈ eta.asIdeal ↔ a.fst = 0 := by
  simp [eta, RingHom.mem_ker, base_apply]

lemma isGenericPoint_eta : IsGenericPoint eta (Set.univ : Set XScheme) := by
  change closure ({eta} : Set (PrimeSpectrum A)) = Set.univ
  rw [Set.eq_univ_iff_forall]
  intro p
  rw [PrimeSpectrum.closure_singleton]
  show eta.asIdeal ≤ p.asIdeal
  intro a ha
  rw [mem_eta_iff] at ha
  have hsq : a ^ 2 = 0 := by
    rw [sq]
    apply TrivSqZeroExt.ext
    · simp [ha]
    · simp [ha]
  exact p.isPrime.mem_of_pow_mem 2 (by simp [hsq])

lemma annihilator_of_fst_eq_zero (a : A) (ha : a.fst = 0) :
    ∃ N : ℤ, N ≠ 0 ∧ TrivSqZeroExt.inl N * a = 0 := by
  refine ⟨∏ i ∈ a.snd.support, (i.1.val : ℤ), ?_, ?_⟩
  · rw [Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast i.1.prop.ne_zero
  · apply TrivSqZeroExt.ext
    · simp [ha]
    · simp only [TrivSqZeroExt.snd_mul, TrivSqZeroExt.fst_inl, TrivSqZeroExt.snd_inl,
        ha, smul_zero, add_zero, TrivSqZeroExt.snd_zero]
      ext i
      simp only [DFinsupp.smul_apply, DFinsupp.zero_apply]
      by_cases hi : i ∈ a.snd.support
      · have hdvd : (i.1.val : ℤ) ∣ ∏ j ∈ a.snd.support, (j.1.val : ℤ) :=
          Finset.dvd_prod_of_mem _ hi
        obtain ⟨k, hk⟩ := hdvd
        rw [hk, mul_comm, mul_smul]
        have hzero : (i.1.val : ℤ) • a.snd i = 0 := by
          rw [zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]
        rw [hzero, smul_zero]
      · simp [DFinsupp.notMem_support_iff.mp hi]

lemma stalk_eta_equiv_rat : Nonempty ((XScheme.presheaf.stalk eta) ≃+* ℚ) := by
  letI : Algebra A ℚ := gen.toAlgebra
  have hloc : IsLocalization.AtPrime ℚ eta.asIdeal := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      have hx : x.1.fst ≠ 0 := by
        intro h
        exact x.2 ((mem_eta_iff x.1).mpr h)
      apply isUnit_iff_ne_zero.mpr
      change (x.1.fst : ℚ) ≠ 0
      exact_mod_cast hx
    · intro q
      refine ⟨⟨TrivSqZeroExt.inl q.num, ⟨TrivSqZeroExt.inl (q.den : ℤ), ?_⟩⟩, ?_⟩
      · intro h
        have h' := (mem_eta_iff _).mp h
        simp only [TrivSqZeroExt.fst_inl] at h'
        exact q.den_nz (by exact_mod_cast h')
      · change q * ((q.den : ℤ) : ℚ) = (q.num : ℚ)
        simp [Rat.mul_den_eq_num]
    · intro x y hxy
      have hfst : (x - y).fst = 0 := by
        have h1 : (x.fst : ℚ) = (y.fst : ℚ) := hxy
        have h2 : x.fst = y.fst := by exact_mod_cast h1
        simp [h2]
      obtain ⟨N, hN, hmul⟩ := annihilator_of_fst_eq_zero (x - y) hfst
      refine ⟨⟨TrivSqZeroExt.inl N, ?_⟩, ?_⟩
      · intro h
        have h' := (mem_eta_iff _).mp h
        simp only [TrivSqZeroExt.fst_inl] at h'
        exact hN h'
      · exact sub_eq_zero.mp (by rw [← mul_sub]; exact hmul)
  have e : ((Spec.structureSheaf A).presheaf.stalk eta) ≃+* ℚ :=
    (IsLocalization.algEquiv eta.asIdeal.primeCompl
      ((Spec.structureSheaf A).presheaf.stalk eta) ℚ).toRingEquiv
  exact ⟨e⟩

lemma affineCoherent_rat : AffineCoherent (ModuleCat.of ℚ ℚ) := by
  refine ⟨inferInstance, ?_⟩
  intro F _ _ _ _ f
  exact IsNoetherian.noetherian f.ker

lemma exists_basicOpen_le (U : XScheme.Opens) (hU : eta ∈ U) :
    ∃ s : A, s.fst ≠ 0 ∧ PrimeSpectrum.basicOpen s ≤ U := by
  have hopen : IsOpen (U.1 : Set (PrimeSpectrum A)) := U.isOpen
  obtain ⟨_, ⟨s, rfl⟩, hs_eta, hs_le⟩ :=
    PrimeSpectrum.isTopologicalBasis_basic_opens.isOpen_iff.mp hopen eta hU
  refine ⟨s, ?_, hs_le⟩
  intro hfst
  exact hs_eta ((mem_eta_iff s).mpr hfst)

lemma gAway_algebraMap (s : A) (hs : s.fst ≠ 0) (a : A) :
    gAway s hs (algebraMap A (Localization.Away s) a) = gen a := by
  unfold gAway
  exact IsLocalization.lift_eq _ a

lemma comap_etaAway (s : A) (hs : s.fst ≠ 0) :
    PrimeSpectrum.comap (algebraMap A (Localization.Away s)) (etaAway s hs) = eta := by
  ext a
  simp only [PrimeSpectrum.comap_asIdeal, Ideal.mem_comap, etaAway, eta, RingHom.mem_ker,
    gAway_algebraMap, gen_apply, base_apply, Int.cast_eq_zero]

lemma snd_mul_of_fst_eq_zero {x y : A} (hy : y.fst = 0) :
    (x * y).snd = x.fst • y.snd := by
  simp [TrivSqZeroExt.snd_mul, hy]

lemma snd_mul_apply_of_fst_eq_zero {x y : A} (hy : y.fst = 0) (i : I) :
    (x * y).snd i = (x.fst : ZMod i.1.val) * y.snd i := by
  rw [snd_mul_of_fst_eq_zero hy, DFinsupp.smul_apply, zsmul_eq_mul]

lemma clear_localized_span {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (g : R) (n : ℕ) (c : Fin n → M) (dg : Fin n → Submonoid.powers g)
    (m : M)
    (hmem : LocalizedModule.mk m (1 : Submonoid.powers g) ∈
      Submodule.span (Localization.Away g)
        (Set.range (fun i : Fin n => LocalizedModule.mk (c i) (dg i)))) :
    ∃ (u : Submonoid.powers g) (w : Fin n → R),
      u.1 • m = ∑ i : Fin n, w i • c i := by
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨r, hr_sum⟩ := hmem
  have hr_mk : ∀ i : Fin n, ∃ (z : R) (dr : Submonoid.powers g),
      r i = Localization.mk z dr := by
    intro i
    obtain ⟨⟨z, dr⟩, h⟩ := Quotient.exists_rep (r i)
    exact ⟨z, dr, h.symm⟩
  choose z dr hr_eq using hr_mk
  let P_g : Submonoid.powers g := ∏ i : Fin n, (dr i * dg i)
  let q_g : Fin n → Submonoid.powers g := fun i => ∏ j ∈ Finset.univ.erase i, (dr j * dg j)
  have hq_g : ∀ i : Fin n, dr i * dg i * q_g i = P_g := fun i =>
    Finset.mul_prod_erase Finset.univ (fun j => dr j * dg j) (Finset.mem_univ i)
  have hmk_eq : LocalizedModule.mk (P_g.1 • m) (1 : Submonoid.powers g) =
      LocalizedModule.mk (∑ i : Fin n, ((q_g i).1 * z i) • c i) (1 : Submonoid.powers g) := by
    have h1 : Localization.mk P_g.1 (1 : Submonoid.powers g) •
        LocalizedModule.mk m (1 : Submonoid.powers g) =
        LocalizedModule.mk (P_g.1 • m) (1 : Submonoid.powers g) := by
      simp [LocalizedModule.mk_smul_mk]
    rw [← h1, ← hr_sum, Finset.smul_sum]
    have hterm : ∀ i : Fin n,
        Localization.mk P_g.1 (1 : Submonoid.powers g) •
          (r i • LocalizedModule.mk (c i) (dg i)) =
        LocalizedModule.mk (((q_g i).1 * z i) • c i) (1 : Submonoid.powers g) := by
      intro i
      rw [hr_eq i, smul_smul, Localization.mk_mul, one_mul, LocalizedModule.mk_smul_mk,
        LocalizedModule.mk_eq]
      refine ⟨1, ?_⟩
      simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul]
      rw [← hq_g i]
      simp only [Submonoid.coe_mul]
      rw [← mul_smul, mul_assoc]
    simp_rw [hterm]
    clear h1 hterm hr_sum
    induction (Finset.univ : Finset (Fin n)) using Finset.cons_induction with
    | empty => simp [LocalizedModule.zero_mk]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, ih, LocalizedModule.mk_add_mk]
      simp
  rw [LocalizedModule.mk_eq] at hmk_eq
  obtain ⟨u_g, hu_g⟩ := hmk_eq
  refine ⟨u_g * P_g, fun i => u_g.1 * ((q_g i).1 * z i), ?_⟩
  simp only [one_smul, Submonoid.smul_def, Submonoid.coe_mul, mul_smul] at hu_g ⊢
  rw [hu_g, Finset.smul_sum]

lemma away_ker_contradiction (s : A) (hs : s.fst ≠ 0) (p : ℕ) [Fact p.Prime] (hp : p.Prime)
    (hs_mod : (s.fst : ZMod p) ≠ 0)
    (g : Localization.Away s)
    (hg_mod : IsLocalization.Away.lift s (g := (Int.castRingHom (ZMod p)).comp base)
      (isUnit_iff_ne_zero.mpr hs_mod) g ≠ 0)
    (n : ℕ) (c : Fin n → Localization.Away s)
    (hc : ∀ i : Fin n, gAway s hs (c i) = 0)
    (hgen : ∀ (k : ℕ), ∃ (u : Submonoid.powers g) (w : Fin n → Localization.Away s),
      u.1 * algebraMap A (Localization.Away s)
        (TrivSqZeroExt.inr (DFinsupp.single (⟨p, hp⟩, k) (1 : ZMod p))) =
      ∑ i : Fin n, w i * c i) : False := by
  let B := Localization.Away s
  let πA : A →+* ZMod p := (Int.castRingHom (ZMod p)).comp base
  let πB : B →+* ZMod p := IsLocalization.Away.lift s (g := πA) (isUnit_iff_ne_zero.mpr hs_mod)
  have hπB_alg : ∀ a : A, πB (algebraMap A B a) = (a.fst : ZMod p) := fun a =>
    IsLocalization.lift_eq _ a
  have hc_surj : ∀ i : Fin n, ∃ (a : A) (dc : Submonoid.powers s),
      c i * algebraMap A B dc.1 = algebraMap A B a := by
    intro i
    obtain ⟨⟨a, dc⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) (c i)
    exact ⟨a, dc, h⟩
  choose a dc ha_eq using hc_surj
  have ha_fst : ∀ i : Fin n, (a i).fst = 0 := by
    intro i
    have h0 : gAway s hs (algebraMap A B (a i)) = 0 := by
      rw [← ha_eq i, map_mul, hc i, zero_mul]
    rw [gAway_algebraMap, gen_apply] at h0
    exact_mod_cast h0
  let suppAll : Finset I := Finset.univ.biUnion (fun i : Fin n => (a i).snd.support)
  let k : ℕ := (suppAll.image Prod.snd).sup id + 1
  let idx : I := (⟨p, hp⟩, k)
  have ha_idx : ∀ i : Fin n, (a i).snd idx = 0 := by
    intro i
    by_contra hne
    have hmem : idx ∈ suppAll :=
      Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, DFinsupp.mem_support_iff.mpr hne⟩
    have hk_mem : k ∈ suppAll.image Prod.snd :=
      Finset.mem_image.mpr ⟨idx, hmem, rfl⟩
    have hle : k ≤ (suppAll.image Prod.snd).sup id := Finset.le_sup (f := id) hk_mem
    omega
  let ek : A := TrivSqZeroExt.inr (DFinsupp.single idx (1 : ZMod p))
  have hek_fst : ek.fst = 0 := rfl
  have hek_idx : ek.snd idx = 1 := by simp [ek, idx]
  obtain ⟨u_g, w, hB_eq⟩ := hgen k
  obtain ⟨M, hM⟩ := u_g.2
  obtain ⟨⟨g_num, d_g⟩, hg_num⟩ := IsLocalization.surj (Submonoid.powers s) g
  have hg_num_mod : (g_num.fst : ZMod p) ≠ 0 := by
    have h1 : πB (algebraMap A B g_num) = πB g * πB (algebraMap A B d_g.1) := by
      rw [← hg_num, map_mul]
    rw [hπB_alg, hπB_alg] at h1
    rw [h1]
    obtain ⟨eg, heg⟩ := d_g.2
    have hdg_mod : (d_g.1.fst : ZMod p) ≠ 0 := by
      rw [← heg, TrivSqZeroExt.fst_pow, Int.cast_pow]
      exact pow_ne_zero eg hs_mod
    exact mul_ne_zero hg_mod hdg_mod
  have hw_surj : ∀ i : Fin n, ∃ (w_num : A) (dw : Submonoid.powers s),
      w i * algebraMap A B dw.1 = algebraMap A B w_num := by
    intro i
    obtain ⟨⟨w_num, dw⟩, h⟩ := IsLocalization.surj (Submonoid.powers s) (w i)
    exact ⟨w_num, dw, h⟩
  choose w_num dw hw_eq using hw_surj
  let d_all : Submonoid.powers s := ∏ i : Fin n, (dw i * dc i)
  let Q_s : Submonoid.powers s := d_g ^ M * d_all
  let q_s : Fin n → Submonoid.powers s := fun i =>
    d_g ^ M * ∏ j ∈ Finset.univ.erase i, (dw j * dc j)
  have hq_s : ∀ i : Fin n, dw i * dc i * q_s i = Q_s := by
    intro i
    dsimp [q_s, Q_s, d_all]
    rw [← mul_assoc, mul_comm (dw i * dc i) (d_g ^ M), mul_assoc]
    congr 1
    exact Finset.mul_prod_erase Finset.univ (fun j => dw j * dc j) (Finset.mem_univ i)
  have hB_cleared : algebraMap A B (d_all.1 * g_num ^ M * ek) =
      algebraMap A B (∑ i : Fin n, (q_s i).1 * w_num i * a i) := by
    have hmul := congrArg (· * algebraMap A B Q_s.1) hB_eq
    have hLHS : u_g.1 * algebraMap A B ek * algebraMap A B Q_s.1 =
        algebraMap A B (d_all.1 * g_num ^ M * ek) := by
      rw [← hM]
      dsimp [Q_s]
      rw [map_mul, map_pow]
      have hpow : g ^ M * algebraMap A B d_g.1 ^ M = algebraMap A B (g_num ^ M) := by
        rw [← mul_pow, hg_num, map_pow]
      calc g ^ M * algebraMap A B ek * (algebraMap A B d_g.1 ^ M * algebraMap A B d_all.1)
          = algebraMap A B d_all.1 * (g ^ M * algebraMap A B d_g.1 ^ M) * algebraMap A B ek := by ring
        _ = algebraMap A B d_all.1 * algebraMap A B (g_num ^ M) * algebraMap A B ek := by rw [hpow]
        _ = algebraMap A B (d_all.1 * g_num ^ M * ek) := by simp [map_mul]
    have hRHS : (∑ i : Fin n, w i * c i) * algebraMap A B Q_s.1 =
        algebraMap A B (∑ i : Fin n, (q_s i).1 * w_num i * a i) := by
      rw [Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl ?_
      intro i _
      rw [← hq_s i, Submonoid.coe_mul, Submonoid.coe_mul, map_mul, map_mul]
      calc w i * c i * (algebraMap A B (dw i).1 * algebraMap A B (dc i).1 *
            algebraMap A B (q_s i).1)
          = algebraMap A B (q_s i).1 * (w i * algebraMap A B (dw i).1) *
            (c i * algebraMap A B (dc i).1) := by ring
        _ = algebraMap A B (q_s i).1 * algebraMap A B (w_num i) * algebraMap A B (a i) := by
            rw [hw_eq i, ha_eq i]
        _ = algebraMap A B ((q_s i).1 * w_num i * a i) := by simp [map_mul]
    rw [← hLHS, ← hRHS]
    exact hmul
  obtain ⟨t_s, ht_s⟩ := IsLocalization.exists_of_eq (M := Submonoid.powers s) hB_cleared
  have hA_idx := congrArg (fun z : A => z.snd idx) ht_s
  have hRHS_zero : (t_s.1 * ∑ i : Fin n, (q_s i).1 * w_num i * a i).snd idx = 0 := by
    rw [Finset.mul_sum, TrivSqZeroExt.snd_sum]
    simp only [DFinsupp.finset_sum_apply]
    refine Finset.sum_eq_zero ?_
    intro i _
    rw [← mul_assoc, snd_mul_apply_of_fst_eq_zero (ha_fst i), ha_idx i, mul_zero]
  have hLHS_ne : (t_s.1 * (d_all.1 * g_num ^ M * ek)).snd idx ≠ 0 := by
    rw [← mul_assoc, snd_mul_apply_of_fst_eq_zero hek_fst, hek_idx, mul_one]
    simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.fst_pow, Int.cast_mul, Int.cast_pow]
    obtain ⟨et, het⟩ := t_s.2
    obtain ⟨ea, hea⟩ := d_all.2
    have ht_mod : (t_s.1.fst : ZMod p) ≠ 0 := by
      rw [← het, TrivSqZeroExt.fst_pow, Int.cast_pow]
      exact pow_ne_zero et hs_mod
    have ha_mod : (d_all.1.fst : ZMod p) ≠ 0 := by
      rw [← hea, TrivSqZeroExt.fst_pow, Int.cast_pow]
      exact pow_ne_zero ea hs_mod
    exact mul_ne_zero ht_mod (mul_ne_zero ha_mod (pow_ne_zero M hg_num_mod))
  exact hLHS_ne (hA_idx.trans hRHS_zero)

lemma extract_away_ker {B : Type} [CommRing B] (f : A →+* B) (gB : B →+* ℚ)
    (P : ModuleCat B) (hP : LocalAffineCoherent P)
    (e : (letI : Algebra B ℚ := gB.toAlgebra; ℚ ⊗[B] P) ≃ ℚ)
    (p : ℕ) (hp : p.Prime) [Fact p.Prime] (πB : B →+* ZMod p) :
    ∃ (g : B), πB g ≠ 0 ∧ ∃ (n : ℕ) (c : Fin n → B),
      (∀ i : Fin n, gB (c i) = 0) ∧
      ∀ (k : ℕ), ∃ (u : Submonoid.powers g) (w : Fin n → B),
        u.1 * f (TrivSqZeroExt.inr (DFinsupp.single (⟨p, hp⟩, k) (1 : ZMod p))) =
        ∑ i : Fin n, w i * c i := by
  letI : Algebra B ℚ := gB.toAlgebra
  have hnt : Nontrivial (ℚ ⊗[B] P) := e.symm.injective.nontrivial
  have hx_exists : ∃ x : P, (1 : ℚ) ⊗ₜ[B] x ≠ 0 := by
    by_contra h
    push_neg at h
    have hsub : Subsingleton (ℚ ⊗[B] P) := by
      refine subsingleton_iff_forall_eq 0 |>.mpr ?_
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul q x =>
        have hqx : q ⊗ₜ[B] x = q • ((1 : ℚ) ⊗ₜ[B] x) := by
          rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [hqx, h x, smul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    exact not_subsingleton (ℚ ⊗[B] P) hsub
  obtain ⟨x, hx⟩ := hx_exists
  let qp : PrimeSpectrum B := ⟨RingHom.ker πB, RingHom.ker_isPrime πB⟩
  let φ : B →ₗ[B] P := LinearMap.toSpanSingleton B P ((p : B) • x)
  have hlocK := hP.2 B φ
  obtain ⟨g, hg_not_mem, hfin⟩ := hlocK qp
  have hg_mod : πB g ≠ 0 := by
    intro h0
    exact hg_not_mem h0
  obtain ⟨n, v, hv_span⟩ := Module.Finite.exists_fin (R := Localization.Away g)
    (M := LocalizedModule.Away g φ.ker)
  have hv_mk : ∀ i : Fin n, ∃ (c : φ.ker) (dg : Submonoid.powers g),
      v i = LocalizedModule.mk c dg := by
    intro i
    obtain ⟨⟨c, dg⟩, h⟩ := Quotient.exists_rep (v i)
    exact ⟨c, dg, h.symm⟩
  choose c dg hv_eq using hv_mk
  have hc_gB : ∀ i : Fin n, gB (c i).1 = 0 := by
    intro i
    have hker : ((p : B) * (c i).1) • x = 0 := by
      have hmem : (c i).1 ∈ φ.ker := (c i).2
      rw [LinearMap.mem_ker] at hmem
      change (c i).1 • ((p : B) • x) = 0 at hmem
      rwa [← mul_smul, mul_comm] at hmem
    have htmul : ((p : ℚ) * gB (c i).1) • ((1 : ℚ) ⊗ₜ[B] x) = 0 := by
      have h1 : (1 : ℚ) ⊗ₜ[B] (((p : B) * (c i).1) • x) = 0 := by rw [hker, TensorProduct.tmul_zero]
      rw [← TensorProduct.smul_tmul, Algebra.smul_def] at h1
      rw [TensorProduct.smul_tmul']
      simpa [RingHom.algebraMap_toAlgebra, map_mul, map_natCast, smul_eq_mul] using h1
    by_contra hne
    have hq : (p : ℚ) * gB (c i).1 ≠ 0 :=
      mul_ne_zero (Nat.cast_ne_zero.mpr hp.ne_zero) hne
    have h0 : (1 : ℚ) ⊗ₜ[B] x = 0 := by
      calc (1 : ℚ) ⊗ₜ[B] x
          = ((p : ℚ) * gB (c i).1)⁻¹ • (((p : ℚ) * gB (c i).1) • ((1 : ℚ) ⊗ₜ[B] x)) := by
            rw [inv_smul_smul₀ hq]
        _ = 0 := by rw [htmul, smul_zero]
    exact hx h0
  refine ⟨g, hg_mod, n, fun i => (c i).1, hc_gB, ?_⟩
  intro k
  let idx : I := (⟨p, hp⟩, k)
  let ek : A := TrivSqZeroExt.inr (DFinsupp.single idx (1 : ZMod p))
  have hek_fst : ek.fst = 0 := rfl
  have hpek : (p : A) * ek = 0 := by
    apply TrivSqZeroExt.ext
    · simp [hek_fst]
    · rw [snd_mul_of_fst_eq_zero hek_fst]
      ext j
      simp only [ek, TrivSqZeroExt.fst_natCast, TrivSqZeroExt.snd_inr, TrivSqZeroExt.snd_zero,
        DFinsupp.smul_apply, DFinsupp.zero_apply]
      by_cases hj : j = idx
      · subst hj
        simp [idx, zsmul_eq_mul, ZMod.natCast_self]
      · simp [DFinsupp.single_eq_of_ne hj]
  let bk : B := f ek
  have hbk_ker : bk ∈ φ.ker := by
    rw [LinearMap.mem_ker]
    change bk • ((p : B) • x) = 0
    rw [← mul_smul, mul_comm, ← map_natCast f, ← map_mul, hpek, map_zero]
    exact zero_smul B x
  have hmem_span : LocalizedModule.mk (⟨bk, hbk_ker⟩ : φ.ker) (1 : Submonoid.powers g) ∈
      Submodule.span (Localization.Away g)
        (Set.range (fun i : Fin n => LocalizedModule.mk (c i) (dg i))) := by
    have hrange : (fun i : Fin n => LocalizedModule.mk (c i) (dg i)) = v :=
      funext (fun i => (hv_eq i).symm)
    rw [hrange, hv_span]
    trivial
  obtain ⟨u_g, w, hu_g⟩ := clear_localized_span g n c dg ⟨bk, hbk_ker⟩ hmem_span
  refine ⟨u_g, w, ?_⟩
  have hval := congrArg Subtype.val hu_g
  simpa only [AddSubmonoid.coe_finset_sum, Submodule.coe_sum, SetLike.val_smul,
    smul_eq_mul] using hval

lemma not_nonempty_genericPullback (s : A) (hs : s.fst ≠ 0)
    (F : (Spec (CommRingCat.of (Localization.Away s))).Modules)
    (hF : AffineCohSheaf F) :
    ¬ Nonempty (genericPullback s hs ((AlgebraicGeometry.moduleSpecΓFunctor
      (R := CommRingCat.of (Localization.Away s))).obj F) ≃ ℚ) := by
  rintro ⟨e⟩
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (s.fst.natAbs + 1)
  haveI : Fact p.Prime := ⟨hp⟩
  have hs_mod : (s.fst : ZMod p) ≠ 0 := by
    intro h0
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at h0
    have hdvd : p ∣ s.fst.natAbs := Int.natCast_dvd.mp h0
    have hle : p ≤ s.fst.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hs) hdvd
    omega
  let πB : Localization.Away s →+* ZMod p :=
    IsLocalization.Away.lift s (g := (Int.castRingHom (ZMod p)).comp base)
      (isUnit_iff_ne_zero.mpr hs_mod)
  unfold genericPullback at e
  obtain ⟨g, hg_mod, n, c, hc, hgen⟩ :=
    extract_away_ker (B := Localization.Away s) (algebraMap A (Localization.Away s)) (gAway s hs)
      ((AlgebraicGeometry.moduleSpecΓFunctor
        (R := CommRingCat.of (Localization.Away s))).obj F)
      hF.2 e p hp πB
  exact away_ker_contradiction s hs p hp hs_mod g hg_mod n c hc hgen

end
end OMA.P_mo_481570

theorem OMA.solution : type_of% @OMA.S_mo_481570.main := by
  refine ⟨OMA.P_mo_481570.isGenericPoint_eta,
    OMA.P_mo_481570.stalk_eta_equiv_rat,
    OMA.P_mo_481570.affineCoherent_rat,
    OMA.P_mo_481570.exists_basicOpen_le,
    fun s => ⟨awayChart s⟩,
    fun s hs => ⟨OMA.P_mo_481570.comap_etaAway s hs,
      OMA.P_mo_481570.gAway_algebraMap s hs,
      OMA.P_mo_481570.not_nonempty_genericPullback s hs⟩⟩

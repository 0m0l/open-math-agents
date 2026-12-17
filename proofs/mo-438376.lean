import OMAStatements.S_mo_438376

namespace OMA.S_mo_438376.Aux

theorem core {R : Type} [CommRing R] [IsNoetherianRing R] {X : Type*} [AddCommGroup X]
    [Module R X] [Module.Finite R X] (I : Ideal R) (S : Submonoid R) (n : ℕ)
    (L₀ : Submodule R X) (hL : I ^ n • (⊤ : Submodule R X) ≤ L₀) :
    ∀ L : Submodule R X, L₀ ≤ L →
    ∃ (Ps : List (Ideal R)) (c : ℕ), (∀ P ∈ Ps, P.IsPrime ∧ I ≤ P ∧ Disjoint (P : Set R) S) ∧
      ∀ e : X, (∀ P ∈ Ps, ∃ t ∉ P, t • e ∈ P ^ c • (⊤ : Submodule R X) ⊔ L₀) →
        ∃ s ∈ S, s • e ∈ L := by
  intro L
  induction L using WellFoundedGT.induction with
  | _ L ih =>
  intro hL0
  by_cases htop : L = ⊤
  · refine ⟨[], 0, by simp, fun e _ => ⟨1, S.one_mem, by simp [htop]⟩⟩
  have : Nontrivial (X ⧸ L) := Submodule.Quotient.nontrivial_iff.2 htop
  obtain ⟨P, hP⟩ := associatedPrimes.nonempty R (X ⧸ L)
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hP
  obtain ⟨hPp, xb, hPx⟩ := hP
  obtain ⟨x, rfl⟩ := Submodule.Quotient.mk_surjective L xb
  have memP : ∀ r, r ∈ P ↔ r • x ∈ L := by
    intro r
    rw [hPx, Submodule.mem_colon_singleton, Submodule.mem_bot, ← Submodule.Quotient.mk_smul,
      Submodule.Quotient.mk_eq_zero]
  have hxL : x ∉ L := by
    intro h
    exact hPp.ne_top ((Ideal.eq_top_iff_one _).2 ((memP 1).2 (by simpa using h)))
  have hIP : I ≤ P := by
    apply hPp.le_of_pow_le
    intro r hr
    rw [memP]
    exact hL0 (hL (Submodule.smul_mem_smul hr Submodule.mem_top))
  set N : Submodule R X := L ⊔ Submodule.span R {x} with hN
  have hLN : L < N := by
    refine lt_of_le_of_ne le_sup_left ?_
    intro h
    apply hxL
    rw [h]
    exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self x)
  obtain ⟨Ps', c', hPs', hc'⟩ := ih N hLN (hL0.trans hLN.le)
  have memN : ∀ y ∈ N, ∃ l ∈ L, ∃ r : R, y = l + r • x := by
    intro y hy
    obtain ⟨l, hl, z, hz, rfl⟩ := Submodule.mem_sup.1 hy
    obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hz
    exact ⟨l, hl, r, rfl⟩
  have PN : P • N ≤ L := by
    rw [Submodule.smul_le]
    intro r hr y hy
    obtain ⟨l, hl, a, rfl⟩ := memN y hy
    rw [smul_add, smul_comm]
    exact L.add_mem (L.smul_mem _ hl) (L.smul_mem _ ((memP r).1 hr))
  by_cases hdisj : Disjoint (P : Set R) S
  · obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul P N
    refine ⟨P :: Ps', max c' (k + 1), ?_, ?_⟩
    · intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact ⟨hPp, hIP, hdisj⟩
      · exact hPs' Q hQ
    intro e he
    have he' : ∀ Q ∈ Ps', ∃ t ∉ Q, t • e ∈ Q ^ c' • (⊤ : Submodule R X) ⊔ L₀ := by
      intro Q hQ
      obtain ⟨t, ht, hte⟩ := he Q (List.mem_cons_of_mem _ hQ)
      refine ⟨t, ht, ?_⟩
      exact (sup_le_sup_right (Submodule.smul_mono_left
        (Ideal.pow_le_pow_right (le_max_left c' (k + 1)))) L₀) hte
    obtain ⟨s, hs, hse⟩ := hc' e he'
    obtain ⟨t, ht, hte⟩ := he P List.mem_cons_self
    refine ⟨s, hs, ?_⟩
    have h1 : t • s • e ∈ P ^ (max c' (k + 1)) • (⊤ : Submodule R X) ⊔ L := by
      rw [smul_comm]
      exact Submodule.smul_mem _ _ (sup_le_sup_left hL0 _ hte)
    obtain ⟨p, hp, l, hl, hpl⟩ := Submodule.mem_sup.1 h1
    have hpN : p ∈ N := by
      have : p = t • s • e - l := by rw [← hpl]; abel
      rw [this]
      exact N.sub_mem (N.smul_mem _ hse) (le_sup_left (a := L) hl)
    have hpL : p ∈ L := by
      have hmem : p ∈ P ^ (max c' (k + 1)) • (⊤ : Submodule R X) ⊓ N := ⟨hp, hpN⟩
      rw [hk _ (le_trans (Nat.le_succ k) (le_max_right _ _))] at hmem
      apply PN
      refine Submodule.smul_mono ?_ inf_le_right hmem
      calc P ^ (max c' (k + 1) - k) ≤ P ^ 1 :=
            Ideal.pow_le_pow_right (by omega)
        _ = P := pow_one P
    have htse : t • s • e ∈ L := by rw [← hpl]; exact L.add_mem hpL hl
    obtain ⟨l', hl', r, hr⟩ := memN _ hse
    rw [hr] at htse ⊢
    have : (t * r) • x ∈ L := by
      rw [mul_smul]
      have := L.sub_mem htse (L.smul_mem t hl')
      simpa [smul_add] using this
    rw [← memP] at this
    have hr' : r ∈ P := (hPp.mem_or_mem this).resolve_left ht
    exact L.add_mem hl' ((memP r).1 hr')
  · rw [Set.not_disjoint_iff] at hdisj
    obtain ⟨s0, hs0P, hs0S⟩ := hdisj
    refine ⟨Ps', c', hPs', ?_⟩
    intro e he
    obtain ⟨s, hs, hse⟩ := hc' e he
    refine ⟨s0 * s, S.mul_mem hs0S hs, ?_⟩
    rw [mul_smul]
    exact PN (Submodule.smul_mem_smul hs0P hse)

open CategoryTheory in
theorem refine2 {J : Type} [Category J] [IsCofiltered J] {j : J}
    (Φ Ψ : ∀ i : J, (i ⟶ j) → Prop)
    (hΨ : ∀ i i' (v : i' ⟶ i) (u : i ⟶ j), Ψ i u → Ψ i' (v ≫ u))
    (hΦ : ∀ i i' (v : i' ⟶ i) (u : i ⟶ j), Φ i u → Φ i' (v ≫ u))
    (h1 : ∃ i u, Φ i u) (h2 : ∃ i u, Ψ i u) : ∃ i u, Φ i u ∧ Ψ i u := by
  obtain ⟨i1, u1, h1⟩ := h1
  obtain ⟨i2, u2, h2⟩ := h2
  obtain ⟨k, g, g', hg⟩ := IsCofiltered.cospan u1 u2
  exact ⟨k, g ≫ u1, hΦ _ _ g u1 h1, hg ▸ hΨ _ _ g' u2 h2⟩

open CategoryTheory in
theorem refineList {J : Type} [Category J] [IsCofiltered J] {j : J} {α : Type}
    (Φ : α → ∀ i : J, (i ⟶ j) → Prop)
    (hΦ : ∀ a i i' (v : i' ⟶ i) (u : i ⟶ j), Φ a i u → Φ a i' (v ≫ u))
    (l : List α) (h : ∀ a ∈ l, ∃ i u, Φ a i u) : ∃ i u, ∀ a ∈ l, Φ a i u := by
  induction l with
  | nil => exact ⟨j, 𝟙 j, by simp⟩
  | cons a l ih =>
    obtain ⟨i, u, h1, h2⟩ := refine2 (Φ a) (fun i u => ∀ b ∈ l, Φ b i u)
      (fun i i' v u hu b hb => hΦ b i i' v u (hu b hb)) (hΦ a)
      (h a List.mem_cons_self) (ih fun b hb => h b (List.mem_cons_of_mem _ hb))
    refine ⟨i, u, ?_⟩
    intro b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · exact h1
    · exact h2 b hb

theorem lmap_mk {R : Type} [CommRing R] (I : Ideal R) (S : Submonoid R) {m n : ℕ} (h : n ≤ m)
    {M N : ModuleCat R} (f : M ⟶ N) (a : M) (s : S) :
    localizedMap I S h f (LocalizedModule.mk (Submodule.Quotient.mk a) s) =
      LocalizedModule.mk (Submodule.Quotient.mk (f.hom a)) s := by
  unfold localizedMap
  rw [IsLocalizedModule.map_LocalizedModules]
  rfl

theorem mk_zero_iff {R : Type} [CommRing R] (S : Submonoid R) {X : Type*} [AddCommGroup X]
    [Module R X] (x : X) (s : S) : LocalizedModule.mk x s = 0 ↔ ∃ u : S, u • x = 0 := by
  rw [IsLocalizedModule.mk_eq_mk', IsLocalizedModule.mk'_eq_zero']

theorem qmk_smul_zero {R : Type} [CommRing R] {X : Type*} [AddCommGroup X] [Module R X]
    (p : Submodule R X) (S : Submonoid R) (u : S) (x : X) :
    u • (Submodule.Quotient.mk x : X ⧸ p) = 0 ↔ (u : R) • x ∈ p := by
  rw [Submonoid.smul_def, ← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero]

end OMA.S_mo_438376.Aux

open CategoryTheory OMA.S_mo_438376 OMA.S_mo_438376.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_438376.main := by
  intro R _ _ I S J _ _ M N f hfin H j n
  have nat : ∀ {i i' : J} (v : i' ⟶ i) (z : M.obj i'),
      (f.app i).hom ((M.map v).hom z) = (N.map v).hom ((f.app i').hom z) := by
    intro i i' v z
    have := congrArg (fun g => g.hom z) (f.naturality v)
    simpa using this
  have := (hfin j).1
  have := (hfin j).2
  -- kernel part
  obtain ⟨PsA, cA, hPsA, hcA⟩ := core (X := ↑(M.obj j)) I S n (I ^ n • ⊤) le_rfl _ le_rfl
  obtain ⟨iA, uA, hA⟩ := refineList
    (fun (P : Ideal R) (i : J) (u : i ⟶ j) => ∀ z : M.obj i, (f.app i).hom z = 0 →
      ∃ t ∉ P, t • (M.map u).hom z ∈ P ^ cA • (⊤ : Submodule R (M.obj j)) ⊔
        I ^ n • (⊤ : Submodule R (M.obj j)))
    (by
      intro P i i' v u hu z hz
      have := hu ((M.map v).hom z) (by rw [nat, hz, map_zero])
      simpa using this)
    PsA (by
      intro P hP
      obtain ⟨hPp, hIP, hdisj⟩ := hPsA P hP
      obtain ⟨i, u, m, hm, hker, -⟩ := H P hIP hdisj j cA
      refine ⟨i, u, fun z hz => ?_⟩
      have h0 := hker (LocalizedModule.mk (Submodule.Quotient.mk z) 1)
        (by rw [lmap_mk, hz, Submodule.Quotient.mk_zero, LocalizedModule.zero_mk])
      rw [lmap_mk, mk_zero_iff] at h0
      obtain ⟨t, ht⟩ := h0
      rw [qmk_smul_zero] at ht
      exact ⟨t, t.2, le_sup_left (a := P ^ cA • (⊤ : Submodule R (M.obj j))) ht⟩)
  -- cokernel part
  obtain ⟨PsB, cB, hPsB, hcB⟩ := core (X := ↑(N.obj j)) I S n (I ^ n • ⊤ ⊔
    LinearMap.range (f.app j).hom) le_sup_left _ le_rfl
  obtain ⟨iB, uB, hB⟩ := refineList
    (fun (P : Ideal R) (i : J) (u : i ⟶ j) => ∀ b : N.obj i,
      ∃ t ∉ P, t • (N.map u).hom b ∈ P ^ cB • (⊤ : Submodule R (N.obj j)) ⊔
        (I ^ n • (⊤ : Submodule R (N.obj j)) ⊔ LinearMap.range (f.app j).hom))
    (by
      intro P i i' v u hu b
      have := hu ((N.map v).hom b)
      simpa using this)
    PsB (by
      intro P hP
      obtain ⟨hPp, hIP, hdisj⟩ := hPsB P hP
      obtain ⟨i, u, m, hm, -, hcok⟩ := H P hIP hdisj j cB
      refine ⟨i, u, fun b => ?_⟩
      obtain ⟨x, hx⟩ := hcok (LocalizedModule.mk (Submodule.Quotient.mk b) 1)
      induction x using LocalizedModule.induction_on with
      | h q t' =>
      obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
      rw [lmap_mk, lmap_mk, LocalizedModule.mk_eq] at hx
      obtain ⟨w, hw⟩ := hx
      have hw' : (Submodule.Quotient.mk (((w : R) * t') • (N.map u).hom b) :
          N.obj j ⧸ P ^ cB • (⊤ : Submodule R (N.obj j))) =
          Submodule.Quotient.mk ((w : R) • (f.app j).hom a) := by
        simp only [Submonoid.smul_def, one_smul, ← Submodule.Quotient.mk_smul, mul_smul] at hw ⊢
        exact hw.symm
      rw [Submodule.Quotient.eq] at hw'
      refine ⟨(w : R) * t', (w * t').2, ?_⟩
      have : ((w : R) * t') • (N.map u).hom b = (((w : R) * t') • (N.map u).hom b -
          (w : R) • (f.app j).hom a) + (f.app j).hom ((w : R) • a) := by
        rw [map_smul]; abel
      rw [this]
      exact Submodule.add_mem _ (Submodule.mem_sup_left hw')
        (Submodule.mem_sup_right (Submodule.mem_sup_right ⟨_, rfl⟩)))
  have hA' : ∀ z : M.obj iA, (f.app iA).hom z = 0 →
      ∃ s ∈ S, s • (M.map uA).hom z ∈ I ^ n • (⊤ : Submodule R (M.obj j)) :=
    fun z hz => hcA _ (fun P hP => hA P hP z hz)
  have hB' : ∀ b : N.obj iB, ∃ s ∈ S, s • (N.map uB).hom b ∈
      I ^ n • (⊤ : Submodule R (N.obj j)) ⊔ LinearMap.range (f.app j).hom :=
    fun b => hcB _ (fun P hP => hB P hP b)
  obtain ⟨i, u, hAi, hBi⟩ := refine2
    (fun i u => ∀ z : M.obj i, (f.app i).hom z = 0 →
      ∃ s ∈ S, s • (M.map u).hom z ∈ I ^ n • (⊤ : Submodule R (M.obj j)))
    (fun i u => ∀ b : N.obj i, ∃ s ∈ S, s • (N.map u).hom b ∈
      I ^ n • (⊤ : Submodule R (N.obj j)) ⊔ LinearMap.range (f.app j).hom)
    (by
      intro i i' v u hu b
      have := hu ((N.map v).hom b)
      simpa using this)
    (by
      intro i i' v u hu z hz
      have := hu ((M.map v).hom z) (by rw [nat, hz, map_zero])
      simpa using this)
    ⟨iA, uA, hA'⟩ ⟨iB, uB, hB'⟩
  have := (hfin i).2
  obtain ⟨k, hk⟩ := Ideal.exists_pow_inf_eq_pow_smul I (LinearMap.range (f.app i).hom)
  refine ⟨i, u, n + k, by omega, ?_, ?_⟩
  · intro x hx
    induction x using LocalizedModule.induction_on with
    | h q s =>
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    rw [lmap_mk, mk_zero_iff] at hx ⊢
    obtain ⟨s1, hs1⟩ := hx
    rw [qmk_smul_zero] at hs1
    have hmem : (f.app i).hom ((s1 : R) • a) ∈
        I ^ (n + k) • (⊤ : Submodule R (N.obj i)) ⊓ LinearMap.range (f.app i).hom :=
      ⟨by rwa [map_smul], ⟨_, rfl⟩⟩
    rw [hk _ (by omega), Nat.add_sub_cancel] at hmem
    have hmem2 : (f.app i).hom ((s1 : R) • a) ∈
        (I ^ n • (⊤ : Submodule R (M.obj i))).map (f.app i).hom := by
      rw [Submodule.map_smul'', ← LinearMap.range_eq_map]
      exact Submodule.smul_mono le_rfl inf_le_right hmem
    obtain ⟨a'', ha'', hfa''⟩ := hmem2
    obtain ⟨s, hs, hsz⟩ := hAi ((s1 : R) • a - a'') (by rw [map_sub, hfa'', sub_self])
    refine ⟨⟨s, hs⟩ * s1, ?_⟩
    rw [qmk_smul_zero]
    have h2 : (M.map u).hom a'' ∈ I ^ n • (⊤ : Submodule R (M.obj j)) :=
      Submodule.smul_top_le_comap_smul_top _ _ ha''
    have : ((⟨s, hs⟩ * s1 : S) : R) • (M.map u).hom a =
        s • (M.map u).hom ((s1 : R) • a - a'') + s • (M.map u).hom a'' := by
      rw [map_sub, smul_sub, sub_add_cancel, map_smul, Submonoid.coe_mul, mul_smul]
    rw [this]
    exact Submodule.add_mem _ hsz (Submodule.smul_mem _ _ h2)
  · intro y
    induction y using LocalizedModule.induction_on with
    | h q s =>
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ q
    obtain ⟨s0, hs0, hb⟩ := hBi b
    obtain ⟨z, hz, w, ⟨a, rfl⟩, hzw⟩ := Submodule.mem_sup.1 hb
    refine ⟨LocalizedModule.mk (Submodule.Quotient.mk a) (⟨s0, hs0⟩ * s), ?_⟩
    rw [lmap_mk, lmap_mk, LocalizedModule.mk_eq]
    refine ⟨1, ?_⟩
    simp only [one_smul, Submonoid.smul_def, ← Submodule.Quotient.mk_smul]
    rw [Submodule.Quotient.eq]
    have : (s : R) • (f.app j).hom a - ((⟨s0, hs0⟩ * s : S) : R) • (N.map u).hom b =
        -((s : R) • z) := by
      rw [Submonoid.coe_mul, mul_comm, mul_smul, ← hzw, smul_add]
      abel
    rw [this]
    exact Submodule.neg_mem _ (Submodule.smul_mem _ _ hz)

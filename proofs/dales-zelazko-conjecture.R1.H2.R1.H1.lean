import OMAReductions.R_dales_zelazko_conjecture_R1_H2_R1

/-! Algebraic proof of Dales-Zelazko Lemma 1.9 (`Ring.jacobson A` is finitely generated). -/

private lemma comap_isMaximal_of_quotient {A : Type} [Ring A] (J : Ideal A) [J.IsTwoSided]
    (m : Ideal (A ⧸ J)) (hm : m.IsMaximal) :
    (m.comap (Ideal.Quotient.mk J)).IsMaximal := by
  let q : A →+* A ⧸ J := Ideal.Quotient.mk J
  have hsurj : Function.Surjective q := Ideal.Quotient.mk_surjective
  let M : Ideal A := m.comap q
  rw [Ideal.isMaximal_def]
  refine ⟨fun htop => hm.ne_top ?_, fun K hK => ?_⟩
  · rw [Ideal.eq_top_iff_one]
    have h1 : (1 : A) ∈ m.comap q := htop ▸ Submodule.mem_top
    exact h1
  · have hle : m ≤ Ideal.map q K := by
      intro y hy
      obtain ⟨x, rfl⟩ := hsurj y
      exact Ideal.mem_map_of_mem q (hK.le hy)
    have hlt : m < Ideal.map q K := by
      refine lt_of_le_of_ne hle ?_
      intro heq
      obtain ⟨x, hxK, hxM⟩ := SetLike.exists_of_lt hK
      exact hxM (heq ▸ Ideal.mem_map_of_mem q hxK)
    have htop : Ideal.map q K = ⊤ := hm.out.2 _ hlt
    rw [Ideal.eq_top_iff_one] at htop ⊢
    have hJle : J ≤ K := by
      intro z hz
      apply hK.le
      change q z ∈ m
      rw [Ideal.Quotient.eq_zero_iff_mem.mpr hz]
      exact m.zero_mem
    have h1map : (1 : A ⧸ J) ∈ Ideal.map q K := htop
    rw [Ideal.map_eq_submodule_map] at h1map
    obtain ⟨x, hxK, hqx⟩ := Submodule.mem_map.mp h1map
    have hsub : 1 - x ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_one]
      exact sub_eq_zero.mpr hqx.symm
    simpa using K.add_mem (hJle hsub) hxK

private lemma finite_iInf_maximal_eq_bot {Q : Type} [Ring Q] [Algebra ℂ Q]
    [Module.Finite ℂ Q] (hbot : Ring.jacobson Q = ⊥) :
    ∃ T : Finset {m : Ideal Q // m.IsMaximal}, (⨅ m ∈ T, m.1) = ⊥ := by
  classical
  have hsInf : sInf {m : Ideal Q | m.IsMaximal} = ⊥ := by
    rwa [← Ring.jacobson_eq_sInf_isMaximal]
  have hdesc : ∀ n : ℕ, ∀ S : Finset {m : Ideal Q // m.IsMaximal},
      Module.finrank ℂ ((⨅ m ∈ S, m.1).restrictScalars ℂ) = n →
      ∃ T : Finset {m : Ideal Q // m.IsMaximal}, (⨅ m ∈ T, m.1) = ⊥ := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro S hn
      let I : Ideal Q := ⨅ m ∈ S, m.1
      by_cases hI : I = ⊥
      · exact ⟨S, hI⟩
      · have hex : ∃ x ∈ I, x ≠ 0 := by
          by_contra! h
          exact hI (le_bot_iff.mp fun x hx => by simp [h x hx])
        obtain ⟨x, hxI, hx0⟩ := hex
        have hx_not_sInf : x ∉ sInf {m : Ideal Q | m.IsMaximal} := by
          rw [hsInf]
          exact hx0
        rw [Submodule.mem_sInf] at hx_not_sInf
        push Not at hx_not_sInf
        obtain ⟨m, hm_max, hxm⟩ := hx_not_sInf
        let m' : {m : Ideal Q // m.IsMaximal} := ⟨m, hm_max⟩
        let S' := insert m' S
        let I' : Ideal Q := ⨅ p ∈ S', p.1
        have hI'_le : I' ≤ I := le_iInf₂ fun p hp => iInf₂_le p (Finset.mem_insert_of_mem hp)
        have hI'_mem : I' ≤ m := iInf₂_le m' (Finset.mem_insert_self m' S)
        have hlt_sub : I'.restrictScalars ℂ < I.restrictScalars ℂ := by
          refine lt_of_le_of_ne hI'_le ?_
          intro heq
          have hxI' : x ∈ I'.restrictScalars ℂ := heq ▸ hxI
          exact hxm (hI'_mem hxI')
        have hlt_dim : Module.finrank ℂ (I'.restrictScalars ℂ) <
            Module.finrank ℂ (I.restrictScalars ℂ) :=
          Submodule.finrank_lt_finrank_of_lt hlt_sub
        exact ih (Module.finrank ℂ (I'.restrictScalars ℂ)) (hn ▸ hlt_dim) S' rfl
  exact hdesc (Module.finrank ℂ ((⨅ m ∈ (∅ : Finset {m : Ideal Q // m.IsMaximal}), m.1).restrictScalars ℂ)) ∅ rfl

theorem OMA.solution : OMA.R_dales_zelazko_conjecture_R1_H2_R1.H1 := by
  classical
  intro A _ _ hfin hDZ
  let J : Ideal A := Ring.jacobson A
  let Q := A ⧸ J
  let q : A →+* Q := Ideal.Quotient.mk J
  have hQ_bot : Ring.jacobson Q = ⊥ := Ring.jacobson_quotient_jacobson A
  obtain ⟨T₀, hT₀⟩ := finite_iInf_maximal_eq_bot (Q := Q) hQ_bot
  let P : ℕ → Prop := fun k =>
    ∃ T : Finset {m : Ideal Q // m.IsMaximal}, T.card = k ∧ (⨅ m ∈ T, m.1) = ⊥
  have hex : ∃ k, P k := ⟨T₀.card, T₀, rfl, hT₀⟩
  obtain ⟨T, hTcard, hTbot⟩ := Nat.find_spec hex
  have hmin : ∀ k' < T.card, ¬ P k' := fun k' hk' => Nat.find_min hex (hTcard ▸ hk')
  have hcoprime : ∀ m ∈ T, m.1 ⊔ (⨅ n ∈ T.erase m, n.1) = ⊤ := by
    intro m hm
    let K : Ideal Q := ⨅ n ∈ T.erase m, n.1
    have hnotle : ¬ K ≤ m.1 := by
      intro hKle
      have hKbot : K = ⊥ := by
        rw [← hTbot]
        refine le_antisymm ?_ (le_iInf₂ fun p hp => ?_)
        · exact le_iInf₂ fun p hp => by
            rcases eq_or_ne p m with rfl | hne
            · exact hKle
            · exact iInf₂_le p (Finset.mem_erase.mpr ⟨hne, hp⟩)
        · exact iInf₂_le p (Finset.erase_subset m T hp)
      exact hmin (T.erase m).card (Finset.card_erase_lt_of_mem hm) ⟨T.erase m, rfl, hKbot⟩
    have hlt : m.1 < m.1 ⊔ K := lt_of_le_of_ne le_sup_left (fun heq => hnotle (heq ▸ le_sup_right))
    exact m.2.out.2 _ hlt
  have hlift : ∀ m : T, ∃ a : A, 1 - a ∈ m.1.1.comap q ∧
      ∀ n : T, n ≠ m → a ∈ n.1.1.comap q := by
    intro m
    have h1 : (1 : Q) ∈ m.1.1 ⊔ ⨅ n ∈ T.erase m.1, n.1 := by
      rw [hcoprime m.1 m.2]
      exact Submodule.mem_top
    obtain ⟨u, hu, e, he, hue⟩ := Submodule.mem_sup.mp h1
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective e
    refine ⟨a, ?_, fun n hne => ?_⟩
    · change q (1 - a) ∈ m.1.1
      rw [map_sub, map_one]
      have hqa : q a = e := ha
      rw [hqa]
      have : 1 - e = u := sub_eq_iff_eq_add.mpr hue.symm
      rwa [this]
    · change q a ∈ n.1.1
      have hqa : q a = e := ha
      rw [hqa]
      have hmem : n.1 ∈ T.erase m.1 :=
        Finset.mem_erase.mpr ⟨fun heq => hne (Subtype.ext heq), n.2⟩
      have hle : (⨅ k ∈ T.erase m.1, k.1) ≤ n.1 := iInf₂_le n.1 hmem
      exact hle he
  choose a_vec ha_one ha_other using hlift
  let M : T → Ideal A := fun m => m.1.1.comap q
  have hM_max : ∀ m : T, (M m).IsMaximal :=
    fun m => comap_isMaximal_of_quotient J m.1.1 m.1.2
  have hM_fg : ∀ m : T, (M m).FG := fun m => hDZ (M m) (hM_max m)
  have hM_fin : ∀ m : T, Module.Finite A (M m) :=
    fun m => Module.Finite.iff_fg.mpr (hM_fg m)
  have hJle : ∀ m : T, J ≤ M m := by
    intro m x hx
    change q x ∈ m.1.1
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hx]
    exact m.1.1.zero_mem
  have hmemJ : ∀ x : A, (∀ m : T, x ∈ M m) → x ∈ J := by
    intro x hx
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    have hqmem : q x ∈ ⨅ m ∈ T, m.1 := by
      simp only [Submodule.mem_iInf]
      intro m hm
      exact hx ⟨m, hm⟩
    rwa [hTbot, Submodule.mem_bot] at hqmem
  let θ_fun : A × (∀ m : T, M m) → A :=
    fun aw => aw.1 - ∑ m : T, (aw.1 + (aw.2 m : A)) * a_vec m
  have θ_mem : ∀ aw, θ_fun aw ∈ J := by
    intro ⟨a, w⟩
    refine hmemJ _ fun n => ?_
    dsimp only [θ_fun]
    rw [← Finset.add_sum_erase Finset.univ (fun m : T => (a + (w m : A)) * a_vec m) (Finset.mem_univ n)]
    have hid : a - ((a + (w n : A)) * a_vec n +
        ∑ m ∈ Finset.univ.erase n, (a + (w m : A)) * a_vec m) =
        a * (1 - a_vec n) - ((w n : A) - (w n : A) * (1 - a_vec n)) -
        ∑ m ∈ Finset.univ.erase n, (a + (w m : A)) * a_vec m := by
      simp only [mul_sub, add_mul, mul_one]
      abel
    rw [hid]
    refine (M n).sub_mem ((M n).sub_mem ((M n).smul_mem a (ha_one n)) ?_) ?_
    · exact (M n).sub_mem (w n).2 ((M n).smul_mem (w n : A) (ha_one n))
    · refine (M n).sum_mem fun m hm => ?_
      exact (M n).smul_mem (a + (w m : A)) (ha_other m n (Finset.ne_of_mem_erase hm).symm)
  let θ : A × (∀ m : T, M m) →ₗ[A] J :=
    { toFun := fun aw => ⟨θ_fun aw, θ_mem aw⟩
      map_add' := fun x y => Subtype.ext <| by
        dsimp only [θ_fun]
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, Submodule.coe_add, add_mul,
          Finset.sum_add_distrib]
        abel
      map_smul' := fun r x => Subtype.ext <| by
        dsimp only [θ_fun]
        have h1 : (r • x).1 = r * x.1 := rfl
        have h2 : ∀ m : T, ((r • x).2 m : A) = r * (x.2 m : A) := fun _ => rfl
        have h3 : ∀ y : J, ((r • y : J) : A) = r * (y : A) := fun _ => rfl
        simp only [RingHom.id_apply, h1, h2, h3, ← mul_add, mul_assoc, ← Finset.mul_sum, ← mul_sub] }
  have hθ_surj : Function.Surjective θ := by
    intro ⟨x, hx⟩
    refine ⟨⟨x, fun m => ⟨-x, (M m).neg_mem (hJle m hx)⟩⟩, Subtype.ext ?_⟩
    simp [θ, θ_fun]
  have : ∀ m : T, Module.Finite A (M m) := hM_fin
  have hfinJ : Module.Finite A J := Module.Finite.of_surjective θ hθ_surj
  exact Module.Finite.iff_fg.mp hfinJ

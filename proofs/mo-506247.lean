import OMAStatements.S_mo_506247

open OMA.S_mo_506247

private lemma limit_step {X : Type} [LinearOrder X]
    {x : X} (u : ℕ → X) (hu_mono : StrictMono u)
    (hu_lt : ∀ k, u k < x) (hu_cof : ∀ y < x, ∃ k, y < u k)
    (g : (y : X) → y < x → X → ℕ)
    (hg_inj : ∀ y (hy : y < x), Set.InjOn (g y hy) (Set.Iio y))
    (hg_inf : ∀ y (hy : y < x), (Set.univ \ (g y hy '' Set.Iio y)).Infinite)
    (hg_coh : ∀ y₁ (hy₁ : y₁ < x) y₂ (hy₂ : y₂ < x), y₁ ≤ y₂ →
      {a ∈ Set.Iio y₁ | g y₁ hy₁ a ≠ g y₂ hy₂ a}.Finite) :
    ∃ f : X → ℕ,
      Set.InjOn f (Set.Iio x) ∧
      (Set.univ \ (f '' Set.Iio x)).Infinite ∧
      ∀ y (hy : y < x), {a ∈ Set.Iio y | g y hy a ≠ f a}.Finite := by
  classical
  let P : ℕ → (X → ℕ) × Finset ℕ → Prop := fun k p =>
    Set.InjOn p.1 (Set.Iio (u k)) ∧
    {a ∈ Set.Iio (u k) | p.1 a ≠ g (u k) (hu_lt k) a}.Finite ∧
    Disjoint (p.2 : Set ℕ) (p.1 '' Set.Iio (u k)) ∧
    p.2.card = k
  have hstep : ∀ k (p : (X → ℕ) × Finset ℕ), P k p →
      ∃ q : (X → ℕ) × Finset ℕ, P (k + 1) q ∧
        (∀ a < u k, q.1 a = p.1 a) ∧ p.2 ⊆ q.2 := by
    intro k ⟨hk, Rk⟩ ⟨h_inj, h_fin, h_disj, h_card⟩
    let g1 := g (u (k + 1)) (hu_lt (k + 1))
    let g0 := g (u k) (hu_lt k)
    have huk_lt : u k < u (k + 1) := hu_mono (Nat.lt_succ_self k)
    have hdiff_k : {a ∈ Set.Iio (u k) | hk a ≠ g1 a}.Finite := by
      have hsub : {a ∈ Set.Iio (u k) | hk a ≠ g1 a} ⊆
          {a ∈ Set.Iio (u k) | hk a ≠ g0 a} ∪ {a ∈ Set.Iio (u k) | g0 a ≠ g1 a} := by
        intro a ⟨ha, hne⟩
        by_cases h0 : hk a = g0 a
        · exact Or.inr ⟨ha, by rw [← h0]; exact hne⟩
        · exact Or.inl ⟨ha, h0⟩
      exact (h_fin.union (hg_coh (u k) (hu_lt k) (u (k + 1)) (hu_lt (k + 1)) huk_lt.le)).subset hsub
    let Fset : Set ℕ := hk '' {a ∈ Set.Iio (u k) | hk a ≠ g1 a}
    have hFfin : Fset.Finite := hdiff_k.image hk
    let U : Set ℕ := (Set.univ \ (g1 '' Set.Iio (u (k + 1)))) \ (Fset ∪ (Rk : Set ℕ))
    have hUinf : U.Infinite :=
      (hg_inf (u (k + 1)) (hu_lt (k + 1))).sdiff (hFfin.union Rk.finite_toSet)
    let r_new : ℕ := Nat.nth (· ∈ U) 0
    have hr_new_U : r_new ∈ U := Nat.nth_mem_of_infinite hUinf 0
    let R1 : Finset ℕ := insert r_new Rk
    have hr_new_not_Rk : r_new ∉ Rk := fun h => hr_new_U.2 (Or.inr h)
    have hR1_card : R1.card = k + 1 := by
      rw [Finset.card_insert_of_notMem hr_new_not_Rk, h_card]
    let Bset : Set X := {a ∈ Set.Iio (u (k + 1)) \ Set.Iio (u k) |
      g1 a ∈ (hk '' Set.Iio (u k)) ∪ (R1 : Set ℕ)}
    have hB_sub : g1 '' Bset ⊆ Fset ∪ (R1 : Set ℕ) := by
      rintro _ ⟨a, ⟨⟨ha1, ha0⟩, hmem⟩, rfl⟩
      rcases hmem with ⟨b, hb0, hba⟩ | hR
      · by_cases hbg : hk b = g1 b
        · exfalso
          have hbe : b ∈ Set.Iio (u (k + 1)) := lt_trans hb0 huk_lt
          have heq : b = a := hg_inj (u (k + 1)) (hu_lt (k + 1)) hbe ha1 (hbg.symm.trans hba)
          exact ha0 (heq ▸ hb0)
        · exact Or.inl ⟨b, ⟨hb0, hbg⟩, hba⟩
      · exact Or.inr hR
    have hBfin : Bset.Finite := by
      have hInjB : Set.InjOn g1 Bset :=
        (hg_inj (u (k + 1)) (hu_lt (k + 1))).mono (fun a ha => ha.1.1)
      exact Set.Finite.of_finite_image ((hFfin.union R1.finite_toSet).subset hB_sub) hInjB
    let B : Finset X := hBfin.toFinset
    let eB : B ≃ Fin (Fintype.card B) := Fintype.equivFin B
    let h1 : X → ℕ := fun a =>
      if a < u k then hk a
      else if hB : a ∈ B then Nat.nth (· ∈ U) ((eB ⟨a, hB⟩).1 + 1)
      else g1 a
    have h1_eq_hk : ∀ a < u k, h1 a = hk a := fun a ha => if_pos ha
    have h1_not_B_mem_U : ∀ (a : X) (hB : a ∈ B),
        Nat.nth (· ∈ U) ((eB ⟨a, hB⟩).1 + 1) ∈ U :=
      fun a hB => Nat.nth_mem_of_infinite hUinf _
    have hU_not_hk : ∀ n ∈ U, n ∉ hk '' Set.Iio (u k) := by
      intro n hnU ⟨b, hb0, hbn⟩
      by_cases hbg : hk b = g1 b
      · exact hnU.1.2 ⟨b, lt_trans hb0 huk_lt, hbg.symm.trans hbn⟩
      · exact hnU.2 (Or.inl ⟨b, ⟨hb0, hbg⟩, hbn⟩)
    have hU_not_g1 : ∀ n ∈ U, n ∉ g1 '' Set.Iio (u (k + 1)) := fun n hnU => hnU.1.2
    have h1_inj : Set.InjOn h1 (Set.Iio (u (k + 1))) := by
      intro a ha b hb hab
      by_cases ha0 : a < u k <;> by_cases hb0 : b < u k
      · rw [h1_eq_hk a ha0, h1_eq_hk b hb0] at hab
        exact h_inj ha0 hb0 hab
      · exfalso
        rw [h1_eq_hk a ha0] at hab
        simp only [h1, if_neg hb0] at hab
        split_ifs at hab with hbB
        · exact hU_not_hk _ (h1_not_B_mem_U b hbB) ⟨a, ha0, hab⟩
        · have hb_not_Bset : b ∉ Bset := by rwa [← Set.Finite.mem_toFinset hBfin]
          exact hb_not_Bset ⟨⟨hb, hb0⟩, Or.inl ⟨a, ha0, hab⟩⟩
      · exfalso
        rw [h1_eq_hk b hb0] at hab
        simp only [h1, if_neg ha0] at hab
        split_ifs at hab with haB
        · exact hU_not_hk _ (h1_not_B_mem_U a haB) ⟨b, hb0, hab.symm⟩
        · have ha_not_Bset : a ∉ Bset := by rwa [← Set.Finite.mem_toFinset hBfin]
          exact ha_not_Bset ⟨⟨ha, ha0⟩, Or.inl ⟨b, hb0, hab.symm⟩⟩
      · simp only [h1, if_neg ha0, if_neg hb0] at hab
        by_cases haB : a ∈ B <;> by_cases hbB : b ∈ B
        · simp only [dif_pos haB, dif_pos hbB] at hab
          have hinj_nth := (Nat.nth_strictMono hUinf).injective
          have h1' := hinj_nth hab
          have h2' : (eB ⟨a, haB⟩).1 = (eB ⟨b, hbB⟩).1 := Nat.succ.inj h1'
          have h3' : (⟨a, haB⟩ : B) = ⟨b, hbB⟩ := eB.injective (Fin.ext h2')
          exact congrArg Subtype.val h3'
        · exfalso
          simp only [dif_pos haB, dif_neg hbB] at hab
          exact hU_not_g1 _ (h1_not_B_mem_U a haB) ⟨b, hb, hab.symm⟩
        · exfalso
          simp only [dif_neg haB, dif_pos hbB] at hab
          exact hU_not_g1 _ (h1_not_B_mem_U b hbB) ⟨a, ha, hab⟩
        · simp only [dif_neg haB, dif_neg hbB] at hab
          exact hg_inj (u (k + 1)) (hu_lt (k + 1)) ha hb hab
    have h1_fin : {a ∈ Set.Iio (u (k + 1)) | h1 a ≠ g1 a}.Finite := by
      have hsub : {a ∈ Set.Iio (u (k + 1)) | h1 a ≠ g1 a} ⊆
          {a ∈ Set.Iio (u k) | hk a ≠ g1 a} ∪ (B : Set X) := by
        intro a ⟨ha, hne⟩
        by_cases ha0 : a < u k
        · rw [h1_eq_hk a ha0] at hne
          exact Or.inl ⟨ha0, hne⟩
        · simp only [h1, if_neg ha0] at hne
          by_cases haB : a ∈ B
          · exact Or.inr haB
          · simp [haB] at hne
      exact (hdiff_k.union B.finite_toSet).subset hsub
    have h1_disj : Disjoint (R1 : Set ℕ) (h1 '' Set.Iio (u (k + 1))) := by
      rw [Set.disjoint_left]
      rintro n hnR ⟨a, ha, rfl⟩
      by_cases ha0 : a < u k
      · rw [h1_eq_hk a ha0] at hnR
        rcases Finset.mem_insert.mp hnR with h0 | hnRk
        · exact hU_not_hk _ hr_new_U ⟨a, ha0, h0⟩
        · exact Set.disjoint_left.mp h_disj hnRk ⟨a, ha0, rfl⟩
      · simp only [h1, if_neg ha0] at hnR
        split_ifs at hnR with haB
        · rcases Finset.mem_insert.mp hnR with h0 | hnRk
          · have hinj_nth := (Nat.nth_strictMono hUinf).injective
            have := hinj_nth h0
            omega
          · exact (h1_not_B_mem_U a haB).2 (Or.inr hnRk)
        · have ha_not_Bset : a ∉ Bset := by rwa [← Set.Finite.mem_toFinset hBfin]
          exact ha_not_Bset ⟨⟨ha, ha0⟩, Or.inr hnR⟩
    exact ⟨⟨h1, R1⟩, ⟨h1_inj, h1_fin, h1_disj, hR1_card⟩, h1_eq_hk, Finset.subset_insert _ _⟩
  have h0 : P 0 (g (u 0) (hu_lt 0), ∅) := by
    refine ⟨hg_inj (u 0) (hu_lt 0), ?_, by simp, rfl⟩
    simp
  let build : (k : ℕ) → {p : (X → ℕ) × Finset ℕ // P k p} :=
    Nat.rec ⟨(g (u 0) (hu_lt 0), ∅), h0⟩ fun k prev =>
      ⟨Classical.choose (hstep k prev.1 prev.2),
        (Classical.choose_spec (hstep k prev.1 prev.2)).1⟩
  have hbuild_ext : ∀ k a, a < u k → (build (k + 1)).1.1 a = (build k).1.1 a := by
    intro k a ha
    exact (Classical.choose_spec (hstep k (build k).1 (build k).2)).2.1 a ha
  have hbuild_R : ∀ k, (build k).1.2 ⊆ (build (k + 1)).1.2 := by
    intro k
    exact (Classical.choose_spec (hstep k (build k).1 (build k).2)).2.2
  have hbuild_R_le : ∀ {j k} (hjk : j ≤ k), (build j).1.2 ⊆ (build k).1.2 := by
    intro j k hjk
    induction hjk with
    | refl => exact Finset.Subset.refl _
    | @step m _ ih => exact ih.trans (hbuild_R m)
  have hbuild_ext_le : ∀ {j k} (hjk : j ≤ k) a, a < u j →
      (build k).1.1 a = (build j).1.1 a := by
    intro j k hjk a ha
    induction hjk with
    | refl => rfl
    | @step m hjm ih =>
      rw [hbuild_ext m a (lt_of_lt_of_le ha (hu_mono.monotone hjm)), ih]
  let f : X → ℕ := fun a =>
    if h : a < x then (build (Classical.choose (hu_cof a h))).1.1 a else 0
  have hf_eq : ∀ k a, a < u k → f a = (build k).1.1 a := by
    intro k a ha
    have hax : a < x := lt_trans ha (hu_lt k)
    simp only [f, dif_pos hax]
    let k0 := Classical.choose (hu_cof a hax)
    have hk0 : a < u k0 := Classical.choose_spec (hu_cof a hax)
    rcases le_total k0 k with hle | hle
    · exact (hbuild_ext_le hle a hk0).symm
    · exact hbuild_ext_le hle a ha
  refine ⟨f, ?_, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨ka, hka⟩ := hu_cof a ha
    obtain ⟨kb, hkb⟩ := hu_cof b hb
    let k := max ka kb
    have ha' : a < u k := lt_of_lt_of_le hka (hu_mono.monotone (le_max_left _ _))
    have hb' : b < u k := lt_of_lt_of_le hkb (hu_mono.monotone (le_max_right _ _))
    rw [hf_eq k a ha', hf_eq k b hb'] at hab
    exact (build k).2.1 ha' hb' hab
  · rw [Set.infinite_iff_exists_gt]
    intro N
    have hcard : (build (N + 2)).1.2.card = N + 2 := (build (N + 2)).2.2.2.2
    have hne : ∃ n ∈ (build (N + 2)).1.2, N < n := by
      by_contra hall
      push Not at hall
      have hsub : (build (N + 2)).1.2 ⊆ Finset.range (N + 1) := by
        intro n hn
        exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hall n hn))
      have hle := Finset.card_le_card hsub
      rw [hcard, Finset.card_range] at hle
      omega
    obtain ⟨n, hnR, hnN⟩ := hne
    refine ⟨n, ⟨trivial, ?_⟩, hnN⟩
    rintro ⟨a, ha, rfl⟩
    obtain ⟨ka, hka⟩ := hu_cof a ha
    let k := max (N + 2) ka
    have ha' : a < u k := lt_of_lt_of_le hka (hu_mono.monotone (le_max_right _ _))
    have hnRk : f a ∈ (build k).1.2 := hbuild_R_le (le_max_left _ _) hnR
    rw [hf_eq k a ha'] at hnRk
    exact Set.disjoint_left.mp (build k).2.2.2.1 hnRk ⟨a, ha', rfl⟩
  · intro y hy
    obtain ⟨k, hk⟩ := hu_cof y hy
    have hsub : {a ∈ Set.Iio y | g y hy a ≠ f a} ⊆
        {a ∈ Set.Iio y | g y hy a ≠ g (u k) (hu_lt k) a} ∪
        {a ∈ Set.Iio (u k) | (build k).1.1 a ≠ g (u k) (hu_lt k) a} := by
      intro a ⟨hay, hne⟩
      have hauk : a < u k := lt_trans hay hk
      rw [hf_eq k a hauk] at hne
      by_cases h1 : g y hy a = g (u k) (hu_lt k) a
      · exact Or.inr ⟨hauk, fun h2 => hne (h1.trans h2.symm)⟩
      · exact Or.inl ⟨hay, h1⟩
    exact ((hg_coh y hy (u k) (hu_lt k) hk.le).union (build k).2.2.1).subset hsub

theorem OMA.solution : type_of% @OMA.S_mo_506247.main := by
  intro X _ _ hcount
  classical
  by_cases hXc : (Set.univ : Set X).Countable
  · have : Countable X := Set.countable_univ_iff.mp hXc
    obtain ⟨g, hg⟩ := exists_injective_nat X
    refine ⟨fun _ => g, fun s => hg.injOn, fun s t => ?_⟩
    simp
  · let Q : (x : X) → ((y : X) → y < x → X → ℕ) → (X → ℕ) → Prop := fun x ih f =>
      Set.InjOn f (Set.Iio x) ∧
      (Set.univ \ (f '' Set.Iio x)).Infinite ∧
      ∀ y (hy : y < x), {a ∈ Set.Iio y | ih y hy a ≠ f a}.Finite
    let F : (x : X) → ((y : X) → y < x → X → ℕ) → X → ℕ := fun x ih =>
      if h : ∃ f, Q x ih f then Classical.choose h else fun _ => 0
    let g : X → X → ℕ := WellFoundedLT.fix F
    have hg_prop : ∀ x : X,
        Set.InjOn (g x) (Set.Iio x) ∧
        (Set.univ \ (g x '' Set.Iio x)).Infinite ∧
        ∀ y < x, {a ∈ Set.Iio y | g y a ≠ g x a}.Finite := by
      intro x
      induction x using WellFoundedLT.induction with
      | ind x ih =>
        have hg_eq : g x = F x (fun y _ => g y) := WellFoundedLT.fix_eq F x
        have hex : ∃ f, Q x (fun y _ => g y) f := by
          by_cases hemp : (Set.Iio x).Nonempty
          · by_cases hmax : ∃ m ∈ Set.Iio x, ∀ y ∈ Set.Iio x, y ≤ m
            · obtain ⟨m, hm_lt, hm_max⟩ := hmax
              have hinf_m := (ih m hm_lt).2.1
              obtain ⟨n, hn⟩ := hinf_m.nonempty
              refine ⟨fun a => if a = m then n else g m a, ?_, ?_, ?_⟩
              · intro a ha b hb hab
                by_cases ham : a = m <;> by_cases hbm : b = m
                · exact ham.trans hbm.symm
                · exfalso
                  simp only [if_pos ham, if_neg hbm] at hab
                  have hblt : b < m := lt_of_le_of_ne (hm_max b hb) hbm
                  exact hn.2 ⟨b, hblt, hab.symm⟩
                · exfalso
                  simp only [if_neg ham, if_pos hbm] at hab
                  have halt : a < m := lt_of_le_of_ne (hm_max a ha) ham
                  exact hn.2 ⟨a, halt, hab⟩
                · simp only [if_neg ham, if_neg hbm] at hab
                  exact (ih m hm_lt).1 (lt_of_le_of_ne (hm_max a ha) ham)
                    (lt_of_le_of_ne (hm_max b hb) hbm) hab
              · have hsub : (Set.univ \ (g m '' Set.Iio m)) \ {n} ⊆
                    Set.univ \ ((fun a => if a = m then n else g m a) '' Set.Iio x) := by
                  intro k ⟨⟨_, hkm⟩, hkn⟩
                  refine ⟨trivial, ?_⟩
                  rintro ⟨a, ha, rfl⟩
                  by_cases ham : a = m
                  · exact hkn (by simp [ham])
                  · simp only [if_neg ham] at hkm
                    exact hkm ⟨a, lt_of_le_of_ne (hm_max a ha) ham, rfl⟩
                exact (hinf_m.sdiff (Set.finite_singleton n)).mono hsub
              · intro y hy
                have hym : y ≤ m := hm_max y hy
                have hsub : {a ∈ Set.Iio y | g y a ≠ (if a = m then n else g m a)} ⊆
                    {a ∈ Set.Iio y | g y a ≠ g m a} := by
                  intro a ⟨hay, hne⟩
                  have ham : a ≠ m := ne_of_lt (lt_of_lt_of_le hay hym)
                  simp only [if_neg ham] at hne
                  exact ⟨hay, hne⟩
                rcases lt_or_eq_of_le hym with hlt | rfl
                · exact ((ih m hm_lt).2.2 y hlt).subset hsub
                · exact (by simp : {a ∈ Set.Iio y | g y a ≠ g y a}.Finite).subset hsub
            · push Not at hmax
              have hcount_x : (Set.Iio x).Countable := hcount x
              obtain ⟨e, he⟩ := hcount_x.exists_eq_range hemp
              have he_lt : ∀ k, e k < x := fun k => by
                have : e k ∈ Set.Iio x := by rw [he]; exact Set.mem_range_self k
                exact this
              let u : ℕ → Set.Iio x :=
                Nat.rec ⟨e 0, he_lt 0⟩ fun k prev =>
                  let m := max prev.1 (e (k + 1))
                  have hm : m < x := max_lt prev.2 (he_lt (k + 1))
                  ⟨Classical.choose (hmax m hm), (Classical.choose_spec (hmax m hm)).1⟩
              have hu_step : ∀ k, max (u k).1 (e (k + 1)) < (u (k + 1)).1 := fun k =>
                (Classical.choose_spec (hmax (max (u k).1 (e (k + 1))) (max_lt (u k).2 (he_lt (k + 1))))).2
              have hu_mono : StrictMono (fun k => (u k).1) :=
                strictMono_nat_of_lt_succ fun k => lt_of_le_of_lt (le_max_left _ _) (hu_step k)
              have hu_cof : ∀ y < x, ∃ k, y < (u k).1 := by
                intro y hy
                have hy' : y ∈ Set.range e := by rw [← he]; exact hy
                obtain ⟨k, rfl⟩ := hy'
                cases k with
                | zero =>
                  have h0 : (u 0).1 = e 0 := rfl
                  exact ⟨1, h0 ▸ lt_of_le_of_lt (le_max_left _ _) (hu_step 0)⟩
                | succ j =>
                  exact ⟨j + 1, lt_of_le_of_lt (le_max_right _ _) (hu_step j)⟩
              exact limit_step (fun k => (u k).1) hu_mono (fun k => (u k).2) hu_cof
                (fun y _ => g y) (fun y hy => (ih y hy).1) (fun y hy => (ih y hy).2.1)
                (fun y₁ hy₁ y₂ hy₂ hle => by
                  rcases lt_or_eq_of_le hle with hlt | rfl
                  · exact (ih y₂ hy₂).2.2 y₁ hlt
                  · simp)
          · rw [Set.not_nonempty_iff_eq_empty] at hemp
            refine ⟨fun _ => 0, by simp [hemp], by simpa [hemp] using Set.infinite_univ, fun y hy => ?_⟩
            exfalso
            exact Set.notMem_empty y (hemp ▸ hy)
        rw [hg_eq]
        simp only [F, dif_pos hex]
        exact Classical.choose_spec hex
    have hbound : ∀ s : Set X, s.Countable → ∃ b : X, ∀ a ∈ s, a < b := by
      intro s hs
      by_contra hall
      push Not at hall
      apply hXc
      have huniv : (Set.univ : Set X) ⊆ ⋃ a ∈ s, ({y : X | y < a} ∪ {a}) := by
        intro y _
        obtain ⟨a, has, hya⟩ := hall y
        refine Set.mem_biUnion has ?_
        rcases lt_or_eq_of_le hya with hlt | rfl
        · exact Or.inl hlt
        · exact Or.inr rfl
      exact (hs.biUnion fun a _ => (hcount a).union (Set.countable_singleton a)).mono huniv
    refine ⟨fun s => g (Classical.choose (hbound s.1 s.2)), ?_, ?_⟩
    · intro s
      have hb := Classical.choose_spec (hbound s.1 s.2)
      exact (hg_prop _).1.mono hb
    · intro s t
      let bs := Classical.choose (hbound s.1 s.2)
      let bt := Classical.choose (hbound t.1 t.2)
      have hbs : ∀ a ∈ s.1, a < bs := Classical.choose_spec (hbound s.1 s.2)
      have hbt : ∀ a ∈ t.1, a < bt := Classical.choose_spec (hbound t.1 t.2)
      show {a ∈ s.1 ∩ t.1 | g bs a ≠ g bt a}.Finite
      rcases lt_trichotomy bs bt with hlt | heq | hgt
      · exact ((hg_prop bt).2.2 bs hlt).subset (fun a ⟨⟨has, _⟩, hne⟩ => ⟨hbs a has, hne⟩)
      · rw [heq]
        simp
      · have hsub : {a ∈ s.1 ∩ t.1 | g bs a ≠ g bt a} ⊆ {a ∈ Set.Iio bt | g bt a ≠ g bs a} :=
          fun a ⟨⟨_, hat⟩, hne⟩ => ⟨hbt a hat, hne.symm⟩
        exact ((hg_prop bs).2.2 bt hgt).subset hsub

import OMAStatements.S_mo_323581

open OMA.S_mo_323581 MvPolynomial

noncomputable section

private def I_sq : Ideal (MvPolynomial ℕ ℚ) :=
  Ideal.span (Set.range fun i : ℕ => (X i : MvPolynomial ℕ ℚ) ^ 2)

private abbrev R_ex := MvPolynomial ℕ ℚ ⧸ I_sq

private def mkR : MvPolynomial ℕ ℚ →+* R_ex := Ideal.Quotient.mk I_sq

private lemma mkR_X_sq (i : ℕ) : mkR (X i) ^ 2 = 0 := by
  dsimp only [mkR]
  rw [← map_pow, Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span ⟨i, rfl⟩

private lemma coeff_eq_zero_of_mem_I_sq {f : MvPolynomial ℕ ℚ} (hf : f ∈ I_sq)
    {d : ℕ →₀ ℕ} (hd : ∀ i, d i ≤ 1) : f.coeff d = 0 := by
  induction hf using Submodule.span_induction generalizing d with
  | mem x hx =>
    obtain ⟨i, rfl⟩ := hx
    dsimp only
    rw [X_pow_eq_monomial, coeff_monomial]
    rw [if_neg]
    intro heq
    have := congrArg (fun g : ℕ →₀ ℕ => g i) heq
    simp only [Finsupp.single_eq_same] at this
    have := hd i
    omega
  | zero => simp
  | add _ _ _ _ ih1 ih2 =>
    simp [ih1 hd, ih2 hd]
  | smul p g _ ih =>
    change (p * g).coeff d = 0
    rw [coeff_mul]
    refine Finset.sum_eq_zero fun x hx => ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have hle : ∀ i, x.2 i ≤ 1 := fun i => by
      have h1 : x.2 i ≤ (x.1 + x.2) i := Nat.le_add_left _ _
      rw [hx] at h1
      exact h1.trans (hd i)
    simp [ih hle]

private lemma mkR_nilpotent_of_coeff_zero {f : MvPolynomial ℕ ℚ} (hf0 : f.coeff 0 = 0) :
    IsNilpotent (mkR f) := by
  have hsum : f = ∑ d ∈ f.support, monomial d (f.coeff d) := f.as_sum
  rw [hsum, map_sum]
  refine isNilpotent_sum fun d hd => ?_
  have hd0 : d ≠ 0 := fun h => by
    subst h
    simp only [mem_support_iff, ne_eq] at hd
    exact hd hf0
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hd0
  have hpos : 0 < d i := Finsupp.mem_support_iff.mp hi |> Nat.pos_of_ne_zero
  have hdecomp : d = (d - Finsupp.single i 1) + Finsupp.single i 1 := by
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with hij
    · subst hij; omega
    · omega
  have hmul : monomial d (f.coeff d) = monomial (d - Finsupp.single i 1) (f.coeff d) * X i := by
    conv_lhs => arg 1; rw [hdecomp]
    rw [← pow_one (X i : MvPolynomial ℕ ℚ), X_pow_eq_monomial, monomial_mul, mul_one]
  rw [hmul, map_mul]
  refine ⟨2, ?_⟩
  rw [mul_pow, mkR_X_sq, mul_zero]

private lemma hasACCRadical_R_ex : HasACCRadical R_ex := by
  intro I hmono hrad
  have hpair : ∀ J₁ J₂ : Ideal R_ex, J₁.IsRadical → J₂.IsRadical →
      J₁ ≠ ⊤ → J₂ ≠ ⊤ → J₁ = J₂ := by
    suffices hle : ∀ J₁ J₂ : Ideal R_ex, J₂.IsRadical → J₁ ≠ ⊤ → J₁ ≤ J₂ from
      fun J₁ J₂ hr1 hr2 ht1 ht2 => le_antisymm (hle J₁ J₂ hr2 ht1) (hle J₂ J₁ hr1 ht2)
    intro J₁ J₂ hr2 ht1 r hr1
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    let a : ℚ := f.coeff 0
    have hsplit : mkR f = mkR (C a) + mkR (f - C a) := by
      rw [← map_add, add_sub_cancel]
    have hnil : IsNilpotent (mkR (f - C a)) := by
      apply mkR_nilpotent_of_coeff_zero
      simp [a]
    by_cases ha : a = 0
    · change mkR f ∈ J₂
      obtain ⟨m, hm⟩ := hnil
      rw [ha, map_zero, sub_zero] at hm
      exact hr2 ⟨m, by rw [hm]; exact J₂.zero_mem⟩
    · have hunitC : IsUnit (mkR (C a)) := by
        refine ⟨⟨mkR (C a), mkR (C a⁻¹), ?_, ?_⟩, rfl⟩
        · rw [← map_mul, ← map_mul, mul_inv_cancel₀ ha, map_one, map_one]
        · rw [← map_mul, ← map_mul, inv_mul_cancel₀ ha, map_one, map_one]
      have hunit : IsUnit (mkR f) := by
        rw [hsplit]
        exact hnil.isUnit_add_left_of_commute hunitC (Commute.all _ _)
      exact (ht1 (J₁.eq_top_of_isUnit_mem hr1 hunit)).elim
  by_cases htop : ∃ N, I N = ⊤
  · obtain ⟨N, hN⟩ := htop
    refine ⟨N, fun n hn => ?_⟩
    exact (top_unique (hN ▸ hmono hn)).trans hN.symm
  · push Not at htop
    refine ⟨0, fun n _ => hpair (I n) (I 0) (hrad n) (hrad 0) (htop n) (htop 0)⟩

private lemma finset_image_eq_range_of_sum_eq {k : ℕ} {S : Finset ℕ} (hcard : S.card = k)
    (hsum : ∑ m ∈ S, m = ∑ i ∈ Finset.range k, i) : S = Finset.range k := by
  have hcards : (S \ Finset.range k).card = (Finset.range k \ S).card := by
    have h1 := Finset.card_sdiff_add_card_inter S (Finset.range k)
    have h2 := Finset.card_sdiff_add_card_inter (Finset.range k) S
    simp only [Finset.card_range] at h2
    rw [Finset.inter_comm] at h2
    omega
  by_contra hne
  have hnonempty : (Finset.range k \ S).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    exact hne (Finset.eq_of_subset_of_card_le hemp (by simp [hcard])).symm
  obtain ⟨b₀, hb₀⟩ := hnonempty
  have hlt1 : ∑ b ∈ Finset.range k \ S, b < (Finset.range k \ S).card * k := by
    rw [← smul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_lt_sum
      (fun b hb => Nat.le_of_lt (Finset.mem_range.mp (Finset.mem_sdiff.mp hb).1))
      ⟨b₀, hb₀, Finset.mem_range.mp (Finset.mem_sdiff.mp hb₀).1⟩
  have hle2 : (S \ Finset.range k).card * k ≤ ∑ a ∈ S \ Finset.range k, a := by
    refine Finset.card_nsmul_le_sum _ _ k fun a ha => ?_
    rw [Finset.mem_sdiff, Finset.mem_range] at ha
    omega
  rw [hcards] at hle2
  have hs1 : ∑ x ∈ S \ Finset.range k, x + ∑ x ∈ S ∩ Finset.range k, x = ∑ x ∈ S, x := by
    rw [← Finset.sum_union ((Finset.sdiff_disjoint).mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  have hs2 : ∑ x ∈ Finset.range k \ S, x + ∑ x ∈ S ∩ Finset.range k, x = ∑ x ∈ Finset.range k, x := by
    rw [Finset.inter_comm S,
      ← Finset.sum_union ((Finset.sdiff_disjoint).mono_right Finset.inter_subset_right),
      Finset.sdiff_union_inter]
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_323581.main) := by
  classical
  intro hmain
  have hacc := hmain R_ex hasACCRadical_R_ex
  let g : ℕ → PowerSeries R_ex := fun m =>
    PowerSeries.mk fun k => mkR (X (Nat.pair m k))
  let I : ℕ → Ideal (PowerSeries R_ex) := fun n =>
    (Ideal.span { p | ∃ m < n, p = g m }).radical
  have hmono : Monotone I := by
    intro a b hab
    refine Ideal.radical_mono (Ideal.span_mono ?_)
    rintro p ⟨m, hm, rfl⟩
    exact ⟨m, lt_of_lt_of_le hm hab, rfl⟩
  have hrad : ∀ n, (I n).IsRadical := fun n => Ideal.radical_isRadical _
  obtain ⟨N, hN⟩ := hacc I hmono hrad
  have hgN : g N ∈ I (N + 1) :=
    Ideal.le_radical (Ideal.subset_span ⟨N, Nat.lt_succ_self N, rfl⟩)
  rw [hN (N + 1) (Nat.le_succ N)] at hgN
  obtain ⟨k, hk⟩ := hgN
  let ψ : MvPolynomial ℕ ℚ →+* R_ex :=
    eval₂Hom (algebraMap ℚ R_ex) (fun j => if ∃ m, j = Nat.pair N m then mkR (X j) else 0)
  have hker : ∀ a ∈ I_sq, ψ a = 0 := by
    intro a ha
    rw [← RingHom.mem_ker]
    refine (Ideal.span_le.mpr ?_) ha
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe, RingHom.mem_ker, map_pow]
    dsimp only [ψ]
    rw [eval₂Hom_X']
    split_ifs
    · exact mkR_X_sq i
    · simp
  let φ : R_ex →+* R_ex := Ideal.Quotient.lift I_sq ψ hker
  have hφ_g : ∀ m, PowerSeries.map φ (g m) = if m = N then g N else 0 := by
    intro m
    ext j
    rw [PowerSeries.coeff_map]
    dsimp only [g, φ]
    rw [PowerSeries.coeff_mk]
    change Ideal.Quotient.lift I_sq ψ hker (Ideal.Quotient.mk I_sq (X (Nat.pair m j))) = _
    rw [Ideal.Quotient.lift_mk]
    dsimp only [ψ]
    rw [eval₂Hom_X']
    by_cases hm : m = N
    · subst hm
      rw [if_pos rfl, if_pos ⟨j, rfl⟩, PowerSeries.coeff_mk]
    · rw [if_neg hm, if_neg]
      · simp
      · rintro ⟨m', hm'⟩
        exact hm (Nat.pair_eq_pair.mp hm').1
  have hmap_zero : (PowerSeries.map φ) (g N ^ k) = 0 := by
    have hmem : (PowerSeries.map φ) (g N ^ k) ∈
        Ideal.span ((PowerSeries.map φ) '' { p | ∃ m < N, p = g m }) := by
      rw [← Ideal.map_span]
      exact Ideal.mem_map_of_mem (PowerSeries.map φ) hk
    have himg : (PowerSeries.map φ) '' { p | ∃ m < N, p = g m } ⊆ {0} := by
      rintro _ ⟨p, ⟨m, hm, rfl⟩, rfl⟩
      rw [hφ_g m, if_neg (Nat.ne_of_lt hm)]
      rfl
    have hbot : Ideal.span ((PowerSeries.map φ) '' { p | ∃ m < N, p = g m }) = ⊥ :=
      le_bot_iff.mp (Ideal.span_le.mpr himg)
    rw [hbot] at hmem
    exact Ideal.mem_bot.mp hmem
  rw [map_pow, hφ_g N, if_pos rfl] at hmap_zero
  let K : ℕ := ∑ i ∈ Finset.range k, i
  have hcoeff0 : ((g N) ^ k).coeff K = 0 := by rw [hmap_zero, map_zero]
  rw [PowerSeries.coeff_pow] at hcoeff0
  have hterm : ∀ l ∈ Finset.finsuppAntidiag (Finset.range k) K,
      (∏ i ∈ Finset.range k, (g N).coeff (l i)) =
        if Set.InjOn (l : ℕ → ℕ) (Finset.range k : Set ℕ) then
          ∏ m ∈ Finset.range k, mkR (X (Nat.pair N m))
        else 0 := by
    intro l hl
    rw [Finset.mem_finsuppAntidiag] at hl
    split_ifs with hinj
    · have himg : (Finset.range k).image l = Finset.range k :=
        finset_image_eq_range_of_sum_eq
          ((Finset.card_image_of_injOn hinj).trans (Finset.card_range k))
          (by rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy), hl.1])
      conv_rhs => rw [← himg]
      rw [Finset.prod_image (fun x hx y hy hxy => hinj hx hy hxy)]
      simp [g]
    · simp only [Set.InjOn, not_forall] at hinj
      obtain ⟨i, hi, j, hj, heq, hne⟩ := hinj
      have hsub : {i, j} ⊆ Finset.range k := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      rw [← Finset.prod_sdiff hsub, Finset.prod_pair hne]
      simp only [PowerSeries.coeff_mk, g, heq, ← sq, mkR_X_sq, mul_zero]
  rw [Finset.sum_congr rfl hterm] at hcoeff0
  let s_inj := (Finset.finsuppAntidiag (Finset.range k) K).filter
    (fun (l : ℕ →₀ ℕ) => Set.InjOn (l : ℕ → ℕ) (Finset.range k : Set ℕ))
  have hsum_eq : (∑ l ∈ Finset.finsuppAntidiag (Finset.range k) K,
      if Set.InjOn (l : ℕ → ℕ) (Finset.range k : Set ℕ) then
        ∏ m ∈ Finset.range k, mkR (X (Nat.pair N m)) else 0) =
      (s_inj.card : R_ex) * ∏ m ∈ Finset.range k, mkR (X (Nat.pair N m)) := by
    rw [← Finset.sum_filter]
    simp [s_inj]
  rw [hsum_eq] at hcoeff0
  let l₀ : ℕ →₀ ℕ := ∑ i ∈ Finset.range k, Finsupp.single i i
  have hl₀_apply : ∀ i ∈ Finset.range k, l₀ i = i := fun i hi => by
    simp only [l₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hne; simp [hne]
    · intro hnot; exact (hnot hi).elim
  have hl₀_mem : l₀ ∈ s_inj := by
    rw [Finset.mem_filter, Finset.mem_finsuppAntidiag]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [Finset.sum_congr rfl hl₀_apply]
    · intro i hi
      simp only [l₀, Finsupp.mem_support_iff, Finsupp.finsetSum_apply, Finsupp.single_apply] at hi
      by_contra hnot
      apply hi
      refine Finset.sum_eq_zero fun j hj => if_neg (fun heq => by subst heq; exact hnot hj)
    · intro i hi j hj heq
      rw [hl₀_apply i hi, hl₀_apply j hj] at heq
      exact heq
  have hcard_pos : 0 < s_inj.card := Finset.card_pos.mpr ⟨l₀, hl₀_mem⟩
  let P_poly : MvPolynomial ℕ ℚ :=
    C (s_inj.card : ℚ) * ∏ m ∈ Finset.range k, X (Nat.pair N m)
  have hmkP : mkR P_poly = 0 := by
    simpa [P_poly, map_mul, map_natCast, map_prod] using hcoeff0
  rw [mkR, Ideal.Quotient.eq_zero_iff_mem] at hmkP
  let d₀ : ℕ →₀ ℕ := ∑ m ∈ Finset.range k, Finsupp.single (Nat.pair N m) 1
  have hd₀_le : ∀ i, d₀ i ≤ 1 := by
    intro i
    simp only [d₀, Finsupp.finsetSum_apply, Finsupp.single_apply]
    by_cases h : ∃ m ∈ Finset.range k, Nat.pair N m = i
    · obtain ⟨m, hm, rfl⟩ := h
      rw [Finset.sum_eq_single m]
      · simp
      · intro m' _ hne
        rw [if_neg]
        intro heq
        exact hne (Nat.pair_eq_pair.mp heq).2
      · intro hnot; exact (hnot hm).elim
    · push Not at h
      rw [Finset.sum_eq_zero fun m hm => if_neg (h m hm)]
      omega
  have hprod_mon : (∏ m ∈ Finset.range k, (X (Nat.pair N m) : MvPolynomial ℕ ℚ)) = monomial d₀ 1 := by
    have hgen : ∀ s : Finset ℕ,
        (∏ m ∈ s, (X (Nat.pair N m) : MvPolynomial ℕ ℚ)) =
          monomial (∑ m ∈ s, Finsupp.single (Nat.pair N m) 1) 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert m s hm ih =>
        rw [Finset.prod_insert hm, Finset.sum_insert hm, ih,
          ← pow_one (X (Nat.pair N m) : MvPolynomial ℕ ℚ), X_pow_eq_monomial, monomial_mul, one_mul]
    exact hgen (Finset.range k)
  have hcoeff_P : P_poly.coeff d₀ = (s_inj.card : ℚ) := by
    dsimp only [P_poly]
    rw [hprod_mon, C_mul_monomial, mul_one, coeff_monomial, if_pos rfl]
  have hzero := coeff_eq_zero_of_mem_I_sq hmkP hd₀_le
  rw [hcoeff_P] at hzero
  have hne0 : (s_inj.card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hcard_pos.ne'
  exact hne0 hzero

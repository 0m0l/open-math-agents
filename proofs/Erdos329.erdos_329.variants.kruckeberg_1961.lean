import FormalConjectures.ErdosProblems.«329»

section
open Filter Erdos329 Finset
open scoped Topology

private lemma ruzsa (p : ℕ) (hp : p.Prime) : ∃ A : Finset ℕ, A ⊆ range (p * (p - 1)) ∧ IsSidon (A : Set ℕ) ∧ p - 1 ≤ A.card := by
  have := Fact.mk hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod p)ˣ)
  rw [Nat.card_eq_fintype_card, ZMod.card_units] at hg
  have co := (Nat.coprime_self_sub_right hp.one_lt.le).2 (Nat.coprime_one_right p)
  let A := (range (p * (p - 1))).filter fun x : ℕ => (x : ZMod p) = ↑(g ^ x)
  have key (x) (hx : x ∈ A) (y) (hy : y ∈ A) (h : (x : ZMod p) = y) : x = y := by
    simp only [A, mem_filter, mem_range] at hx hy
    exact ((Nat.modEq_and_modEq_iff_modEq_mul co).1 ⟨(ZMod.natCast_eq_natCast_iff ..).1 h,
      by rw [← hg]; exact pow_eq_pow_iff_modEq.1 (Units.ext (hx.2.symm.trans (h.trans hy.2)))⟩).eq_of_lt_of_lt hx.1 hy.1
  refine ⟨A, filter_subset _ _, fun a ha b hb c hc d hd e => ?_, ?_⟩
  · have h1 : (a : ZMod p) + c = b + d := by exact_mod_cast congrArg (Nat.cast : ℕ → ZMod p) e
    have h2 : (a : ZMod p) * c = b * d := by
      rw [(mem_filter.1 ha).2, (mem_filter.1 hb).2, (mem_filter.1 hc).2, (mem_filter.1 hd).2,
        ← Units.val_mul, ← Units.val_mul, ← pow_add, ← pow_add, e]
    rcases mul_eq_zero.1 (show ((a : ZMod p) - b) * (a - d) = 0 by linear_combination (a : ZMod p) * h1 - h2) with h | h
    · have := key a ha b hb (sub_eq_zero.1 h); omega
    · have := key a ha d hd (sub_eq_zero.1 h); omega
  · simpa using card_le_card_of_injOn (fun i => (Nat.chineseRemainder co (g ^ i).1.val i : ℕ)) (s := range (p - 1)) (t := A)
      (fun i _ => by
        have h := (Nat.chineseRemainder co (g ^ i).1.val i).2
        simp only [A, coe_filter, Set.mem_ofPred_eq, mem_range]
        refine ⟨Nat.chineseRemainder_lt_mul co _ _ hp.ne_zero (by have := hp.two_le; omega), ?_⟩
        rw [(ZMod.natCast_eq_natCast_iff ..).2 h.1, ZMod.natCast_zmod_val]
        exact congrArg _ (pow_eq_pow_iff_modEq.2 (by rw [hg]; exact h.2.symm)))
      fun i hi j hj e => Nat.ModEq.eq_of_lt_of_lt (((Nat.chineseRemainder co _ i).2.2.symm.trans
        (congrArg (· % (p - 1)) e)).trans (Nat.chineseRemainder co _ j).2.2) (by simpa using hi) (by simpa using hj)

private lemma s_bd (B : Set ℕ) (hB : IsSidon B) (N : ℕ) : sqrtPartialDensity B N ≤ 3 := by
  unfold sqrtPartialDensity
  have hfin : (B ∩ Set.Icc 1 N).Finite := (Set.finite_Icc 1 N).subset Set.inter_subset_right
  rw [Set.ncard_eq_toFinset_card _ hfin]; set s := hfin.toFinset with hs
  have hm (x) : x ∈ s ↔ x ∈ B ∧ 1 ≤ x ∧ x ≤ N := by rw [hs, Set.Finite.mem_toFinset]; simp
  have hc : s.offDiag.card ≤ (Icc (-(N : ℤ)) N).card := card_le_card_of_injOn (fun q : ℕ × ℕ => (q.2 : ℤ) - q.1)
    (fun q hq => by rw [mem_coe, mem_offDiag] at hq; simp only [mem_coe, mem_Icc]; have := (hm _).1 hq.1; have := (hm _).1 hq.2.1; constructor <;> omega)
    fun q hq q' hq' e => by
      simp only [mem_coe, mem_offDiag] at hq hq'; dsimp at e
      rcases hB q.2 ((hm _).1 hq.2.1).1 q'.2 ((hm _).1 hq'.2.1).1 q'.1 ((hm _).1 hq'.1).1 q.1 ((hm _).1 hq.1).1 (by omega) with ⟨x1, x2⟩ | ⟨x1, _⟩
      · exact Prod.ext x2.symm x1
      · exact absurd x1.symm hq.2.2
  rw [offDiag_card, Int.card_Icc] at hc
  have hk : s.card * s.card ≤ 2 * N + 1 + s.card := by omega
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have hk2 : ((s.card : ℝ)) ^ 2 ≤ 9 * N := by exact_mod_cast (show s.card ^ 2 ≤ 9 * N by rcases le_or_gt s.card 3 with _ | _ <;> nlinarith)
  rw [div_le_iff₀ (Real.sqrt_pos.2 (by exact_mod_cast hN))]
  have hs2 := Real.sq_sqrt (show (0 : ℝ) ≤ N by positivity)
  have hk0 : (0 : ℝ) ≤ s.card := by positivity
  nlinarith [Real.sqrt_nonneg (N : ℝ)]

private lemma ext_stage (S : Finset ℕ) (hs : IsSidon (S : Set ℕ)) (j : ℕ) :
    ∃ T : Finset ℕ, S ⊆ T ∧ IsSidon (T : Set ℕ) ∧ ∃ N ≥ j, (1 - 1 / ((j : ℝ) + 1)) / Real.sqrt 2 ≤ sqrtPartialDensity T N := by
  classical
  let m := S.sup id
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes ((j + 1) * (m + 1) + 1)
  have hm : m + 1 ≤ p := by nlinarith [Nat.zero_le (j * m)]
  have hj : j ≤ p := by nlinarith [Nat.zero_le (j * m)]
  obtain ⟨B, hB, hBs, hBc⟩ := ruzsa p prime
  let P := (B ×ˢ B).filter fun z => z.1 < z.2 ∧ z.2 ≤ z.1 + m
  have hP : P.card ≤ m := by
    simpa using card_le_card_of_injOn (fun z : ℕ × ℕ => z.2 - z.1) (t := Icc 1 m)
      (fun z hz => by simp only [P, mem_coe, mem_filter, mem_product, mem_Icc] at hz ⊢; omega)
      fun z hz v hv he => by
        simp only [P, mem_coe, mem_filter, mem_product] at hz hv; dsimp at he
        rcases hBs z.2 hz.1.2 v.2 hv.1.2 v.1 hv.1.1 z.1 hz.1.1 (by omega) with ⟨h1, h2⟩ | ⟨h1, _⟩
        · exact Prod.ext h2.symm h1
        · omega
  let C := B \ P.image Prod.snd
  have hCc : B.card ≤ C.card + m := by
    have := card_le_card (show B ⊆ C ∪ P.image Prod.snd by intro x hx; by_cases h : x ∈ P.image Prod.snd <;> simp [C, hx, h])
    have := card_union_le C (P.image Prod.snd); have := (card_image_le (s := P) (f := Prod.snd)).trans hP; omega
  have hgap {x y} (hx : x ∈ C) (hy : y ∈ C) (hxy : x < y) : x + m < y := by
    by_contra! h; exact (mem_sdiff.1 hy).2 (mem_image.2 ⟨(x, y), mem_filter.2 ⟨mem_product.2 ⟨(mem_sdiff.1 hx).1, (mem_sdiff.1 hy).1⟩, hxy, h⟩, rfl⟩)
  let D := C.image (p ^ 2 + 1 + ·)
  have hD (x) (hx : x ∈ D) : p ^ 2 < x ∧ x + m ≤ 2 * p ^ 2 := by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    have := mem_range.1 (hB (sdiff_subset hy))
    have : p * (p - 1) + p = p ^ 2 := by rw [← Nat.mul_succ, show (p - 1).succ = p by have := prime.pos; omega]; ring
    omega
  have sd : IsSidon (D : Set ℕ) := fun a ha c hc b hb d hd e => by
    obtain ⟨a, ha', rfl⟩ := mem_image.1 (mem_coe.1 ha); obtain ⟨b, hb', rfl⟩ := mem_image.1 (mem_coe.1 hb)
    obtain ⟨c, hc', rfl⟩ := mem_image.1 (mem_coe.1 hc); obtain ⟨d, hd', rfl⟩ := mem_image.1 (mem_coe.1 hd)
    rcases hBs a (sdiff_subset ha') c (sdiff_subset hc') b (sdiff_subset hb') d (sdiff_subset hd') (by omega) with h | h <;> omega
  have hsep {x y} (hx : x ∈ D) (hy : y ∈ D) (hlt : x < y) : x + m < y := by
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hx; obtain ⟨b, hb, rfl⟩ := mem_image.1 hy; have := hgap ha hb (by omega); omega
  have hS (x) (hx : x ∈ S) : x ≤ m := le_sup (f := id) hx
  have h2m : 2 * m ≤ p ^ 2 := by nlinarith [prime.two_le, Nat.sub_add_cancel prime.pos, sq_nonneg (p : ℤ)]
  have hjoin : IsSidon (↑(S ∪ D) : Set ℕ) := by
    have sep (x y) (hx : x ∈ D) (hy : y ∈ D) (h1 : x ≤ y + m) (h2 : y ≤ x + m) : x = y := by
      rcases lt_trichotomy x y with h | h | h
      · have := hsep hx hy h; omega
      · exact h
      · have := hsep hy hx h; omega
    intro a ha c hc b hb d hd h
    simp only [mem_coe, mem_union] at ha hb hc hd
    rcases ha with ha | ha <;> rcases hb with hb | hb <;> rcases hc with hc | hc <;> rcases hd with hd | hd
    all_goals first | exact hs a ha c hc b hb d hd h | exact sd a ha c hc b hb d hd h | skip
    all_goals
      try have := hS _ ha
      try have := hD _ ha
      try have := hS _ hb
      try have := hD _ hb
      try have := hS _ hc
      try have := hD _ hc
      try have := hS _ hd
      try have := hD _ hd
      try have := sep a c ha hc (by omega) (by omega)
      try have := sep a d ha hd (by omega) (by omega)
      try have := sep b c hb hc (by omega) (by omega)
      try have := sep b d hb hd (by omega) (by omega)
      omega
  refine ⟨S ∪ D, subset_union_left, hjoin, 2 * p ^ 2, by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) p], ?_⟩
  have hcnt := Set.ncard_le_ncard (show (D : Set ℕ) ⊆ (↑(S ∪ D) : Set ℕ) ∩ Set.Icc 1 (2 * p ^ 2) from fun x hx =>
    let ⟨h1, h2⟩ := hD x hx; ⟨mem_union_right _ hx, by omega, by omega⟩) ((Set.finite_Icc _ _).subset Set.inter_subset_right)
  rw [Set.ncard_coe_finset, show D.card = C.card from card_image_of_injective _ fun _ _ => Nat.add_left_cancel] at hcnt
  unfold sqrtPartialDensity
  rw [show ((2 * p ^ 2 : ℕ) : ℝ) = 2 * (p : ℝ) ^ 2 by push_cast; ring, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity), div_mul_eq_div_div_swap]
  refine div_le_div_of_nonneg_right ((le_div_iff₀ (by exact_mod_cast prime.pos : (0 : ℝ) < p)).2 ?_) (Real.sqrt_nonneg 2)
  have ht : (m : ℝ) + 1 ≤ p / ((j : ℝ) + 1) := (le_div_iff₀' (by positivity)).2 (by exact_mod_cast (show (j + 1) * (m + 1) ≤ p by omega))
  have hc' : (p : ℝ) ≤ ((↑(S ∪ D) : Set ℕ) ∩ Set.Icc 1 (2 * p ^ 2)).ncard + ((m : ℝ) + 1) := by exact_mod_cast (show p ≤ _ + (m + 1) by omega)
  rw [sub_mul, one_mul, one_div, ← div_eq_inv_mul]; linarith

private noncomputable def stg : ℕ → {S : Finset ℕ // IsSidon (S : Set ℕ)}
  | 0 => ⟨∅, by simp [IsSidon]⟩
  | j + 1 => let e := ext_stage (stg j).1 (stg j).2 j; ⟨e.choose, e.choose_spec.2.1⟩

theorem OMA.solution : type_of% @Erdos329.erdos_329.variants.kruckeberg_1961 := by
  classical
  let bl : Set ℕ := ⋃ j, ((stg j).1 : Set ℕ)
  have hbS : IsSidon bl := by
    have mono : Monotone (fun j => (stg j).1) := monotone_nat_of_le_succ fun j => (ext_stage _ (stg j).2 j).choose_spec.1
    rintro a ha b hb c hc d hd e
    obtain ⟨i, hi⟩ := Set.mem_iUnion.1 ha; obtain ⟨j, hj⟩ := Set.mem_iUnion.1 hb
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hc; obtain ⟨l, hl⟩ := Set.mem_iUnion.1 hd
    exact (stg (i + j + k + l)).2 a (mono (by omega) hi) b (mono (by omega) hj) c (mono (by omega) hk) d (mono (by omega) hl) e
  have cob (A : Set ℕ) (f : Filter ℕ) [f.NeBot] : f.IsCoboundedUnder (· ≤ ·) (sqrtPartialDensity A) :=
    isCoboundedUnder_le_of_le f (x := 0) fun _ => by unfold sqrtPartialDensity; positivity
  have hd : 1 / Real.sqrt 2 ≤ sidonUpperDensity bl := by
    choose n hn hd using fun j => (ext_stage _ (stg j).2 j).choose_spec.2.2
    have hlim : Tendsto (fun j : ℕ => (1 - 1 / ((j : ℝ) + 1)) / Real.sqrt 2) atTop (𝓝 (1 / Real.sqrt 2)) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_one_div_add_atTop_nhds_zero_nat).div_const (Real.sqrt 2)
    refine le_of_forall_lt_imp_le_of_dense fun b hb => le_limsup_of_frequently_le (frequently_atTop.2 fun m => ?_) (isBoundedUnder_of ⟨3, s_bd bl hbS⟩)
    obtain ⟨j, hj⟩ := ((hlim.eventually (lt_mem_nhds hb)).and ((tendsto_atTop_mono hn tendsto_id).eventually_ge_atTop m)).exists
    refine ⟨n j, hj.2, hj.1.le.trans ((hd j).trans (?_ : sqrtPartialDensity (stg (j + 1)).1 _ ≤ _))⟩
    unfold sqrtPartialDensity
    exact div_le_div_of_nonneg_right (by exact_mod_cast Set.ncard_le_ncard (Set.inter_subset_inter_left _ (Set.subset_iUnion (fun i => ((stg i).1 : Set ℕ)) (j + 1))) ((Set.finite_Icc _ _).subset Set.inter_subset_right)) (Real.sqrt_nonneg _)
  let t := (1 / Real.sqrt 2) / sidonUpperDensity bl
  have hpos : 0 < sidonUpperDensity bl := lt_of_lt_of_le (by positivity) hd
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have h1 : t ≤ 1 := (div_le_one hpos).2 hd
  let cnt (A : Set ℕ) (n : ℕ) : ℕ := (A ∩ Set.Icc 1 n).ncard
  have csucc (A : Set ℕ) (n : ℕ) : cnt A (n + 1) = cnt A n + if n + 1 ∈ A then 1 else 0 := by
    unfold cnt; rw [← Set.insert_Icc_right_eq_Icc_add_one (by omega)]
    split_ifs with h
    · rw [Set.inter_insert_of_mem h, Set.ncard_insert_of_notMem (by simp) ((Set.finite_Icc _ _).subset Set.inter_subset_right)]
    · rw [Set.inter_insert_of_notMem h]; rfl
  let B : Set ℕ := {n | n ∈ bl ∧ ⌊t * cnt bl (n - 1)⌋₊ < ⌊t * cnt bl n⌋₊}
  have hsB : IsSidon B := Set.IsSidon.subset hbS fun _ h => h.1
  have htc (n : ℕ) : cnt B n = ⌊t * cnt bl n⌋₊ := by
    induction n with
    | zero => simp [cnt]
    | succ n ih =>
      rw [csucc B, ih]
      have mem : n + 1 ∈ B ↔ n + 1 ∈ bl ∧ ⌊t * cnt bl n⌋₊ < ⌊t * cnt bl (n + 1)⌋₊ := by simp [B]
      by_cases ha : n + 1 ∈ bl
      · have hc := csucc bl n; rw [if_pos ha] at hc
        have hf : ⌊t * cnt bl n⌋₊ ≤ ⌊t * cnt bl (n + 1)⌋₊ := Nat.floor_mono (by rw [hc]; push_cast; nlinarith)
        have hg : ⌊t * cnt bl (n + 1)⌋₊ ≤ ⌊t * cnt bl n⌋₊ + 1 := by rw [← Nat.floor_add_one (by positivity)]; exact Nat.floor_mono (by rw [hc]; push_cast; nlinarith)
        split_ifs with h
        · have := (mem.1 h).2; omega
        · have : ¬⌊t * cnt bl n⌋₊ < ⌊t * cnt bl (n + 1)⌋₊ := fun e => h (mem.2 ⟨ha, e⟩); omega
      · rw [if_neg (fun hx => ha (mem.1 hx).1), csucc bl n, if_neg ha]; simp
  have hbd (n : ℕ) : 0 ≤ t * sqrtPartialDensity bl n - sqrtPartialDensity B n ∧ t * sqrtPartialDensity bl n - sqrtPartialDensity B n ≤ 1 / Real.sqrt n := by
    change 0 ≤ t * ((cnt bl n : ℝ) / Real.sqrt n) - (cnt B n : ℝ) / Real.sqrt n ∧ t * ((cnt bl n : ℝ) / Real.sqrt n) - (cnt B n : ℝ) / Real.sqrt n ≤ _
    rw [htc, ← mul_div_assoc, ← sub_div]
    exact ⟨div_nonneg (sub_nonneg.2 (Nat.floor_le (by positivity))) (Real.sqrt_nonneg _),
      div_le_div_of_nonneg_right (by linarith [Nat.lt_floor_add_one (t * (cnt bl n : ℝ))]) (Real.sqrt_nonneg _)⟩
  refine ⟨B, hsB, ?_⟩
  rw [← div_mul_cancel₀ (1 / Real.sqrt 2) hpos.ne']
  change sidonUpperDensity B = t * sidonUpperDensity bl
  have hmap := (show Monotone (t * ·) from fun _ _ h => mul_le_mul_of_nonneg_left h ht).map_limsup_of_continuousAt
    (sqrtPartialDensity bl) (continuous_const.mul continuous_id).continuousAt (isBoundedUnder_of ⟨3, s_bd bl hbS⟩) (cob bl atTop)
  refine le_antisymm ?_ ?_
  · unfold sidonUpperDensity; rw [hmap]
    exact limsup_le_limsup (Eventually.of_forall fun n => sub_nonneg.1 (hbd n).1) (cob B atTop) (isBoundedUnder_of ⟨t * 3, fun n => mul_le_mul_of_nonneg_left (s_bd bl hbS n) ht⟩)
  · obtain ⟨φ, hφ, hφt⟩ := exists_seq_tendsto_limsup (cob bl atTop) (isBoundedUnder_of ⟨3, s_bd bl hbS⟩)
    have her := squeeze_zero (fun n => (hbd n).1) (fun n => (hbd n).2) (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop))
    have hB' : Tendsto (sqrtPartialDensity B ∘ φ) atTop (𝓝 (t * sidonUpperDensity bl)) := by simpa [Function.comp_def, sidonUpperDensity] using (hφ.const_mul t).sub (her.comp hφt)
    exact hB'.limsup_eq.symm.le.trans (hφt.limsup_comp_le_limsup (cob B _) (isBoundedUnder_of ⟨3, s_bd B hsB⟩))

end

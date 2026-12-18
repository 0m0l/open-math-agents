import OMAStatements.S_oeis_a388062

open Filter OMA.S_oeis_a388062

private theorem extendOffsets (s : Finset ℕ) (m : ℕ) (hz : 0 ∈ s) (hs : admissible s) :
    {b : ℕ | m < b ∧ admissible (insert b s)}.Nonempty := by
  classical
  let M := max (m + 1) (s.card + 1)
  let b := M.factorial
  refine ⟨b, lt_of_lt_of_le (Nat.lt_succ_self _) (le_trans (le_max_left _ _) (Nat.self_le_factorial _)), ?_⟩
  intro q hq
  by_cases hqM : q ≤ M
  · obtain ⟨x, hx⟩ := hs q hq
    refine ⟨x, fun h hh => ?_⟩
    rcases Finset.mem_insert.mp hh with rfl | hh
    · have hb : q ∣ b := Nat.dvd_factorial hq.pos hqM
      intro hd
      have hdbx : q ∣ b + x := by simpa only [Nat.add_comm] using hd
      simpa using hx 0 hz (by simpa using (Nat.dvd_add_iff_right hb).2 hdbx)
    · exact hx h hh
  · have : NeZero q := ⟨hq.ne_zero⟩
    let bad : Finset (ZMod q) := (insert b s).image (fun h : ℕ => -(h : ZMod q))
    have hcard : bad.card < (Finset.univ : Finset (ZMod q)).card := by
      rw [Finset.card_univ, ZMod.card]
      exact lt_of_le_of_lt (Finset.card_image_le.trans (Finset.card_insert_le b s))
        (lt_of_le_of_lt (le_max_right _ _) (Nat.lt_of_not_ge hqM))
    obtain ⟨x, _, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
    refine ⟨x.val, fun h hh hd => hx (Finset.mem_image.mpr ⟨h, hh, ?_⟩)⟩
    have he := (ZMod.natCast_eq_zero_iff (x.val + h) q).mpr hd
    rw [Nat.cast_add, ZMod.natCast_zmod_val] at he
    exact (eq_neg_of_add_eq_zero_left he).symm

open Classical in
private noncomputable def offsetsState : ℕ → ℕ × Finset ℕ
  | 0 => (0, {0})
  | n + 1 =>
    let (m, s) := offsetsState n
    let b := sInf {b : ℕ | m < b ∧ admissible (insert b s)}
    (b, insert b s)

private theorem offsetsInvariant (n : ℕ) :
    0 ∈ (offsetsState n).2 ∧ admissible (offsetsState n).2 ∧
      (offsetsState n).2 = (Finset.range (n + 1)).image (fun k => (offsetsState k).1) := by
  classical
  induction n with
  | zero =>
    refine ⟨by simp [offsetsState], ?_, by simp [offsetsState, Finset.range_add_one]⟩
    intro q hq
    exact ⟨1, by simp [offsetsState, hq.ne_one]⟩
  | succ n ih =>
    let m := (offsetsState n).1
    let s := (offsetsState n).2
    let b := sInf {b : ℕ | m < b ∧ admissible (insert b s)}
    have hb : IsLeast {b : ℕ | m < b ∧ admissible (insert b s)} b :=
      isLeast_csInf (extendOffsets s m ih.1 ih.2.1)
    change 0 ∈ insert b s ∧ admissible (insert b s) ∧ _
    refine ⟨Finset.mem_insert_of_mem ih.1, hb.1.2, ?_⟩
    rw [Finset.range_add_one, Finset.image_insert, ← ih.2.2]
    rfl

private theorem tupleAvoidance (hl : hardyLittlewood) (a : ℕ → ℕ) (ha : greedyOffsets a)
    (n : ℕ) (hn : 0 < n) :
    ∃ p : ℕ, p.Prime ∧ (∀ k < n, (p + a k).Prime) ∧ ¬ (p + a n).Prime := by
  classical
  let t := (Finset.range n).image a
  let s := insert (a n) t
  have hmono : StrictMono a := strictMono_nat_of_lt_succ fun k => (ha.2 k).1.1
  have hnot : a n ∉ t := by
    intro h
    obtain ⟨k, hk, e⟩ := Finset.mem_image.mp h
    exact (hmono (Finset.mem_range.mp hk)).ne e
  have hs : admissible s := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact (ha.2 k).1.2
  have ht : admissible t := by
    intro q hq
    obtain ⟨b, hb⟩ := hs q hq
    exact ⟨b, fun h hh => hb h (Finset.mem_insert_of_mem hh)⟩
  by_contra! h
  have hcount (x : ℕ) : tupleCount s x = tupleCount t x := by
    unfold tupleCount
    congr 1
    apply Finset.filter_congr
    intro p _
    constructor
    · exact fun hp v hv => hp v (Finset.mem_insert_of_mem hv)
    · intro hp v hv
      rcases Finset.mem_insert.mp hv with rfl | hv
      · apply h p
        · have hzero : a 0 ∈ t := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
          simpa only [ha.1, Nat.add_zero] using hp (a 0) hzero
        · exact fun k hk => hp (a k) (Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr hk, rfl⟩)
      · exact hp v hv
  have hcard : s.card = t.card + 1 := Finset.card_insert_of_notMem hnot
  obtain ⟨c, hc, hct⟩ := hl t ht
  obtain ⟨d, _, hds⟩ := hl s hs
  have hlog : Tendsto (fun x : ℕ => Real.log x) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv := hds.div_atTop hlog
  have hct0 : Tendsto (fun x : ℕ => (tupleCount t x : ℝ) * (Real.log x) ^ t.card / x)
      atTop (nhds 0) := by
    refine hdiv.congr' ?_
    filter_upwards [eventually_gt_atTop (1 : ℕ)] with x hx
    have hx' : (1 : ℝ) < x := by exact_mod_cast hx
    have he : Real.log (x : ℝ) ≠ 0 := (Real.log_pos hx').ne'
    rw [hcount, hcard, pow_succ]
    field_simp
  exact hc.ne' (tendsto_nhds_unique hct hct0)

theorem OMA.solution : type_of% @OMA.S_oeis_a388062.main := by
  intro hl
  let a := fun k => (offsetsState k).1
  have ha : greedyOffsets a := by
    refine ⟨rfl, fun n => ?_⟩
    obtain ⟨hz, hs, hp⟩ := offsetsInvariant n
    rw [← show (offsetsState n).2 = (Finset.range (n + 1)).image a from hp]
    exact isLeast_csInf (extendOffsets _ _ hz hs)
  exact ⟨a, ha, tupleAvoidance hl a ha⟩

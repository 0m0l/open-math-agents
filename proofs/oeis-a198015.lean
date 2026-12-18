import OMAStatements.S_oeis_a198015

open OMA.S_oeis_a198015

private lemma mem_orbit_iff {k : ℕ} (r : Equiv.Perm (Fin k)) (d e : Fin k) :
    e ∈ orbit r d ↔ r.SameCycle d e := by
  simp [orbit]

private lemma orbit_eq_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) {d e : Fin k}
    (h : r.SameCycle d e) : orbit r d = orbit r e := by
  ext a
  rw [mem_orbit_iff, mem_orbit_iff]
  constructor
  · exact fun hda => h.symm.trans hda
  · exact fun hea => h.trans hea

private lemma sameCycle_of_orbit_eq {k : ℕ} (r : Equiv.Perm (Fin k)) {d e : Fin k}
    (h : orbit r d = orbit r e) : r.SameCycle d e := by
  have hd : d ∈ orbit r e := by
    rw [← h]
    exact (mem_orbit_iff r d d).mpr (Equiv.Perm.SameCycle.refl r d)
  exact ((mem_orbit_iff r e d).mp hd).symm

private lemma orbit_mem_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    orbit r d ∈ orbits r := by
  exact Finset.mem_image.mpr ⟨d, Finset.mem_univ _, rfl⟩

private lemma sum_card_orbits {k : ℕ} (r : Equiv.Perm (Fin k)) :
    ∑ F ∈ orbits r, F.card = k := by
  classical
  rw [orbits]
  calc
    ∑ F ∈ Finset.univ.image (orbit r), F.card =
        ∑ F ∈ Finset.univ.image (orbit r),
          (Finset.univ.filter fun d => orbit r d = F).card := by
      apply Finset.sum_congr rfl
      intro F hF
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hF
      obtain ⟨d, rfl⟩ := hF
      congr 1
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_orbit_iff]
      constructor
      · exact fun h => (orbit_eq_orbit r h).symm
      · exact fun h => (sameCycle_of_orbit_eq r h).symm
    _ = k := by
      rw [← Finset.card_eq_sum_card_image]
      simp

private lemma isCycleOn_orbit {k : ℕ} (r : Equiv.Perm (Fin k)) (d : Fin k) :
    r.IsCycleOn (orbit r d : Set (Fin k)) := by
  classical
  constructor
  · refine ⟨?_, r.injective.injOn, ?_⟩
    · intro e he
      exact (mem_orbit_iff r d (r e)).mpr
        ((mem_orbit_iff r d e).mp he).apply_right
    · intro e he
      refine ⟨r.symm e, ?_, r.apply_symm_apply e⟩
      exact (mem_orbit_iff r d (r.symm e)).mpr
        ((mem_orbit_iff r d e).mp he).symm_apply_right
  · intro a ha b hb
    exact ((mem_orbit_iff r d a).mp ha).symm.trans ((mem_orbit_iff r d b).mp hb)

private lemma sum_card_add_count {α : Type*} [DecidableEq α] (s : Finset α)
    (f : α → ℕ) (m : ℕ) (h : ∀ a ∈ s, f a = m ∨ f a = m + 1) :
    (∑ a ∈ s, f a) + (s.filter fun a => f a = m).card = (m + 1) * s.card := by
  classical
  have hcount : (∑ a ∈ s, if f a = m then 1 else 0) =
      (s.filter fun a => f a = m).card := by
    simp
  calc
    (∑ a ∈ s, f a) + (s.filter fun a => f a = m).card =
        (∑ a ∈ s, f a) + ∑ a ∈ s, if f a = m then 1 else 0 := by rw [hcount]
    _ = ∑ a ∈ s, (f a + if f a = m then 1 else 0) := by
      rw [Finset.sum_add_distrib]
    _ = ∑ a ∈ s, (m + 1) := by
      apply Finset.sum_congr rfl
      intro a ha
      rcases h a ha with ha' | ha'
      · simp [ha']
      · simp [ha']
    _ = (m + 1) * s.card := by simp [Nat.mul_comm]

private lemma side_length' (n : ℕ) : (side n).length = 2 * n + 1 := by
  induction n with
  | zero => simp [side]
  | succ n ih =>
      simp [side, List.replicate_succ] at ih ⊢
      omega

private lemma side_count' (n : ℕ) : (side n).count 2 = n + 1 := by
  induction n with
  | zero => simp [side]
  | succ n ih =>
      simp [side, List.replicate_succ] at ih ⊢
      omega

private lemma boundary_length' (n : ℕ) : (boundary n).length = 8 * n + 4 := by
  simp only [boundary, List.length_append, side_length']
  omega

private lemma boundary_count' (n : ℕ) : (boundary n).count 2 = 4 * (n + 1) := by
  simp only [boundary, List.count_append, side_count']
  omega

private lemma count_filter_range (m : ℕ) (f : ℕ → ℕ) :
    ((Finset.range m).filter fun j => f j = 2).card =
      ((List.range m).map f).count 2 := by
  classical
  induction m with
  | zero => simp
  | succ m ih =>
      rw [Finset.card_filter] at ih ⊢
      rw [Finset.sum_range_succ, List.range_succ]
      by_cases h : f m = 2 <;> simp [h, ih]

private lemma no_patch (n : ℕ) (M : MapData) (hM : IsPatch (boundary n) M) : False := by
  classical
  rcases hM with ⟨_, _, _, _, _, _, hEuler, hfaceTurn, hdeg, hinner, hpent, _, hword⟩
  have hturnSizes : ∀ F ∈ orbits M.turn, F.card = 2 ∨ F.card = 2 + 1 := by
    intro F hF
    change F ∈ Finset.univ.image (orbit M.turn) at hF
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hF
    rcases hdeg d with h3 | ⟨h2, _⟩
    · exact Or.inr (by simpa [degree] using h3)
    · exact Or.inl (by simpa [degree] using h2)
  have hvertexSum := sum_card_orbits M.turn
  have hvertexCount := sum_card_add_count (orbits M.turn) (fun F => F.card) 2 hturnSizes
  have hNV :
      M.size + ((orbits M.turn).filter fun F => F.card = 2).card =
        3 * (orbits M.turn).card := by
    omega
  have houtMem : outside M ∈ orbits (face M) := orbit_mem_orbits (face M) M.root
  have hIF : (inside M).card + 1 = (orbits (face M)).card := by
    exact Finset.card_erase_add_one houtMem
  have hfaceSum : (∑ F ∈ inside M, F.card) + (outside M).card = M.size := by
    calc
      (∑ F ∈ inside M, F.card) + (outside M).card =
          ∑ F ∈ orbits (face M), F.card := by
        exact Finset.sum_erase_add _ _ houtMem
      _ = M.size := sum_card_orbits (face M)
  have hfaceSizes : ∀ F ∈ inside M, F.card = 5 ∨ F.card = 5 + 1 := by
    intro F hF
    simpa using hinner F hF
  have hfaceCount := sum_card_add_count (inside M) (fun F => F.card) 5 hfaceSizes
  have hNF : M.size + 4 = (outside M).card + 6 * (inside M).card := by
    omega
  have hupper : 2 * ((orbits M.turn).filter fun F => F.card = 2).card ≤
      (outside M).card + 2 := by
    omega
  obtain ⟨d, hd, hspell⟩ := hword
  have hwlen : (boundaryWord M d).length = 8 * n + 4 := by
    rcases hspell with h | h
    · rw [h, boundary_length']
    · rw [h, List.length_reverse, boundary_length']
  have hBcard : (outside M).card = 8 * n + 4 := by
    calc
      (outside M).card = (boundaryWord M d).length := by simp [boundaryWord]
      _ = 8 * n + 4 := hwlen
  have hwcount : (boundaryWord M d).count 2 = 4 * (n + 1) := by
    rcases hspell with h | h
    · rw [h, boundary_count']
    · rw [h, List.count_reverse, boundary_count']
  let S : Finset ℕ := (Finset.range (outside M).card).filter
    (fun j => degree M (((face M) ^ j) d) = 2)
  let g : ℕ → Finset (Fin M.size) := fun j => orbit M.turn (((face M) ^ j) d)
  have hScard : S.card = 4 * (n + 1) := by
    calc
      S.card = ((List.range (outside M).card).map
          (fun j => degree M (((face M) ^ j) d))).count 2 := by
        exact count_filter_range (outside M).card
          (fun j => degree M (((face M) ^ j) d))
      _ = (boundaryWord M d).count 2 := rfl
      _ = 4 * (n + 1) := hwcount
  have hpowMem (j : ℕ) : ((face M) ^ j) d ∈ outside M := by
    apply (mem_orbit_iff (face M) M.root _).mpr
    have hj : (face M).SameCycle d (((face M) ^ j) d) := ⟨j, rfl⟩
    exact ((mem_orbit_iff (face M) M.root d).mp hd).trans hj
  have hginj : Set.InjOn g S := by
    intro j hj l hl hgl
    change j ∈ S at hj
    change l ∈ S at hl
    have hjlt : j < (outside M).card :=
      Finset.mem_range.mp (Finset.mem_filter.mp hj).1
    have hllt : l < (outside M).card :=
      Finset.mem_range.mp (Finset.mem_filter.mp hl).1
    change orbit M.turn (((face M) ^ j) d) = orbit M.turn (((face M) ^ l) d) at hgl
    have hturn : M.turn.SameCycle (((face M) ^ j) d) (((face M) ^ l) d) :=
      sameCycle_of_orbit_eq M.turn hgl
    have hface : (face M).SameCycle (((face M) ^ j) d) (((face M) ^ l) d) :=
      ((mem_orbit_iff (face M) M.root _).mp (hpowMem j)).symm.trans
        ((mem_orbit_iff (face M) M.root _).mp (hpowMem l))
    have heq : ((face M) ^ j) d = ((face M) ^ l) d := hfaceTurn _ _ hface hturn
    have hmod : j ≡ l [MOD (outside M).card] := by
      have hm := ((isCycleOn_orbit (face M) M.root).pow_apply_eq_pow_apply hd).mp heq
      simpa [outside] using hm
    exact Nat.ModEq.eq_of_lt_of_lt hmod hjlt hllt
  have himage : S.image g ⊆ (orbits M.turn).filter (fun F => F.card = 2) := by
    intro F hF
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hF
    refine Finset.mem_filter.mpr ⟨orbit_mem_orbits _ _, ?_⟩
    have hj2 := (Finset.mem_filter.mp hj).2
    simpa [g, degree] using hj2
  have hlower : 4 * (n + 1) ≤ ((orbits M.turn).filter fun F => F.card = 2).card := by
    have hi := Finset.card_le_card himage
    have hc := Finset.card_image_of_injOn hginj
    omega
  omega

private lemma classes_isEmpty (n : ℕ) : IsEmpty (Classes (boundary n)) := by
  constructor
  intro q
  refine Quot.inductionOn q ?_
  intro P
  exact no_patch n P.val P.property

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a198015.main) := by
  intro h
  have hseries : series = 0 := by
    have hcard (n : ℕ) : Nat.card (Classes (boundary n)) = 0 := by
      exact @Nat.card_of_isEmpty _ (classes_isEmpty n)
    ext n
    simp [series, hcard n]
  have heq := h.2
  rw [hseries] at heq
  have hc := congrArg (fun p : PowerSeries ℚ => PowerSeries.coeff (0 + 2) p) heq
  rw [PowerSeries.coeff_mul_X_pow] at hc
  norm_num [PowerSeries.coeff_zero_eq_constantCoeff_apply] at hc

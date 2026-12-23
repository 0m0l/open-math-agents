import OMAStatements.S_mo_356220

open OMA.S_mo_356220

open Cardinal Set

/-- Supremum of the code `c` over rationals strictly to the left of `x`. -/
noncomputable def lsup (c : ℚ → EReal) (x : ℝ) : EReal := ⨆ q : {q : ℚ // (q : ℝ) < x}, c q

theorem up_countable {ι : Type} [LinearOrder ι] (e : ι → ℚ → EReal)
    (hsurj : Function.Surjective e) (hcount : ∀ i : ι, {j | j < i}.Countable)
    (a b : ι → ℝ) (T : Set (ℝ × ℝ))
    (hb : ∀ i j, j < i → ((b i : ℝ) : EReal) ≠ lsup (e j) (a i))
    (hT : T ⊆ Set.range (fun i => (a i, b i)))
    (hlt : ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 → p.2 ≤ q.2)
    (hinj : ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q) : T.Countable := by
  classical
  let c : ℚ → EReal := fun q =>
    ⨆ p : {p : ℝ × ℝ // p ∈ T ∧ p.1 < (q : ℝ)}, ((p.1.2 : ℝ) : EReal)
  obtain ⟨k, hk⟩ := hsurj c
  let J : Set (ℝ × ℝ) := {p | p ∈ T ∧ lsup c p.1 < ((p.2 : ℝ) : EReal)}
  have hle : ∀ p ∈ T, lsup c p.1 ≤ ((p.2 : ℝ) : EReal) := by
    intro p hp
    refine iSup_le fun q => ?_
    refine iSup_le fun p' => ?_
    have h1 : p'.1.1 < p.1 := lt_trans p'.2.2 q.2
    exact_mod_cast hlt _ p'.2.1 _ hp h1
  have hJc : J.Countable := by
    have h0 : ∀ p ∈ J, ∃ r : ℚ, lsup c p.1 < (((r : ℚ) : ℝ) : EReal) ∧ (((r : ℚ) : ℝ) : EReal) < ((p.2 : ℝ) : EReal) :=
      fun p hp => EReal.exists_rat_btwn_of_lt hp.2
    choose! r hr using h0
    have key : ∀ p ∈ J, ∀ p' ∈ J, p.1 < p'.1 → r p ≠ r p' := by
      intro p hp p' hp' h hrr
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn h
      have h1 : ((p.2 : ℝ) : EReal) ≤ c q := le_iSup_of_le ⟨p, hp.1, hq1⟩ le_rfl
      have h2 : c q ≤ lsup c p'.1 := le_iSup_of_le ⟨q, hq2⟩ le_rfl
      have h3 : ((p.2 : ℝ) : EReal) < ((p.2 : ℝ) : EReal) :=
        calc ((p.2 : ℝ) : EReal) ≤ c q := h1
          _ ≤ lsup c p'.1 := h2
          _ < (((r p' : ℚ) : ℝ) : EReal) := (hr p' hp').1
          _ = (((r p : ℚ) : ℝ) : EReal) := by rw [hrr]
          _ < ((p.2 : ℝ) : EReal) := (hr p hp).2
      exact lt_irrefl _ h3
    refine Set.MapsTo.countable_of_injOn (f := r) (t := Set.univ) (fun _ _ => Set.mem_univ _) ?_
      Set.countable_univ
    intro p hp p' hp' hrr
    by_contra hne
    have hx : p.1 ≠ p'.1 := fun h => hne (hinj p hp.1 p' hp'.1 h)
    rcases lt_or_gt_of_ne hx with h | h
    · exact key p hp p' hp' h hrr
    · exact key p' hp' p hp h hrr.symm
  have hsub : T ⊆ ((fun i => (a i, b i)) '' {j | j < k} ∪ {(a k, b k)}) ∪ J := by
    intro p hp
    obtain ⟨i, rfl⟩ := hT hp
    rcases lt_trichotomy i k with h | h | h
    · left; left; exact ⟨i, h, rfl⟩
    · left; right; subst h; rfl
    · right
      refine ⟨hp, ?_⟩
      have hne := hb i k h
      rw [hk] at hne
      exact lt_of_le_of_ne (hle _ hp) (fun h' => hne h'.symm)
  exact (((hcount k).image _).union (Set.countable_singleton _) |>.union hJc).mono hsub

theorem exists_y {ι : Type} [LinearOrder ι] (e : ι → ℚ → EReal)
    (hcount : ∀ i : ι, {j | j < i}.Countable) (x : ι → ℝ) :
    ∃ y : ι → ℝ, ∀ i j, j < i → ((y i : ℝ) : EReal) ≠ lsup (e j) (x i) ∧
      (((-y i : ℝ)) : EReal) ≠ lsup (e j) (x i) := by
  have h : ∀ i, ∃ z : ℝ, ∀ j, j < i → ((z : ℝ) : EReal) ≠ lsup (e j) (x i) ∧
      (((-z : ℝ)) : EReal) ≠ lsup (e j) (x i) := by
    intro i
    have hB : (⋃ j ∈ {j | j < i}, ({z : ℝ | ((z : ℝ) : EReal) = lsup (e j) (x i)} ∪
        {z : ℝ | (((-z : ℝ)) : EReal) = lsup (e j) (x i)})).Countable := by
      refine (hcount i).biUnion fun j _ => ?_
      refine Set.Countable.union (Set.Subsingleton.countable ?_) (Set.Subsingleton.countable ?_)
      · intro z hz z' hz'
        have : ((z : ℝ) : EReal) = ((z' : ℝ) : EReal) := hz.trans hz'.symm
        exact_mod_cast this
      · intro z hz z' hz'
        have : (((-z : ℝ)) : EReal) = (((-z' : ℝ)) : EReal) := hz.trans hz'.symm
        have h2 : -z = -z' := by exact_mod_cast this
        linarith
    have hex : ∃ z : ℝ, z ∉ (⋃ j ∈ {j | j < i}, ({z : ℝ | ((z : ℝ) : EReal) = lsup (e j) (x i)} ∪
        {z : ℝ | (((-z : ℝ)) : EReal) = lsup (e j) (x i)})) := by
      by_contra hcon
      push Not at hcon
      exact Cardinal.not_countable_real (hB.mono fun z _ => hcon z)
    obtain ⟨z, hz⟩ := hex
    refine ⟨z, fun j hj => ⟨fun h1 => hz ?_, fun h1 => hz ?_⟩⟩
    · exact Set.mem_iUnion₂.2 ⟨j, hj, Or.inl h1⟩
    · exact Set.mem_iUnion₂.2 ⟨j, hj, Or.inr h1⟩
  choose y hy using h
  exact ⟨y, hy⟩

theorem up_hlt (T : Set (ℝ × ℝ)) (hup : UpMonotone T) :
    ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 → p.2 ≤ q.2 := by
  intro p hp q hq h
  have hne : p ≠ q := fun h' => by subst h'; exact lt_irrefl _ h
  have h1 := (hup p hp q hq hne).2
  by_contra hn
  push Not at hn
  have h2 : (q.2 - p.2) / (q.1 - p.1) < 0 := div_neg_of_neg_of_pos (by linarith) (by linarith)
  linarith

theorem up_hinj (T : Set (ℝ × ℝ)) (hup : UpMonotone T) :
    ∀ p ∈ T, ∀ q ∈ T, p.1 = q.1 → p = q := by
  intro p hp q hq h
  by_contra hne
  exact (hup p hp q hq hne).1 h

theorem down_hlt (T : Set (ℝ × ℝ)) (hdown : DownMonotone T) :
    ∀ p ∈ T, ∀ q ∈ T, p.1 < q.1 → q.2 ≤ p.2 := by
  intro p hp q hq h
  have hne : p ≠ q := fun h' => by subst h'; exact lt_irrefl _ h
  rcases hdown p hp q hq hne with h1 | h1
  · exact absurd h1 (ne_of_lt h)
  · by_contra hn
    push Not at hn
    have h2 : 0 < (q.2 - p.2) / (q.1 - p.1) := div_pos (by linarith) (by linarith)
    linarith

theorem construct {ι : Type} [LinearOrder ι] (e : ι → ℚ → EReal)
    (hsurj : Function.Surjective e) (hcount : ∀ i : ι, {j | j < i}.Countable)
    (x : ι → ℝ) (hx : Function.Injective x) (hnc : ¬ (Set.univ : Set ι).Countable) :
    ∃ S : Set (ℝ × ℝ), ¬ S.Countable ∧
      (∀ T ⊆ S, UpMonotone T → T.Countable) ∧
      (∀ T ⊆ S, DownMonotone T → T.Countable) ∧
      (∃ T ⊆ S, T.Infinite ∧ T.Countable ∧ UpMonotone T) ∧
      (∃ T ⊆ S, T.Infinite ∧ T.Countable ∧ DownMonotone T) := by
  obtain ⟨y, hy⟩ := exists_y e hcount x
  let S0 : Set (ℝ × ℝ) := Set.range (fun i => (x i, y i))
  let D1 : Set (ℝ × ℝ) := Set.range (fun n : ℕ => ((n : ℝ), (n : ℝ)))
  let D2 : Set (ℝ × ℝ) := Set.range (fun n : ℕ => ((n : ℝ), -(n : ℝ)))
  have hD : (D1 ∪ D2).Countable := (Set.countable_range _).union (Set.countable_range _)
  have hD1 : D1.Infinite := by
    refine Set.infinite_range_of_injective fun m n h => ?_
    have : (m : ℝ) = n := congrArg Prod.fst h
    exact_mod_cast this
  have hD2 : D2.Infinite := by
    refine Set.infinite_range_of_injective fun m n h => ?_
    have : (m : ℝ) = n := congrArg Prod.fst h
    exact_mod_cast this
  refine ⟨S0 ∪ D1 ∪ D2, ?_, ?_, ?_, ?_, ?_⟩
  · intro hS
    apply hnc
    refine Set.MapsTo.countable_of_injOn (f := fun i => (x i, y i)) (t := S0 ∪ D1 ∪ D2)
      (fun i _ => Or.inl (Or.inl ⟨i, rfl⟩)) ?_ hS
    intro i _ j _ h
    exact hx (congrArg Prod.fst h)
  · intro T hTS hup
    have hT0 : (T ∩ S0).Countable := by
      refine up_countable e hsurj hcount x y (T ∩ S0) (fun i j hij => (hy i j hij).1)
        (fun p hp => hp.2) ?_ ?_
      · exact fun p hp q hq h => up_hlt T hup p hp.1 q hq.1 h
      · exact fun p hp q hq h => up_hinj T hup p hp.1 q hq.1 h
    refine (hT0.union hD).mono fun p hp => ?_
    rcases hTS hp with (h | h) | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro T hTS hdown
    have hT0 : (T ∩ S0).Countable := by
      have hT' : ((fun p : ℝ × ℝ => (p.1, -p.2)) '' (T ∩ S0)).Countable := by
        refine up_countable e hsurj hcount x (fun i => - y i) _
          (fun i j hij => (hy i j hij).2) ?_ ?_ ?_
        · rintro _ ⟨p, hp, rfl⟩
          obtain ⟨i, hi⟩ := hp.2
          exact ⟨i, by rw [← hi]⟩
        · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
          have := down_hlt T hdown p hp.1 q hq.1 h
          show -p.2 ≤ -q.2
          linarith
        · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ h
          have h1 : p.1 = q.1 := h
          obtain ⟨i, rfl⟩ := hp.2
          obtain ⟨j, rfl⟩ := hq.2
          have : i = j := hx h1
          subst this
          rfl
      refine (hT'.image (fun p : ℝ × ℝ => (p.1, -p.2))).mono fun p hp => ?_
      exact ⟨(p.1, -p.2), ⟨p, hp, rfl⟩, by simp⟩
    refine (hT0.union hD).mono fun p hp => ?_
    rcases hTS hp with (h | h) | h
    · exact Or.inl ⟨hp, h⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · refine ⟨D1, fun p hp => Or.inl (Or.inr hp), hD1, Set.countable_range _, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : (m : ℝ) ≠ n := fun h =>
      hne (by show ((m : ℝ), (m : ℝ)) = ((n : ℝ), (n : ℝ)); rw [h])
    refine ⟨hmn, ?_⟩
    show 0 ≤ ((n : ℝ) - m) / ((n : ℝ) - m)
    rw [div_self (sub_ne_zero.2 hmn.symm)]
    norm_num
  · refine ⟨D2, fun p hp => Or.inr hp, hD2, Set.countable_range _, ?_⟩
    rintro _ ⟨m, rfl⟩ _ ⟨n, rfl⟩ hne
    have hmn : (m : ℝ) ≠ n := fun h =>
      hne (by show ((m : ℝ), -(m : ℝ)) = ((n : ℝ), -(n : ℝ)); rw [h])
    right
    show (-(n : ℝ) - -(m : ℝ)) / ((n : ℝ) - m) < 0
    have h1 : (-(n : ℝ) - -(m : ℝ)) = -((n : ℝ) - m) := by ring
    rw [h1, neg_div, div_self (sub_ne_zero.2 hmn.symm)]
    norm_num

theorem OMA.solution : type_of% @OMA.S_mo_356220.main := by
  intro hCH
  have hι : #(Cardinal.aleph 1).ord.ToType = Cardinal.aleph 1 := by simp
  have hE : #EReal = Cardinal.continuum := by
    change #(Option (Option ℝ)) = _
    rw [mk_option, mk_option, mk_real, Cardinal.add_one_eq aleph0_le_continuum,
      Cardinal.add_one_eq aleph0_le_continuum]
  have hcodes : #(ℚ → EReal) = Cardinal.continuum := by
    rw [mk_arrow]
    simp [hE, continuum_power_aleph0]
  obtain ⟨eq1⟩ : Nonempty ((Cardinal.aleph 1).ord.ToType ≃ (ℚ → EReal)) :=
    Cardinal.eq.1 (by rw [hι, hcodes]; exact hCH.symm)
  obtain ⟨eq2⟩ : Nonempty ((Cardinal.aleph 1).ord.ToType ≃ ℝ) :=
    Cardinal.eq.1 (by rw [hι, mk_real]; exact hCH.symm)
  refine construct (fun i => eq1 i) eq1.surjective ?_ (fun i => eq2 i) eq2.injective ?_
  · intro i
    have h := mk_Iio_lt i (by rw [hι, Ordinal.type_toType])
    rw [hι] at h
    exact le_aleph0_iff_set_countable.1 (lt_aleph_one_iff.1 h)
  · rw [Set.countable_univ_iff, ← mk_le_aleph0_iff, hι]
    simp

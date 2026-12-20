import OMAStatements.S_mo_357797
theorem OMA.solution : type_of% @OMA.S_mo_357797.main := by
  intro X _ F f _ h
  rw [Metric.tendstoUniformly_iff]
  intro ε hε
  by_contra hcon
  simp only [Filter.not_eventually, Filter.frequently_atTop, not_forall, not_lt] at hcon
  obtain ⟨-, -, y0, -⟩ := hcon 0
  have : Nonempty X := ⟨y0⟩
  let S := {n | ∃ y, ε ≤ dist (f y) (F n y)}
  let e n := Classical.epsilon fun y => ε ≤ dist (f y) (F n y)
  have P (a b : ℕ → X) (hs : ∀ n, a n = F n (e n) ∧ b n = f (e n) ∨ a n = f (e n) ∧ b n = F n (e n)) (T : Set ℕ) (A : Set X) (hT : ∀ N, ∃ y ≥ N, y ∈ T) (ha : ∀ y ∈ T, a y ∈ A) (hb : ∀ y ∈ T, ∀ z ∈ A, ε / 3 ≤ dist (b y) z) : False := by
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((Metric.tendstoUniformly_iff.1 (h _ (Metric.lipschitz_infDist_pt A).uniformContinuous)) (ε / 3) (by positivity))
    obtain ⟨y, hy, hyT⟩ := hT N
    have := abs_lt.1 (Real.dist_eq _ _ ▸ hN y hy (e y))
    have h1 := (Metric.le_infDist ⟨_, ha y hyT⟩).2 (hb y hyT)
    have h2 := Metric.infDist_zero_of_mem (ha y hyT)
    rcases hs y with ⟨u, v⟩ | ⟨u, v⟩ <;> simp only [Function.comp, ← u, ← v] at this <;> linarith
  have Q (a b : ℕ → X) (hs : ∀ n, a n = F n (e n) ∧ b n = f (e n) ∨ a n = f (e n) ∧ b n = F n (e n)) (hd : ∀ n ∈ S, ε ≤ dist (b n) (a n)) (x : ℕ) (hx : ∀ N, ∃ y ≥ N, y ∈ S ∧ dist (a y) (b x) < ε / 3) : False :=
    P a b hs {y | y ∈ S ∧ dist (a y) (b x) < ε / 3} (a '' {y | y ∈ S ∧ dist (a y) (b x) < ε / 3}) (fun N => let ⟨y, h, h'⟩ := hx N; ⟨y, h, h'⟩) (fun y hy => ⟨y, hy, rfl⟩) fun y hy _ ⟨z, hz, e⟩ => by
      subst e; linarith [hd y hy.1, dist_triangle (b y) (a z) (a y), dist_triangle (a z) (b x) (a y), dist_comm (b x) (a y), hy.2, hz.2]
  have hab n (hn : n ∈ S) : ε ≤ dist (f (e n)) (F n (e n)) := Classical.epsilon_spec hn
  by_cases h1 : ∃ x, ∀ N, ∃ y ≥ N, y ∈ S ∧ dist (F y (e y)) (f (e x)) < ε / 3
  · obtain ⟨x, hx⟩ := h1
    exact Q _ _ (fun _ => .inl ⟨rfl, rfl⟩) hab x hx
  by_cases h2 : ∃ x, ∀ N, ∃ y ≥ N, y ∈ S ∧ dist (f (e y)) (F x (e x)) < ε / 3
  · obtain ⟨x, hx⟩ := h2
    exact Q _ _ (fun _ => .inr ⟨rfl, rfl⟩) (fun n hn => dist_comm (F n (e n)) _ ▸ hab n hn) x hx
  push Not at h1 h2
  choose N1 hN1 using h1
  choose N2 hN2 using h2
  obtain ⟨g, hgS, hg⟩ := exists_seq_of_forall_finset_exists (fun n => n ∈ S) (fun x y => x < y ∧ ε / 3 ≤ dist (F y (e y)) (f (e x)) ∧ ε / 3 ≤ dist (f (e y)) (F x (e x))) fun s _ => by
    obtain ⟨y, hy, hyS⟩ := hcon (s.sup fun x => N1 x + N2 x + x + 1)
    exact ⟨y, hyS, fun x hx => have := (Finset.le_sup (f := fun x => N1 x + N2 x + x + 1) hx).trans hy; ⟨by omega, hN1 x y (by omega) hyS, hN2 x y (by omega) hyS⟩⟩
  have hm : StrictMono g := strictMono_nat_of_lt_succ fun n => (hg n (n + 1) n.lt_succ_self).1
  refine P _ _ (fun _ => .inl ⟨rfl, rfl⟩) (Set.range g) ((fun n => F n (e n)) '' Set.range g) (fun N => ⟨g N, hm.le_apply, N, rfl⟩) (fun y hy => ⟨y, hy, rfl⟩) ?_
  rintro _ ⟨N, rfl⟩ _ ⟨_, ⟨m, rfl⟩, rfl⟩
  rcases lt_trichotomy m N with h | rfl | h
  · exact (hg m N h).2.2
  · linarith [hab _ (hgS m)]
  · exact dist_comm (f (e (g N))) _ ▸ (hg N m h).2.1

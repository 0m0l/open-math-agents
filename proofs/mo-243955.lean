import OMAStatements.S_mo_243955

theorem OMA.solution : type_of% @OMA.S_mo_243955.main := by
  intro n k m hk hkn _ E a b hinj hE hind
  classical
  by_contra hcon
  push Not at hcon
  set D := n + 1 - k with hD
  let deg : Fin n → ℕ := fun x => (Finset.univ.filter (fun y => E x y)).card
  have hcompl : ∀ x, (Finset.univ.filter (fun y => ¬ E x y)).card = n - deg x := by
    intro x
    have := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun y => E x y)
    simp only [Finset.card_univ, Fintype.card_fin] at this
    simp only [deg]; omega
  have hsub : ∀ i j, ((Finset.univ.erase j).image (b i)) ⊆
      Finset.univ.filter (fun y => ¬ E (a i j) y) := by
    intro i j z hz
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at hz
    obtain ⟨l, hl, rfl⟩ := hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hind]; exact fun h => hl h.symm
  have hTcard : ∀ i j, ((Finset.univ.erase j).image (b i)).card = k - 1 := by
    intro i j
    rw [Finset.card_image_of_injective _ (b i).injective,
      Finset.card_erase_of_mem (Finset.mem_univ _)]
    simp
  have hdeg_n : ∀ x, deg x ≤ n := by
    intro x
    simp only [deg]; exact (Finset.card_le_univ _).trans (by simp)
  have hdeg_le : ∀ x, deg x ≤ D := by
    intro x
    by_cases h : ∃ y, E x y
    · obtain ⟨y, hy⟩ := h
      obtain ⟨i, j, hij⟩ := (hE x y).1 hy
      simp only [Prod.mk.injEq] at hij
      obtain ⟨rfl, rfl⟩ := hij
      have := Finset.card_le_card (hsub i j)
      rw [hTcard, hcompl] at this
      have := hdeg_n (a i j)
      omega
    · push Not at h
      have : deg x = 0 := by simp [deg, h]
      omega
  have hsum : ∑ x, deg x = m * k := by
    have h1 : ∑ x, deg x =
        (Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2)).card := by
      simp only [deg, Finset.card_filter]
      rw [Fintype.sum_prod_type]
    have h2 : Finset.univ.filter (fun p : Fin n × Fin n => E p.1 p.2) =
        Finset.univ.image (fun p : Fin m × Fin k => (a p.1 p.2, b p.1 p.2)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists, hE]
    rw [h1, h2, Finset.card_image_of_injective _ hinj]
    simp
  have hdeg : ∀ x, deg x = D := by
    by_contra h
    push Not at h
    obtain ⟨x, hx⟩ := h
    have : ∑ x, deg x < ∑ _x : Fin n, D :=
      Finset.sum_lt_sum (fun x _ => hdeg_le x)
        ⟨x, Finset.mem_univ _, lt_of_le_of_ne (hdeg_le x) hx⟩
    simp at this
    omega
  have hL : ∀ i j z, ¬ E (a i j) z → ∃ l, l ≠ j ∧ b i l = z := by
    intro i j z hz
    have heq := Finset.eq_of_subset_of_card_le (hsub i j)
      (by rw [hTcard, hcompl, hdeg]; omega)
    have : z ∈ Finset.univ.filter (fun y => ¬ E (a i j) y) := by simpa using hz
    rw [← heq] at this
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true] at this
    exact this
  have key : ∀ x0 c y, ¬ E x0 c → E x0 y → ∃ x', E x' c ∧
      (∀ c', ¬ E x0 c' → c' ≠ c → ¬ E x' c') ∧ ¬ E x' y ∧
      (∀ y', E x0 y' → y' ≠ y → E x' y') := by
    intro x0 c y hc hy
    obtain ⟨i, j, hij⟩ := (hE x0 y).1 hy
    simp only [Prod.mk.injEq] at hij
    obtain ⟨hx0, hy0⟩ := hij
    subst hx0 hy0
    obtain ⟨l, hl, rfl⟩ := hL i j c hc
    refine ⟨a i l, (hind _ _ _).2 rfl, ?_, ?_, ?_⟩
    · intro c' hc' hne h
      obtain ⟨l', hl', rfl⟩ := hL i j c' hc'
      rw [hind] at h; subst h; exact hne rfl
    · rw [hind]; exact hl
    · intro y' hy' hne
      by_contra h
      obtain ⟨l', hl', rfl⟩ := hL i l y' h
      by_cases hlj : l' = j
      · subst hlj; exact hne rfl
      · exact hlj ((hind i j l').1 hy').symm
  have hn : 0 < n := by omega
  let x0 : Fin n := ⟨0, hn⟩
  choose g hg1 hg2 hg3 hg4 using key x0
  let F : {c // ¬ E x0 c} × {y // E x0 y} → {x // x ≠ x0} := fun p =>
    ⟨g p.1.1 p.2.1 p.1.2 p.2.2, fun h => p.1.2 (by
      have := hg1 p.1.1 p.2.1 p.1.2 p.2.2; rw [h] at this; exact this)⟩
  have hF : Function.Injective F := by
    rintro ⟨⟨c, hc⟩, ⟨y, hy⟩⟩ ⟨⟨c', hc'⟩, ⟨y', hy'⟩⟩ h
    simp only [F, Subtype.mk.injEq] at h
    have hcc : c = c' := by
      by_contra hne
      have := hg1 c y hc hy
      rw [h] at this
      exact hg2 c' y' hc' hy' c hc hne this
    have hyy : y = y' := by
      by_contra hne
      have := hg3 c y hc hy
      rw [h] at this
      exact this (hg4 c' y' hc' hy' y hy hne)
    subst hcc hyy
    rfl
  have hcard := Fintype.card_le_of_injective F hF
  rw [Fintype.card_prod, Fintype.card_subtype, Fintype.card_subtype, Fintype.card_subtype,
    hcompl] at hcard
  have h1 : (Finset.univ.filter (fun y => E x0 y)).card = D := hdeg x0
  have h2 : (Finset.univ.filter (fun x : Fin n => x ≠ x0)).card = n - 1 := by
    simp [Finset.filter_ne']
  rw [h1, h2] at hcard
  have hdx : deg x0 = D := hdeg x0
  rw [hdx] at hcard
  obtain ⟨u, hu⟩ : ∃ u, u = k - 1 := ⟨_, rfl⟩
  have hnu : n - D = u := by omega
  rw [hnu] at hcard
  have hu2 : 2 ≤ u := by omega
  have hD2 : 2 ≤ D := by omega
  have hsum2 : u + D = n := by omega
  have hn1 : n - 1 + 1 = n := by omega
  have hmul : (u - 2) * (D - 2) + 2 * u + 2 * D = u * D + 4 := by
    obtain ⟨u', rfl⟩ : ∃ u', u = u' + 2 := ⟨u - 2, by omega⟩
    obtain ⟨d', hd'⟩ : ∃ d', D = d' + 2 := ⟨D - 2, by omega⟩
    rw [hd']; simp only [Nat.add_sub_cancel]; ring
  have := Nat.zero_le ((u - 2) * (D - 2))
  omega

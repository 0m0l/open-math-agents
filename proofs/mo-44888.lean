import OMAStatements.S_mo_44888

open OMA.S_mo_44888

theorem OMA.solution : type_of% @OMA.S_mo_44888.main := by
  intro U I _ hU _ sets k p hp
  classical
  dsimp only
  -- The prime divisors of a row correspond exactly to the points it misses.
  have prime_dvd_row (i : Rows I k) {q : ℕ} (hq : q.Prime) :
      q ∣ row sets p i ↔ ∃ x, covers sets i x = false ∧ p x = q := by
    rw [row, Prime.dvd_finsetProd_iff hq.prime]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simp only [Nat.Prime.dvd_iff_eq (hp _) hq.ne_one]
  have gcd_eq_one (S : Finset (Rows I k)) :
      S.gcd (row sets p) = 1 ↔ ∀ x, ∃ i ∈ S, covers sets i x = true := by
    constructor
    · intro hg x
      by_contra! h
      have hd : p x ∣ S.gcd (row sets p) := Finset.dvd_gcd fun i hi =>
        (prime_dvd_row i (hp x)).2 ⟨x, Bool.eq_false_iff.mpr (h i hi), rfl⟩
      rw [hg] at hd
      exact (hp x).ne_one (Nat.dvd_one.mp hd)
    · intro h
      by_contra hg
      obtain ⟨q, hq, hd⟩ := Nat.exists_prime_and_dvd hg
      obtain ⟨u⟩ := hU
      obtain ⟨i, hi, _⟩ := h (u, 0)
      obtain ⟨x, _, hx⟩ := (prime_dvd_row i hq).1 (hd.trans (Finset.gcd_dvd hi))
      obtain ⟨j, hj, hc⟩ := h x
      obtain ⟨y, hy, hyq⟩ := (prime_dvd_row j hq).1 (hd.trans (Finset.gcd_dvd hj))
      have hxy : y = x := p.injective (hyq.trans hx.symm)
      rw [hxy, hc] at hy
      contradiction
  have fallback_card : (fallback I k).card = k + 1 := by simp [fallback]
  refine ⟨fallback_card, (gcd_eq_one _).2 ?_, ?_⟩
  · intro x
    exact ⟨Sum.inr x.2, by simp [fallback], by simp [covers]⟩
  constructor
  · rintro ⟨S, hS, hg⟩
    -- At most k rows leave a layer without its fallback row.
    have hmissing : ¬fallback I k ⊆ S := by
      intro hsub
      have hle := Finset.card_le_card hsub
      omega
    obtain ⟨i, hi, hiS⟩ := Finset.not_subset.mp hmissing
    obtain ⟨layer, _, rfl⟩ := Finset.mem_map.mp hi
    change Sum.inr layer ∉ S at hiS
    refine ⟨S.toLeft, Finset.card_toLeft_le.trans hS, fun x => ?_⟩
    obtain ⟨j, hj, hc⟩ := (gcd_eq_one S).1 hg (x, layer)
    cases j with
    | inl j => exact ⟨j, Finset.mem_toLeft.mpr hj, by simpa [covers] using hc⟩
    | inr j =>
      have hjl : j = layer := by simpa [covers] using hc
      subst j
      exact (hiS hj).elim
  · rintro ⟨T, hT, hcover⟩
    refine ⟨T.map Function.Embedding.inl, by simpa using hT, (gcd_eq_one _).2 ?_⟩
    intro x
    obtain ⟨i, hi, hx⟩ := hcover x.1
    exact ⟨Sum.inl i, Finset.mem_map.mpr ⟨i, hi, rfl⟩, by simpa [covers] using hx⟩

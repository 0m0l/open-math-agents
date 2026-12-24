import OMAStatements.S_mo_453387

-- Argument of the merged proof (credit @marcusbuffett): f is injective and commutes with
-- multiplication by a; M is the set of non-multiples of a outside the image of f.
theorem OMA.solution : type_of% @OMA.S_mo_453387.main := by
  intro a ha f
  have ha0 : 0 < a := by omega
  have pos : ∀ {y}, ¬ a ∣ y → 0 < y := fun hy => Nat.pos_of_ne_zero fun h => hy (h ▸ dvd_zero a)
  constructor
  · intro hf
    have inj : ∀ n n', 0 < n → 0 < n' → f n = f n' → n = n' := fun n n' hn hn' h =>
      Nat.eq_of_mul_eq_mul_left ha0 (by rw [← (hf n hn).2, ← (hf n' hn').2, h])
    have hmul : ∀ n, 0 < n → f (a * n) = a * f n := fun n hn => by
      rw [← (hf n hn).2]; exact (hf _ (hf n hn).1).2
    have hpow : ∀ m n, 0 < n → f (a ^ m * n) = a ^ m * f n := by
      intro m
      induction m with
      | zero => simp
      | succ k ih =>
        intro n hn
        rw [pow_succ', mul_assoc, hmul _ (Nat.mul_pos (Nat.pow_pos ha0) hn), ih n hn]; ring
    refine ⟨{x | ¬ a ∣ x ∧ ∀ n, 0 < n → f n ≠ x}, f, fun x hx => hx.1,
      ⟨fun x hx => ⟨?_, fun h => h.2 x (pos hx.1) rfl⟩, fun x hx y hy => inj _ _ (pos hx.1) (pos hy.1),
        fun y hy => ?_⟩, fun m x hx => ⟨hpow m x (pos hx.1), ?_⟩⟩
    · rintro ⟨k, hk⟩
      have hk0 : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; have := (hf x (pos hx.1)).1; omega)
      exact hx.2 k hk0 (inj _ _ (hf k hk0).1 (pos hx.1) (by rw [(hf k hk0).2, hk]))
    · obtain ⟨n, hn, rfl⟩ : ∃ n, 0 < n ∧ f n = y := by simpa [hy.1] using hy.2
      refine ⟨n, ⟨?_, fun n' hn' h => hy.1 ⟨n', by rw [← h, (hf n' hn').2]⟩⟩, rfl⟩
      rintro ⟨k, rfl⟩
      exact hy.1 ⟨f k, hmul k (Nat.pos_of_mul_pos_left hn)⟩
    · rw [← hpow m x (pos hx.1), (hf _ (Nat.mul_pos (Nat.pow_pos ha0) (pos hx.1))).2]; ring
  · rintro ⟨M, u, hM, hb, hfm⟩ n hn
    obtain ⟨m, x, hx, rfl⟩ := Nat.exists_eq_pow_mul_and_not_dvd hn.ne' a (by omega)
    by_cases hxM : x ∈ M
    · rw [(hfm m x hxM).1, (hfm m x hxM).2]
      exact ⟨Nat.mul_pos (Nat.pow_pos ha0) (pos (hb.mapsTo hxM).1), by ring⟩
    · obtain ⟨y, hyM, rfl⟩ := hb.surjOn ⟨hx, hxM⟩
      rw [(hfm m y hyM).2, (hfm (m + 1) y hyM).1]
      exact ⟨Nat.mul_pos (Nat.pow_pos ha0) (pos (hM y hyM)), by ring⟩

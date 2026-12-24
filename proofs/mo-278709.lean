import OMAStatements.S_mo_278709

open OMA.S_mo_278709 TrivSqZeroExt

theorem OMA.solution : type_of% @OMA.S_mo_278709.main := by
  intro A B _ _ φ I e hnil hI hsurj hee he hle
  let J : Ideal A := Ideal.span {e}
  have hJI : J ≤ I := by
    apply Ideal.span_le.mpr
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact (hI e).2 (by rw [he, DualNumber.fst_eps])
  have hpow (n : ℕ) : I ≤ J ⊔ I ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      calc
        I ≤ J ⊔ I * I := hle
        _ ≤ J ⊔ I * (J ⊔ I ^ n) :=
          sup_le_sup_left (Ideal.mul_mono_right ih) J
        _ = J ⊔ I ^ (n + 1) := by
          have hmul : J ⊔ I * J = J := sup_eq_left.mpr Ideal.mul_le_right
          rw [Ideal.mul_sup, ← sup_assoc, hmul, pow_succ']
  obtain ⟨n, hn⟩ := hnil
  have hIJ : I = J := le_antisymm (by simpa [hn] using hpow n) hJI
  have hsnd (a : A) : snd (φ (a * e)) = fst (φ a) := by
    simp [map_mul, he, DualNumber.snd_mul]
  refine ⟨hIJ, ?_, ?_⟩
  · have hker (x : A) (hx : φ x = 0) : x = 0 := by
      have hxJ : x ∈ J := by
        rw [← hIJ]
        exact (hI x).2 (by simp [hx])
      obtain ⟨a, rfl⟩ := Ideal.mem_span_singleton.mp hxJ
      rw [mul_comm e a] at hx
      have ha : fst (φ a) = 0 := by rw [← hsnd, hx, snd_zero]
      have haJ : a ∈ J := by
        rw [← hIJ]
        exact (hI a).2 ha
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton.mp haJ
      rw [← mul_assoc, hee, zero_mul]
    intro x y hxy
    exact sub_eq_zero.mp (hker (x - y) (by rw [map_sub, hxy, sub_self]))
  · intro y
    obtain ⟨a, ha⟩ := hsurj (fst y)
    obtain ⟨b, hb⟩ := hsurj (snd y - snd (φ a))
    refine ⟨a + b * e, TrivSqZeroExt.ext ?_ ?_⟩
    · simp [map_add, map_mul, he, ha]
    · rw [map_add, snd_add, hsnd, hb, add_comm (snd (φ a)), sub_add_cancel]

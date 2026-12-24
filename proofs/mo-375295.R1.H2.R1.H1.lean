import OMAReductions.R_mo_375295_R1_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem liftRat (r : ℚ) (hr : 0 ≤ r) (c : ℕ) (hd : r.den ∣ c) :
    ∃ m : ℕ, (m : ℚ) = (c : ℚ) * r := by
  have hn : (r.num.natAbs : ℚ) = (r.num : ℚ) := by
    have hn' : (r.num.natAbs : ℤ) = r.num :=
      Int.natAbs_of_nonneg (Rat.num_nonneg.mpr hr)
    simpa only [Int.cast_natCast] using congrArg (fun z : ℤ => (z : ℚ)) hn'
  have hc : ((c / r.den : ℕ) : ℚ) * (r.den : ℚ) = c := by
    exact_mod_cast (Nat.div_mul_cancel hd)
  have he : (r.num : ℚ) = r * (r.den : ℚ) :=
    (div_eq_iff (by exact_mod_cast r.den_ne_zero)).mp (Rat.num_div_den r)
  refine ⟨c / r.den * r.num.natAbs, ?_⟩
  push_cast
  rw [hn, he]
  calc
    _ = (((c / r.den : ℕ) : ℚ) * r.den) * r := by ring
    _ = _ := by rw [hc]

private theorem sqrtSq (z : ℚ) (hz : IsSquare z) : (Rat.sqrt z)^2 = z := by
  obtain ⟨r, hr⟩ := hz
  rw [hr, Rat.sqrt_eq, sq_abs, pow_two]

private theorem scale375 (S : Finset ℚ) (hs : ∀ z ∈ S, IsSquare z) :
    ∃ C : ℕ, 0 < C ∧ (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (C : ℚ)^2 * z) ∧
      ∀ D : ℕ, 0 < D → (∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (D : ℚ)^2 * z) → C ≤ D := by
  classical
  let P : ℕ → Prop := fun c => 0 < c ∧
    ∀ z ∈ S, ∃ m : ℕ, (m : ℚ)^2 = (c : ℚ)^2 * z
  have hex : ∃ c, P c := by
    let c := S.prod (fun z => (Rat.sqrt z).den)
    have hc : 0 < c := Finset.prod_pos (fun z _ => (Rat.sqrt z).den_pos)
    refine ⟨c, hc, ?_⟩
    intro z hz
    have hd : (Rat.sqrt z).den ∣ c := Finset.dvd_prod_of_mem (fun z => (Rat.sqrt z).den) hz
    obtain ⟨m, hm⟩ := liftRat (Rat.sqrt z) (Rat.sqrt_nonneg z) c hd
    refine ⟨m, ?_⟩
    rw [hm, mul_pow, sqrtSq z (hs z hz)]
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro D hD hD'
  exact Nat.find_min' hex ⟨hD, hD'⟩

theorem OMA.solution : OMA.R_mo_375295_R1_H2_R1.H1 := scale375

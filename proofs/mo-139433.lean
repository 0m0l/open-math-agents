import OMAStatements.S_mo_139433

open Set Filter OMA.S_mo_139433
open scoped Topology

private noncomputable def window (n : ℕ) : Finset ℤ := Finset.Icc 0 (n : ℤ)

private theorem zero_mem_window (n : ℕ) : 0 ∈ window n := by
  simp [window]

private theorem card_window (n : ℕ) : (window n).card = n + 1 := by
  rw [window, Int.card_Icc, sub_zero, ← Int.natCast_succ, Int.toNat_natCast]

private theorem tally_window (n : ℕ) (g : ℤ) :
    tally (window n) (fun a => -g + a ∈ window n) = ((n : ℤ) + 1 - |g|).toNat := by
  classical
  have hoverlap :
      tally (window n) (fun a => -g + a ∈ window n) =
        (Finset.Icc (max 0 g) ((n : ℤ) + min 0 g)).card := by
    unfold tally
    congr 1
    ext a
    simp only [window, Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [hoverlap, Int.card_Icc]
  congr 1
  by_cases hg : 0 ≤ g
  · simp [max_eq_right hg, min_eq_left hg, abs_of_nonneg hg]
  · have h : g ≤ 0 := le_of_not_ge hg
    rw [max_eq_left h, min_eq_right h, abs_of_nonpos h]
    omega

private theorem window_folner : Folner window := by
  refine ⟨fun n => ⟨0, zero_mem_window n⟩, fun g => ?_⟩
  have hzero : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hlim :
      Tendsto (fun n : ℕ => 1 - ((|g| : ℤ) : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub (hzero.const_mul ((|g| : ℤ) : ℝ))
  apply hlim.congr'
  filter_upwards [eventually_ge_atTop g.natAbs] with n hn
  have hnonneg : 0 ≤ (n : ℤ) + 1 - |g| := by
    rw [← Int.natCast_natAbs]
    omega
  have hcast : (((n : ℤ) + 1 - |g|).toNat : ℝ) =
      (n : ℝ) + 1 - ((|g| : ℤ) : ℝ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnonneg]
    push_cast
    rfl
  rw [tally_window, card_window, hcast, Nat.cast_succ, sub_div, div_self (by positivity)]
  rw [mul_one_div]

private def shift (g : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + g)

private theorem shift_zero (x : ℤ → Bool) : shift 0 x = x := by
  funext i
  simp [shift]

private def pulse : ℤ → Bool := fun i => decide (i = 0)

private theorem eq_of_shift_eq_pulse {x : ℤ → Bool} {g h : ℤ}
    (hg : shift g x = pulse) (hh : shift h x = pulse) : g = h := by
  have hx : x g = true := by simpa [shift, pulse] using congrFun hg 0
  have he := congrFun hh (g - h)
  simpa [shift, pulse, hx, sub_eq_zero] using he

private theorem sup_tally (n : ℕ) :
    sSup (range (fun x => tally (window n) (fun g => shift g x ∈ ({pulse} : Set _)))) = 1 := by
  classical
  have hbound (x : ℤ → Bool) : tally (window n) (fun g => shift g x ∈ ({pulse} : Set _)) ≤ 1 := by
    unfold tally
    apply Finset.card_le_one.mpr
    intro g hg h hh
    exact eq_of_shift_eq_pulse (mem_singleton_iff.mp (Finset.mem_filter.mp hg).2)
      (mem_singleton_iff.mp (Finset.mem_filter.mp hh).2)
  have hub : ∀ a ∈ range (fun x => tally (window n) (fun g => shift g x ∈ ({pulse} : Set _))),
      a ≤ 1 := by
    rintro _ ⟨x, rfl⟩
    exact hbound x
  have hp : 1 ≤ tally (window n) (fun g => shift g pulse ∈ ({pulse} : Set _)) := by
    unfold tally
    exact Finset.card_pos.mpr
      ⟨0, Finset.mem_filter.mpr ⟨zero_mem_window n, mem_singleton_iff.mpr (shift_zero pulse)⟩⟩
  exact le_antisymm (csSup_le (range_nonempty _) hub)
    (hp.trans (le_csSup ⟨1, hub⟩ (mem_range_self pulse)))

private theorem pulse_capacity : capacity shift window {pulse} = 0 := by
  apply Tendsto.limsup_eq
  simpa only [sup_tally, card_window, Nat.cast_add, Nat.cast_one] using
    (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))

private theorem pulse_not_thin : ¬ Thin shift {pulse} := by
  intro hthin
  let U : Set (ℤ → Bool) :=
    (fun x : ℤ → Bool => x 0) ⁻¹' {true} ∩ (fun x : ℤ → Bool => x 1) ⁻¹' {true}
  have hopen : IsOpen U :=
    ((isOpen_discrete _).preimage (continuous_apply 0)).inter
      ((isOpen_discrete _).preimage (continuous_apply 1))
  have hne : U.Nonempty := ⟨fun _ => true, by simp [U]⟩
  obtain ⟨m, V, g, _, hcover, hsub, _⟩ := hthin U hopen hne
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hcover (mem_singleton pulse))
  have hmem : shift (g i) pulse ∈ U := hsub i ⟨pulse, hi, rfl⟩
  obtain ⟨h0, h1⟩ := hmem
  simp [shift, pulse] at h0 h1
  omega

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_139433.main) := by
  intro h
  apply pulse_not_thin
  refine h ℤ (ℤ → Bool) shift shift_zero ?_ ?_ window window_folner {pulse}
    isClosed_singleton pulse_capacity
  · intro g h x
    funext i
    simp [shift, add_assoc]
  · intro g
    exact continuous_pi fun i => continuous_apply (i + g)

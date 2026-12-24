import OMAStatements.S_mo_76030

lemma mo76030_units (p : ℕ) [Fact p.Prime] (g : ZMod p → ℚ) :
    ∑ u : (ZMod p)ˣ, g (u : ZMod p) = ∑ a ∈ Finset.Icc 1 (p - 1), g ((a : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  refine Finset.sum_bij (fun u _ => (u : ZMod p).val) ?_ ?_ ?_ ?_
  · intro u _
    have h1 : (u : ZMod p).val ≠ 0 := by
      rw [Ne, ZMod.val_eq_zero]
      exact u.ne_zero
    have h2 : (u : ZMod p).val < p := ZMod.val_lt _
    rw [Finset.mem_Icc]
    omega
  · intro u _ v _ h
    exact Units.ext (ZMod.val_injective p h)
  · intro a ha
    rw [Finset.mem_Icc] at ha
    have hne : ((a : ℕ) : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    refine ⟨Units.mk0 _ hne, Finset.mem_univ _, ?_⟩
    simp only [Units.val_mk0]
    exact ZMod.val_natCast_of_lt (by omega)
  · intro u _
    rw [ZMod.natCast_zmod_val]

lemma mo76030_fiber (p : ℕ) [Fact p.Prime] (f : ℕ → ℚ) :
    ∑ u : (ZMod p)ˣ, f (orderOf u) = ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * f d := by
  have hp : p.Prime := Fact.out
  have hcard : Fintype.card (ZMod p)ˣ = p - 1 := ZMod.card_units p
  have hmaps : ∀ u ∈ (Finset.univ : Finset (ZMod p)ˣ), orderOf u ∈ (p - 1).divisors := by
    intro u _
    rw [Nat.mem_divisors]
    refine ⟨ZMod.orderOf_units_dvd_card_sub_one u, ?_⟩
    have := hp.two_le
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl (fun d hd => ?_)
  have hd' : d ∣ Fintype.card (ZMod p)ˣ := by
    rw [hcard]
    exact Nat.dvd_of_mem_divisors hd
  rw [← IsCyclic.card_orderOf_eq_totient hd']
  have hc : ∀ u ∈ Finset.univ.filter (fun u : (ZMod p)ˣ => orderOf u = d),
      f (orderOf u) = f d := by
    intro u hu
    rw [(Finset.mem_filter.mp hu).2]
  rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]

theorem OMA.solution : type_of% @OMA.S_mo_76030.main := by
  intro p hp
  have : Fact p.Prime := ⟨hp⟩
  have h1 := mo76030_units p (fun x => ((p : ℚ) - 1) / (orderOf x : ℚ))
  have h2 := mo76030_fiber p (fun n => ((p : ℚ) - 1) / (n : ℚ))
  simp only [orderOf_units] at h1
  beta_reduce at h2
  have key : ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) * (((p : ℚ) - 1) / (d : ℚ))
      = ((p : ℚ) - 1) * ∑ d ∈ (p - 1).divisors, (Nat.totient d : ℚ) / (d : ℚ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun d _ => ?_)
    ring
  rw [← h1, h2, key]
  ring

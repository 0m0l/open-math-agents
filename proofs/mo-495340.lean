import OMAStatements.S_mo_495340

private lemma exists_normal_quotient_card_pow (p : ℕ) [hp : Fact p.Prime] :
    ∀ (d : ℕ) (G : Type) [Group G] [Finite G] (k : ℕ),
      Nat.card G = p ^ (k + d) →
      ∃ (N : Subgroup G) (_ : N.Normal), Nat.card (G ⧸ N) = p ^ k := by
  intro d
  induction d with
  | zero =>
    intro G _ _ k hcard
    refine ⟨⊥, inferInstance, ?_⟩
    rw [Nat.card_congr (QuotientGroup.quotientBot.toEquiv), hcard, add_zero]
  | succ d ih =>
    intro G _ _ k hcard
    have hP : IsPGroup p G := IsPGroup.of_card hcard
    have hcard_gt1 : 1 < Nat.card G := by
      rw [hcard]
      exact one_lt_pow₀ hp.out.one_lt (Nat.succ_ne_zero _)
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.mp hcard_gt1
    have hZ_nontriv : Nontrivial (Subgroup.center G) := hP.center_nontrivial
    have hp_dvd_Z := (hP.to_subgroup (Subgroup.center G)).card_eq_or_dvd.resolve_left
      Finite.one_lt_card.ne'
    obtain ⟨z, hz_ord⟩ := exists_prime_orderOf_dvd_card' p hp_dvd_Z
    let H : Subgroup G := Subgroup.zpowers z.1
    have hH_norm : H.Normal := by
      constructor
      intro h hh g
      obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hh
      have hcomm : g * z.1 ^ m = z.1 ^ m * g :=
        (Commute.zpow_right (Subgroup.mem_center_iff.mp z.2 g) m).eq
      rw [hcomm, mul_inv_cancel_right]
      exact Subgroup.zpow_mem_zpowers z.1 m
    have hH_card : Nat.card H = p := by
      rw [Nat.card_zpowers, Subgroup.orderOf_coe, hz_ord]
    have hQ_card : Nat.card (G ⧸ H) = p ^ (k + d) := by
      have hlag : Nat.card (G ⧸ H) * Nat.card H = Nat.card G := by
        rw [← Subgroup.index_eq_card, mul_comm]
        exact Subgroup.card_mul_index H
      rw [hH_card, hcard, ← Nat.add_assoc, pow_succ] at hlag
      exact Nat.eq_of_mul_eq_mul_right hp.out.pos hlag
    obtain ⟨M, hM, hM_card⟩ := ih (G ⧸ H) k hQ_card
    let π : G →* (G ⧸ H) ⧸ M := (QuotientGroup.mk' M).comp (QuotientGroup.mk' H)
    have hπ_surj : Function.Surjective π :=
      (QuotientGroup.mk'_surjective M).comp (QuotientGroup.mk'_surjective H)
    refine ⟨π.ker, inferInstance, ?_⟩
    rw [Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective π hπ_surj).toEquiv, hM_card]

theorem OMA.solution : type_of% @OMA.S_mo_495340.main := by
  intro p n hp P _ _ hcard hexp ⟨a, b, hgen⟩ k hk2 hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨N, hN, hcardQ⟩ := exists_normal_quotient_card_pow p d P k hcard
  refine ⟨N, hN, hcardQ, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N y
    rw [← map_pow, hexp x, map_one]
  · refine ⟨QuotientGroup.mk' N a, QuotientGroup.mk' N b, ?_⟩
    rw [← Set.image_pair, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  · intro hcyc
    obtain ⟨g, hg⟩ := hcyc.exists_generator
    have hcard_g := orderOf_eq_card_of_forall_mem_zpowers (g := g)
      (fun y => Subgroup.mem_zpowers_iff.mpr (hg y))
    have hgp : g ^ p = 1 := by
      obtain ⟨x, rfl⟩ := QuotientGroup.mk'_surjective N g
      rw [← map_pow, hexp x, map_one]
    have hle : orderOf g ≤ p := Nat.le_of_dvd hp.out.pos (orderOf_dvd_of_pow_eq_one hgp)
    have hpow : p < p ^ k := by
      calc p = p ^ 1 := (pow_one p).symm
        _ < p ^ k := Nat.pow_lt_pow_right hp.out.one_lt (by omega)
    omega

import OMAStatements.S_mo_495340

open Subgroup QuotientGroup in
private lemma L (p : ℕ) [hp : Fact p.Prime] (d : ℕ) : ∀ (G : Type) [Group G] [Finite G] (k : ℕ),
    Nat.card G = p ^ (k + d) → ∃ (N : Subgroup G) (_ : N.Normal), Nat.card (G ⧸ N) = p ^ k := by
  induction d with
  | zero => exact fun G _ _ k h => ⟨⊥, inferInstance, by rw [Nat.card_congr quotientBot.toEquiv, h]; rfl⟩
  | succ d ih =>
    intro G _ _ k h
    have hP := IsPGroup.of_card h
    have : Nontrivial G := Finite.one_lt_card_iff_nontrivial.1 (by rw [h]; exact one_lt_pow₀ hp.out.one_lt (by omega))
    have := hP.center_nontrivial
    obtain ⟨z, hz⟩ := exists_prime_orderOf_dvd_card' p
      ((hP.to_subgroup (center G)).card_eq_or_dvd.resolve_left Finite.one_lt_card.ne')
    have : (zpowers z.1).Normal := ⟨fun h hh g => by
      obtain ⟨m, rfl⟩ := mem_zpowers_iff.1 hh
      rw [(Commute.zpow_right (mem_center_iff.1 z.2 g) m).eq, mul_inv_cancel_right]
      exact zpow_mem_zpowers _ _⟩
    obtain ⟨M, _, hM⟩ := ih (G ⧸ zpowers z.1) k (Nat.eq_of_mul_eq_mul_right hp.out.pos (by
      rw [← pow_succ, add_assoc, ← h, card_eq_card_quotient_mul_card_subgroup (zpowers z.1), Nat.card_zpowers,
        orderOf_coe, hz]))
    exact ⟨_, inferInstance, (Nat.card_congr (quotientKerEquivOfSurjective ((mk' M).comp (mk' _))
      ((mk'_surjective M).comp (mk'_surjective _))).toEquiv).trans hM⟩

theorem OMA.solution : type_of% @OMA.S_mo_495340.main := by
  intro p n hp P _ _ hcard hexp ⟨a, b, hgen⟩ k hk2 hkn
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hkn
  obtain ⟨N, hN, hQ⟩ := L p d P k hcard
  have e : ∀ y : P ⧸ N, y ^ p = 1 := fun y => QuotientGroup.induction_on y fun x => by
    rw [← QuotientGroup.mk_pow, hexp, QuotientGroup.mk_one]
  refine ⟨N, hN, hQ, e, ⟨QuotientGroup.mk' N a, QuotientGroup.mk' N b, ?_⟩, fun hc => ?_⟩
  · rw [← Set.image_pair, ← MonoidHom.map_closure, hgen,
      Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective N)]
  · have := Nat.le_of_dvd hp.out.pos (hQ ▸ hc.exponent_eq_card ▸ Monoid.exponent_dvd_of_forall_pow_eq_one e)
    exact (lt_self_pow₀ hp.out.one_lt (by omega : 1 < k)).not_ge this

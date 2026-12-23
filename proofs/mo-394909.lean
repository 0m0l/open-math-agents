import OMAStatements.S_mo_394909
-- Frobenius t ↦ t^p is an additive bijection L(Z/p) → V that is semilinear over the Frobenius of k,
-- so rank_eq_of_equiv_equiv gives the equality of ranks directly.
theorem OMA.solution : type_of% @OMA.S_mo_394909.main := by
  intro k K P _ _ _ _ p hp _ _ ord L hL Z V hV
  have H (t : K) : t ^ p ∈ V ↔ t ∈ L (fun x => (Z x : ℤ) / p) := by
    rw [hV]
    rcases eq_or_ne t 0 with rfl | ht
    · simp [hp.out.ne_zero]
    lift t to Kˣ using ht.isUnit
    rw [← Units.val_pow_eq_pow_val, hL, hL, and_iff_left ⟨t, rfl⟩]
    simp [Int.le_ediv_iff_mul_le, hp.out.pos, mul_comm]
  refine congrArg Cardinal.toNat (rank_eq_of_equiv_equiv (frobenius k p) (AddEquiv.ofBijective (AddMonoidHom.mk' (fun t : L _ => (⟨t.1 ^ p, (H _).2 t.2⟩ : V)) fun a b => Subtype.ext (add_pow_char ..)) ⟨fun a b h => Subtype.ext ((frobenius K p).injective (congrArg Subtype.val h)), fun b => ?_⟩) (bijective_frobenius k p) fun a t => Subtype.ext (smul_pow ..)).symm
  obtain ⟨t, ht⟩ := ((hV _).1 b.2).2
  exact ⟨⟨t, (H t).1 (ht ▸ b.2)⟩, Subtype.ext ht⟩

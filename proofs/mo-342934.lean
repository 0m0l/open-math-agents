import OMAStatements.S_mo_342934

open OMA.S_mo_342934

private theorem coprime_torsion {G : Type} [AddCommGroup G] {n d : ℕ}
    (h : Nat.Coprime n d) (x : G) (hn : n • x = 0) (hd : d • x = 0) : x = 0 := by
  have hb := Nat.gcd_eq_gcd_ab n d
  change Nat.gcd n d = 1 at h
  rw [h] at hb
  have hz := congrArg (fun k : ℤ => k • x) hb
  simpa [add_zsmul, mul_comm (n : ℤ), mul_comm (d : ℤ), mul_zsmul, hn, hd] using hz

theorem OMA.solution : type_of% @OMA.S_mo_342934.main := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro A _
    exact ⟨le_rfl, AddMonoidHom.id A, AddMonoidHom.id A,
      fun a => (one_nsmul a).symm, fun a => (one_nsmul a).symm⟩
  · intro A B _ _ d h
    obtain ⟨hd, f, g, hf, hg⟩ := h
    exact ⟨hd, g, f, hg, hf⟩
  · intro A B C _ _ _ d e hd he
    obtain ⟨hd, f, g, hf, hg⟩ := hd
    obtain ⟨he, p, q, hp, hq⟩ := he
    refine ⟨Nat.mul_pos hd he, p.comp f, g.comp q, ?_, ?_⟩
    · intro a
      change g (q (p (f a))) = (d * e) • a
      rw [hp, map_nsmul, hf, mul_nsmul]
    · intro c
      change p (f (g (q c))) = (d * e) • c
      rw [hg, map_nsmul, hq, Nat.mul_comm d e, mul_nsmul]
  · intro A B _ _ d f g h x hx
    rw [← h, hx, map_zero]
  · intro A B _ _ d n h hd
    obtain ⟨_, f, g, hf, hg⟩ := hd
    constructor
    · intro ha b hb
      have hgb : g b = 0 := ha (g b) (by rw [← map_nsmul, hb, map_zero])
      apply coprime_torsion h b hb
      rw [← hg, hgb, map_zero]
    · intro hb a ha
      have hfa : f a = 0 := hb (f a) (by rw [← map_nsmul, ha, map_zero])
      apply coprime_torsion h a ha
      rw [← hf, hfa, map_zero]
  · intro g d hg hd
    dsimp
    have he : d * (g - 1) + 1 = (d - 1) * (g - 1) + g := by
      conv_lhs => rw [show d = (d - 1) + 1 by omega, Nat.add_mul, one_mul]
      omega
    rw [he]
    refine ⟨by omega, by omega, ?_⟩
    intro hd'
    have : 0 < (d - 1) * (g - 1) := Nat.mul_pos (by omega) (by omega)
    omega

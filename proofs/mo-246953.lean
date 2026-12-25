import OMAStatements.S_mo_246953

open OMA.S_mo_246953

theorem OMA.solution : type_of% @OMA.S_mo_246953.main := by
  have finiteGal (p n : ℕ) [Fact p.Prime] (hn : 1 ≤ n) :
      Nonempty ((GaloisField p n ≃ₐ[ZMod p] GaloisField p n) ≃*
        Multiplicative (ZMod n)) := by
    have hcard : Nat.card (GaloisField p n ≃ₐ[ZMod p] GaloisField p n) = n :=
      (IsGalois.card_aut_eq_finrank (ZMod p) (GaloisField p n)).trans
        (GaloisField.finrank p (by omega))
    have e := zmodCyclicMulEquiv
      (inferInstance : IsCyclic (GaloisField p n ≃ₐ[ZMod p] GaloisField p n))
    rw [hcard] at e
    exact ⟨e.symm⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p q n hp hq hn
    obtain ⟨ep⟩ := finiteGal p n hn
    obtain ⟨eq⟩ := finiteGal q n hn
    exact ⟨⟨ep⟩, ⟨ep.trans eq.symm⟩⟩
  · intro p q n hp hq hn hpq
    constructor
    intro e
    have he := Nat.card_congr e.toEquiv
    rw [GaloisField.card p n (by omega), GaloisField.card q n (by omega)] at he
    exact hpq ((Nat.pow_left_injective (by omega : n ≠ 0)) he)
  · have cases (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = AlgEquiv.refl ∨ σ = Complex.conjAe := by
      rcases Complex.real_algHom_eq_id_or_conj σ.toAlgHom with h | h
      · exact Or.inl (AlgEquiv.coe_toAlgHom_injective h)
      · exact Or.inr (AlgEquiv.coe_toAlgHom_injective h)
    have distinct : (AlgEquiv.refl : ℂ ≃ₐ[ℝ] ℂ) ≠ Complex.conjAe := by
      intro h
      have he := congrArg (fun e : ℂ ≃ₐ[ℝ] ℂ => (e Complex.I).im) h
      norm_num [Complex.conjAe] at he
    refine ⟨cases, distinct, ?_⟩
    let f : Bool → (ℂ ≃ₐ[ℝ] ℂ) := fun b =>
      if b then Complex.conjAe else AlgEquiv.refl
    have hf : Function.Bijective f := by
      constructor
      · intro a b h
        cases a <;> cases b <;> simp_all [f, distinct, Ne.symm distinct]
      · intro σ
        rcases cases σ with rfl | rfl
        · exact ⟨false, rfl⟩
        · exact ⟨true, rfl⟩
    simpa using (Nat.card_congr (Equiv.ofBijective f hf)).symm
  · intro n d hn hd
    letI : NeZero n := ⟨by omega⟩
    let K := (nsmulAddMonoidHom (α := ZMod n) d).ker
    have hK : Nat.card K = d := by
      dsimp only [K]
      rw [IsAddCyclic.card_nsmulAddMonoidHom_ker, Nat.card_zmod, Nat.gcd_eq_right hd]
    refine ⟨K, hK, ?_⟩
    intro H hH
    apply AddSubgroup.eq_of_le_of_card_ge
    · intro x hx
      change d • x = 0
      have hz := card_nsmul_eq_zero' (x := (⟨x, hx⟩ : H))
      rw [hH] at hz
      exact congrArg Subtype.val hz
    · rw [hK, hH]

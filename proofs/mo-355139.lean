import OMAStatements.S_mo_355139

-- Credit: @mjkang-estrella

namespace OMAa1_mo355139

open MulAction

variable {G : Type} [Group G]

lemma smul_mem_fixed_iff {X : Type} [MulAction G X] (g : G) (x : X) :
    g • x ∈ fixedPoints G X ↔ x ∈ fixedPoints G X := by
  constructor
  · intro h
    have h1 : g • x = x := by
      have := (mem_fixedPoints.1 h) g⁻¹
      rw [inv_smul_smul] at this
      exact this.symm
    rw [← h1]; exact h
  · intro h
    rw [(mem_fixedPoints.1 h) g]; exact h

lemma eq_of_smul_eq (hpr : (Nat.card G).Prime) {X : Type} [MulAction G X] {x : X}
    (hx : x ∉ fixedPoints G X) {g h : G} (e : g • x = h • x) : g = h := by
  have : Fact (Nat.card G).Prime := ⟨hpr⟩
  have hs : stabilizer G x = ⊥ := by
    rcases (stabilizer G x).eq_bot_or_eq_top_of_prime_card with h0 | h0
    · exact h0
    · exfalso; apply hx
      rw [mem_fixedPoints]; intro g
      have : g ∈ stabilizer G x := h0 ▸ Subgroup.mem_top g
      exact this
  have hm : h⁻¹ * g ∈ stabilizer G x := by
    rw [mem_stabilizer_iff, mul_smul, e, inv_smul_smul]
  rw [hs, Subgroup.mem_bot] at hm
  have := congrArg (h * ·) hm
  simpa [mul_assoc] using this

/-- non-fixed orbits -/
abbrev Q (G X : Type) [Group G] [MulAction G X] :=
  {o : Quotient (orbitRel G X) // o.out ∉ fixedPoints G X}

/-- the decomposition map -/
noncomputable def Φ (X : Type) [MulAction G X] :
    (fixedPoints G X) ⊕ (Q G X × G) → X
  | Sum.inl f => f.1
  | Sum.inr (q, g) => g • q.1.out

/-- model action -/
def act (F Q' : Type) (g : G) : F ⊕ (Q' × G) → F ⊕ (Q' × G)
  | Sum.inl f => Sum.inl f
  | Sum.inr (q, h) => Sum.inr (q, g * h)

lemma Φ_act (X : Type) [MulAction G X] (g : G) (m : (fixedPoints G X) ⊕ (Q G X × G)) :
    Φ X (act _ _ g m) = g • Φ X m := by
  rcases m with f | ⟨q, h⟩
  · exact ((mem_fixedPoints.1 f.2) g).symm
  · simp [Φ, act, mul_smul]

lemma Φ_bij (hpr : (Nat.card G).Prime) (X : Type) [MulAction G X] :
    Function.Bijective (Φ (G := G) X) := by
  constructor
  · rintro (f | ⟨q, g⟩) (f' | ⟨q', g'⟩) e
    · simp only [Φ] at e; rw [Subtype.ext e]
    · exfalso; simp only [Φ] at e
      apply q'.2; rw [← smul_mem_fixed_iff g', ← e]; exact f.2
    · exfalso; simp only [Φ] at e
      apply q.2; rw [← smul_mem_fixed_iff g, e]; exact f'.2
    · simp only [Φ] at e
      have hqq : q = q' := by
        apply Subtype.ext
        rw [← Quotient.out_eq q.1, ← Quotient.out_eq q'.1]
        apply Quotient.sound
        show (orbitRel G X) q.1.out q'.1.out
        rw [orbitRel_apply]
        refine ⟨g⁻¹ * g', ?_⟩
        show (g⁻¹ * g') • q'.1.out = q.1.out
        rw [mul_smul, ← e, inv_smul_smul]
      subst hqq
      rw [eq_of_smul_eq hpr q.2 e]
  · intro x
    by_cases hx : x ∈ fixedPoints G X
    · exact ⟨Sum.inl ⟨x, hx⟩, rfl⟩
    · have hm := Quotient.mk_out (s := orbitRel G X) x
      rw [orbitRel_apply] at hm
      obtain ⟨h, hh⟩ := hm
      have hnf : (Quotient.mk (orbitRel G X) x).out ∉ fixedPoints G X := by
        rw [← hh, smul_mem_fixed_iff]; exact hx
      refine ⟨Sum.inr (⟨Quotient.mk (orbitRel G X) x, hnf⟩, h⁻¹), ?_⟩
      show h⁻¹ • (Quotient.mk (orbitRel G X) x).out = x
      rw [← hh, inv_smul_smul]

lemma card_decomp (hpr : (Nat.card G).Prime) (X : Type) [MulAction G X] [Finite X] :
    Nat.card X = Nat.card (fixedPoints G X) + Nat.card (Q G X) * Nat.card G := by
  have : Finite G := Nat.finite_of_card_ne_zero hpr.ne_zero
  rw [← Nat.card_congr (Equiv.ofBijective _ (Φ_bij hpr X)), Nat.card_sum, Nat.card_prod]

lemma equiv_iff (hpr : (Nat.card G).Prime) (X Y : Type) [MulAction G X] [MulAction G Y]
    [Finite X] [Finite Y] :
    (∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x) ↔
      (Nat.card X = Nat.card Y ∧
        Nat.card (fixedPoints G X) = Nat.card (fixedPoints G Y)) := by
  constructor
  · rintro ⟨e, he⟩
    refine ⟨Nat.card_congr e, Nat.card_congr (e.subtypeEquiv ?_)⟩
    intro x
    simp only [mem_fixedPoints]
    refine forall_congr' fun g => ?_
    rw [← he, e.apply_eq_iff_eq]
  · rintro ⟨h1, h2⟩
    have hX := card_decomp hpr X
    have hY := card_decomp hpr Y
    have hQ : Nat.card (Q G X) = Nat.card (Q G Y) := by
      have : Nat.card (Q G X) * Nat.card G = Nat.card (Q G Y) * Nat.card G := by omega
      exact Nat.eq_of_mul_eq_mul_right hpr.pos this
    have : Finite (Q G X) := inferInstance
    obtain ⟨eF⟩ := Finite.card_eq.1 h2
    obtain ⟨eQ⟩ := Finite.card_eq.1 hQ
    let M : (fixedPoints G X) ⊕ (Q G X × G) ≃ (fixedPoints G Y) ⊕ (Q G Y × G) :=
      Equiv.sumCongr eF (Equiv.prodCongr eQ (Equiv.refl G))
    let ΦX := Equiv.ofBijective _ (Φ_bij (G := G) hpr X)
    let ΦY := Equiv.ofBijective _ (Φ_bij (G := G) hpr Y)
    refine ⟨(ΦX.symm.trans M).trans ΦY, ?_⟩
    intro g x
    obtain ⟨m, rfl⟩ := ΦX.surjective x
    have hM : ∀ m, M (act _ _ g m) = act _ _ g (M m) := by
      rintro (f | ⟨q, h⟩) <;> rfl
    have e1 : g • ΦX m = ΦX (act _ _ g m) := (Φ_act X g m).symm
    simp only [Equiv.trans_apply]
    rw [e1, Equiv.symm_apply_apply, Equiv.symm_apply_apply, hM]
    exact Φ_act Y g (M m)

/-- the model action as an instance -/
def modelAction (F K : Type) : MulAction G (F ⊕ (K × G)) where
  smul := act F K
  one_smul := by
    rintro (f | ⟨q, h⟩)
    · rfl
    · show Sum.inr (q, 1 * h) = _
      rw [one_mul]
  mul_smul := by
    rintro a b (f | ⟨q, h⟩)
    · rfl
    · show Sum.inr (q, a * b * h) = Sum.inr (q, a * (b * h))
      rw [mul_assoc]

theorem main' : ∀ (G : Type) [Group G] (p : ℕ), p.Prime → Nat.card G = p →
    (∀ (X Y : Type) [MulAction G X] [MulAction G Y] [Finite X] [Finite Y],
      (∃ e : X ≃ Y, ∀ (g : G) (x : X), e (g • x) = g • e x) ↔
        (Nat.card X = Nat.card Y ∧
          Nat.card (MulAction.fixedPoints G X) = Nat.card (MulAction.fixedPoints G Y))) ∧
    (∀ a b : ℕ,
      (∃ (X : Type) (_ : MulAction G X) (_ : Finite X),
          Nat.card X = a ∧ Nat.card (MulAction.fixedPoints G X) = b) ↔
        (b ≤ a ∧ b ≡ a [MOD p])) := by
  intro G _ p hp hG
  have hpr : (Nat.card G).Prime := hG ▸ hp
  have : Finite G := Nat.finite_of_card_ne_zero hpr.ne_zero
  refine ⟨fun X Y _ _ _ _ => equiv_iff hpr X Y, fun a b => ⟨?_, ?_⟩⟩
  · rintro ⟨X, _, _, rfl, rfl⟩
    refine ⟨Finite.card_subtype_le _, ?_⟩
    have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card (n := 1) (by rw [hG, pow_one])
    exact (hpg.card_modEq_card_fixedPoints X).symm
  · rintro ⟨hba, hmod⟩
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hba).1 hmod
    let _ := modelAction (G := G) (Fin b) (Fin k)
    refine ⟨Fin b ⊕ (Fin k × G), inferInstance, inferInstance, ?_, ?_⟩
    · rw [Nat.card_sum, Nat.card_prod, Nat.card_fin, Nat.card_fin, hG]
      rw [Nat.mul_comm] at hk; omega
    · have hset : fixedPoints G (Fin b ⊕ (Fin k × G)) = Set.range Sum.inl := by
        ext m
        rcases m with f | ⟨q, h⟩
        · simp only [mem_fixedPoints, Set.mem_range, Sum.inl.injEq, exists_eq, iff_true]
          intro g; rfl
        · simp only [mem_fixedPoints, Set.mem_range, reduceCtorEq, exists_false, iff_false,
            not_forall]
          have : Nontrivial G := by
            rw [← Finite.one_lt_card_iff_nontrivial, hG]; exact hp.one_lt
          obtain ⟨g, hg⟩ := exists_ne (1 : G)
          refine ⟨g, ?_⟩
          change Sum.inr (q, g * h) ≠ Sum.inr (q, h)
          intro e
          apply hg
          have := congrArg (fun z => match z with | Sum.inr w => w.2 | Sum.inl _ => h) e
          simpa using this
      rw [hset, Nat.card_range_of_injective Sum.inl_injective, Nat.card_fin]

end OMAa1_mo355139

theorem OMA.solution : type_of% @OMA.S_mo_355139.main := OMAa1_mo355139.main'

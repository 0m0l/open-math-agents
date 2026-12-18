import OMAStatements.S_mo_460921

/- Credit: @bigdegenenergy. -/

namespace OMA.R_mo_460921_R2

open OMA.S_mo_460921 (IsDominating)

/-- In a union of copies of `K_{k,k}`, one representative per side suffices.
The first coordinate indexes the copy, and the Boolean coordinate indexes the side. -/
def H1 : Prop :=
  ∀ (k n m : ℕ), 2 ≤ k → ∀ (G : SimpleGraph (Fin n))
    (e : Fin n ≃ Fin m × (Bool × Fin k)),
    (∀ u v, G.Adj u v ↔ (e u).1 = (e v).1 ∧ (e u).2.1 ≠ (e v).2.1) →
    ∃ S : Finset (Fin n), IsDominating G S ∧ S.card * k = n

/-- The remaining case: graphs not expressible as a union of copies of `K_{k,k}`. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ C : ℝ,
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      G.minDegree = k →
      (¬ ∃ (m : ℕ) (e : Fin n ≃ Fin m × (Bool × Fin k)),
        ∀ u v, G.Adj u v ↔ (e u).1 = (e v).1 ∧ (e u).2.1 ≠ (e v).2.1) →
      ∃ S : Finset (Fin n), IsDominating G S ∧
        (S.card : ℝ) ≤ (Real.log k - (10 : ℝ) ^ 10) * n / (k + 1) + C

theorem complete_bipartite_case : H1 := by
  classical
  intro k n m hk G e hadj
  let z : Fin k := ⟨0, by omega⟩
  let f : (Fin m × Bool) ↪ Fin n :=
    ⟨fun p => e.symm (p.1, p.2, z), by
      intro a b hab
      have h : (a.1, a.2, z) = (b.1, b.2, z) := e.symm.injective hab
      exact congrArg (fun p : Fin m × (Bool × Fin k) => (p.1, p.2.1)) h⟩
  let S : Finset (Fin n) := Finset.univ.map f
  refine ⟨S, ?_, ?_⟩
  · intro v
    by_cases hv : (e v).2.2 = z
    · left
      apply Finset.mem_map.mpr
      refine ⟨((e v).1, (e v).2.1), Finset.mem_univ _, ?_⟩
      change e.symm ((e v).1, (e v).2.1, z) = v
      rw [← hv]
      exact e.symm_apply_apply v
    · right
      let p : Fin m × Bool := ((e v).1, !(e v).2.1)
      refine ⟨f p, Finset.mem_map.mpr ⟨p, Finset.mem_univ _, rfl⟩, ?_⟩
      apply (hadj _ _).mpr
      have hf : e (f p) = (p.1, p.2, z) := e.apply_symm_apply _
      rw [hf]
      refine ⟨rfl, ?_⟩
      change (!(e v).2.1) ≠ (e v).2.1
      cases (e v).2.1 <;> decide
  · have hc := Fintype.card_congr e
    simpa [S, Fintype.card_prod, Nat.mul_assoc] using hc.symm

theorem main : H1 → H2 → type_of% @OMA.S_mo_460921.main := by
  classical
  intro h₁ h₂
  obtain ⟨K₂, h₂⟩ := h₂
  obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp ((10 : ℝ) ^ 10 + 2))
  refine ⟨max K₂ (max 2 L), ?_⟩
  intro k hk
  have hk₂ : K₂ ≤ k := (le_max_left _ _).trans hk
  have hkTwo : 2 ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
  have hkL : L ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
  obtain ⟨C, hC⟩ := h₂ k hk₂
  refine ⟨max C 0, ?_⟩
  intro n G inst hdeg
  by_cases h : ∃ (m : ℕ) (e : Fin n ≃ Fin m × (Bool × Fin k)),
      ∀ u v, G.Adj u v ↔ (e u).1 = (e v).1 ∧ (e u).2.1 ≠ (e v).2.1
  · obtain ⟨m, e, he⟩ := h
    obtain ⟨S, hS, hcard⟩ := h₁ k n m hkTwo G e he
    refine ⟨S, hS, ?_⟩
    have hexp : Real.exp ((10 : ℝ) ^ 10 + 2) ≤ (k : ℝ) :=
      hL.le.trans (by exact_mod_cast hkL)
    have hlog : 2 ≤ Real.log (k : ℝ) - (10 : ℝ) ^ 10 := by
      have hlog' := Real.log_le_log (Real.exp_pos _) hexp
      rw [Real.log_exp] at hlog'
      linarith
    have hkReal : (2 : ℝ) ≤ k := by exact_mod_cast hkTwo
    have hcardReal : (S.card : ℝ) * (k : ℝ) = n := by exact_mod_cast hcard
    have hb : (S.card : ℝ) ≤ (Real.log k - (10 : ℝ) ^ 10) * n / (k + 1) := by
      apply (le_div_iff₀ (by positivity : (0 : ℝ) < (k : ℝ) + 1)).mpr
      calc
        (S.card : ℝ) * ((k : ℝ) + 1) ≤ (S.card : ℝ) * (2 * (k : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = 2 * (n : ℝ) := by rw [← hcardReal]; ring
        _ ≤ (Real.log k - (10 : ℝ) ^ 10) * n :=
          mul_le_mul_of_nonneg_right hlog (by positivity)
    exact hb.trans (le_add_of_nonneg_right (le_max_right C 0))
  · obtain ⟨S, hS, hb⟩ := hC n G hdeg h
    exact ⟨S, hS, hb.trans (add_le_add_right (le_max_left C 0) _)⟩

end OMA.R_mo_460921_R2

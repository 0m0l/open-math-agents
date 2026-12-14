import OMAStatements.S_mo_242883
open Finset
open OMA.S_mo_242883
private def A : (Option (Fin 2) ⊕ Unit) → (Option (Fin 2) ⊕ Unit) → Prop :=
  fun a b => (a = Sum.inl none ∧ b = Sum.inl (some 0)) ∨
    (a = Sum.inl (some 0) ∧ b = Sum.inr ())
private theorem conn (U : Finset (Fin 2)) : connected A U ↔ (0 : Fin 2) ∈ U := by
  have av : available U (Sum.inl (some 0)) ↔ (0 : Fin 2) ∈ U := by
    simp [available, survive]
  constructor
  · intro h
    cases h with
    | tail _ e =>
      rcases e.1 with h | h
      · cases h.2
      · exact av.mp (h.1 ▸ e.2.1)
  · intro h
    exact Relation.ReflTransGen.tail
      (Relation.ReflTransGen.single (b := Sum.inl (some 0))
        ⟨Or.inl ⟨rfl,rfl⟩, by simp [available, survive], av.mpr h⟩)
      ⟨Or.inr ⟨rfl,rfl⟩, av.mpr h, Or.inl rfl⟩

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_242883.main) := by
  classical
  intro h
  let e : R 2 →+* ℚ := MvPolynomial.eval (fun _ => 1)
  have hc : cutIdeal A ≤ RingHom.ker e := by
    apply Ideal.span_le.mpr
    rintro q ⟨H, S, _, _, rfl⟩
    simp [RingHom.mem_ker, e, cutMonomial]
  have h₀ : expectation A 0 = 0 := by
    unfold expectation
    rw [show ((univ.erase (0 : Fin 2)).powerset).filter (connected A) = ∅ by
      ext U
      simp only [mem_filter, mem_powerset, conn, notMem_empty, iff_false]
      revert U
      decide]
    simp
  have h₁ : expectation A 1 = MvPolynomial.X (0 : Fin 2) := by
    unfold expectation
    rw [show univ.erase (1 : Fin 2) = {0} by decide]
    rw [show ({0} : Finset (Fin 2)).powerset.filter (connected A) = {{0}} by
      ext U
      simp only [mem_filter, mem_powerset, conn, mem_singleton]
      revert U
      decide]
    simp
  simpa [h₀, h₁, RingHom.mem_ker, e] using hc (h 2 A 0 1)

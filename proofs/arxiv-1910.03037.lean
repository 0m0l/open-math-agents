import OMAStatements.S_arxiv_1910_03037
import Mathlib

-- Problem: Non-openness of v-adic Galois representation for A-motives
-- Upstream: formal-conjectures statements/arxiv-1910.03037.lean:0 (declaration OMA.S_arxiv_1910_03037.main)
-- Credit: @AbelCz (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

theorem OMA.solution : type_of% @OMA.S_arxiv_1910_03037.main := by
  intro k _ _ hk squares seriesSquares reduction
  have hsurj : Function.Surjective reduction := by
    intro c
    refine ⟨Units.map (PowerSeries.C (R := k)).toMonoidHom c, ?_⟩
    ext
    simp [reduction]
  have hA : seriesSquares = squares.comap reduction := by
    ext u
    constructor
    · rintro ⟨v, rfl⟩
      exact ⟨reduction v, by simp [map_pow]⟩
    · rintro ⟨s, hs⟩
      have hs' : (s : k) ^ 2 = PowerSeries.constantCoeff (u : PowerSeries k) := by
        have := congrArg (fun w : kˣ => (w : k)) hs
        simpa [reduction, pow_two] using this
      have H := (IsAdicComplete.henselianRing (PowerSeries k)
        (Ideal.span {(PowerSeries.X : PowerSeries k)})).is_henselian
      have h2 : (2 : k) ≠ 0 := Ring.two_ne_zero hk
      obtain ⟨a, ha, -⟩ := H (Polynomial.X ^ 2 - Polynomial.C (u : PowerSeries k))
        (Polynomial.monic_X_pow_sub_C _ (by norm_num)) (PowerSeries.C (s : k)) (by
          simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
          rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff]
          simp [hs']) (by
          have e : (Polynomial.derivative (Polynomial.X ^ 2 - Polynomial.C (u : PowerSeries k))).eval
              (PowerSeries.C (s : k)) = PowerSeries.C (2 * (s : k)) := by
            simp [map_mul]
            rw [← one_add_one_eq_two, map_add, map_one]
          rw [e]
          have hu : IsUnit (2 * (s : k)) := (mul_ne_zero h2 s.ne_zero).isUnit
          exact (hu.map (PowerSeries.C (R := k))).map _)
      simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
        Polynomial.eval_C] at ha
      have hau : IsUnit a := by
        have : IsUnit (a ^ 2) := by rw [sub_eq_zero.1 ha]; exact u.isUnit
        exact (isUnit_pow_iff (by norm_num)).1 this
      refine ⟨hau.unit, ?_⟩
      ext
      simp [pow_two, ← sub_eq_zero.1 ha]
  refine ⟨hA, ?_⟩
  rw [hA, Subgroup.index_comap_of_surjective _ hsurj]
  have : squares.index = 2 := by
    have := IsCyclic.index_powMonoidHom_range (G := kˣ) 2
    rw [show squares = (powMonoidHom 2 : kˣ →* kˣ).range from rfl, this]
    have hc : Nat.card kˣ = Nat.card k - 1 := Nat.card_units k
    have hq : Nat.card k % 2 = 1 := by
      haveI := Fintype.ofFinite k
      rw [Nat.card_eq_fintype_card]
      have := (FiniteField.even_card_iff_char_two (F := k)).not.1 hk
      omega
    have hpos : 0 < Nat.card k := Nat.card_pos
    rw [hc]
    exact Nat.gcd_eq_right (by omega)
  exact this

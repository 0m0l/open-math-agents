import OMAStatements.S_mo_295406
import Mathlib

-- Problem: mo-295406
-- Upstream: https://mathoverflow.net/questions/295406
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



theorem OMA.aux1 (p : ℕ) (a : ℤ) (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ)) :
    a ^ 2 < 4 * (p : ℤ) := by
  refine lt_of_le_of_ne h fun he => ?_
  have h2 : (2 : ℤ) ∣ a := by
    apply Int.prime_two.dvd_of_dvd_pow (n := 2)
    exact ⟨2 * p, by rw [he]; ring⟩
  obtain ⟨b, rfl⟩ := h2
  have hb : (p : ℤ) = b * b := by nlinarith
  exact (Nat.prime_iff_prime_int.mp hp).irreducible.not_isSquare ⟨b, hb⟩

theorem OMA.aux2 {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ))
    (hπ : π * π - (a : R) * π + (p : R) = 0) (m n : ℤ)
    (hmn : (m : R) + (n : R) * π = 0) : m = 0 ∧ n = 0 := by
  have hlt := OMA.aux1 p a hp h
  have e : (n : R) * π = -(m : R) := by
    rw [eq_neg_iff_add_eq_zero, add_comm]; exact hmn
  have c : π * (n : R) = (n : R) * π := (Int.cast_commute n π).eq.symm
  have c2 : (n : R) * (a : R) = (a : R) * (n : R) := (Int.cast_commute n (a : R)).eq
  have e1 : (n : R) * (n : R) * (π * π) = (m : R) * (m : R) := by
    calc (n : R) * (n : R) * (π * π) = (n : R) * ((n : R) * π) * π := by simp only [mul_assoc]
      _ = (n : R) * (π * (n : R)) * π := by rw [c]
      _ = ((n : R) * π) * ((n : R) * π) := by simp only [mul_assoc]
      _ = (m : R) * (m : R) := by rw [e, neg_mul_neg]
  have e2 : (n : R) * (n : R) * ((a : R) * π) = -((n : R) * (a : R) * (m : R)) := by
    calc (n : R) * (n : R) * ((a : R) * π) = (n : R) * ((n : R) * (a : R)) * π := by
          simp only [mul_assoc]
      _ = (n : R) * ((a : R) * (n : R)) * π := by rw [c2]
      _ = (n : R) * (a : R) * ((n : R) * π) := by simp only [mul_assoc]
      _ = _ := by rw [e, mul_neg]
  have key : ((m * m + n * a * m + n * n * p : ℤ) : R) = 0 := by
    push_cast
    have := congrArg (fun t => (n : R) * (n : R) * t) hπ
    simp only [mul_add, mul_sub, mul_zero] at this
    rw [e1, e2, sub_neg_eq_add] at this
    exact this
  have k : m * m + n * a * m + n * n * p = 0 := by exact_mod_cast key
  have hn : n = 0 := by
    by_contra hn
    have : 0 < n ^ 2 := by positivity
    nlinarith [sq_nonneg (2 * m + a * n), mul_pos this (sub_pos.mpr hlt)]
  subst hn
  refine ⟨?_, rfl⟩
  simpa using k

theorem OMA.aux3 {R : Type} [Ring R] [CharZero R] (p : ℕ) (a : ℤ) (π : R)
    (hp : Nat.Prime p) (h : a ^ 2 ≤ 4 * (p : ℤ))
    (hπ : π * π - (a : R) * π + (p : R) = 0) :
    OMA.S_mo_295406.ZLinearIndep4 (OMA.S_mo_295406.nsFrobClasses π) := by
  intro c hc
  rw [Fin.sum_univ_four] at hc
  change c 0 • ((1, 0, 0) : ℤ × ℤ × R) + c 1 • ((0, 1, 0) : ℤ × ℤ × R)
    + c 2 • ((0, 0, 1) : ℤ × ℤ × R) + c 3 • ((0, 0, π) : ℤ × ℤ × R) = 0 at hc
  simp only [Prod.smul_mk, Prod.mk_add_mk, Prod.mk_eq_zero, smul_zero, add_zero, zero_add,
    zsmul_eq_mul, mul_one, mul_zero, Int.cast_id] at hc
  obtain ⟨h0, h1, h2⟩ := hc
  obtain ⟨h2, h3⟩ := OMA.aux2 p a π hp h hπ _ _ h2
  intro i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2
  · exact h3

theorem OMA.aux4 {M : Type} [AddCommGroup M] (w : Fin 4 → M)
    (hw : OMA.S_mo_295406.ZLinearIndep4 w) :
    ¬ ∃ φ : (Fin 3 → ℤ) →+ M, Function.Surjective φ := by
  rintro ⟨φ, hφ⟩
  choose v hv using fun i => hφ (w i)
  have hl : LinearIndependent ℤ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    apply hw g
    have := congrArg φ hg
    simpa only [map_sum, map_zsmul, hv, map_zero] using this
  have := hl.fintype_card_le_finrank
  simp at this

theorem OMA.solution : type_of% @OMA.S_mo_295406.main := by
  refine ⟨OMA.aux1, ?_, OMA.aux4, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro R _ _ p a π hp h hπ
    exact ⟨OMA.aux2 p a π hp h hπ, OMA.aux3 p a π hp h hπ⟩
  · intro R _ _ p a π hp h hπ
    exact OMA.aux4 _ (OMA.aux3 p a π hp h hπ)
  · rintro ⟨z, hz⟩
    have h : (-4096 : ℚ) = 11 * z := by linarith
    have h' : (-4096 : ℤ) = 11 * z := by exact_mod_cast h
    omega
  · decide +kernel
  · intro d m1 m2 r s h
    have he : Even (m1 + m2 + 2 * r) := ⟨d - s, by omega⟩
    refine ⟨he, fun q hq e => ?_⟩
    rw [e] at he
    exact (Nat.not_even_iff_odd.mpr hq) he

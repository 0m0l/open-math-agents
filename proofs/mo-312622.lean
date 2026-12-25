import OMAStatements.S_mo_312622

open OMA.S_mo_312622

theorem OMA.solution : type_of% @OMA.S_mo_312622.main := by
  have sym (h : ℚ) (h₆ : h ≠ -6) (h₁₂ : h ≠ -12) :
      deligneDim h * (deligneDim h + 1) / 2 =
        1 + deligneY2Dim h + deligneY2StarDim h := by
    have d₆ : h + 6 ≠ 0 := by intro e; apply h₆; linarith
    have d₁₂ : h + 12 ≠ 0 := by intro e; apply h₁₂; linarith
    unfold deligneDim deligneY2Dim deligneY2StarDim
    field_simp
    <;> ring
  have integral (h : ℕ) :
      ((h : ℤ) + 6) ∣ (2 * ((h : ℤ) + 1) * (5 * (h : ℤ) - 6)) ↔
        (h + 6) ∣ 360 := by
    have e : 2 * ((h : ℤ) + 1) * (5 * (h : ℤ) - 6) =
        ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) + 360 := by ring
    have d : ((h : ℤ) + 6) ∣ ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) :=
      dvd_mul_right _ _
    rw [e]
    constructor
    · intro hd
      have hr := dvd_sub hd d
      have hs : ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) + 360 -
          ((h : ℤ) + 6) * (10 * (h : ℤ) - 62) = 360 := by ring
      rw [hs] at hr
      exact_mod_cast hr
    · intro hd
      have hcast : ((h : ℤ) + 6) ∣ (360 : ℤ) := by exact_mod_cast hd
      exact dvd_add d hcast
  letI : Fintype (Equiv.Perm (Fin 4)) := fintypePerm
  letI preservesDec : DecidablePred (fun π : Equiv.Perm (Fin 4) =>
      ∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) := fun π =>
    @Nat.decidableForallFin 4 (fun i => ∀ j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j)
      (fun i => @Nat.decidableForallFin 4
        (fun j => cartanD4 (π i) (π j) = cartanD4 i j)
        (fun j => Int.decEq (cartanD4 (π i) (π j)) (cartanD4 i j)))
  have fix : ∀ π : Equiv.Perm (Fin 4),
      (∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) ↔ π 0 = 0 := by
    letI : DecidablePred (fun π : Equiv.Perm (Fin 4) =>
        (∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) ↔ π 0 = 0) :=
      fun π => @instDecidableIff _ _ (preservesDec π) (inferInstance : Decidable (π 0 = 0))
    letI : Decidable (∀ π : Equiv.Perm (Fin 4),
        (∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j) ↔ π 0 = 0) :=
      Fintype.decidableForallFintype
    decide
  have count : Nat.card {π : Equiv.Perm (Fin 4) //
      ∀ i j : Fin 4, cartanD4 (π i) (π j) = cartanD4 i j} = 6 := by
    rw [Nat.card_eq_fintype_card]
    decide +kernel
  refine ⟨sym, ?_, ?_, ?_, integral, ?_, fix, count, ?_, ?_, ?_, ?_⟩
  · norm_num [deligneDim]
  · norm_num [deligneY2Dim, deligneY2StarDim]
  · norm_num [deligneDim]
  · decide
  · decide +kernel
  · decide
  · decide +kernel
  · decide

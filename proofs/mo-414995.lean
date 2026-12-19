import OMAStatements.S_mo_414995

namespace OMA.S_mo_414995

private lemma gaussian_mul (m n p q : ℤ) :
    ((m : ℂ) + (n : ℂ) * Complex.I) * ((p : ℂ) + (q : ℂ) * Complex.I) =
      ((m * p - n * q : ℤ) : ℂ) + ((m * q + n * p : ℤ) : ℂ) * Complex.I := by
  have hII : Complex.I * Complex.I = (-1 : ℂ) := by simp
  calc
    ((m : ℂ) + (n : ℂ) * Complex.I) * ((p : ℂ) + (q : ℂ) * Complex.I)
        = (m : ℂ) * (p : ℂ) +
            ((m : ℂ) * (q : ℂ) + (n : ℂ) * (p : ℂ)) * Complex.I +
            (n : ℂ) * (q : ℂ) * (Complex.I * Complex.I) := by
          ring_nf
    _ = (m : ℂ) * (p : ℂ) -
            (n : ℂ) * (q : ℂ) +
            ((m : ℂ) * (q : ℂ) + (n : ℂ) * (p : ℂ)) * Complex.I := by
          rw [hII]
          ring_nf
    _ = ((m * p - n * q : ℤ) : ℂ) +
            ((m * q + n * p : ℤ) : ℂ) * Complex.I := by
          push_cast
          ring_nf

private lemma L'_mul (m n p q : ℤ) :
    ((m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I) *
        ((p : ℂ) / 2 + (q : ℂ) * Complex.I) =
      (((m * p - 4 * n * q : ℤ) : ℂ) / 2) +
        ((m * q + n * p : ℤ) : ℂ) * Complex.I := by
  have hII : Complex.I * Complex.I = (-1 : ℂ) := by simp
  calc
    ((m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I) *
        ((p : ℂ) / 2 + (q : ℂ) * Complex.I)
        = (m : ℂ) * ((p : ℂ) / 2) +
            ((m : ℂ) * (q : ℂ) + ((2 : ℂ) * (n : ℂ)) * ((p : ℂ) / 2)) * Complex.I +
            ((2 : ℂ) * (n : ℂ)) * (q : ℂ) * (Complex.I * Complex.I) := by
          ring_nf
    _ = (m : ℂ) * ((p : ℂ) / 2) -
            ((2 : ℂ) * (n : ℂ)) * (q : ℂ) +
            ((m : ℂ) * (q : ℂ) + ((2 : ℂ) * (n : ℂ)) * ((p : ℂ) / 2)) * Complex.I := by
          rw [hII]
          ring_nf
    _ = (((m * p - 4 * n * q : ℤ) : ℂ) / 2) +
            ((m * q + n * p : ℤ) : ℂ) * Complex.I := by
          push_cast
          ring_nf

private lemma endL_char (α : ℂ) :
    α ∈ EndSet L ↔ ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I := by
  constructor
  · intro h
    have h1 : (1 : ℂ) ∈ L := by
      change ∃ m n : ℤ, (1 : ℂ) = (m : ℂ) + (n : ℂ) * Complex.I
      exact ⟨1, 0, by norm_num⟩
    have h' : ∀ z, z ∈ L → α * z ∈ L := by
      simpa [EndSet] using h
    have hα : α ∈ L := by
      simpa using h' 1 h1
    change ∃ m n : ℤ, α = (m : ℂ) + (n : ℂ) * Complex.I at hα
    exact hα
  · rintro ⟨m, n, rfl⟩ z hz
    change ∃ p q : ℤ, z = (p : ℂ) + (q : ℂ) * Complex.I at hz
    rcases hz with ⟨p, q, rfl⟩
    change ∃ a b : ℤ,
      ((m : ℂ) + (n : ℂ) * Complex.I) * ((p : ℂ) + (q : ℂ) * Complex.I) =
        (a : ℂ) + (b : ℂ) * Complex.I
    exact ⟨m * p - n * q, m * q + n * p, gaussian_mul m n p q⟩

private lemma endL'_char (α : ℂ) :
    α ∈ EndSet L' ↔ ∃ m n : ℤ, α = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by
  constructor
  · intro h
    have hhalf : (1 / 2 : ℂ) ∈ L' := by
      change ∃ m n : ℤ, (1 / 2 : ℂ) = (m : ℂ) / 2 + (n : ℂ) * Complex.I
      exact ⟨1, 0, by norm_num⟩
    have h' : ∀ z, z ∈ L' → α * z ∈ L' := by
      simpa [EndSet] using h
    have hα2 : α * (1 / 2 : ℂ) ∈ L' := h' (1 / 2 : ℂ) hhalf
    change ∃ m n : ℤ, α * (1 / 2 : ℂ) = (m : ℂ) / 2 + (n : ℂ) * Complex.I at hα2
    rcases hα2 with ⟨m, n, hmn⟩
    refine ⟨m, n, ?_⟩
    calc
      α = (α * (1 / 2 : ℂ)) * 2 := by ring_nf
      _ = ((m : ℂ) / 2 + (n : ℂ) * Complex.I) * 2 := by rw [hmn]
      _ = (m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I := by ring_nf
  · rintro ⟨m, n, rfl⟩ z hz
    change ∃ p q : ℤ, z = (p : ℂ) / 2 + (q : ℂ) * Complex.I at hz
    rcases hz with ⟨p, q, rfl⟩
    change ∃ a b : ℤ,
      ((m : ℂ) + ((2 : ℂ) * (n : ℂ)) * Complex.I) *
        ((p : ℂ) / 2 + (q : ℂ) * Complex.I) =
        (a : ℂ) / 2 + (b : ℂ) * Complex.I
    exact ⟨m * p - 4 * n * q, m * q + n * p, L'_mul m n p q⟩

private lemma I_not_mem_EndL' : Complex.I ∉ EndSet L' := by
  intro h
  have hchar := (endL'_char Complex.I).1 h
  rcases hchar with ⟨m, n, hmn⟩
  have himag : (1 : ℝ) = (2 : ℝ) * (n : ℝ) := by
    have := congrArg Complex.im hmn
    simpa using this
  have hint_real : ((1 : ℤ) : ℝ) = ((2 * n : ℤ) : ℝ) := by
    simpa [Int.cast_mul] using himag
  have hint : (1 : ℤ) = 2 * n := by
    exact_mod_cast hint_real
  omega

end OMA.S_mo_414995

open OMA.S_mo_414995

theorem OMA.solution : type_of% @OMA.S_mo_414995.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro z hz
    change ∃ m n : ℤ, z = (m : ℂ) + (n : ℂ) * Complex.I at hz
    rcases hz with ⟨m, n, rfl⟩
    change ∃ a b : ℤ,
      (m : ℂ) + (n : ℂ) * Complex.I = (a : ℂ) / 2 + (b : ℂ) * Complex.I
    refine ⟨2 * m, n, ?_⟩
    push_cast
    ring_nf
  · intro α
    exact endL_char α
  · intro α
    exact endL'_char α
  · intro hEq
    have hI : Complex.I ∈ EndSet L := by
      exact (endL_char Complex.I).2 ⟨0, 1, by ring⟩
    have hInot : Complex.I ∉ EndSet L' := I_not_mem_EndL'
    rw [hEq] at hI
    exact hInot hI

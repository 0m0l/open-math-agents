import OMAStatements.S_oeis_a362728

/-!
# Two-step lifting for the diagonal of A362728

The first two increments supply separate initial values for the odd and even
heights. The remaining hypothesis compares increments two heights apart, after
normalizing them by the expected factor of p⁶.
-/

namespace OMA.R_oeis_a362728_R3

open PowerSeries OMA.S_oeis_a362728

/-- The even branch starts at height two. -/
def H1 : Prop := ∀ E : PowerSeries ℚ, constantCoeff E=1 →
    X*derivative ℚ E=E*(PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∀ p : ℕ, p.Prime → 7≤p → ∀ n : ℕ, 0<n →
    ∃ z : ℤ, diag E (n*p^2)-diag E (n*p)=(p:ℚ)^6*z

/-- The odd branch starts at height one. -/
def H2 : Prop := ∀ E : PowerSeries ℚ, constantCoeff E=1 →
    X*derivative ℚ E=E*(PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∀ p : ℕ, p.Prime → 7≤p → ∀ n : ℕ, 0<n →
    ∃ z : ℤ, diag E (n*p)-diag E n=(p:ℚ)^3*z

/-- Each increment agrees, to cubic precision, with p⁶ times the increment
two heights earlier. -/
def H3 : Prop := ∀ E : PowerSeries ℚ, constantCoeff E=1 →
    X*derivative ℚ E=E*(PowerSeries.mk fun k => if k=0 then 0 else (A108628 (k-1):ℚ)) →
    ∀ p : ℕ, p.Prime → 7≤p → ∀ n : ℕ, 0<n → ∀ j : ℕ,
    ∃ w : ℤ, diag E (n*p^(j+3))-diag E (n*p^(j+2))-
      (p:ℚ)^6*(diag E (n*p^(j+1))-diag E (n*p^j))=(p:ℚ)^(3*(j+3))*w

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a362728.main := by
  intro h1 h2 h3 E e0 he p hp hp7 n hn r hr
  have all (j : ℕ) : ∃ z : ℤ, diag E (n*p^(j+1))-diag E (n*p^j)=(p:ℚ)^(3*(j+1))*z := by
    induction j using Nat.strong_induction_on with
    | h j ih =>
      rcases j with _|j
      · simpa using h2 E e0 he p hp hp7 n hn
      rcases j with _|j
      · simpa using h1 E e0 he p hp hp7 n hn
      obtain ⟨w,hw⟩ := h3 E e0 he p hp hp7 n hn j
      obtain ⟨z,hz⟩ := ih j (by omega)
      refine ⟨w+z,?_⟩
      have fac : (p:ℚ)^(3*(j+3)) = (p:ℚ)^6*(p:ℚ)^(3*(j+1)) := by
        rw [show 3*(j+3)=6+3*(j+1) by omega,pow_add]
      change diag E (n*p^(j+3))-diag E (n*p^(j+2)) = (p:ℚ)^(3*(j+3))*((w+z:ℤ):ℚ)
      push_cast
      rw [fac] at hw ⊢
      linear_combination hw+(p:ℚ)^6*hz
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne'
  exact all j

end OMA.R_oeis_a362728_R3

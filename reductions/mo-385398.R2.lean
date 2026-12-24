import OMAStatements.S_mo_385398

/-!
Fan Ge's alternating path Vandermonde determinant (MathOverflow 385398).
The first step identifies its specialization with a sum of integer
determinants indexed by the three-colourings. The second asks for an
integer witness to noncancellation in each positive dimension. Reducing
modulo a prime is sufficient for this second step.

Source: https://mathoverflow.net/questions/385398
The ternary character filter and finite checks are recorded in Left to Solve
team note 2355268. The integral weights pair opposite colourings.
-/
namespace OMA.R_mo_385398_R2

open Finset Matrix
open scoped Classical

/-- The integer three-colour identity at every integral specialization. -/
def H1 : Prop := ∀ (n : ℕ) (x : Fin (n+1) → ℤ),
  let V := Fin (n+1)
  let m := (n+2)/2
  let s (d : ZMod 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
  let b (d : ZMod 3) : ℤ := if d = 0 then 2 else -1
  let A (c : V → ZMod 3) : Matrix V V ℤ := Matrix.of fun i k =>
    ∑ u : Option V, (if Even k.val then s (c i - u.elim 0 c) else b (c i - u.elim 0 c)) *
      (x i - u.elim 0 x)^k.val
  let w (c : V → ZMod 3) : ℤ := ∑ i, if Even m then b (c i) else s (c i)
  (2*3^(n+1) : ℂ) *
    MvPolynomial.eval₂Hom (algebraMap ℚ ℂ) (fun i => (x i : ℂ)) (OMA.S_mo_385398.D (n+1)) =
    (-3:ℂ)^(m/2) * (if Even m then 1 else 3) * (((∑ c : V → ZMod 3, w c * (A c).det) : ℤ) : ℂ)

/-- A nonzero integer colour sum exists in each positive dimension. -/
def H2 : Prop := ∀ n : ℕ, ∃ x : Fin (n+1) → ℤ,
  let V := Fin (n+1)
  let m := (n+2)/2
  let s (d : ZMod 3) : ℤ := if d = 0 then 0 else if d = 1 then 1 else -1
  let b (d : ZMod 3) : ℤ := if d = 0 then 2 else -1
  let A (c : V → ZMod 3) : Matrix V V ℤ := Matrix.of fun i k =>
    ∑ u : Option V, (if Even k.val then s (c i - u.elim 0 c) else b (c i - u.elim 0 c)) *
      (x i - u.elim 0 x)^k.val
  let w (c : V → ZMod 3) : ℤ := ∑ i, if Even m then b (c i) else s (c i)
  (∑ c : V → ZMod 3, w c * (A c).det) ≠ 0

theorem main : H1 → H2 → type_of% @OMA.S_mo_385398.main := by
  intro h1 h2 N hN
  cases N with
  | zero => omega
  | succ n =>
    obtain ⟨x,hx⟩ := h2 n
    intro zero
    have eq := h1 n x
    dsimp only at hx eq
    rw [zero,map_zero,mul_zero] at eq
    have pref : (if Even ((n+2)/2) then (1:ℂ) else 3) ≠ 0 := by split <;> norm_num
    exact (mul_ne_zero (mul_ne_zero (pow_ne_zero _ (by norm_num : (-3:ℂ) ≠ 0)) pref)
      (Int.cast_ne_zero.mpr hx)) eq.symm

end OMA.R_mo_385398_R2

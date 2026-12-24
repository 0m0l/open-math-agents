import OMAStatements.S_mo_326022

/-!
Source: https://mathoverflow.net/questions/326022
Credit: @Kay0k1

Explicit inverse character coefficients through degree four for the binomial
coproduct on a single centered Gaussian symbol (variance C, fourth moment 3C^2).
Convolution cancellation determines g uniquely and gives the Wick quartic.
This is the polynomial Gaussian sector, not a general decorated tree recursion.
-/

open OMA.S_mo_326022

theorem OMA.solution : type_of% @OMA.S_mo_326022.main := by
  intro C
  refine ⟨(0,-C,0,3*C^2), ?_, ?_⟩
  · dsimp
    constructor
    · refine ⟨rfl, ?_, ?_, ?_⟩ <;> ring
    · intro x
      ring
  · rintro ⟨a,b,c,d⟩ ⟨⟨ha,hb,hc,hd⟩,_⟩
    change a = 0 at ha
    change b + C = 0 at hb
    change c + 3*a*C = 0 at hc
    change d + 6*b*C + 3*C^2 = 0 at hd
    have eb : b = -C := by linarith
    rw [ha] at hc
    rw [eb] at hd
    have ec : c = 0 := by linarith
    have ed : d = 3*C^2 := by nlinarith
    rw [ha,eb,ec,ed]

import OMAStatements.S_mo_203396
import Mathlib.Tactic.Ring

open OMA.S_mo_203396

theorem OMA.solution : type_of% @OMA.S_mo_203396.main := by
  intro p q r i j hp hq hrp hrq x
  let d := p^i * q^j
  have hd : d ≠ 0 := mul_ne_zero (pow_ne_zero _ hp) (pow_ne_zero _ hq)
  constructor
  · intro h
    obtain ⟨k, l, hl⟩ := h i j
    change x - d*r*k = d*l at hl
    have eq : x = d*(l+r*k) := by
      rw [← sub_add_cancel x (d*r*k), hl]
      ring
    exact ⟨_, eq, fun y hy => mul_left_cancel₀ hd (hy.symm.trans eq)⟩
  · rintro ⟨k, rfl, _⟩ a b
    have prod {s t : ℤ} (hs : IsCoprime r s) (ht : IsCoprime r t) :
        IsCoprime r (s*t) := by
      obtain ⟨u,v,hu⟩ := hs
      obtain ⟨w,z,hw⟩ := ht
      refine ⟨u*(w*r+z*t)+v*s*w,v*z,?_⟩
      calc
        _ = (u*r+v*s)*(w*r+z*t) := by ring
        _ = 1 := by rw [hu, hw, one_mul]
    have power {s : ℤ} (hs : IsCoprime r s) (n : ℕ) : IsCoprime r (s^n) := by
      induction n with
      | zero => exact ⟨0,1,by simp⟩
      | succ n ih => rw [pow_succ]; exact prod ih hs
    have h := prod (power hrp a) (power hrq b)
    obtain ⟨u, v, huv⟩ := h
    refine ⟨u*k, v*d*k, ?_⟩
    change d*k - d*r*(u*k) = p^a*q^b*(v*d*k)
    calc
      _ = d*k*(u*r + v*(p^a*q^b)) - d*r*(u*k) := by rw [huv, mul_one]
      _ = _ := by ring

import OMAStatements.S_mo_180636
import Mathlib
open OMA.S_mo_180636
private theorem trf (n k : ℕ) (c : ℕ → ℕ → ZMod 2) (s t : R) :
 (s*t*(s+t))^k * bj n k c s t = (s*t*(s+t))^n * bm n k c t s := by
 unfold bj bm
 rw [Finset.mul_sum, Finset.mul_sum]
 apply Finset.sum_congr rfl
 intro j hj
 obtain ⟨hj1,hj2⟩ := (Finset.mem_filter.mp hj).2
 have hj3 : j ≤ k := by have := Finset.mem_range.mp (Finset.mem_filter.mp hj).1; omega
 have e : t^2+t*s = t*(s+t) := by ring
 have f : s*t*(s+t) = s*(t*(s+t)) := by ring
 rw [e,f]
 generalize t*(s+t) = u
 simp only [mul_pow, ← pow_mul]
 have e1 : k+(n+j-(k-j)) = n+2*j := by omega
 have e2 : k+(n-j) = n+(k-j) := by omega
 calc
  _ = s^(k+(n+j-(k-j))) * u^(k+(n-j)) * MvPolynomial.C (c (k-j) j) := by simp only [pow_add]; ring
  _ = _ := by rw [e1,e2]; simp only [pow_add]; ring

theorem OMA.solution : type_of% @OMA.S_mo_180636.main := by
 intro n k c
 dsimp only
 let s : R := MvPolynomial.X 0
 let t : R := MvPolynomial.X 1
 change (bm n k c s t = _) ↔ (bj n k c s t = _)
 have h1 := trf n k c s t
 have h2 := trf n k c t s
 have e : t*s*(t+s) = s*t*(s+t) := by ring
 rw [e] at h2
 have hs : s ≠ 0 := MvPolynomial.X_ne_zero _
 have ht : t ≠ 0 := MvPolynomial.X_ne_zero _
 have hd : s+t ≠ 0 := by
  intro hz
  have hh := congrArg (MvPolynomial.eval (fun i : Fin 2 => if i=0 then (1 : ZMod 2) else 0)) hz
  simpa [s,t] using hh
 have hh := mul_ne_zero (mul_ne_zero hs ht) hd
 constructor
 · intro h
   apply mul_left_cancel₀ (pow_ne_zero k hh)
   rw [h1,h2,h]
 · intro h
   apply mul_left_cancel₀ (pow_ne_zero n hh)
   rw [← h2, ← h1,h]

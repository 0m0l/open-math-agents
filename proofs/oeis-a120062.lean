import OMAStatements.S_oeis_a120062

/- Hugo Pfoertner's A120062, with the extremal triangle given by David W. Wilson.
First formal proof in #44150.  We use its semiperimeter variables, and bound the
smallest one directly by the ordered Heron equation. -/
private lemma longest (t x y z : ℤ) (ht : 0 < t) (hz : 0 < z)
    (hzy : z ≤ y) (hyx : y ≤ x) (h : x*y*z = t*(x+y+z)) :
    x + y ≤ t^2 + 3*t + 1 := by
  have hx : 0 < x := by omega
  have hmin : t < y*z := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle hx.le,
      mul_pos ht (show 0 < y+z by omega)]
  have hzsq : z*z ≤ 3*t := by
    apply le_of_mul_le_mul_left (a := x) _ hx
    nlinarith [mul_nonneg (mul_nonneg hx.le hz.le) (sub_nonneg.mpr hzy),
      mul_nonneg ht.le (show 0 ≤ 2*x-y-z by omega)]
  have hzle : z ≤ t+1 := by nlinarith [sq_nonneg (z-2)]
  have hleft : 0 ≤ x*z-t-1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hyx) hz.le]
  have hright : 0 ≤ (t+1)^2-t*z := by
    nlinarith [mul_le_mul_of_nonneg_left hzle ht.le, sq_nonneg t]
  apply le_of_mul_le_mul_left (a := z) _ hz
  nlinarith only [mul_nonneg hleft (show 0 ≤ y*z-t-1 by omega),
    mul_nonneg (show 0 ≤ z-1 by omega) hright, congrArg (· * z) h]

theorem OMA.solution : type_of% @OMA.S_oeis_a120062.main := by
  intro n hn
  constructor
  · refine ⟨n^2+2, n^4+2*n^2+1, by positivity, ?_, ?_, ?_, ?_⟩
    · nlinarith [Nat.one_le_pow 4 n (by omega)]
    · omega
    · omega
    · push_cast
      ring
  · rintro a b c ⟨_, hab, hbc, hc, he⟩
    have hs : Even ((a:ℤ)+b+c) := by
      by_contra oddSum
      obtain ⟨k,hk⟩ := Int.not_even_iff_odd.mp oddSum
      have u : Odd ((b:ℤ)+c-a) := ⟨k-a, by omega⟩
      have v : Odd ((a:ℤ)+c-b) := ⟨k-b, by omega⟩
      have w : Odd ((a:ℤ)+b-c) := ⟨k-c, by omega⟩
      have oddProd := (u.mul v).mul w
      rw [he] at oddProd
      exact (Int.not_even_iff_odd.mpr oddProd) ⟨2*(n:ℤ)^2*(a+b+c), by ring⟩
    obtain ⟨s,hs⟩ := hs
    have heron : (s-a)*(s-b)*(s-c) = (n:ℤ)^2*((s-a)+(s-b)+(s-c)) := by
      rw [show (b:ℤ)+c-a = 2*(s-a) by omega,
          show (a:ℤ)+c-b = 2*(s-b) by omega,
          show (a:ℤ)+b-c = 2*(s-c) by omega,
          show (a:ℤ)+b+c = 2*s by omega] at he
      rw [show (s-a)+(s-b)+(s-c) = s by omega]
      linarith only [he]
    have bound := longest ((n:ℤ)^2) (s-a) (s-b) (s-c) (by positivity)
      (by omega) (by omega) (by omega) heron
    have : (c:ℤ) ≤ (n:ℤ)^4+3*(n:ℤ)^2+1 := by linarith
    exact_mod_cast this

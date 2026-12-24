import OMAStatements.S_mo_310229

open OMA.S_mo_310229

theorem OMA.solution : type_of% @OMA.S_mo_310229.main := by
  intro H _ _ F
  have rot (h : Functorial F) (r : ℝ) : F 1 r = 1 := by
    have powers (s : ℝ) (n : ℕ) : F 1 ((n : ℝ)*s) = (F 1 s)^n := by
      induction n with
      | zero => simp [h.1]
      | succ n ih =>
        rw [Nat.cast_succ,add_mul,one_mul,pow_succ,← ih,add_comm]
        simpa using h.2.2 1 1 (by decide) (by decide) ((n : ℝ)*s) s
    have nz : (Nat.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
    have e := powers (r / Nat.card H) (Nat.card H)
    rw [mul_div_cancel₀ _ nz,pow_card_eq_one'] at e
    exact e
  constructor
  · constructor
    · intro h
      refine ⟨fun n => F n 0,h.1,?_,?_⟩
      · intro n m hn hm
        simpa using h.2.2 n m hn hm 0 0
      · intro n hn r
        simpa [rot h] using h.2.2 1 n (by decide) hn r 0
    · rintro ⟨d,e,mul,fac⟩
      refine ⟨(fac 1 (by decide) 0).trans e,?_,?_⟩
      · intro n hn r
        rw [fac n hn,fac n hn]
      · intro n m hn hm r s
        rw [fac _ (Nat.mul_pos hn hm),fac _ hn,fac _ hm,mul n m hn hm]
  · intro h
    refine ⟨1/2,by norm_num,by norm_num,by norm_num,?_⟩
    rw [rot h,h.1]

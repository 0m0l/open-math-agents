import OMAStatements.S_arxiv_2307_00440

open OMA.S_arxiv_2307_00440

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00440.main := by
  intro N m f hN hf harcs hdiag n hn
  rcases hf with ⟨hz, hedge, hroof, hsym, hp⟩
  have zeroDiag (i : ℕ) (hi : i < N) : f i i = 0 :=
    (hz i i hi hi).2 rfl
  have weak (i k j l : ℕ) (hik : i ≤ k) (hkj : k < j)
      (hjl : j ≤ l) (hl : l < N) :
      f i j * f k l = f i l * f j k + f i k * f j l := by
    rcases eq_or_lt_of_le hik with h | h
    · subst k
      rw [zeroDiag i (by omega), zero_mul, add_zero,
        hsym j i (by omega) (by omega)]
      ring
    · rcases eq_or_lt_of_le hjl with h' | h'
      · subst l
        rw [zeroDiag j (by omega), mul_zero, add_zero,
          hsym j k (by omega) (by omega)]
      · exact hp i k j l h hkj h' hl
  induction n with
  | zero =>
    simp only [Nat.add_zero, Nat.sub_zero, sd, pow_zero]
    have h1 : 1 < N := by omega
    have h2 : N - 1 < N := by omega
    have ha : f 1 (N - 1) = 1 := harcs 1 (by omega) (by omega)
    have hb : f (N - 1) 1 = 1 := (hsym _ _ h2 h1).trans ha
    have hc : f 0 1 = 1 := hedge 0 (by omega)
    have hd : f 0 (N - 1) = 1 := (hsym _ _ (by omega) h2).trans hroof
    simp [zeroDiag 1 h1, zeroDiag (N - 1) h2, ha, hb, hc, hd]
  | succ n ih =>
    obtain ⟨hs, hd, hs', hd', hsum, h0a, h0d⟩ := ih (by omega)
    let a := 1 + n
    let b := 1 + (n + 1)
    let c := N - 1 - (n + 1)
    let d := N - 1 - n
    have hab : a < b := by dsimp [a, b]; omega
    have hbc : b < c := by dsimp [b, c]; omega
    have hcd : c < d := by dsimp [c, d]; omega
    have hdN : d < N := by dsimp [d]; omega
    have had : f a d = 1 := by
      have hh := harcs a (by dsimp [a]; omega) (by dsimp [a]; omega)
      rwa [show N - a = d by dsimp [a, d]; omega] at hh
    have hab1 : f a b = 1 := by
      have hh := hedge a (by omega)
      rwa [show a + 1 = b by dsimp [a,b]; omega] at hh
    have hcd1 : f c d = 1 := by
      have hh := hedge c (by dsimp [c]; omega)
      rwa [show c + 1 = d by dsimp [c,d]; omega] at hh
    have hacbd := hdiag a (by dsimp [a]; omega) (by dsimp [a]; omega)
    rw [show N - 1 - a = c by dsimp [a,c]; omega,
      show a + 1 = b by dsimp [a,b]; omega,
      show N - a = d by dsimp [a,d]; omega] at hacbd
    obtain ⟨hac, hbd⟩ := hacbd
    have leftStep (x : ℕ) (hx : x ≤ a) :
        f x b = Real.sqrt 2 * f x a + f x d ∧
        f x c = Real.sqrt 2 * f x d + f x a := by
      have p := weak x a b d hx hab (by omega) hdN
      rw [had, mul_one, hsym b a (by omega) (by omega), hab1, mul_one, hbd] at p
      have q := weak x a c d hx (by omega) (by omega) hdN
      rw [had, mul_one, hsym c a (by omega) (by omega), hac, hcd1, mul_one] at q
      constructor
      · calc
          f x b = _ := p
          _ = _ := by ring
      · calc
          f x c = _ := q
          _ = _ := by ring
    have rightStep (x : ℕ) (hx : d ≤ x) (hxN : x < N) :
        f x c = Real.sqrt 2 * f x d + f x a ∧
        f x b = Real.sqrt 2 * f x a + f x d := by
      have p := weak a c d x (by omega) hcd hx hxN
      rw [had, one_mul, hsym d c (by omega) (by omega), hcd1,
        mul_one, hac, ← hsym x c hxN (by omega),
        ← hsym x a hxN (by omega), ← hsym x d hxN hdN] at p
      have q := weak a b d x (by omega) (by omega) hx hxN
      rw [had, one_mul, hsym d b (by omega) (by omega), hbd,
        hab1, one_mul, ← hsym x b hxN (by omega),
        ← hsym x a hxN (by omega), ← hsym x d hxN hdN] at q
      exact ⟨by calc
        f x c = _ := p
        _ = _ := by ring, by calc
        f x b = _ := q
        _ = _ := by ring⟩
    obtain ⟨h1b, h1c⟩ := leftStep 1 (by dsimp [a]; omega)
    obtain ⟨hrc, hrb⟩ := rightStep (N - 1) (by dsimp [d]; omega) (by omega)
    obtain ⟨h0b, h0c⟩ := leftStep 0 (by omega)
    change f 1 a = (sd n).1 at hs
    change f 1 d = (sd n).2 at hd
    change f (N - 1) d = (sd n).1 at hs'
    change f (N - 1) a = (sd n).2 at hd'
    change f 0 a = (1 + Real.sqrt 2) ^ n at h0a
    change f 0 d = (1 + Real.sqrt 2) ^ n at h0d
    rw [hs, hd] at h1b h1c
    rw [hs', hd'] at hrc hrb
    rw [h0a, h0d] at h0b h0c
    refine ⟨h1b, h1c, hrc, hrb, ?_, ?_, ?_⟩
    · simp only [sd, pow_succ]
      calc
        _ = ((sd n).1 + (sd n).2) * (1 + Real.sqrt 2) := by ring
        _ = _ := by rw [hsum]
    · change f 0 b = _
      rw [h0b, pow_succ]
      ring
    · change f 0 c = _
      rw [h0c, pow_succ]
      ring

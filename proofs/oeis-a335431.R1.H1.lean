import OMAReductions.R_oeis_a335431_R1

/- Prime fixed points in Antti Karttunen's A335431 conjecture.
   Uses the binary recurrences and relabeling lemmas from reduction #155177. -/

open OMA.S_oeis_a335431 OMA.R_oeis_a335431_R1

private theorem shift_mul {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) :
    A003961 (a*b) = A003961 a * A003961 b := by
  simp only [A003961, Nat.factorization_mul ha hb]
  exact Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)

/-- A nontrivial input has a prime divisor. Its image divides the image of the input. -/
private theorem image_ne_one (f : ℕ → ℕ)
    (mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → f (a*b) = f a * f b)
    (pr : ∀ p : ℕ, p.Prime → f p ≠ 1) {n : ℕ} (hn : 1 < n) : f n ≠ 1 := by
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  have hc0 : c ≠ 0 := by rintro rfl; simp_all
  rw [hc, mul hp.ne_zero hc0]
  exact fun he => pr p hp (Nat.eq_one_of_dvd_one ⟨_, he.symm⟩)

private theorem prime_preimage (f : ℕ → ℕ)
    (mul : ∀ {a b : ℕ}, a ≠ 0 → b ≠ 0 → f (a*b) = f a * f b)
    (pr : ∀ p : ℕ, p.Prime → f p ≠ 1) {n : ℕ} (hn : 1 < n)
    (h : (f n).Prime) : n.Prime := by
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
  by_cases hc1 : c = 1
  · simpa [hc,hc1] using hp
  have hc0 : c ≠ 0 := by rintro rfl; simp_all
  rw [hc, mul hp.ne_zero hc0, Nat.prime_mul_iff] at h
  exact (h.elim (fun z => image_ne_one f mul pr (n := c) (by omega) z.2)
    (fun z => pr p hp z.2)).elim

private theorem shift_nonunit (p : ℕ) (hp : p.Prime) : A003961 p ≠ 1 := by
  rw [shift_prime hp]
  exact (Nat.prime_nth_prime _).ne_one

private theorem label_nonunit (p : ℕ) (hp : p.Prime) : A332212 p ≠ 1 := by
  rw [relabel_prime hp]
  rcases perm_prime_or_zero (Nat.primeCounting p) with h | h
  · exact h.ne_one
  · omega

/-- The leading one encodes 2. Every later zero doubles the encoding,
    whereas a one only shifts the prime labels. -/
private theorem binary_shape (n : ℕ) (hn : 0 < n) :
    1 < A163511 n ∧ ((A163511 n).Prime → ∃ e : ℕ, n = 2^e - 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hsmall : n = 1
    · subst n
      exact ⟨by rw [A163511]; decide, fun _ => ⟨1, by decide⟩⟩
    let m := n / 2
    have hm : 0 < m := by dsimp [m]; omega
    obtain ⟨large, shape⟩ := ih m (by dsimp [m]; omega) hm
    rcases (show n = 2*m ∨ n = 2*m+1 by dsimp [m]; omega) with he | he
    · rw [he, encode_double hm.ne']
      refine ⟨by omega, fun h => ?_⟩
      rcases Nat.prime_mul_iff.mp h with h | h <;> omega
    · have enc := encode_double_add_one hm.ne'
      have nz := encode_ne_zero (2*m+1)
      have nu := image_ne_one A003961 shift_mul shift_nonunit large
      rw [enc] at nz
      rw [he, enc]
      refine ⟨by omega, fun h => ?_⟩
      obtain ⟨e,he'⟩ := shape (prime_preimage A003961 shift_mul shift_nonunit large h)
      have hpow : 0 < (2:ℕ)^e := pow_pos (by decide) e
      exact ⟨e+1, by rw [pow_succ]; omega⟩

theorem OMA.solution : OMA.R_oeis_a335431_R1.H1 := by
  intro p hp _ fixed
  obtain ⟨large,shape⟩ := binary_shape p hp.pos
  have hi : (A332212 (A163511 p)).Prime := by
    change (A332214 p).Prime
    rwa [fixed]
  exact ⟨hp, shape (prime_preimage A332212 relabel_mul label_nonunit large hi)⟩

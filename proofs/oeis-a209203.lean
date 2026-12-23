import OMAStatements.S_oeis_a209203

open OMA.S_oeis_a209203

private def s (i : Fin 3) : ℤ := (i.val : ℤ) + 1

private def t (i : Fin 3) : ℤ := 5 * 5 ^ (i.val + 1)

private theorem d :
    ∀ p : ℕ, p.Prime → ∃ n : ℤ,
      ¬ ((p : ℤ) ∣ ∏ i, (s i * n + t i)) := by
  intro p hp
  by_contra! h
  -- A fixed prime divisor would divide the coprime products at 1 and 2.
  have g := Int.dvd_gcd (h 1) (h 2)
  have b : (∏ i, (s i * 1 + t i)) = 2073656 := by
    norm_num [Fin.prod_univ_succ, s, t]
  have c : (∏ i, (s i * 2 + t i)) = 2197773 := by
    norm_num [Fin.prod_univ_succ, s, t]
  rw [b, c, show Int.gcd 2073656 2197773 = 1 by decide] at g
  exact hp.not_dvd_one g

theorem OMA.solution : type_of% @OMA.S_oeis_a209203.main := by
  intro h
  have p (i : Fin 3) : 0 < s i := by
    unfold s
    positivity
  refine (h 3 s t p d).mono ?_
  rintro d ⟨hd, hprime⟩
  refine ⟨hd, fun j => Fin.cases ?_ (fun i => ?_) j⟩
  · simpa using (by decide : Nat.Prime 5)
  · change Nat.Prime (5 * 5 ^ (i.val + 1) + (i.val + 1) * d)
    have e : s i * (d : ℤ) + t i =
        ((5 * 5 ^ (i.val + 1) + (i.val + 1) * d : ℕ) : ℤ) := by
      unfold s t
      push_cast
      exact add_comm _ _
    simpa only [e, Int.toNat_natCast] using hprime i


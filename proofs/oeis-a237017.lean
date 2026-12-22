import OMAStatements.S_oeis_a237017

open OMA.S_oeis_a237017

theorem OMA.solution : type_of% @OMA.S_oeis_a237017.main := by
  intro hd
  let a : Fin 4 × Bool → ℤ := fun i => 2 ^ (i.1 : ℕ)
  let b : Fin 4 × Bool → ℤ := fun i => a i + if i.2 then 7 else -1
  have hc (p j : ℕ) : (chainTerm p j : ℤ) = 2 ^ j * (p + 1) - 1 := by
    induction j with
    | zero => simp [chainTerm]
    | succ j ih => push_cast [chainTerm]; rw [ih, pow_succ]; ring
  have he (p : ℕ) (j : Fin 4) (s : Bool) :
      a (j, s) * p + b (j, s) = ((chainTerm p j + if s then 8 else 0 : ℕ) : ℤ) := by
    push_cast; rw [hc]; cases s <;> simp [a, b] <;> ring
  refine (hd (Fin 4 × Bool) a b (fun _ => by positivity) fun q hq => ?_).mono fun p hp j => ?_
  · by_cases hq7 : q = 7
    · exact ⟨2, hq7 ▸ by decide⟩
    · refine ⟨q - 1, fun i h => ?_⟩
      have h1 : ((q - 1 : ℕ) : ℤ) = q - 1 := by have := hq.pos; omega
      rw [h1, show a i * (q - 1) + b i = q * a i + if i.2 then 7 else -1 by simp [b]; ring] at h
      have hr := (Int.dvd_add_right (dvd_mul_right (q : ℤ) (a i))).mp h
      cases hi : i.2 <;> simp [hi] at hr
      · exact hq.ne_one (Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp (by simpa using hr)))
      · exact hq7 ((Nat.prime_dvd_prime_iff_eq hq (by decide)).mp (Int.natCast_dvd_natCast.mp hr))
  · have h (s : Bool) : (chainTerm p j + if s then 8 else 0).Prime := by
      have := hp (j, s); rwa [he, Int.toNat_natCast] at this
    exact ⟨by simpa using h false, by simpa using h true⟩

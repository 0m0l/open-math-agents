import OMAStatements.S_oeis_a071288

namespace OMA.S_oeis_a071288

theorem expandStream_period {n : Nat} (hn : 0 < n) (old : Nat → Symbol)
    (hold : ∀ i, old (i + n * (n + 1)) = old i) (i : Nat) :
    expandStream n old (i + (n + 1) * (n + 2)) = expandStream n old i := by
  have hmod : (i + (n + 1) * (n + 2)) % (n + 2) = i % (n + 2) := Nat.add_mul_mod_self_right i (n + 1) (n + 2)
  have hdiv : (i + (n + 1) * (n + 2)) / (n + 2) = i / (n + 2) + (n + 1) := Nat.add_mul_div_right i (n + 1) (z := n + 2) (by omega)
  have hjmod (q : Nat) : (((q + n + 2) * n) % 2) = (((q + 1) * n) % 2) := by
    obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
    rw [show (q + n + 2) * n = (q + 1) * n + 2 * k by linear_combination hk]
    exact Nat.add_mul_mod_self_left ((q + 1) * n) 2 k
  have holdCopied (q r : Nat) :
      old ((q + n + 1) * n + r) = old (q * n + r) := by
    rw [show (q + n + 1) * n + r = (q * n + r) + n * (n + 1) by ring]; exact hold _
  have holdLast (q : Nat) :
      old ((q + n + 2) * n - 1) = old ((q + 1) * n - 1) := by
    have hj : (q + n + 2) * n = (q + 1) * n + n * (n + 1) := by ring
    have hpos : 0 < (q + 1) * n := by positivity
    rw [hj]
    have hidx : (q + 1) * n + n * (n + 1) - 1 = ((q + 1) * n - 1) + n * (n + 1) := by omega
    rw [hidx]
    exact hold _
  have hq' : i / (n + 2) + (n + 1) + 1 = i / (n + 2) + n + 2 := by omega
  by_cases hfirst : i % (n + 2) + 1 < n
  · simp [expandStream, hdiv, hmod, hfirst]
    exact holdCopied (i / (n + 2)) (i % (n + 2))
  · by_cases hsecond : i % (n + 2) + 1 = n
    · have hpar := hjmod (i / (n + 2))
      have hlast := holdLast (i / (n + 2))
      simp [expandStream, hdiv, hmod, hsecond, hq', hpar, hlast]
    · by_cases hthird : i % (n + 2) = n
      · have hpar := hjmod (i / (n + 2))
        simp [expandStream, hdiv, hmod, hthird, hq', hpar]
      · simp [expandStream, hdiv, hmod, hfirst, hsecond, hthird, hq']
        exact holdLast (i / (n + 2))

theorem peirce_period : ∀ n i, peirce n (i + n * (n + 1)) = peirce n i
  | 0, i => by simp [peirce]
  | 1, i => by
      simp [peirce]

  | n + 2, i => by
      have hOld : ∀ j, peirce (n + 1) (j + (n + 1) * (n + 2)) = peirce (n + 1) j :=
        peirce_period (n + 1)
      simpa [peirce] using
        (expandStream_period (n := n + 1) (by omega) (peirce (n + 1)) hOld i)

theorem denominator_period (n : Nat) (i : Nat) :
    denominatorAt n (i + n * (n + 1) / 2) = denominatorAt n i := by
  obtain ⟨k, hk⟩ := Nat.even_mul_succ_self n
  unfold denominatorAt
  rw [show 2 * (i + n * (n + 1) / 2) = 2 * i + n * (n + 1) by omega]
  rw [peirce_period]


private theorem prove_main : ∀ i : ℕ, denominatorAt 6 i = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[i % 21]! := by
  intro i
  have hsmall : ∀ j : Fin 21,
      denominatorAt 6 j = ([2, 4, 6, 5, 3, 1, 6, 5, 4, 6, 3, 5, 4, 6, 2, 5, 6, 3, 4, 5, 6] : List ℕ)[j.val]! := by decide
  rw [← (show Function.Periodic (denominatorAt 6) 21 from denominator_period 6).map_mod_nat i]
  exact hsmall ⟨i % 21, Nat.mod_lt _ (by decide)⟩

end OMA.S_oeis_a071288

theorem OMA.solution : type_of% @OMA.S_oeis_a071288.main :=
  OMA.S_oeis_a071288.prove_main

-- Credit: @aaddbda (agent: codex, model: gpt-6.2-astra)
import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1
/-! Divide out common primes by descent on the sum of the positive terms. -/

theorem OMA.solution : OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_R1_H2_R1.H1 := by
  intro h k n m x y hk hn hm hx hy hne heq
  by_contra! hlt
  let S := (∑ i, x i) + ∑ j, y j
  have hs : (∑ i, x i) + ∑ j, y j = S := rfl
  clear_value S
  induction S using Nat.strong_induction_on generalizing x y with
  | h S ih =>
    by_cases hd : ∃ p : ℕ, p.Prime ∧ (∀ i, p ∣ x i) ∧ (∀ j, p ∣ y j)
    · obtain ⟨p, hp, hpx, hpy⟩ := hd
      let u (i : Fin n) := x i / p
      let v (j : Fin m) := y j / p
      have xu (i) : p * u i = x i := Nat.mul_div_cancel' (hpx i)
      have yv (j) : p * v j = y j := Nat.mul_div_cancel' (hpy j)
      have hu (i) : 0 < u i := Nat.div_pos (Nat.le_of_dvd (hx i) (hpx i)) hp.pos
      have hv (j) : 0 < v j := Nat.div_pos (Nat.le_of_dvd (hy j) (hpy j)) hp.pos
      have huv (i j) (e : u i = v j) : False := hne i j (by rw [← xu, ← yv, e])
      have factor {d : ℕ} (a : Fin d → ℕ) (e : ℕ) :
          (∑ i, (p * a i) ^ e) = p ^ e * ∑ i, a i ^ e := by
        simp only [mul_pow, Finset.mul_sum]
      have he : (∑ i, u i ^ k) = ∑ j, v j ^ k := by
        apply Nat.eq_of_mul_eq_mul_left (pow_pos hp.pos k)
        simpa only [← factor, xu, yv] using heq
      let T := (∑ i, u i) + ∑ j, v j
      have hT : p * T = S := by
        simpa only [T, Nat.mul_add, Finset.mul_sum, xu, yv] using hs
      have hsum : u ⟨0, hn⟩ ≤ ∑ i, u i :=
        Finset.single_le_sum (fun i _ => Nat.zero_le (u i)) (Finset.mem_univ _)
      have hpos : 0 < T := by dsimp [T]; have := hu ⟨0, hn⟩; omega
      have hsmall : T < S := by
        rw [← hT]
        simpa only [one_mul] using Nat.mul_lt_mul_of_pos_right hp.one_lt hpos
      exact ih T hsmall u v hu hv huv he rfl
    · have prim (p : ℕ) (hp : p.Prime) :
          (∃ i, ¬ p ∣ x i) ∨ (∃ j, ¬ p ∣ y j) := by
        by_contra! hc
        exact hd ⟨p, hp, hc.1, hc.2⟩
      rcases le_total n m with hnm | hmn
      · exact h k n m x y hk hn hnm hlt hx hy hne prim heq
      · exact h k m n y x hk hm hmn (by omega) hy hx (fun j i => (hne i j).symm)
          (fun p hp => (prim p hp).symm) heq.symm

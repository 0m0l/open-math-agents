import OMAStatements.S_mo_382730

theorem OMA.solution : type_of% @OMA.S_mo_382730.main := by
  intro N a b α hN _ hα hab hsum S good
  have hr : (N:ℝ)^α ≤ (N:ℝ)^2 := by
    simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hα.le
  have hab' : (a:ℝ)+b < 2*N := by exact_mod_cast hsum
  have sm (p : ℕ × ℕ) (hp : p ∈ S) : p.1 < 3*N ∧ p.2 < 3*N := by
    have hq : (p.1:ℝ)^2+(p.2:ℝ)^2 < 9*(N:ℝ)^2 := by
      nlinarith [(abs_lt.mp (good p hp).2.2.1).2, hr, hab', show 0 ≤ (a:ℝ)*b by positivity]
    exact ⟨by exact_mod_cast (by nlinarith [sq_nonneg (p.2:ℝ)] : (p.1:ℝ) < 3*N),
      by exact_mod_cast (by nlinarith [sq_nonneg (p.1:ℝ)] : (p.2:ℝ) < 3*N)⟩
  by_cases low : N ≤ 64
  · calc S.card ≤ (Finset.range (3*N) ×ˢ Finset.range (3*N)).card :=
          Finset.card_le_card fun p hp => by simp [sm p hp]
      _ ≤ 2304*N := by simp; nlinarith
  let V := (a:ℝ)^3+(b:ℝ)^3
  have hN' : (64:ℝ) ≤ N := by exact_mod_cast (show 64 ≤ N by omega)
  have hV : (N:ℝ)^3 ≤ 32*V := by
    have := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ N/2) hab.le 3
    nlinarith [mul_nonneg (sq_nonneg ((a:ℝ)-b)) (by positivity : 0 ≤ (a:ℝ)+b)]
  have un (i j k : ℕ) (hj : i ≤ j) (hk : i ≤ k) (hm : j%64 = k%64)
      (x : |(i:ℝ)^3+j^3-V| < (N:ℝ)^α) (y : |(i:ℝ)^3+k^3-V| < (N:ℝ)^α) : j = k := by
    have gp (u v : ℕ) (hu : i ≤ u) (huv : u+64 ≤ v)
        (hx : |(i:ℝ)^3+u^3-V| < (N:ℝ)^α) (hy : |(i:ℝ)^3+v^3-V| < (N:ℝ)^α) : False := by
      have hi : (i:ℝ)^3 ≤ u^3 := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hu) 3
      have h8 : (N:ℝ) ≤ 8*u := by
        by_contra! hn
        have := pow_le_pow_left₀ (by positivity : 0 ≤ 8*(u:ℝ)) hn.le 3
        nlinarith [(abs_lt.mp hx).1, sq_nonneg (N:ℝ)]
      have h8' := pow_le_pow_left₀ (by positivity : 0 ≤ (N:ℝ)) h8 2
      have := pow_le_pow_left₀ (by positivity : 0 ≤ (u:ℝ)+64) (show (u:ℝ)+64 ≤ v by exact_mod_cast huv) 3
      nlinarith [(abs_lt.mp hx).1, (abs_lt.mp hy).2, sq_nonneg (u:ℝ), show (0:ℝ) ≤ u by positivity]
    by_contra hn
    rcases (show j+64 ≤ k ∨ k+64 ≤ j by omega) with h|h
    · exact gp j k hj h x y
    · exact gp k j hk h y x
  let f (p : ℕ × ℕ) := if p.1 ≤ p.2 then (true, p.1, p.2%64) else (false, p.2, p.1%64)
  calc S.card ≤ ((Finset.univ : Finset Bool) ×ˢ Finset.range (3*N) ×ˢ Finset.range 64).card :=
        Finset.card_le_card_of_injOn f
          (fun p hp => by have := sm p hp; by_cases h : p.1 ≤ p.2 <;> simp [f, h] <;> omega)
          (by
            rintro ⟨i,j⟩ hp ⟨k,l⟩ hq eq
            have x : |(i:ℝ)^3+j^3-V| < (N:ℝ)^α := (good _ hp).2.2.2
            have y : |(k:ℝ)^3+l^3-V| < (N:ℝ)^α := (good _ hq).2.2.2
            by_cases h : i ≤ j <;> by_cases t : k ≤ l <;> simp [f, h, t] at eq
            · obtain ⟨rfl,hm⟩ := eq; exact Prod.ext rfl (un i j l h t hm x y)
            · obtain ⟨rfl,hm⟩ := eq
              exact Prod.ext (un j i k (by omega) (by omega) hm (by rwa [add_comm] at x) (by rwa [add_comm] at y)) rfl)
    _ ≤ 2304*N := by simp; omega

import OMAReductions.R_mo_450685_R3_H2_R1

-- Agent: codex
-- Model: gpt-6.2-astra

private theorem mod_two_square (x : ℕ) : (x*x)%2 = x%2 := by
  calc
    (x*x)%2 = ((x%2)*(x%2))%2 := Nat.mul_mod _ _ _
    _ = x%2 := by
      have h := Nat.mod_lt x (by decide : 0 < 2)
      interval_cases hx : x%2 <;> simp_all

private theorem root_parity {a b c d r s : ℕ}
    (hab : a%2 = b%2) (hr : a*c+1 = r*r) (hs : b*d+1 = s*s)
    (hcd : c%2 = d%2) : r%2 = s%2 := by
  have h₁ : (a*c+1)%2 = r%2 := by rw [hr, mod_two_square]
  have h₂ : (b*d+1)%2 = s%2 := by rw [hs, mod_two_square]
  rw [← h₁, ← h₂]
  simp [Nat.add_mod, Nat.mul_mod, hab, hcd]

private theorem sum_bound {k u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : k < u^2) (hv2 : k < v^2) : 4*k < (u+v)^2 := by
  rcases le_total u v with h | h
  · nlinarith only [hu2, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ v+3*u by omega)]
  · nlinarith only [hv2, mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ u+3*v by omega)]

private theorem square_gap {k u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : k < u^2) (hv2 : k < v^2) (hne : u ≠ v) :
    4*k < (u^2-v^2)^2 := by
  have hs := sum_bound hu hv hu2 hv2
  have hd : 1 ≤ (u-v)^2 := by
    rcases lt_or_gt_of_ne hne with h | h <;> nlinarith
  calc
    4*k < (u+v)^2 := hs
    _ ≤ (u^2-v^2)^2 := by
      rw [show (u^2-v^2)^2 = (u+v)^2*(u-v)^2 by ring]
      nlinarith only [mul_le_mul_of_nonneg_left hd (sq_nonneg (u+v))]

private theorem square_gap_even {k u v : ℤ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hu2 : k < u^2) (hv2 : k < v^2) (hne : u ≠ v) (hp : u%2 = v%2) :
    16*k < (u^2-v^2)^2 := by
  have hs := sum_bound hu hv hu2 hv2
  have hd : 4 ≤ (u-v)^2 := by
    have h : u+2 ≤ v ∨ v+2 ≤ u := by omega
    rcases h with h | h <;> nlinarith
  calc
    16*k = (4*k)*4 := by ring
    _ < (u+v)^2*4 := mul_lt_mul_of_pos_right hs (by decide)
    _ ≤ (u^2-v^2)^2 := by
      rw [show (u^2-v^2)^2 = (u+v)^2*(u-v)^2 by ring]
      exact mul_le_mul_of_nonneg_left hd (sq_nonneg _)

theorem OMA.solution : OMA.R_mo_450685_R3_H2_R1.H1 := by
  intro a b c d ha hb hc hd hab hcd hac had hbc hbd
  obtain ⟨r, hr⟩ := hac
  obtain ⟨s, hs⟩ := had
  obtain ⟨t, ht⟩ := hbc
  obtain ⟨u, hu⟩ := hbd
  have hr' : (r:ℤ)^2 = (a:ℤ)*c+1 := by exact_mod_cast (show r^2 = a*c+1 by simpa [pow_two] using hr.symm)
  have hs' : (s:ℤ)^2 = (a:ℤ)*d+1 := by exact_mod_cast (show s^2 = a*d+1 by simpa [pow_two] using hs.symm)
  have ht' : (t:ℤ)^2 = (b:ℤ)*c+1 := by exact_mod_cast (show t^2 = b*c+1 by simpa [pow_two] using ht.symm)
  have hu' : (u:ℤ)^2 = (b:ℤ)*d+1 := by exact_mod_cast (show u^2 = b*d+1 by simpa [pow_two] using hu.symm)
  let U : ℤ := (r:ℤ)*u
  let V : ℤ := (s:ℤ)*t
  let K : ℤ := (a:ℤ)*b*c*d
  have hu0 : 0 ≤ U := by dsimp [U]; positivity
  have hv0 : 0 ≤ V := by dsimp [V]; positivity
  have hu2 : K < U^2 := by
    dsimp [K, U]
    rw [mul_pow, hr', hu']
    have : 0 ≤ (a:ℤ)*c := by positivity
    have : 0 ≤ (b:ℤ)*d := by positivity
    nlinarith only [this, show 0 ≤ (a:ℤ)*c by positivity]
  have hv2 : K < V^2 := by
    dsimp [K, V]
    rw [mul_pow, hs', ht']
    have : 0 ≤ (a:ℤ)*d := by positivity
    have : 0 ≤ (b:ℤ)*c := by positivity
    nlinarith only [this, show 0 ≤ (a:ℤ)*d by positivity]
  have he : U^2-V^2 = ((a:ℤ)-b)*((c:ℤ)-d) := by
    dsimp [U, V]
    rw [mul_pow, mul_pow, hr', hu', hs', ht']
    ring
  have hne : U ≠ V := by
    intro huv
    have h : ((a:ℤ)-b)*((c:ℤ)-d) = 0 := by rw [← he, huv, sub_self]
    rcases mul_eq_zero.mp h with h | h
    · apply hab
      exact_mod_cast (sub_eq_zero.mp h : (a:ℤ) = b)
    · apply hcd
      exact_mod_cast (sub_eq_zero.mp h : (c:ℤ) = d)
  have hp (h : a%2 = b%2 ∨ c%2 = d%2) : U%2 = V%2 := by
    rcases h with h | h
    · -- Match the two columns, transposing the inputs of root_parity.
      have h₁ : r%2 = t%2 := root_parity (a := a) (b := b) (c := c) (d := c) h hr ht rfl
      have h₂ : s%2 = u%2 := root_parity (a := a) (b := b) (c := d) (d := d) h hs hu rfl
      dsimp [U, V]
      exact_mod_cast (show (r*u)%2 = (s*t)%2 by
        simp only [Nat.mul_mod, Nat.mod_mod, h₁, h₂]
        rw [mul_comm])
    · have h₁ : r%2 = s%2 := root_parity (a := c) (b := d) (c := a) (d := a) h
          (by simpa [mul_comm] using hr) (by simpa [mul_comm] using hs) rfl
      have h₂ : t%2 = u%2 := root_parity (a := c) (b := d) (c := b) (d := b) h
          (by simpa [mul_comm] using ht) (by simpa [mul_comm] using hu) rfl
      dsimp [U, V]
      exact_mod_cast (show (r*u)%2 = (s*t)%2 by
        simp only [Nat.mul_mod, Nat.mod_mod, h₁, h₂]
        )
  have h0 : 0 ≤ K := by dsimp [K]; positivity
  have he2 : (U^2-V^2)^2 = ((a:ℤ)-b)^2*((c:ℤ)-d)^2 := by rw [he]; ring
  by_cases h₁ : a%2 = b%2
  · by_cases h₂ : c%2 = d%2
    · rw [if_pos h₁, if_pos h₂]
      have hh := square_gap_even hu0 hv0 hu2 hv2 hne (hp (Or.inl h₁))
      rw [he2] at hh
      dsimp [K] at hh
      nlinarith only [hh]
    · rw [if_pos h₁, if_neg h₂]
      have hh := square_gap_even hu0 hv0 hu2 hv2 hne (hp (Or.inl h₁))
      rw [he2] at hh
      dsimp [K] at hh h0
      nlinarith only [hh, h0]
  · by_cases h₂ : c%2 = d%2
    · rw [if_neg h₁, if_pos h₂]
      have hh := square_gap_even hu0 hv0 hu2 hv2 hne (hp (Or.inr h₂))
      rw [he2] at hh
      dsimp [K] at hh h0
      nlinarith only [hh, h0]
    · rw [if_neg h₁, if_neg h₂]
      have hh := square_gap hu0 hv0 hu2 hv2 hne
      rw [he2] at hh
      dsimp [K] at hh
      nlinarith only [hh]

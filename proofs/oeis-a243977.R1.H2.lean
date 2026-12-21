import OMAReductions.R_oeis_a243977_R1

open OMA.S_oeis_a243977

private theorem repunit_add (m : ℕ) : repunit (m + 1) = repunit m + 10 ^ m := by
  induction m with
  | zero => decide
  | succ m ih =>
    calc
      repunit (m + 1 + 1) = 1 + 10 * repunit (m + 1) := rfl
      _ = 1 + 10 * (repunit m + 10 ^ m) := by rw [ih]
      _ = repunit (m + 1) + 10 ^ (m + 1) := by rw [repunit, pow_succ]; ring

private theorem repunit_lt (m : ℕ) : repunit m < 10 ^ m := by
  induction m with
  | zero => decide
  | succ m ih => rw [repunit, pow_succ]; omega

-- A tenth power lifts the modulus by one decimal digit and retains the coefficient 3.
private theorem lift_generator (n : ℕ) :
    ∃ t : ℕ, 71 ^ (250 * 10 ^ n) = 1 + (3 + 10 * t) * 10 ^ (n + 4) := by
  induction n with
  | zero =>
    refine ⟨71 ^ 250 / 100000, ?_⟩
    decide +kernel
  | succ n ih =>
    obtain ⟨t, ht⟩ := ih
    let q := 10 ^ (n + 2)
    let c := 3 + 10 * t
    let x := c * (100 * q)
    let P := 45 + 120*x + 210*x^2 + 252*x^3 + 210*x^4 + 120*x^5 + 45*x^6 + 10*x^7 + x^8
    have hx : (1 + x)^10 = 1 + 10*x + x^2*P := by dsimp only [P]; ring
    have hM : 10 ^ (n + 4) = 100 * q := by
      dsimp [q]
      rw [show n + 4 = n + 2 + 2 by omega, pow_add]
      ring
    have he : 250 * 10 ^ (n + 1) = (250 * 10 ^ n) * 10 := by rw [pow_succ]; ring
    have hN : 10 ^ (n + 1 + 4) = (100 * q) * 10 := by
      rw [show n + 1 + 4 = (n + 4) + 1 by omega, pow_succ, hM]
    refine ⟨t + q*c^2*P, ?_⟩
    rw [he, pow_mul, ht, hM, hN]
    change (1 + x)^10 = _
    rw [hx]
    dsimp only [x, c]
    ring

private theorem adjust (M t q : ℕ) (hM : M = 10*q) (j : ℕ) :
    ∃ r : ℕ, (1 + (3+10*t)*M)^j = 1 + (3*j+10*r)*M := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨r+t+q*(3*j+10*r)*(3+10*t), ?_⟩
    rw [pow_succ, hr, hM]
    ring

-- Starting with the suffix 1111, multiply by a suitable power of the lifted generator.
private theorem runs (n : ℕ) :
    ∃ k s : ℕ, 0 < k ∧ 71^k = repunit (n+4) + s*10^(n+4) := by
  induction n with
  | zero =>
    refine ⟨13, 71^13/10000, by decide, ?_⟩
    decide +kernel
  | succ n ih =>
    obtain ⟨k, s, hk, hs⟩ := ih
    obtain ⟨t, ht⟩ := lift_generator n
    let M := 10^(n+4)
    let q := 10^(n+3)
    let R := repunit (n+4)
    let j := 7*(11 - s%10)
    let C := s+3*j
    have hM : M = 10*q := by dsimp [M,q]; rw [pow_succ]; ring
    have hR : R = 1 + 10*repunit (n+3) := rfl
    have hC : C % 10 = 1 := by dsimp [C,j]; omega
    have hC' : C = 1 + 10*(C/10) := by omega
    obtain ⟨r, hr⟩ := adjust M t q hM j
    let u := 3*j+10*r
    let v := r + u*repunit (n+3) + u*s*q
    refine ⟨k + (250*10^n)*j, C/10 + v, by omega, ?_⟩
    have hN : 10^(n+1+4) = M*10 := by
      rw [show n+1+4 = (n+4)+1 by omega, pow_succ]
    have hrep : repunit (n+1+4) = R+M := repunit_add (n+4)
    rw [pow_add, pow_mul, hs, ht, hrep, hN]
    change (R+s*M)*(1+(3+10*t)*M)^j = _
    rw [hr]
    calc
      (R+s*M)*(1+u*M) = R + M*(C + 10*v) := by
        dsimp only [C,v,u]
        rw [hR, hM]
        ring
      _ = R + M + (C/10 + v)*(M*10) := by
        conv_lhs => rw [hC']
        ring

theorem OMA.solution : OMA.R_oeis_a243977_R1.H2 := by
  unfold OMA.R_oeis_a243977_R1.H2 a
  apply Nat.sSup_of_not_bddAbove
  rintro ⟨b, hb⟩
  obtain ⟨k, s, hk, hs⟩ := runs b
  have h : HasRun 71 (b+4) := by
    refine ⟨by omega, k, 1, hk, by decide, ?_, ?_⟩
    · rw [show b+4-1 = b+3 by omega, hs, repunit_add (b+3)]
      omega
    · rw [hs, Nat.add_mod]
      simp [Nat.mod_eq_of_lt (repunit_lt (b+4))]
  have hbound := hb h
  omega

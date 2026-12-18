import OMAReductions.R_mo_37529_R1

private def foldValue (n x : ℤ) : ℤ := min (x % (2 * n)) (2 * n - x % (2 * n))

private theorem fold_bounds (n x : ℤ) (hn : 0 < n) :
    0 ≤ foldValue n x ∧ foldValue n x ≤ n := by
  have h₀ := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have h₁ := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  unfold foldValue
  omega

private theorem fold_shift (n x : ℤ) (hn : 0 < n) :
    foldValue n (x + n) = n - foldValue n x := by
  let r := x % (2 * n)
  have hr₀ : 0 ≤ r := Int.emod_nonneg x (by omega)
  have hr₁ : r < 2 * n := Int.emod_lt_of_pos x (by omega)
  have he : (x + n) % (2 * n) = (r + n) % (2 * n) := by
    change (x + n) % (2 * n) = (x % (2 * n) + n) % (2 * n)
    rw [Int.add_emod x n, Int.add_emod (x % (2 * n)) n, Int.emod_emod]
  unfold foldValue
  rw [he]
  change min ((r + n) % (2 * n)) (2 * n - (r + n) % (2 * n)) = n - min r (2 * n - r)
  by_cases h : r < n
  · rw [Int.emod_eq_of_lt (by omega : 0 ≤ r + n) (by omega : r + n < 2 * n)]
    omega
  · have hh : (r + n) % (2 * n) = r - n := by
      rw [show r + n = r - n + 2 * n by omega, Int.add_emod_right,
        Int.emod_eq_of_lt (by omega : 0 ≤ r - n) (by omega : r - n < 2 * n)]
    rw [hh]
    omega

private theorem strip_gap (n x y : ℤ) (hn : 0 < n) (hxy : x ≤ y)
    (hne : x / (2 * n) ≠ y / (2 * n)) :
    2 * n - x % (2 * n) + y % (2 * n) ≤ y - x := by
  have hq := Int.ediv_le_ediv (c := 2 * n) (by omega : 0 < 2 * n) hxy
  have hq' : x / (2 * n) + 1 ≤ y / (2 * n) := by omega
  have hm := mul_le_mul_of_nonneg_left hq' (by omega : 0 ≤ 2 * n)
  rw [mul_add, mul_one] at hm
  have hx := Int.mul_ediv_add_emod x (2 * n)
  have hy := Int.mul_ediv_add_emod y (2 * n)
  omega

private theorem lipschitz_ordered (n x y : ℤ) (hn : 0 < n) (hxy : x ≤ y) :
    (foldValue n x - foldValue n y).natAbs ≤ (x - y).natAbs := by
  have h₀ := Int.emod_nonneg x (by omega : 2 * n ≠ 0)
  have h₁ := Int.emod_lt_of_pos x (by omega : 0 < 2 * n)
  have h₂ := Int.emod_nonneg y (by omega : 2 * n ≠ 0)
  have h₃ := Int.emod_lt_of_pos y (by omega : 0 < 2 * n)
  by_cases h : x / (2 * n) = y / (2 * n)
  · have hx := Int.mul_ediv_add_emod x (2 * n)
    have hy := Int.mul_ediv_add_emod y (2 * n)
    rw [h] at hx
    unfold foldValue
    omega
  · have hg := strip_gap n x y hn hxy h
    unfold foldValue
    omega

private theorem same_strip_ordered (n x y l : ℤ) (hn : 0 < n) (hxy : x ≤ y)
    (hd : (x - y).natAbs < l.toNat) (hx : l ≤ foldValue n x) :
    x / (2 * n) = y / (2 * n) := by
  by_contra h
  have hg := strip_gap n x y hn hxy h
  have hy := Int.emod_nonneg y (by omega : 2 * n ≠ 0)
  unfold foldValue at hx
  omega

private theorem same_strip (n x y l : ℤ) (hn : 0 < n)
    (hd : (x - y).natAbs < l.toNat) (hx : l ≤ foldValue n x) (hy : l ≤ foldValue n y) :
    x / (2 * n) = y / (2 * n) := by
  rcases le_total x y with h | h
  · exact same_strip_ordered n x y l hn h hd hx
  · exact (same_strip_ordered n y x l hn h (by omega) hy).symm

theorem OMA.solution : OMA.R_mo_37529_R1.H2 := by
  intro lam N hlam hN
  have hn : (0 : ℤ) < (N : ℤ) := by omega
  let f : ℤ → Fin (N + 1) := fun x => ⟨(foldValue N x).toNat, by
    have hb := fold_bounds N x hn
    omega⟩
  have hf (x : ℤ) : ((f x).val : ℤ) = foldValue N x := by
    exact Int.toNat_of_nonneg (fold_bounds N x hn).1
  refine ⟨f, ?_, ?_⟩
  · intro x y
    rw [hf, hf]
    rcases le_total x y with h | h
    · exact lipschitz_ordered N x y hn h
    · have hp := lipschitz_ordered N y x hn h
      omega
  · intro x y hd
    refine ⟨?_, ?_⟩
    · intro hx hy
      have hfx := hf x
      have hfy := hf y
      exact same_strip N x y lam hn (by omega) (by omega) (by omega)
    · intro hx hy
      have hx' := fold_shift N x hn
      have hy' := fold_shift N y hn
      have hfx := hf x
      have hfy := hf y
      exact same_strip N (x + N) (y + N) lam hn (by omega) (by omega) (by omega)

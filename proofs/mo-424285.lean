import OMAStatements.S_mo_424285

open OMA.S_mo_424285
open Finset
open scoped BigOperators

private theorem moment {k : ℕ} (g : Fin k → ℝ)
    (hz : ∑ a, g a = 0) (hb : ∀ a, (g a)^2 ≤ 1) (n : ℕ) :
    ∑ x : Fin n → Fin k, (∑ i, g (x i))^2 ≤ (n : ℝ) * (k : ℝ)^n := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n+1) => Fin k)
    have he : (∑ x : Fin (n+1) → Fin k, (∑ i, g (x i))^2) =
        ∑ p : Fin k × (Fin n → Fin k), (g p.1 + ∑ i, g (p.2 i))^2 := by
      symm
      apply Fintype.sum_equiv e
      intro p
      simp [e, Fin.sum_univ_succ]
    rw [he, Fintype.sum_prod_type_right]
    have hinner (v : ℝ) : ∑ a : Fin k, (g a + v)^2 ≤ (k : ℝ) + k * v^2 := by
      calc
        _ = (∑ a : Fin k, (g a)^2) + 2 * v * (∑ a : Fin k, g a) + k * v^2 := by
          simp_rw [show ∀ a : Fin k, (g a + v)^2 = (g a)^2 + 2*v*g a + v^2 by intro a; ring,
            sum_add_distrib, ← mul_sum]
          simp
        _ ≤ _ := by
          rw [hz, mul_zero, add_zero]
          have h := sum_le_sum (s := (univ : Finset (Fin k))) (fun a _ => hb a)
          simpa using add_le_add_right h ((k : ℝ) * v^2)
    calc
      _ ≤ ∑ x : Fin n → Fin k, ((k : ℝ) + k * (∑ i, g (x i))^2) :=
        sum_le_sum fun x _ => hinner _
      _ = (k : ℝ)^n * k + k * (∑ x : Fin n → Fin k, (∑ i, g (x i))^2) := by
        rw [sum_add_distrib, ← mul_sum]
        simp [Fintype.card_pi]
      _ ≤ (n : ℝ) * k^n * k + k^n * k := by nlinarith [mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg k)]
      _ = _ := by push_cast; ring

theorem OMA.solution : type_of% @OMA.S_mo_424285.main := by
  classical
  refine ⟨1/12, by norm_num, ?_⟩
  intro k n hk hn
  let z : Fin k := ⟨0, by omega⟩
  let u : Fin k := ⟨1, by omega⟩
  have hzu : u ≠ z := by intro h; have := congrArg Fin.val h; simp [u,z] at this
  let p : ℝ := 1 / k
  have hk' : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hp : 0 ≤ p ∧ p ≤ 1 := ⟨by positivity, by dsimp [p]; rw [div_le_one hk']; exact_mod_cast (show 1 ≤ k by omega)⟩
  let g : Fin k → ℝ := fun a => (if a = z then 1 else 0) - p
  have hz : ∑ a, g a = 0 := by
    simp [g, sum_sub_distrib]
    dsimp [p]
    field_simp <;> norm_num
  have hb : ∀ a, (g a)^2 ≤ 1 := by
    intro a
    dsimp [g]
    split <;> nlinarith [sq_nonneg p, mul_nonneg hp.1 (sub_nonneg.mpr hp.2)]
  let cnt : (Fin n → Fin k) → ℕ := fun x => (fiber x z).card
  let m : ℝ := n * p
  have hm (x : Fin n → Fin k) : ∑ i, g (x i) = (cnt x : ℝ) - m := by
    simp [g, sum_sub_distrib, cnt, fiber, m, Finset.sum_boole]
  have hv := moment g hz hb n
  simp_rw [hm] at hv
  let r := Real.sqrt n
  have hr : 0 < r := Real.sqrt_pos.2 (by exact_mod_cast (show 0 < n by omega))
  have hr2 : r^2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
  have hr1 : 1 ≤ r := by nlinarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  let t := Finset.Icc ⌊m - 2*r⌋ ⌊m + 2*r⌋
  have ht : t.Nonempty := by
    apply Finset.nonempty_Icc.mpr
    exact Int.floor_le_floor (by linarith)
  have htc : (t.card : ℝ) ≤ 6*r := by
    have he := Int.card_Icc_of_le (a := ⌊m-2*r⌋) (b := ⌊m+2*r⌋)
      (by have := Int.floor_le_floor (show m-2*r ≤ m+2*r by linarith); omega)
    have he' : (t.card : ℝ) = (⌊m+2*r⌋ : ℤ) + 1 - (⌊m-2*r⌋ : ℤ) := by exact_mod_cast he
    linarith [Int.floor_le (m+2*r), Int.lt_floor_add_one (m-2*r)]
  let w : (Fin n → Fin k) → ℝ := fun x => 1 - ((cnt x : ℝ) - m)^2 / (2*n)
  have hn' : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hw (x) : w x ≤ 1 := by dsimp [w]; exact sub_le_self _ (by positivity)
  have hnon (y : ℤ) (hy : y ∉ t) :
      ∑ x ∈ (univ : Finset (Fin n → Fin k)) with (cnt x : ℤ) = y, w x ≤ 0 := by
    apply sum_nonpos
    intro x hx
    have hxy := (mem_filter.mp hx).2
    have h : (y : ℝ) < m - 2*r ∨ m + 2*r < (y : ℝ) := by
      simp only [t, mem_Icc, not_and_or, not_le] at hy
      rcases hy with h | h
      · left
        exact (Int.cast_lt.mpr h).trans_le (Int.floor_le _)
      · right
        have hh : ⌊m+2*r⌋ + 1 ≤ y := by omega
        exact (Int.lt_floor_add_one _).trans_le (by exact_mod_cast hh)
    have hxy' : (cnt x : ℝ) = (y : ℝ) := by exact_mod_cast hxy
    dsimp [w]
    rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < (2:ℝ)*n), hxy']
    rcases h with h | h <;> nlinarith
  have hsum : (k : ℝ)^n / 2 ≤ ∑ x, w x := by
    dsimp [w]
    rw [sum_sub_distrib, ← sum_div]
    simp [Fintype.card_pi]
    have := (div_le_div_of_nonneg_right hv (show 0 ≤ (2:ℝ)*n by positivity))
    rw [show (n:ℝ)*k^n/(2*n) = k^n/2 by field_simp] at this
    linarith
  let b : ℝ := (1/12) * (k : ℝ)^n / r
  have hb' : t.card • b ≤ ∑ x, w x := by
    rw [nsmul_eq_mul]
    apply le_trans (mul_le_mul_of_nonneg_right htc (by dsimp [b]; positivity))
    apply le_trans _ hsum
    dsimp [b]
    field_simp
    <;> ring_nf <;> linarith
  obtain ⟨y, hy, hlarge⟩ := Finset.exists_le_sum_fiber_of_sum_fiber_nonpos_of_nsmul_le_sum hnon ht hb'
  let S : Fin k → Set (Finset (Fin n)) := fun j => if j = z then {s | (s.card : ℤ) = y} else Set.univ
  have hset : prodSet S = {x | (cnt x : ℤ) = y} := by
    ext x
    constructor
    · intro hx
      have := hx z
      simpa [S, cnt] using this
    · intro hx j
      by_cases hj : j = z
      · subst j; simpa [S, cnt] using hx
      · simp [S, hj]
  refine ⟨S, ?_, ?_⟩
  · rw [hset]
    rintro ⟨W, f, ⟨i, hi⟩, h⟩
    have he : (cnt (fun l => if l ∈ W then z else f l) : ℤ) =
        (cnt (fun l => if l ∈ W then u else f l) : ℤ) := (h z).trans (h u).symm
    have hlt : cnt (fun l => if l ∈ W then u else f l) <
        cnt (fun l => if l ∈ W then z else f l) := by
      apply card_lt_card
      apply Finset.ssubset_iff_subset_ne.mpr
      constructor
      · intro l hl
        simp [cnt, fiber] at hl ⊢
        split_ifs at hl ⊢ <;> simp_all
      · intro heq
        have hmem : i ∈ fiber (fun l => if l ∈ W then z else f l) z := by simp [fiber, hi]
        have hnot : i ∉ fiber (fun l => if l ∈ W then u else f l) z := by simp [fiber, hi, hzu]
        exact hnot (heq.symm ▸ hmem)
    exact (ne_of_lt (show (cnt (fun l => if l ∈ W then u else f l) : ℤ) <
      (cnt (fun l => if l ∈ W then z else f l) : ℤ) by exact_mod_cast hlt)) he.symm
  · rw [hset, Set.ncard_eq_toFinset_card]
    apply le_trans hlarge
    calc
      _ ≤ ∑ x ∈ (univ : Finset (Fin n → Fin k)) with (cnt x : ℤ) = y, (1 : ℝ) :=
        sum_le_sum fun x _ => hw x
      _ = _ := by
        simp

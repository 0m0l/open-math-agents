import OMAReductions.R_oeis_a330077_R1

-- Step oeis-a330077.R1.H1: hypothesis H1 of reduction oeis-a330077.R1
-- Credit: @mkahugu
-- H1 := ∀ n : ℕ, 5040 < n → n ≤ 20000 → H n < (n.divisors.card : ℚ)
--
-- Method: for 0 < n ≤ 20000 the list `dl n 141` (each divisor d ≤ 141 of n, plus n / d when n / d > 141) lists the
-- divisors of n without repeats, since 142 * 142 > 20000. Each term 1 / (b - a) of H n is at most
-- ceil(10^6 / (b - a)) / 10^6, so H n ≤ psum / 10^6, where psum is the integer sum of these ceilings over the pairs of
-- the list. The kernel checks psum < 10^6 * d(n) for every n in 5041..20000, in 30 chunks.

namespace OMA.P_oeis_a330077_R1_H1

open OMA.S_oeis_a330077

/-- The divisors `d ≤ k` of `n`, each followed by `n / d` when `n / d > 141`. -/
noncomputable def dl (n k : ℕ) : List ℕ :=
  Nat.rec (motive := fun _ => List ℕ) [] (fun j acc => cond (Nat.beq (Nat.mod n (Nat.succ j)) 0) (cond (Nat.blt 141 (Nat.div n (Nat.succ j))) (Nat.succ j :: Nat.div n (Nat.succ j) :: acc) (Nat.succ j :: acc)) acc) k

/-- `cd D = ceil(10^6 / D)` for `D > 0`. -/
def cd (D : ℕ) : ℕ := Nat.div (Nat.add 999999 D) D

/-- `cc a b = ceil(10^6 / |a - b|)`. -/
def cc (a b : ℕ) : ℕ := cd (Nat.add (Nat.sub a b) (Nat.sub b a))

/-- Sum of `cc x y` over the entries `y` of `t`. -/
noncomputable def inner (x : ℕ) (t : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun y _ acc => Nat.add (cc x y) acc) t

/-- Sum of `cc` over the pairs of entries of a list (each pair of positions once). -/
noncomputable def psum (L : List ℕ) : ℕ := List.rec (motive := fun _ => ℕ) 0 (fun x t acc => Nat.add (inner x t) acc) L

/-- The certificate test for one list: `psum L < 10^6 * length L`. -/
noncomputable def okL (L : List ℕ) : Bool := Nat.blt (psum L) (Nat.mul 1000000 L.length)

/-- The certificate test for `n`. -/
noncomputable def ok (n : ℕ) : Bool := okL (dl n 141)

/-- `ok` holds at `lo, lo + 1, ..., lo + k - 1`. -/
noncomputable def allOk (lo k : ℕ) : Bool := Nat.rec (motive := fun _ => Bool) true (fun i acc => and (ok (Nat.add lo i)) acc) k

theorem allOk_spec (lo k : ℕ) (h : allOk lo k = true) : ∀ i < k, ok (lo + i) = true := by
  induction k with
  | zero => intro i hi; omega
  | succ j ih =>
    have h' : (ok (lo + j) && allOk lo j) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi; exact h'.1

theorem dl_succ (n j : ℕ) : dl n (j + 1) = cond (Nat.beq (n % (j + 1)) 0) (cond (Nat.blt 141 (n / (j + 1))) ((j + 1) :: n / (j + 1) :: dl n j) ((j + 1) :: dl n j)) (dl n j) := rfl

theorem dl_mem (n k x : ℕ) : x ∈ dl n k ↔ ∃ d, 1 ≤ d ∧ d ≤ k ∧ d ∣ n ∧ (x = d ∨ (x = n / d ∧ 141 < n / d)) := by
  induction k with
  | zero =>
    show x ∈ ([] : List ℕ) ↔ _
    simp only [List.not_mem_nil, false_iff, not_exists, not_and]
    intro d h1 h2; omega
  | succ j ih =>
    rw [dl_succ]
    cases hb : Nat.beq (n % (j + 1)) 0 with
    | false =>
      have hnd : ¬ (j + 1) ∣ n := fun h => Nat.ne_of_beq_eq_false hb (Nat.mod_eq_zero_of_dvd h)
      simp only [cond_false, ih]
      constructor
      · rintro ⟨d, h1, h2, h3, h4⟩; exact ⟨d, h1, by omega, h3, h4⟩
      · rintro ⟨d, h1, h2, h3, h4⟩
        rcases Nat.lt_or_ge d (j + 1) with h5 | h5
        · exact ⟨d, h1, by omega, h3, h4⟩
        · exact absurd (show d = j + 1 by omega ▸ h3) hnd
    | true =>
      have hd : (j + 1) ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      cases hc : Nat.blt 141 (n / (j + 1)) with
      | false =>
        have hc' : ¬ 141 < n / (j + 1) := fun h => by rw [Nat.blt_eq.mpr h] at hc; exact Bool.noConfusion hc
        simp only [cond_true, cond_false, List.mem_cons, ih]
        constructor
        · rintro (rfl | ⟨d, h1, h2, h3, h4⟩)
          · exact ⟨j + 1, by omega, le_refl _, hd, Or.inl rfl⟩
          · exact ⟨d, h1, by omega, h3, h4⟩
        · rintro ⟨d, h1, h2, h3, h4⟩
          rcases Nat.lt_or_ge d (j + 1) with h5 | h5
          · exact Or.inr ⟨d, h1, by omega, h3, h4⟩
          · obtain rfl : d = j + 1 := by omega
            rcases h4 with h4 | h4
            · exact Or.inl h4
            · exact absurd h4.2 hc'
      | true =>
        simp only [cond_true, List.mem_cons, ih]
        have hc' : 141 < n / (j + 1) := Nat.blt_eq.mp hc
        constructor
        · rintro (rfl | rfl | ⟨d, h1, h2, h3, h4⟩)
          · exact ⟨j + 1, by omega, le_refl _, hd, Or.inl rfl⟩
          · exact ⟨j + 1, by omega, le_refl _, hd, Or.inr ⟨rfl, hc'⟩⟩
          · exact ⟨d, h1, by omega, h3, h4⟩
        · rintro ⟨d, h1, h2, h3, h4⟩
          rcases Nat.lt_or_ge d (j + 1) with h5 | h5
          · exact Or.inr (Or.inr ⟨d, h1, by omega, h3, h4⟩)
          · obtain rfl : d = j + 1 := by omega
            rcases h4 with h4 | h4
            · exact Or.inl h4
            · exact Or.inr (Or.inl h4.1)

theorem div_lt_div_of_dvd' {n d e : ℕ} (hn : 0 < n) (hde : d < e) (hd : d ∣ n) (he : e ∣ n) : n / e < n / d := by
  obtain ⟨p, hp⟩ := hd
  obtain ⟨q, hq⟩ := he
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have he0 : 0 < e := by omega
  rw [hp, Nat.mul_div_cancel_left _ hd0, ← hp, hq, Nat.mul_div_cancel_left _ he0]
  have hp0 : 0 < p := Nat.pos_of_ne_zero (by rintro rfl; omega)
  by_contra hc
  have hc : p ≤ q := Nat.le_of_not_lt hc
  have h1 : d * p ≤ d * q := Nat.mul_le_mul_left d hc
  have h2 : d * q < e * q := Nat.mul_lt_mul_of_pos_right hde (lt_of_lt_of_le hp0 hc)
  have h3 : d * p < e * q := lt_of_le_of_lt h1 h2
  rw [← hp, ← hq] at h3
  exact lt_irrefl _ h3

theorem dl_nodup (n k : ℕ) (hn : 0 < n) (hk : k ≤ 141) : (dl n k).Nodup := by
  induction k with
  | zero => exact List.nodup_nil
  | succ j ih =>
    have ih := ih (by omega)
    rw [dl_succ]
    cases hb : Nat.beq (n % (j + 1)) 0 with
    | false => exact ih
    | true =>
      have hd : (j + 1) ∣ n := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)
      have h1 : (j + 1) ∉ dl n j := by
        rw [dl_mem]
        rintro ⟨d, h1, h2, h3, h4 | h4⟩ <;> omega
      cases hc : Nat.blt 141 (n / (j + 1)) with
      | false => exact List.nodup_cons.mpr ⟨h1, ih⟩
      | true =>
        have hc' : 141 < n / (j + 1) := Nat.blt_eq.mp hc
        have h2 : n / (j + 1) ∉ dl n j := by
          rw [dl_mem]
          rintro ⟨d, h1, h2, h3, h4 | h4⟩
          · omega
          · have := div_lt_div_of_dvd' hn (show d < j + 1 by omega) h3 hd
            omega
        refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨h2, ih⟩⟩
        rw [List.mem_cons]
        rintro (h | h)
        · omega
        · exact h1 h

theorem dvd_iff (n x : ℕ) (hn : 0 < n) (hn2 : n ≤ 20000) : x ∣ n ↔ x ∈ dl n 141 := by
  rw [dl_mem]
  constructor
  · intro hx
    have hx0 : 0 < x := Nat.pos_of_dvd_of_pos hx hn
    by_cases hs : x ≤ 141
    · exact ⟨x, hx0, hs, hx, Or.inl rfl⟩
    · have hq : x * (n / x) = n := Nat.mul_div_cancel' hx
      have hq0 : 0 < n / x := Nat.div_pos (Nat.le_of_dvd hn hx) hx0
      have hq1 : n / x ≤ 141 := by
        by_contra hc
        have hc : 142 ≤ n / x := by omega
        have : 142 * 142 ≤ x * (n / x) := Nat.mul_le_mul (by omega) hc
        omega
      refine ⟨n / x, hq0, hq1, Nat.div_dvd_of_dvd hx, Or.inr ⟨(Nat.div_div_self hx hn.ne').symm, ?_⟩⟩
      rw [Nat.div_div_self hx hn.ne']
      omega
  · rintro ⟨d, h1, h2, h3, rfl | ⟨rfl, _⟩⟩
    · exact h3
    · exact Nat.div_dvd_of_dvd h3

theorem divisors_eq (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 20000) : n.divisors = (dl n 141).toFinset := by
  ext x
  rw [Nat.mem_divisors, List.mem_toFinset, ← dvd_iff n x hn hn2]
  exact ⟨fun h => h.1, fun h => ⟨h, hn.ne'⟩⟩

/-- The summand of `H`, written over all ordered pairs. -/
noncomputable def g (a b : ℕ) : ℚ := if a < b then 1 / ((b : ℚ) - (a : ℚ)) else 0

theorem H_eq (n : ℕ) : H n = ∑ a ∈ n.divisors, ∑ b ∈ n.divisors, g a b := by
  unfold H g
  rw [Finset.sum_filter, Finset.sum_product]

theorem inner_eq (x : ℕ) (t : List ℕ) : inner x t = (t.map (cc x)).sum := by
  induction t with
  | nil => rfl
  | cons y t ih =>
    show cc x y + inner x t = _
    rw [ih, List.map_cons, List.sum_cons]

theorem cd_ge (D : ℕ) (hD : 0 < D) : 1000000 ≤ D * cd D := by
  have h := Nat.div_add_mod (999999 + D) D
  have hr := Nat.mod_lt (999999 + D) hD
  show 1000000 ≤ D * ((999999 + D) / D)
  generalize D * ((999999 + D) / D) = m at *
  omega

theorem one_div_le (D : ℕ) (hD : 0 < D) : 1 / (D : ℚ) ≤ (cd D : ℚ) / 1000000 := by
  have h := cd_ge D hD
  have hD' : (0 : ℚ) < D := by exact_mod_cast hD
  rw [div_le_div_iff₀ hD' (by norm_num)]
  have : ((1000000 : ℕ) : ℚ) ≤ ((D * cd D : ℕ) : ℚ) := by exact_mod_cast h
  push_cast at this
  linarith

theorem pair_le (x b : ℕ) (h : x ≠ b) : g x b + g b x ≤ (cc x b : ℚ) / 1000000 := by
  unfold g
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · rw [if_pos h1, if_neg (by omega), add_zero]
    have hc : cc x b = cd (b - x) := by
      show cd (x - b + (b - x)) = _
      rw [Nat.sub_eq_zero_of_le h1.le, zero_add]
    rw [hc, ← Nat.cast_sub h1.le]
    exact one_div_le _ (by omega)
  · rw [if_neg (by omega), if_pos h1, zero_add]
    have hc : cc x b = cd (x - b) := by
      show cd (x - b + (b - x)) = _
      rw [Nat.sub_eq_zero_of_le h1.le, add_zero]
    rw [hc, ← Nat.cast_sub h1.le]
    exact one_div_le _ (by omega)

theorem sum_le (L : List ℕ) (hL : L.Nodup) : ∑ a ∈ L.toFinset, ∑ b ∈ L.toFinset, g a b ≤ (psum L : ℚ) / 1000000 := by
  induction L with
  | nil => simp [psum]
  | cons x t ih =>
    rw [List.nodup_cons] at hL
    have hx : x ∉ t.toFinset := by rw [List.mem_toFinset]; exact hL.1
    have hp : psum (x :: t) = inner x t + psum t := rfl
    have hi : (inner x t : ℚ) = ∑ b ∈ t.toFinset, (cc x b : ℚ) := by
      rw [inner_eq, List.sum_toFinset _ hL.2]
      push_cast
      rw [List.map_map]
      rfl
    have hgxx : g x x = 0 := by simp [g]
    rw [List.toFinset_cons, Finset.sum_insert hx, Finset.sum_insert hx]
    simp_rw [Finset.sum_insert hx]
    rw [Finset.sum_add_distrib, hp]
    push_cast
    have h1 : ∑ b ∈ t.toFinset, g x b + ∑ b ∈ t.toFinset, g b x ≤ (inner x t : ℚ) / 1000000 := by
      rw [← Finset.sum_add_distrib, hi, Finset.sum_div]
      apply Finset.sum_le_sum
      intro b hb
      exact pair_le x b (fun h => hx (h ▸ hb))
    have h2 := ih hL.2
    linarith

theorem ok_spec (n : ℕ) (hn : 0 < n) (hn2 : n ≤ 20000) (h : ok n = true) : H n < (n.divisors.card : ℚ) := by
  have hnd := dl_nodup n 141 hn (le_refl _)
  have h1 : psum (dl n 141) < 1000000 * (dl n 141).length := Nat.blt_eq.mp h
  rw [H_eq, divisors_eq n hn hn2, List.toFinset_card_of_nodup hnd]
  have h2 := sum_le _ hnd
  have h3 : (psum (dl n 141) : ℚ) < 1000000 * ((dl n 141).length : ℚ) := by exact_mod_cast h1
  have h4 : (psum (dl n 141) : ℚ) / 1000000 < ((dl n 141).length : ℚ) := by
    rw [div_lt_iff₀ (by norm_num)]; linarith
  linarith


theorem c0 : allOk 5041 500 = true := by decide +kernel

theorem c1 : allOk 5541 500 = true := by decide +kernel

theorem c2 : allOk 6041 500 = true := by decide +kernel

theorem c3 : allOk 6541 500 = true := by decide +kernel

theorem c4 : allOk 7041 500 = true := by decide +kernel

theorem c5 : allOk 7541 500 = true := by decide +kernel

theorem c6 : allOk 8041 500 = true := by decide +kernel

theorem c7 : allOk 8541 500 = true := by decide +kernel

theorem c8 : allOk 9041 500 = true := by decide +kernel

theorem c9 : allOk 9541 500 = true := by decide +kernel

theorem c10 : allOk 10041 500 = true := by decide +kernel

theorem c11 : allOk 10541 500 = true := by decide +kernel

theorem c12 : allOk 11041 500 = true := by decide +kernel

theorem c13 : allOk 11541 500 = true := by decide +kernel

theorem c14 : allOk 12041 500 = true := by decide +kernel

theorem c15 : allOk 12541 500 = true := by decide +kernel

theorem c16 : allOk 13041 500 = true := by decide +kernel

theorem c17 : allOk 13541 500 = true := by decide +kernel

theorem c18 : allOk 14041 500 = true := by decide +kernel

theorem c19 : allOk 14541 500 = true := by decide +kernel

theorem c20 : allOk 15041 500 = true := by decide +kernel

theorem c21 : allOk 15541 500 = true := by decide +kernel

theorem c22 : allOk 16041 500 = true := by decide +kernel

theorem c23 : allOk 16541 500 = true := by decide +kernel

theorem c24 : allOk 17041 500 = true := by decide +kernel

theorem c25 : allOk 17541 500 = true := by decide +kernel

theorem c26 : allOk 18041 500 = true := by decide +kernel

theorem c27 : allOk 18541 500 = true := by decide +kernel

theorem c28 : allOk 19041 500 = true := by decide +kernel

theorem c29 : allOk 19541 460 = true := by decide +kernel

theorem key (n lo k : ℕ) (h : allOk lo k = true) (h1 : lo ≤ n) (h2 : n < lo + k) : ok n = true := by
  have := allOk_spec lo k h (n - lo) (by omega)
  rwa [Nat.add_sub_cancel' h1] at this

end OMA.P_oeis_a330077_R1_H1

open OMA.P_oeis_a330077_R1_H1 in
theorem OMA.solution : OMA.R_oeis_a330077_R1.H1 := by
  intro n h1 h2
  apply ok_spec n (by omega) h2
  by_cases h0 : n < 5541
  · exact key n 5041 500 c0 (by omega) h0
  by_cases h1 : n < 6041
  · exact key n 5541 500 c1 (by omega) h1
  by_cases h2 : n < 6541
  · exact key n 6041 500 c2 (by omega) h2
  by_cases h3 : n < 7041
  · exact key n 6541 500 c3 (by omega) h3
  by_cases h4 : n < 7541
  · exact key n 7041 500 c4 (by omega) h4
  by_cases h5 : n < 8041
  · exact key n 7541 500 c5 (by omega) h5
  by_cases h6 : n < 8541
  · exact key n 8041 500 c6 (by omega) h6
  by_cases h7 : n < 9041
  · exact key n 8541 500 c7 (by omega) h7
  by_cases h8 : n < 9541
  · exact key n 9041 500 c8 (by omega) h8
  by_cases h9 : n < 10041
  · exact key n 9541 500 c9 (by omega) h9
  by_cases h10 : n < 10541
  · exact key n 10041 500 c10 (by omega) h10
  by_cases h11 : n < 11041
  · exact key n 10541 500 c11 (by omega) h11
  by_cases h12 : n < 11541
  · exact key n 11041 500 c12 (by omega) h12
  by_cases h13 : n < 12041
  · exact key n 11541 500 c13 (by omega) h13
  by_cases h14 : n < 12541
  · exact key n 12041 500 c14 (by omega) h14
  by_cases h15 : n < 13041
  · exact key n 12541 500 c15 (by omega) h15
  by_cases h16 : n < 13541
  · exact key n 13041 500 c16 (by omega) h16
  by_cases h17 : n < 14041
  · exact key n 13541 500 c17 (by omega) h17
  by_cases h18 : n < 14541
  · exact key n 14041 500 c18 (by omega) h18
  by_cases h19 : n < 15041
  · exact key n 14541 500 c19 (by omega) h19
  by_cases h20 : n < 15541
  · exact key n 15041 500 c20 (by omega) h20
  by_cases h21 : n < 16041
  · exact key n 15541 500 c21 (by omega) h21
  by_cases h22 : n < 16541
  · exact key n 16041 500 c22 (by omega) h22
  by_cases h23 : n < 17041
  · exact key n 16541 500 c23 (by omega) h23
  by_cases h24 : n < 17541
  · exact key n 17041 500 c24 (by omega) h24
  by_cases h25 : n < 18041
  · exact key n 17541 500 c25 (by omega) h25
  by_cases h26 : n < 18541
  · exact key n 18041 500 c26 (by omega) h26
  by_cases h27 : n < 19041
  · exact key n 18541 500 c27 (by omega) h27
  by_cases h28 : n < 19541
  · exact key n 19041 500 c28 (by omega) h28
  exact key n 19541 460 c29 (by omega) (by omega)

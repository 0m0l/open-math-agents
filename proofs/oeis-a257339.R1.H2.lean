import OMAReductions.R_oeis_a257339_R1

-- Step oeis-a257339.R1.H2: hypothesis H2 of reduction oeis-a257339.R1
-- Credit: @Cameron-Lyons
-- H2 := ∀ a : ℕ → ℕ, a 0 = 1 → (∀ n : ℕ, 0 < n → IsLeast {v : ℕ | Eligible a n v} (a n)) → ∀ q e : ℕ, q.Prime → 0 < e → ∃ n : ℕ, a n = q ^ e

namespace OeisA257339H2Proof

open OMA.S_oeis_a257339

private def radius (p : ℤ × ℤ) : ℕ :=
  max p.1.natAbs p.2.natAbs

private def idxZ (x y : ℤ) : ℤ :=
  let r : ℤ := max |x| |y|
  if r = 0 then 0
  else if x = r ∧ y < r then (2 * r - 1) ^ 2 + (r - 1 - y)
  else if y = -r ∧ x < r then (2 * r - 1) ^ 2 + 2 * r - 1 + (r - x)
  else if x = -r ∧ -r < y then (2 * r - 1) ^ 2 + 4 * r - 1 + (y + r)
  else (2 * r - 1) ^ 2 + 6 * r - 1 + (x + r)

private lemma idxZ_next (x y : ℤ) :
    idxZ (nextPosition x y).1 (nextPosition x y).2 = idxZ x y + 1 := by
  unfold nextPosition idxZ
  by_cases h1 : 0 < x ∧ -x < y ∧ y < x
  · rw [if_pos h1]
    have hr1 : max |x| |y| = x := by
      rw [abs_of_pos h1.1, max_eq_left]
      rw [abs_le]
      omega
    have hr2 : max |x| |y - 1| = x := by
      rw [abs_of_pos h1.1, max_eq_left]
      rw [abs_le]
      omega
    dsimp only
    rw [hr1, hr2]
    split_ifs <;> omega
  · rw [if_neg h1]
    by_cases h2 : y < 0 ∧ y < x ∧ x ≤ -y
    · rw [if_pos h2]
      have hr1 : max |x| |y| = -y := by
        rw [abs_of_neg h2.1, max_eq_right]
        rw [abs_le]
        omega
      have hr2 : max |x - 1| |y| = -y := by
        rw [abs_of_neg h2.1, max_eq_right]
        rw [abs_le]
        omega
      dsimp only
      rw [hr1, hr2]
      split_ifs <;> omega
    · rw [if_neg h2]
      by_cases h3 : x < 0 ∧ x ≤ y ∧ y < -x
      · rw [if_pos h3]
        have hr1 : max |x| |y| = -x := by
          rw [abs_of_neg h3.1, max_eq_left]
          rw [abs_le]
          omega
        have hr2 : max |x| |y + 1| = -x := by
          rw [abs_of_neg h3.1, max_eq_left]
          rw [abs_le]
          omega
        dsimp only
        rw [hr1, hr2]
        split_ifs <;> omega
      · rw [if_neg h3]
        by_cases h0 : x = 0 ∧ y = 0
        · rcases h0 with ⟨rfl, rfl⟩
          norm_num
        · have hypos : 0 < y := by
            by_contra hy
            push Not at hy
            by_cases hx0 : 0 < x
            · by_cases hxy : y = -x
              · exact h2 ⟨by omega, by omega, by omega⟩
              · by_cases hlt : -x < y
                · exact h1 ⟨hx0, hlt, by omega⟩
                · exact h2 ⟨by omega, by omega, by omega⟩
            · by_cases hxneg : x < 0
              · by_cases hxy : x ≤ y
                · exact h3 ⟨hxneg, hxy, by omega⟩
                · exact h2 ⟨by omega, by omega, by omega⟩
              · have hx0' : x = 0 := by omega
                have hyneg : y < 0 := by omega
                exact h2 ⟨hyneg, by omega, by omega⟩
          have hxy_le : -y ≤ x ∧ x ≤ y := by
            constructor
            · by_contra hlt
              exact h3 ⟨by omega, by omega, by omega⟩
            · by_contra hgt
              exact h1 ⟨by omega, by omega, by omega⟩
          have hr1 : max |x| |y| = y := by
            rw [abs_of_pos hypos, max_eq_right]
            rw [abs_le]
            omega
          by_cases hcorner : x = y
          · subst hcorner
            have hr2 : max |x + 1| |x| = x + 1 := by
              rw [abs_of_pos (by omega : 0 < x + 1), abs_of_pos hypos, max_eq_left (by omega)]
            dsimp only
            rw [hr1, hr2]
            split_ifs <;> first | (exfalso; omega) | nlinarith
          · have hr2 : max |x + 1| |y| = y := by
              rw [abs_of_pos hypos, max_eq_right]
              rw [abs_le]
              omega
            dsimp only
            rw [hr1, hr2]
            split_ifs <;> omega

private lemma idxZ_position (n : ℕ) :
    idxZ (position n).1 (position n).2 = (n : ℤ) := by
  induction n with
  | zero =>
    simp [position, idxZ]
  | succ n ih =>
    change idxZ (nextPosition (position n).1 (position n).2).1
      (nextPosition (position n).1 (position n).2).2 = (n + 1 : ℕ)
    rw [idxZ_next, ih]
    push_cast
    ring

private lemma idxZ_le_sq (x y : ℤ) :
    idxZ x y ≤ (2 * (radius (x, y) : ℤ) + 1) ^ 2 := by
  unfold idxZ radius
  have hr : max |x| |y| = ((max x.natAbs y.natAbs : ℕ) : ℤ) := by
    rw [Nat.cast_max, Int.natCast_natAbs, Int.natCast_natAbs]
  dsimp only
  rw [hr]
  set r : ℤ := ((max x.natAbs y.natAbs : ℕ) : ℤ)
  have hx : |x| ≤ r := by
    rw [← hr]
    exact le_max_left _ _
  have hy : |y| ≤ r := by
    rw [← hr]
    exact le_max_right _ _
  have hxb := abs_le.mp hx
  have hyb := abs_le.mp hy
  have hr0 : 0 ≤ r := le_trans (abs_nonneg x) hx
  split_ifs <;> nlinarith

private lemma radius_triangle {u v : ℤ × ℤ} (h : Adjacent u v) :
    radius v ≤ radius u + 1 := by
  unfold Adjacent at h
  unfold radius
  have h1 : (u.1 - v.1).natAbs ≤ 1 := by omega
  have h2 : (u.2 - v.2).natAbs ≤ 1 := by omega
  have ha : v.1.natAbs ≤ u.1.natAbs + 1 := by omega
  have hb : v.2.natAbs ≤ u.2.natAbs + 1 := by omega
  omega

end OeisA257339H2Proof

theorem OMA.solution : OMA.R_oeis_a257339_R1.H2 := by
  open OMA.S_oeis_a257339 OeisA257339H2Proof in
  intro a ha0 hg q e hq he
  by_contra hnone
  push Not at hnone
  have hinj : Function.Injective a := by
    intro i j hij
    rcases lt_trichotomy i j with hlt | heq | hgt
    · have hel := (hg j (by omega)).1
      exact (hel.2.1 i hlt hij).elim
    · exact heq
    · have hel := (hg i (by omega)).1
      exact (hel.2.1 j hgt hij.symm).elim
  have hfin : {n : ℕ | a n < q ^ e}.Finite := by
    have hsub : a '' {n : ℕ | a n < q ^ e} ⊆ (Finset.range (q ^ e) : Set ℕ) := by
      rintro _ ⟨n, hn, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr hn)
    exact Set.Finite.of_finite_image ((Finset.finite_toSet _).subset hsub) (hinj.injOn)
  obtain ⟨B, hB⟩ := hfin.bddAbove
  let N := B + 1
  have hltN : ∀ n : ℕ, a n < q ^ e → n < N := by
    intro n hn
    have hle : n ≤ B := hB hn
    omega
  have hdvd_ltN : ∀ j : ℕ, q ∣ a j → j < N := by
    intro j hj
    by_cases hj0 : j = 0
    · subst hj0
      rw [ha0] at hj
      exact (hq.not_dvd_one hj).elim
    · have hel : Eligible a j (q ^ e) := by
        refine ⟨pow_pos hq.pos e, fun i _ => hnone i, fun i hij hadj => ?_⟩
        have hcop_aj : Nat.Coprime (a j) (a i) := (hg j (by omega)).1.2.2 i hij hadj
        have hcop_q : Nat.Coprime q (a i) := hcop_aj.coprime_dvd_left hj
        exact hcop_q.pow_left e
      have hle : a j ≤ q ^ e := (hg j (by omega)).2 hel
      exact hltN j (lt_of_le_of_ne hle (hnone j))
  let R : ℕ := (Finset.range N).sup (fun j => radius (position j))
  let n : ℕ := max N ((2 * (R + 1) + 1) ^ 2 + 1)
  have hn0 : 0 < n := by
    have : 0 < (2 * (R + 1) + 1) ^ 2 + 1 := Nat.succ_pos _
    exact lt_of_lt_of_le this (le_max_right _ _)
  have hNn : N ≤ n := le_max_left _ _
  have hrad_n : R + 1 < radius (position n) := by
    have hidx := idxZ_position n
    have hle := idxZ_le_sq (position n).1 (position n).2
    rw [hidx] at hle
    have hbig : ((2 * (R + 1) + 1) ^ 2 : ℤ) < (n : ℤ) := by
      have : (2 * (R + 1) + 1) ^ 2 + 1 ≤ n := le_max_right _ _
      exact_mod_cast (show (2 * (R + 1) + 1) ^ 2 < n by omega)
    have hsq : ((2 * (R + 1) + 1 : ℤ)) ^ 2 < (2 * (radius (position n) : ℤ) + 1) ^ 2 := by
      have hcast : ((2 * (R + 1) + 1 : ℤ)) ^ 2 = (((2 * (R + 1) + 1) ^ 2 : ℕ) : ℤ) := by
        push_cast; ring
      linarith
    have hpos : (0 : ℤ) ≤ 2 * (radius (position n) : ℤ) + 1 := by positivity
    have hlin : (2 * ((R : ℤ) + 1) + 1) < 2 * (radius (position n) : ℤ) + 1 := by
      nlinarith
    omega
  have hel_n : Eligible a n (q ^ e) := by
    refine ⟨pow_pos hq.pos e, fun j _ => hnone j, fun j hjn hadj => ?_⟩
    have hndvd : ¬ q ∣ a j := by
      intro hdvd
      have hjN : j < N := hdvd_ltN j hdvd
      have hrad_j : radius (position j) ≤ R :=
        Finset.le_sup (f := fun k => radius (position k)) (Finset.mem_range.mpr hjN)
      have htri : radius (position n) ≤ radius (position j) + 1 := radius_triangle hadj
      omega
    exact (hq.coprime_iff_not_dvd.mpr hndvd).pow_left e
  have hle_n : a n ≤ q ^ e := (hg n hn0).2 hel_n
  have hn_ltN : n < N := hltN n (lt_of_le_of_ne hle_n (hnone n))
  omega

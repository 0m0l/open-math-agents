import OMAReductions.R_Singmaster_singmaster_R1_H3_R2

/-
Large prime-power factors in Pascal's triangle.
The criterion here is the one attributed in the reduction to King and Williams,
doi:10.7546/nntdm.2026.32.2.430-438. We use an elementary uniform edge bound:
Kummer gives t ≤ n^r, and if the shorter edge distance exceeds r, the falling
factorial of length r+1 already forces n-r ≤ (r+1)! * 2^r.
-/

open Singmaster

private lemma rising {n i j : ℕ} (h : i ≤ j) (hj : 2*j ≤ n) :
    n.choose i ≤ n.choose j := by
  induction h using Nat.decreasingInduction with
  | self => rfl
  | of_succ k hk ih => exact (Nat.choose_le_succ_of_lt_half_left (by omega)).trans ih

private lemma edge_bound {n k r : ℕ} (hk : 2*k ≤ n) (ht : n.choose k ≤ n^r) :
    k ≤ r + (r+1).factorial * 2^r := by
  by_cases h : k ≤ r
  · omega
  have low : (n-r)^(r+1) ≤ (r+1).factorial * 2^r * (n-r)^r := by
    calc
      _ = (n+1-(r+1))^(r+1) := by rw [Nat.add_sub_add_right]
      _ ≤ n.descFactorial (r+1) := Nat.pow_sub_le_descFactorial _ _
      _ = (r+1).factorial * n.choose (r+1) := Nat.descFactorial_eq_factorial_mul_choose _ _
      _ ≤ (r+1).factorial * (2*(n-r))^r := by
        apply Nat.mul_le_mul_left
        exact (rising (by omega : r+1 ≤ k) hk).trans
          (ht.trans (Nat.pow_le_pow_left (by omega) _))
      _ = _ := by rw [mul_pow, mul_assoc]
  rw [pow_succ'] at low
  have hn := Nat.le_of_mul_le_mul_right low (Nat.pow_pos (by omega : 0 < n-r))
  omega

private lemma strict_row {n m k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (hnm : n < m) :
    n.choose k < m.choose k := by
  apply lt_of_lt_of_le _ (Nat.choose_le_choose k (by omega : n+1 ≤ m))
  rw [Nat.choose_succ_left n k hk]
  have := Nat.choose_pos (show k-1 ≤ n by omega)
  omega

theorem OMA.solution : OMA.R_Singmaster_singmaster_R1_H3_R2.H1 := by
  intro r _
  let B := r + (r+1).factorial * 2^r
  let box : Set (ℕ × ℕ) := Set.Iic (B, 1)
  refine ⟨box.ncard, ?_⟩
  rintro t ht ⟨p, e, hp, _, hd, hlarge⟩
  let code (q : ℕ × ℕ) : ℕ × ℕ := (min q.2 (q.1-q.2), if q.2 ≤ q.1-q.2 then 0 else 1)
  have folded (q : ℕ × ℕ) (hq : q ∈ solutions t) :
      0 < (code q).1 ∧ 2*(code q).1 ≤ q.1 ∧ q.1.choose (code q).1 = t := by
    rcases q with ⟨n,k⟩
    obtain ⟨hk, hkn, he⟩ := hq
    dsimp [code]
    refine ⟨by omega, by omega, ?_⟩
    rcases le_total k (n-k) with h | h
    · rw [min_eq_left h, he]
    · rw [min_eq_right h, Nat.choose_symm hkn.le, he]
  have hm : Set.MapsTo code (solutions t) box := by
    intro q hq
    obtain ⟨hk, hkn, he⟩ := folded q hq
    have he' := (hp.pow_dvd_iff_le_factorization (by omega : t ≠ 0)).mp hd
    have hpn : p^e ≤ q.1 := by
      apply (Nat.pow_le_pow_right hp.pos he').trans
      rw [← he]
      exact Nat.pow_factorization_choose_le (by omega)
    refine ⟨edge_bound (r := r) hkn (he.le.trans (hlarge.trans (Nat.pow_le_pow_left hpn _))), ?_⟩
    dsimp [code]
    split <;> omega
  have hi : Set.InjOn code (solutions t) := by
    intro a ha b hb eq
    obtain ⟨ka, ba, ea⟩ := folded a ha
    obtain ⟨kb, bb, eb⟩ := folded b hb
    rw [← eq] at kb bb eb
    have row : a.1 = b.1 := by
      rcases lt_trichotomy a.1 b.1 with h | h | h
      · exact ((strict_row ka (by omega) h).ne (ea.trans eb.symm)).elim
      · exact h
      · exact ((strict_row ka (by omega) h).ne (eb.trans ea.symm)).elim
    have ha' : a.2 < a.1 := ha.2.1
    have hb' : b.2 < b.1 := hb.2.1
    apply Prod.ext row
    simp only [code, Prod.mk.injEq] at eq
    by_cases h : a.2 ≤ a.1-a.2
    · have h' : b.2 ≤ b.1-b.2 := by by_contra hh; simp [h, hh] at eq
      exact (min_eq_left h).symm.trans (eq.1.trans (min_eq_left h'))
    · have h' : ¬ b.2 ≤ b.1-b.2 := by intro hh; simp [h, hh] at eq
      have e := (min_eq_right (le_of_not_ge h)).symm.trans
        (eq.1.trans (min_eq_right (le_of_not_ge h')))
      omega
  have hf : box.Finite := Set.finite_Iic _
  exact ⟨Set.Finite.of_injOn hm hi hf, Set.ncard_le_ncard_of_injOn code hm hi hf⟩

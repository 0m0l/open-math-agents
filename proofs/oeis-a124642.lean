import OMAStatements.S_oeis_a124642

namespace OMA.P124642
open OMA.S_oeis_a124642 PowerSeries

private lemma T0 (n : ℕ) : T n 0 = 1 := by cases n <;> simp [T]
private lemma Td (n : ℕ) : T n n = 1 := by cases n <;> simp [T]
private lemma Ta {n k : ℕ} (h : n < k) : T n k = 0 := by
  cases k with | zero => omega | succ k => cases n with | zero => simp [T] | succ n => rw [T, if_neg (by omega), if_neg (by omega)]
private lemma Ts {n k : ℕ} (h : k < n) : T (n + 1) (k + 1) = T n (k + 1) + T (n + 1) k := by rw [T, if_neg (by omega), if_pos h]
private lemma Ts' {n k : ℕ} (h : k + 1 < n) : T n (k + 1) = T (n - 1) (k + 1) + T n k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩; rw [Ts (by omega)]; simp

private def b (e : ℕ) : ℕ → ℤ
  | 0 => 1
  | i + 1 => ((e + 2 * i + 2).choose (i + 1) : ℤ) - ((e + 2 * i + 2).choose i : ℤ)

private lemma T_closed : ∀ k e : ℕ, (T (k + e + 1) k : ℤ) = ∑ i ∈ Finset.range (k + 1), b e i
  | 0, e => by simp [T0, b]
  | k + 1, 0 => by
      have b0s (i : ℕ) : b 0 (i + 1) = b 1 i := by
        cases i with
        | zero => simp [b]
        | succ j =>
          simp only [b]
          have hs : (2 * j + 3).choose (j + 2) = (2 * j + 3).choose (j + 1) := Nat.choose_symm_of_eq_add (by ring)
          rw [show 0 + 2 * (j + 1) + 2 = (2 * j + 3) + 1 by ring, show 1 + 2 * j + 2 = 2 * j + 3 by ring,
            Nat.choose_succ_succ' (2 * j + 3) (j + 1), Nat.choose_succ_succ' (2 * j + 3) j, hs]; push_cast; ring
      rw [show T (k + 1 + 0 + 1) (k + 1) = T (k + 1) (k + 1) + T (k + 1 + 1) k from Ts (by omega), Td]
      push_cast; rw [T_closed k 1, Finset.sum_range_succ' _ (k + 1)]; simp only [b0s]; simp [b]; ring
  | k + 1, e + 1 => by
      have br (i : ℕ) : b (e + 1) (i + 1) = b e (i + 1) + b (e + 2) i := by
        cases i with
        | zero => simp only [b]; push_cast; simp; ring
        | succ j =>
          simp only [b]
          rw [show e + 1 + 2 * (j + 1) + 2 = (e + 2 * j + 4) + 1 by ring,
            show e + 2 * (j + 1) + 2 = e + 2 * j + 4 by ring, show e + 2 + 2 * j + 2 = e + 2 * j + 4 by ring,
            Nat.choose_succ_succ' (e + 2 * j + 4) (j + 1), Nat.choose_succ_succ' (e + 2 * j + 4) j]; push_cast; ring
      change (T (k + 1 + e + 1 + 1) (k + 1) : ℤ) = _
      rw [Ts (show k < k + 1 + e + 1 by omega), show k + 1 + e + 1 + 1 = k + (e + 2) + 1 by ring]
      push_cast; rw [T_closed (k + 1) e, T_closed k (e + 2), Finset.sum_range_succ' _ (k + 1), Finset.sum_range_succ' _ (k + 1)]
      simp only [br, Finset.sum_add_distrib]; simp [b]; ring

private def P (r : ℕ) : ℤ := ∑ i ∈ Finset.range (r + 1), ((2 * i).choose i : ℤ)
private lemma P_succ (r : ℕ) : P (r + 1) = P r + ((2 * r + 2).choose (r + 1) : ℤ) := Finset.sum_range_succ _ (r + 1)

private lemma a_trunc {n r : ℕ} (h1 : n ≤ 2 * r + 1) (h2 : r ≤ n) :
    a n = ∑ j ∈ Finset.range (r + 1), T (n - j) j := by
  unfold a; symm
  exact Finset.sum_subset (Finset.range_mono (by omega)) fun m hm hm' => by
    simp only [Finset.mem_range] at hm hm'; exact Ta (by omega)

private lemma a_closed (r : ℕ) : 2 * (a (2 * r) : ℤ) = P r + 1 ∧ (a (2 * r + 1) : ℤ) = P r := by
  have hodd (m : ℕ) : a (2 * m + 1) + 1 = 2 * a (2 * m) := by
    have hE1 : a (2 * m) = ∑ j ∈ Finset.range m, T (2 * m - (j + 1)) (j + 1) + 1 := by
      rw [a_trunc (r := m) (by omega) (by omega), Finset.sum_range_succ']; simp [T0]
    have hE2 : a (2 * m) = ∑ j ∈ Finset.range m, T (2 * m - j) j + 1 := by
      rw [a_trunc (r := m) (by omega) (by omega), Finset.sum_range_succ, show 2 * m - m = m by omega, Td]
    have hO : a (2 * m + 1) = ∑ j ∈ Finset.range m, (T (2 * m - (j + 1)) (j + 1) + T (2 * m - j) j) + 1 := by
      rw [a_trunc (r := m) (by omega) (by omega), Finset.sum_range_succ']; simp only [Nat.sub_zero, T0]; congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [Ts' (n := 2 * m + 1 - (j + 1)) (k := j) (by omega), show 2 * m + 1 - (j + 1) - 1 = 2 * m - (j + 1) by omega,
        show 2 * m + 1 - (j + 1) = 2 * m - j by omega]
    rw [Finset.sum_add_distrib] at hO; omega
  have heven (m : ℕ) : a (2 * m + 2) + T (m + 1) m = 2 * a (2 * m + 1) + 1 := by
    have hO1 : a (2 * m + 1) = ∑ j ∈ Finset.range m, T (2 * m + 1 - (j + 1)) (j + 1) + 1 := by
      rw [a_trunc (r := m) (by omega) (by omega), Finset.sum_range_succ']; simp [T0]
    have hO2 : a (2 * m + 1) = ∑ j ∈ Finset.range m, T (2 * m + 1 - j) j + T (m + 1) m := by
      rw [a_trunc (r := m) (by omega) (by omega), Finset.sum_range_succ, show 2 * m + 1 - m = m + 1 by omega]
    have hE : a (2 * m + 2) = ∑ j ∈ Finset.range m, (T (2 * m + 1 - (j + 1)) (j + 1) + T (2 * m + 1 - j) j) + 1 + 1 := by
      rw [a_trunc (r := m + 1) (by omega) (by omega), Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.sub_zero, T0, show 2 * m + 2 - (m + 1) = m + 1 by omega, Td]; congr 2
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [Ts' (n := 2 * m + 2 - (j + 1)) (k := j) (by omega), show 2 * m + 2 - (j + 1) - 1 = 2 * m + 1 - (j + 1) by omega,
        show 2 * m + 2 - (j + 1) = 2 * m + 1 - j by omega]
    rw [Finset.sum_add_distrib] at hE; omega
  have hsb (s : ℕ) : 2 * ∑ i ∈ Finset.range (s + 1), b 0 i = 3 * P s + 1 - ((2 * s + 2).choose (s + 1) : ℤ) := by
    induction s with
    | zero => simp [b, P]
    | succ s ih =>
        rw [Finset.sum_range_succ _ (s + 1), mul_add, ih, P_succ]; simp only [b]
        have hs : (2 * s + 2).choose (s + 2) = (2 * s + 2).choose s := Nat.choose_symm_of_eq_add (by ring)
        rw [show 2 * (s + 1) + 2 = (2 * s + 3) + 1 by ring, show 0 + 2 * s + 2 = 2 * s + 2 by ring,
          Nat.choose_succ_succ' (2 * s + 3) (s + 1), show 2 * s + 3 = (2 * s + 2) + 1 by ring,
          Nat.choose_succ_succ' (2 * s + 2) s, Nat.choose_succ_succ' (2 * s + 2) (s + 1), hs]; push_cast; ring
  induction r with
  | zero => exact ⟨by simp [a, P, T], by simp [a, P, T, Finset.sum_range_succ]⟩
  | succ r ih =>
      obtain ⟨h1, h2⟩ := ih
      have hs : (a (2 * r + 2) : ℤ) + T (r + 1) r = 2 * a (2 * r + 1) + 1 := by exact_mod_cast heven r
      have ho : (a (2 * (r + 1) + 1) : ℤ) + 1 = 2 * a (2 * (r + 1)) := by exact_mod_cast hodd (r + 1)
      have ht : 2 * (T (r + 1) r : ℤ) = 3 * P r + 1 - ((2 * r + 2).choose (r + 1) : ℤ) := by
        have := T_closed r 0; rw [add_zero] at this; rw [this, hsb]
      rw [show 2 * (r + 1) = 2 * r + 2 by ring] at ho ⊢
      have hp := P_succ r; constructor <;> linarith

private noncomputable def w (n : ℕ) : ℚ := if n % 2 = 0 then (n.choose (n / 2) : ℚ) else 0
private lemma w_even (m : ℕ) : w (2 * m) = ((2 * m).choose m : ℚ) := by simp [w, show 2 * m / 2 = m by omega]
private lemma w_odd (m : ℕ) : w (2 * m + 1) = 0 := by simp [w]

private lemma W_mul_S (S : ℚ⟦X⟧) (hS : S ^ 2 = 1 - 4 * X ^ 2) (hS0 : coeff 0 S = 1) : mk w * S = 1 := by
  have wrec (n : ℕ) : ((n : ℚ) + 2) * w (n + 2) = 4 * ((n : ℚ) + 1) * w n := by
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · rw [show 2 * m + 2 = 2 * (m + 1) by ring, w_even, w_even]
      have h := Nat.succ_mul_centralBinom_succ m; simp only [Nat.centralBinom_eq_two_mul_choose] at h
      have hq : ((m : ℚ) + 1) * ((2 * (m + 1)).choose (m + 1) : ℚ) = 2 * (2 * m + 1) * ((2 * m).choose m : ℚ) := by exact_mod_cast h
      push_cast; linear_combination 2 * hq
    · rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, w_odd, w_odd]; simp
  have h3 : d⁄dX ℚ (mk w) = X * (C 4 * mk w) + X ^ 2 * (C 4 * d⁄dX ℚ (mk w)) := by
    ext n; rcases n with _ | _ | n
    · simp [coeff_derivative, w_odd 0]
    · have h := wrec 0; have h0 : w 0 = 1 := by simp [w]
      simp [coeff_derivative, coeff_X_pow_mul', coeff_succ_X_mul, coeff_C_mul, h0] at h ⊢; linarith
    · have h := wrec (n + 1)
      rw [map_add, coeff_succ_X_mul, coeff_X_pow_mul', if_pos (by omega : 2 ≤ n + 1 + 1), coeff_C_mul, coeff_C_mul,
        coeff_derivative, coeff_derivative, coeff_mk, coeff_mk, coeff_mk, show n + 1 + 1 - 2 + 1 = n + 1 by omega]
      push_cast at h ⊢; linarith
  have h4 : (4 : ℚ⟦X⟧) = C 4 := (map_ofNat C 4).symm
  have h1 : S * S = 1 - C 4 * X ^ 2 := by rw [← h4, ← hS]; ring
  have h2 : S * d⁄dX ℚ S + S * d⁄dX ℚ S = -(C 4 * (X + X)) := by
    have := congrArg (d⁄dX ℚ) h1; rw [Derivation.leibniz] at this; simp only [smul_eq_mul] at this
    rw [this, pow_two, map_sub, Derivation.leibniz, Derivation.leibniz]; simp
  have hU : (1 - C 4 * X ^ 2) * (d⁄dX ℚ (mk w * S) + d⁄dX ℚ (mk w * S)) = 0 := by
    rw [Derivation.leibniz]; simp only [smul_eq_mul]
    linear_combination (-(2 * mk w * d⁄dX ℚ S)) * h1 + (mk w * S) * h2 + (2 * S) * h3
  have hU' := (mul_eq_zero.1 hU).resolve_left fun h => by have := congrArg (coeff 0) h; simp at this
  ext n; cases n with
  | zero =>
      have h0 : w 0 = 1 := by simp [w]
      simp [coeff_zero_eq_constantCoeff_apply] at hS0 ⊢; simp [hS0, h0]
  | succ n =>
      have := congrArg (coeff n) hU'; rw [map_add, coeff_derivative] at this
      have h' : 2 * (coeff (n + 1) (mk w * S) * ((n : ℚ) + 1)) = 0 := by simpa [two_mul] using this
      have hz : coeff (n + 1) (mk w * S) = 0 :=
        (mul_eq_zero.1 ((mul_eq_zero.1 h').resolve_left (by norm_num))).resolve_right (by positivity)
      rw [hz]; simp [coeff_one]

private lemma A_eq : mk (fun n => (a n : ℚ)) + mk (fun n => (a n : ℚ)) -
    X ^ 2 * (mk (fun n => (a n : ℚ)) + mk (fun n => (a n : ℚ))) = X * (mk w + mk w) + mk w + 1 := by
  ext n; rcases n with _ | _ | n
  · have h0 : w 0 = 1 := by simp [w]
    have ha : a 0 = 1 := by simp [a, T]
    simp [h0, ha]
  · have h0 : w 0 = 1 := by simp [w]
    have ha : a 1 = 1 := by simp [a, T, Finset.sum_range_succ]
    simp [coeff_X_pow_mul', coeff_succ_X_mul, h0, w_odd 0, ha, coeff_one]
  · have haw : 2 * (a (n + 2) : ℚ) - 2 * a n = 2 * w (n + 1) + w (n + 2) := by
      rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
      · have e : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [w_odd, e, w_even]
        have hz : 2 * (a (2 * (m + 1)) : ℤ) - 2 * a (2 * m) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
          have hp := P_succ m; rw [e] at hp; linarith [(a_closed (m + 1)).1, (a_closed m).1]
        have hq : 2 * (a (2 * (m + 1)) : ℚ) - 2 * a (2 * m) = ((2 * (m + 1)).choose (m + 1) : ℚ) := by exact_mod_cast hz
        linarith
      · have e2 : 2 * m + 2 = 2 * (m + 1) := by ring
        rw [show 2 * m + 1 + 2 = 2 * (m + 1) + 1 by ring, w_odd, show 2 * m + 1 + 1 = 2 * (m + 1) by ring, w_even]
        have hz : (a (2 * (m + 1) + 1) : ℤ) - a (2 * m + 1) = ((2 * (m + 1)).choose (m + 1) : ℤ) := by
          have hp := P_succ m; rw [e2] at hp; linarith [(a_closed (m + 1)).2, (a_closed m).2]
        have hq : (a (2 * (m + 1) + 1) : ℚ) - a (2 * m + 1) = ((2 * (m + 1)).choose (m + 1) : ℚ) := by exact_mod_cast hz
        linarith
    rw [map_sub, map_add, map_add, map_add, coeff_X_pow_mul', if_pos (by omega : 2 ≤ n + 1 + 1), coeff_succ_X_mul,
      map_add, map_add, coeff_mk, coeff_mk, coeff_mk, coeff_mk, coeff_one, if_neg (by omega : n + 1 + 1 ≠ 0),
      show n + 1 + 1 - 2 = n by omega]
    linarith

end OMA.P124642

open OMA.S_oeis_a124642 OMA.P124642 PowerSeries in
theorem OMA.solution : type_of% @OMA.S_oeis_a124642.main := fun S G hS hS0 hG => by
  have key : (G - X * mk (fun n => (a n : ℚ))) * (2 * S * (1 - X ^ 2)) = 0 := by
    rw [sub_mul, hG]; linear_combination (-(X * S)) * A_eq + (-(X * (2 * X + 1))) * W_mul_S S hS hS0
  have hGA : G = X * mk (fun n => (a n : ℚ)) := sub_eq_zero.1 <| (mul_eq_zero.1 key).resolve_right fun h => by
    rw [show (2 : ℚ⟦X⟧) = C 2 from (map_ofNat C 2).symm] at h
    have := congrArg (coeff 0) h; simp [coeff_zero_eq_constantCoeff_apply] at this hS0; simp [hS0] at this
  rw [hGA]; exact ⟨coeff_zero_X_mul _, fun n => by rw [coeff_succ_X_mul, coeff_mk]⟩

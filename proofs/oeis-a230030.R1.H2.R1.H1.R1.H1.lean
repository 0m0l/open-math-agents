import OMAReductions.R_oeis_a230030_R1_H2_R1_H1_R1
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Tactic.Ring

private def poly (r : ℕ) : ℕ := 25*r^2 + 18*r + 3

private theorem digit_bound (n : ℕ) (h : ∀ d ∈ Nat.digits 5 n, d ≤ 1) (j : ℕ) :
    n / 5 ^ j % 5 ≤ 1 := by
  induction j generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [hn]
    · have hh : n % 5 ∈ Nat.digits 5 n := by
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
        exact List.mem_cons_self
      simpa using h _ hh
  | succ j ih =>
    by_cases hn : n = 0
    · simp [hn]
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      apply ih
      intro d hd
      apply h d
      rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 5) hn]
      exact List.mem_cons_of_mem _ hd

private theorem poly_digit_shift (r m q : ℕ) (hm : 0 < m) :
    poly (r + (m * 5) * q) / m % 5 = poly r / m % 5 := by
  have he : poly (r + (m * 5) * q) =
      poly r + (5 * (q * (50*r + 25*(m*5)*q + 18))) * m := by
    unfold poly
    ring
  rw [he, Nat.add_mul_div_right _ _ hm]
  omega

private def sift (terminal : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, r, _ => terminal r
  | steps + 1, r, m =>
      (List.range 5).all (fun d =>
        let x := r + m*d
        decide (1 < poly x / m % 5) || sift terminal steps x (m*5))

private theorem sift_sound (terminal : ℕ → Bool) (steps lev r q : ℕ)
    (hg : ∀ d ∈ Nat.digits 5 (poly (r + 5 ^ lev * q)), d ≤ 1)
    (hs : sift terminal steps r (5 ^ lev) = true) :
    ∃ y u : ℕ, r + 5 ^ lev * q = y + 5 ^ (lev + steps) * u ∧ terminal y = true := by
  induction steps generalizing lev r q with
  | zero => exact ⟨r, q, by simp, hs⟩
  | succ steps ih =>
    let d := q % 5
    let x := r + 5 ^ lev * d
    have hd : d < 5 := Nat.mod_lt _ (by decide)
    have hk : r + 5 ^ lev * q = x + (5 ^ lev * 5) * (q / 5) := by
      calc
        _ = r + 5 ^ lev * (q % 5 + 5 * (q / 5)) := by rw [Nat.mod_add_div]
        _ = _ := by dsimp [x, d]; ring
    have hbound := digit_bound _ hg lev
    rw [hk, poly_digit_shift _ _ _ (by positivity)] at hbound
    rw [sift] at hs
    have hc := (List.all_eq_true.mp hs) d (List.mem_range.mpr hd)
    change (decide (1 < poly x / 5 ^ lev % 5) ||
      sift terminal steps x (5 ^ lev * 5)) = true at hc
    rcases Bool.or_eq_true_iff.mp hc with hbad | hnext
    · exact (Nat.not_lt_of_ge hbound (of_decide_eq_true hbad)).elim
    · rw [← pow_succ 5 lev] at hnext
      have hgood : ∀ d ∈ Nat.digits 5 (poly (x + 5 ^ (lev+1) * (q/5))), d ≤ 1 := by
        rw [pow_succ, ← hk]
        exact hg
      obtain ⟨y, u, hy, ht⟩ := ih (lev+1) x (q/5) hgood hnext
      refine ⟨y, u, ?_, ht⟩
      rw [hk, ← pow_succ 5 lev, hy, show lev + (steps + 1) = lev + 1 + steps by omega]

private def badDigits (r : ℕ) : Bool :=
  (Nat.digits 5 (poly r)).any (fun d => decide (1 < d))

private def starts : List ℕ := [1436, 2686, 561, 1811, 111, 1986, 986, 2861, 646, 2521, 1646, 2896, 221, 1471, 1096, 2346, 679, 2554, 1679, 2929, 1479, 2729, 604, 1854, 639, 2514, 1639, 2889, 839, 2714, 464, 1714]

private theorem starts_checked : sift (fun r => decide (r ∈ starts)) 5 0 1 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block0 : sift badDigits 7 1436 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block1 : sift badDigits 7 2686 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block2 : sift badDigits 7 561 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block3 : sift badDigits 7 1811 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block4 : sift badDigits 7 111 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block5 : sift badDigits 7 1986 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block6 : sift badDigits 7 986 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block7 : sift badDigits 7 2861 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block8 : sift badDigits 7 646 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block9 : sift badDigits 7 2521 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block10 : sift badDigits 7 1646 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block11 : sift badDigits 7 2896 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block12 : sift badDigits 7 221 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block13 : sift badDigits 7 1471 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block14 : sift badDigits 7 1096 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block15 : sift badDigits 7 2346 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block16 : sift badDigits 7 679 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block17 : sift badDigits 7 2554 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block18 : sift badDigits 7 1679 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block19 : sift badDigits 7 2929 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block20 : sift badDigits 7 1479 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block21 : sift badDigits 7 2729 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block22 : sift badDigits 7 604 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block23 : sift badDigits 7 1854 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block24 : sift badDigits 7 639 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block25 : sift badDigits 7 2514 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block26 : sift badDigits 7 1639 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block27 : sift badDigits 7 2889 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block28 : sift badDigits 7 839 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block29 : sift badDigits 7 2714 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block30 : sift badDigits 7 464 3125 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
private theorem block31 : sift badDigits 7 1714 3125 = true := by
  decide +kernel

private theorem checked (r : ℕ) (hr : r ∈ starts) :
    sift badDigits 7 r (5 ^ 5) = true := by
  simp only [starts, List.mem_cons, List.mem_nil_iff, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact block0
  · exact block1
  · exact block2
  · exact block3
  · exact block4
  · exact block5
  · exact block6
  · exact block7
  · exact block8
  · exact block9
  · exact block10
  · exact block11
  · exact block12
  · exact block13
  · exact block14
  · exact block15
  · exact block16
  · exact block17
  · exact block18
  · exact block19
  · exact block20
  · exact block21
  · exact block22
  · exact block23
  · exact block24
  · exact block25
  · exact block26
  · exact block27
  · exact block28
  · exact block29
  · exact block30
  · exact block31

theorem OMA.solution : OMA.R_oeis_a230030_R1_H2_R1_H1_R1.H1 := by
  intro k hk hg
  have hgood : ∀ d ∈ Nat.digits 5 (poly (0 + 5 ^ 0 * k)), d ≤ 1 := by
    simpa [poly] using hg
  obtain ⟨r, q, hr, hstart⟩ := sift_sound (fun r => decide (r ∈ starts)) 5 0 0 k
    hgood starts_checked
  have hre : k = r + 5 ^ 5 * q := by simpa using hr
  have hcert := checked r (of_decide_eq_true hstart)
  have hg' : ∀ d ∈ Nat.digits 5 (poly (r + 5 ^ 5 * q)), d ≤ 1 := by
    rw [← hre]
    exact hg
  obtain ⟨y, u, hy, hb⟩ := sift_sound badDigits 7 5 r q hg' hcert
  have he : k = y + 244140625 * u := hre.trans hy
  change k < 244140625 at hk
  have hu : u = 0 := by omega
  have he' : k = y := by simpa [hu] using he
  obtain ⟨d, hd, hn⟩ := List.any_eq_true.mp hb
  rw [← he'] at hd
  exact Nat.not_lt_of_ge (hg d hd) (of_decide_eq_true hn)

import OMAReductions.R_oeis_a070993_R1
import Mathlib

private lemma step_bounds (n k : ℕ) :
    let x := OMA.S_oeis_a070993.T^[k] n
    let b := ((Finset.range k).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0).card
    let e := ((Finset.range k).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0).card
    let B := 3 ^ b
    let C := 2 ^ b
    let E := 2 ^ e
    (C ≤ 2 * E ∧ (x % 2 ≠ 0 → C ≤ E)) ∧
    B * (n + 1) ≤ E * x + C ∧
    (C * E * (x + 2) ≤ C * B * n + 2 * E * B ∧
      (x % 2 ≠ 0 → C * E * (x + 1) ≤ C * B * n + E * B)) := by
  induction k with
  | zero =>
    simp
  | succ k ih =>
    dsimp only at ih ⊢
    set x := OMA.S_oeis_a070993.T^[k] n
    set b := ((Finset.range k).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0).card
    set e := ((Finset.range k).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0).card
    set B := 3 ^ b
    set C := 2 ^ b
    set E := 2 ^ e
    obtain ⟨⟨ih1a, ih1b⟩, ih2, ⟨ih3a, ih3b⟩⟩ := ih
    have hCB : C ≤ B := Nat.pow_le_pow_left (by decide) b
    have hx_succ : OMA.S_oeis_a070993.T^[k + 1] n = OMA.S_oeis_a070993.T x :=
      Function.iterate_succ_apply' OMA.S_oeis_a070993.T k n
    by_cases hx : x % 2 = 0
    · have hb_succ :
          ((Finset.range (k + 1)).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0).card = b := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg (not_not.mpr hx)]
      have he_succ :
          ((Finset.range (k + 1)).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0).card = e + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hx, Finset.card_insert_of_notMem]
        simp
      have hTx : OMA.S_oeis_a070993.T x = x / 2 := by
        unfold OMA.S_oeis_a070993.T
        exact if_pos hx
      set x' := OMA.S_oeis_a070993.T x
      have hx_two : x = 2 * x' := by omega
      rw [hx_succ, hb_succ, he_succ]
      have hE_succ : 2 ^ (e + 1) = 2 * E := by
        change 2 ^ (e + 1) = 2 * 2 ^ e
        ring
      rw [hE_succ]
      change (C ≤ 2 * (2 * E) ∧ (x' % 2 ≠ 0 → C ≤ 2 * E)) ∧
        B * (n + 1) ≤ 2 * E * x' + C ∧
        (C * (2 * E) * (x' + 2) ≤ C * B * n + 2 * (2 * E) * B ∧
          (x' % 2 ≠ 0 → C * (2 * E) * (x' + 1) ≤ C * B * n + 2 * E * B))
      have h2' : B * (n + 1) ≤ 2 * E * x' + C := by
        have hEq : 2 * E * x' = E * x := by rw [hx_two]; ring
        omega
      have h3b' : C * (2 * E) * (x' + 1) ≤ C * B * n + 2 * E * B := by
        have hEq : C * (2 * E) * (x' + 1) = C * E * (x + 2) := by rw [hx_two]; ring
        omega
      have h3a' : C * (2 * E) * (x' + 2) ≤ C * B * n + 2 * (2 * E) * B := by
        have hEq1 : C * (2 * E) * (x' + 2) = C * E * (x + 2) + 2 * (C * E) := by rw [hx_two]; ring
        have hEq2 : C * B * n + 2 * (2 * E) * B = C * B * n + 2 * E * B + 2 * (B * E) := by ring
        have hCE_BE : C * E ≤ B * E := Nat.mul_le_mul_right E hCB
        omega
      exact ⟨⟨by omega, fun _ => ih1a⟩, h2', ⟨h3a', fun _ => h3b'⟩⟩
    · have hb_succ :
          ((Finset.range (k + 1)).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0).card = b + 1 := by
        rw [Finset.range_add_one, Finset.filter_insert, if_pos hx, Finset.card_insert_of_notMem]
        simp
      have he_succ :
          ((Finset.range (k + 1)).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0).card = e := by
        rw [Finset.range_add_one, Finset.filter_insert, if_neg hx]
      have hTx : OMA.S_oeis_a070993.T x = 3 * x + 1 := by
        unfold OMA.S_oeis_a070993.T
        exact if_neg hx
      set x' := OMA.S_oeis_a070993.T x
      have hx'_even : x' % 2 = 0 := by omega
      have hCE : C ≤ E := ih1b hx
      have h3b_hx : C * E * (x + 1) ≤ C * B * n + E * B := ih3b hx
      rw [hx_succ, hb_succ, he_succ]
      have hB_succ : 3 ^ (b + 1) = 3 * B := by
        change 3 ^ (b + 1) = 3 * 3 ^ b
        ring
      have hC_succ : 2 ^ (b + 1) = 2 * C := by
        change 2 ^ (b + 1) = 2 * 2 ^ b
        ring
      rw [hB_succ, hC_succ]
      change (2 * C ≤ 2 * E ∧ (x' % 2 ≠ 0 → 2 * C ≤ E)) ∧
        3 * B * (n + 1) ≤ E * x' + 2 * C ∧
        (2 * C * E * (x' + 2) ≤ 2 * C * (3 * B) * n + 2 * E * (3 * B) ∧
          (x' % 2 ≠ 0 → 2 * C * E * (x' + 1) ≤ 2 * C * (3 * B) * n + E * (3 * B)))
      have h2' : 3 * B * (n + 1) ≤ E * x' + 2 * C := by
        have hmul : 3 * (B * (n + 1)) ≤ 3 * (E * x + C) := Nat.mul_le_mul_left 3 ih2
        have hEq1 : 3 * B * (n + 1) = 3 * (B * (n + 1)) := by ring
        have hEq2 : E * x' + 2 * C = 3 * (E * x) + E + 2 * C := by rw [show x' = 3 * x + 1 from hTx]; ring
        have hEq3 : 3 * (E * x + C) = 3 * (E * x) + 3 * C := by ring
        omega
      have h3a' : 2 * C * E * (x' + 2) ≤ 2 * C * (3 * B) * n + 2 * E * (3 * B) := by
        have hmul : 6 * (C * E * (x + 1)) ≤ 6 * (C * B * n + E * B) := Nat.mul_le_mul_left 6 h3b_hx
        have hEq1 : 2 * C * E * (x' + 2) = 6 * (C * E * (x + 1)) := by
          rw [show x' = 3 * x + 1 from hTx]; ring
        have hEq2 : 2 * C * (3 * B) * n + 2 * E * (3 * B) = 6 * (C * B * n + E * B) := by ring
        omega
      exact ⟨⟨by omega, fun h => absurd hx'_even h⟩, h2', ⟨h3a', fun h => absurd hx'_even h⟩⟩

private lemma pow_two_ne_pow_three {e b : ℕ} (hne : e ≠ 0 ∨ b ≠ 0) : 2 ^ e ≠ 3 ^ b := by
  intro hEq
  have h3_odd : 3 ^ b % 2 = 1 := by
    rw [Nat.pow_mod]
    norm_num
  rcases e with _ | e
  · have hb0 : b = 0 := by
      rcases b with _ | b
      · rfl
      · have : 3 ≤ 3 ^ (b + 1) := by
          calc 3 = 3 ^ 1 := by ring
          _ ≤ 3 ^ (b + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
    rcases hne with he | hb
    · exact he rfl
    · exact hb hb0
  · have h2_even : 2 ^ (e + 1) % 2 = 0 := by
      have : 2 ^ (e + 1) = 2 * 2 ^ e := by ring
      omega
    omega

theorem OMA.solution : OMA.R_oeis_a070993_R1.H1 := by
  intro n i hi
  set b := ((Finset.range i).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0).card
  set e := ((Finset.range i).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0).card
  set B := 3 ^ b
  set C := 2 ^ b
  set E := 2 ^ e
  obtain ⟨_, h1, ⟨h2, _⟩⟩ := step_bounds n i
  rw [hi] at h1 h2
  have h1' : B * (n + 1) ≤ E * (n + 1) + C := h1
  have h2' : C * E * (n + 3) ≤ C * B * n + 2 * E * B := h2
  refine ⟨h1', h2', ?_⟩
  have hi0 : i ≠ 0 := by
    rintro rfl
    simp at hi
  have hne : e ≠ 0 ∨ b ≠ 0 := by
    by_cases hn0 : OMA.S_oeis_a070993.T^[0] n % 2 = 0
    · left
      have hmem : 0 ∈ (Finset.range i).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 = 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hi0), hn0⟩
      exact (Finset.card_pos.mpr ⟨0, hmem⟩).ne'
    · right
      have hmem : 0 ∈ (Finset.range i).filter fun j => OMA.S_oeis_a070993.T^[j] n % 2 ≠ 0 :=
        Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.pos_of_ne_zero hi0), hn0⟩
      exact (Finset.card_pos.mpr ⟨0, hmem⟩).ne'
  have hEB_ne : E ≠ B := pow_two_ne_pow_three hne
  have hCB : C ≤ B := Nat.pow_le_pow_left (by decide) b
  rcases lt_or_gt_of_ne hEB_ne with hlt | hgt
  · have hmul : (E + 1) * (n + 1) ≤ B * (n + 1) := Nat.mul_le_mul_right (n + 1) hlt
    have hEq : (E + 1) * (n + 1) = E * (n + 1) + (n + 1) := by ring
    have hnC : n ≤ C := by omega
    calc C * n ≤ C * C := Nat.mul_le_mul_left C hnC
      _ ≤ B * B := Nat.mul_le_mul hCB hCB
      _ ≤ 2 * B ^ 2 := by
        have : B ^ 2 = B * B := by ring
        omega
  · set d := E - B
    have hd : 1 ≤ d := by omega
    have hEd : E = B + d := by omega
    have hB1 : 1 ≤ B := Nat.one_le_pow b 3 (by decide)
    have hC1 : 1 ≤ C := Nat.one_le_pow b 2 (by decide)
    set d' := d - 1
    set B' := B - 1
    set C' := C - 1
    have hd' : d = d' + 1 := by omega
    have hB' : B = B' + 1 := by omega
    have hC' : C = C' + 1 := by omega
    have h2_sub : C * B * n + d * (C * n) + 3 * C * (B + d) ≤ C * B * n + (2 * B ^ 2 + 2 * d * B) := by
      have hL : C * E * (n + 3) = C * B * n + d * (C * n) + 3 * C * (B + d) := by
        rw [hEd]; ring
      have hR : C * B * n + 2 * E * B = C * B * n + (2 * B ^ 2 + 2 * d * B) := by
        rw [hEd]; ring
      omega
    have hgap : 2 * B ^ 2 + 2 * d * B ≤ d * (2 * B ^ 2) + 3 * C * (B + d) := by
      have hId :
          d * (2 * B ^ 2) + 3 * C * (B + d) =
            2 * B ^ 2 + 2 * d * B +
              (2 * d' * (B' + 1) * B' + (B' + 1) + 3 * (d' + 1) + 3 * C' * ((B' + 1) + (d' + 1))) := by
        rw [hd', hB', hC']
        ring
      omega
    have hd_mul : d * (C * n) ≤ d * (2 * B ^ 2) := by omega
    exact Nat.le_of_mul_le_mul_left hd_mul (by omega)

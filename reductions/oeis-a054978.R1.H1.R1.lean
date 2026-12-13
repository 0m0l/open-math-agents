import OMAReductions.R_oeis_a054978_R1

-- Reduction oeis-a054978.R1.H1.R1 of step oeis-a054978.R1.H1
-- Credit: @zebramaster

namespace OMA.R_oeis_a054978_R1_H1_R1

open OMA.S_oeis_a054978

private theorem abs_sub_nat (x y : ℕ) : ((y : ℤ) - x).natAbs = (x - y) + (y - x) := by
  apply Int.natAbs_eq_iff.mpr
  omega

private theorem odd_sieve (s j : ℕ) : luckySieve s j % 2 = 1 := by
  induction s generalizing j with
  | zero => simp [luckySieve]
  | succ s ih => exact ih _

private theorem uniform_parity (t j : ℕ) : gilbreathRow t j % 2 = if t = 0 then 1 else 0 := by
  induction t generalizing j with
  | zero => exact odd_sieve j j
  | succ t ih =>
      rw [gilbreathRow, abs_sub_nat, if_neg (Nat.succ_ne_zero t)]
      have hl := ih j
      have hr := ih (j + 1)
      omega

private theorem half_parity_step (t j : ℕ) :
    gilbreathRow (t + 1) j / 2 % 2 =
      (gilbreathRow t j / 2 + gilbreathRow t (j + 1) / 2) % 2 := by
  have hl := uniform_parity t j
  have hr := uniform_parity t (j + 1)
  rw [gilbreathRow, abs_sub_nat]
  omega

private theorem dyadic_parity (m t j : ℕ) :
    gilbreathRow (t + 2 ^ m) j / 2 % 2 =
      (gilbreathRow t j / 2 + gilbreathRow t (j + 2 ^ m) / 2) % 2 := by
  induction m generalizing t j with
  | zero => exact half_parity_step t j
  | succ m ih =>
      have ht : t + 2 ^ (m + 1) = t + 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      have hj : j + 2 ^ (m + 1) = j + 2 ^ m + 2 ^ m := by rw [Nat.pow_succ]; omega
      rw [ht, hj, ih (t + 2 ^ m) j]
      calc
        _ = (gilbreathRow (t + 2 ^ m) j / 2 % 2 +
            gilbreathRow (t + 2 ^ m) (j + 2 ^ m) / 2 % 2) % 2 := Nat.add_mod _ _ _
        _ = _ := by rw [ih t j, ih t (j + 2 ^ m)]; omega

private theorem local_cap (r t j : ℕ) (h : ∀ i ≤ t, gilbreathRow r (j + i) ≤ 4) :
    gilbreathRow (r + t) j ≤ 4 := by
  induction t generalizing j with
  | zero => simpa using h 0 (Nat.le_refl 0)
  | succ t ih =>
      have hl := ih j (fun i hi => h i (by omega))
      have hr := ih (j + 1) (fun i hi => by
        simpa only [Nat.add_assoc, Nat.add_comm 1 i] using h (i + 1) (by omega))
      rw [Nat.add_succ, gilbreathRow, abs_sub_nat]
      omega

private theorem residues_of_apex_four (r t j : ℕ)
    (h : ∀ i ≤ t, gilbreathRow r (j + i) ≤ 4) (hfour : gilbreathRow (r + t) j = 4) :
    (∀ i ≤ t, gilbreathRow r (j + i) % 4 = 0) ∧ ∃ i ≤ t, gilbreathRow r (j + i) = 4 := by
  induction t generalizing r j with
  | zero =>
      refine ⟨?_, ⟨0, Nat.le_refl 0, by simpa using hfour⟩⟩
      intro i hi
      obtain rfl : i = 0 := by omega
      change gilbreathRow r j = 4 at hfour
      simp [hfour]
  | succ t ih =>
      have hr : r + (t + 1) = r + 1 + t := by omega
      have h' (i : ℕ) (hi : i ≤ t) : gilbreathRow (r + 1) (j + i) ≤ 4 := by
        have hl := h i (by omega)
        have hh := h (i + 1) (by omega)
        rw [gilbreathRow, abs_sub_nat, Nat.add_assoc]
        omega
      obtain ⟨hmod, k, hk, hmax⟩ := ih (r + 1) j h' (by rwa [← hr])
      have hedge (i : ℕ) (hi : i ≤ t) :
          gilbreathRow r (j + i) % 4 = gilbreathRow r (j + (i + 1)) % 4 := by
        have he := hmod i hi
        rw [gilbreathRow, abs_sub_nat, Nat.add_assoc] at he
        omega
      have hw : ∃ i ≤ t + 1, gilbreathRow r (j + i) = 4 := by
        have hleft := h k (by omega)
        have hright := h (k + 1) (by omega)
        rw [gilbreathRow, abs_sub_nat, Nat.add_assoc] at hmax
        by_cases hx : gilbreathRow r (j + k) = 4
        · exact ⟨k, by omega, hx⟩
        · exact ⟨k + 1, by omega, by omega⟩
      have hchain : ∀ i ≤ t + 1, gilbreathRow r (j + i) % 4 = gilbreathRow r j % 4 := by
        intro i
        induction i with
        | zero => simp
        | succ i iih =>
            intro hi
            exact (hedge i (by omega)).symm.trans (iih (by omega))
      obtain ⟨i, hi, hv⟩ := hw
      have hz := hchain i hi
      rw [hv] at hz
      exact ⟨fun k hk => (hchain k hk).trans hz.symm, ⟨i, hi, hv⟩⟩

/-- A magnitude bound on a finite segment of each dyadic row. -/
def H1 : Prop := ∀ m : ℕ, 6 ≤ m → ∀ j ≤ 3 * 2 ^ m, gilbreathRow (2 ^ m) j ≤ 4

/-- At each relevant dyadic shift, one pair of lucky numbers disagrees modulo four. -/
def H2 : Prop := ∀ m : ℕ, 6 ≤ m → ∃ j ≤ 2 ^ m, lucky j % 4 ≠ lucky (j + 2 ^ m) % 4

theorem main : H1 → H2 → OMA.R_oeis_a054978_R1.H1 := by
  intro ha hb n hn
  let m := (n / 2).log2
  have hnz : n / 2 ≠ 0 := by omega
  have hm : 6 ≤ m := (Nat.le_log2 hnz).2 (by omega)
  obtain ⟨hlo, hhi⟩ := (Nat.log2_eq_iff (n := n / 2) (k := m) hnz).mp rfl
  rw [Nat.pow_succ] at hhi
  let r := 2 ^ m
  have hsum : r + (n - r) = n := by dsimp [r]; omega
  have hbase : ∀ i ≤ n - r, gilbreathRow r (0 + i) ≤ 4 := fun i hi => by
    simpa only [Nat.zero_add] using ha m hm i (by dsimp [r] at hi; omega)
  have hcap := local_cap r (n - r) 0 hbase
  rw [hsum] at hcap
  have heven := uniform_parity n 0
  rw [if_neg (by omega)] at heven
  suffices hne : gilbreathRow n 0 ≠ 4 by unfold a; omega
  intro hf
  have hzero := (residues_of_apex_four r (n - r) 0 hbase (by rwa [hsum])).1
  obtain ⟨i, hi, hdiff⟩ := hb m hm
  have hrowmod := hzero i (by dsimp [r]; omega)
  simp only [Nat.zero_add] at hrowmod
  have he := dyadic_parity m 0 i
  simp only [Nat.zero_add, gilbreathRow] at he
  have ho1 : lucky i % 2 = 1 := odd_sieve _ _
  have ho2 : lucky (i + 2 ^ m) % 2 = 1 := odd_sieve _ _
  dsimp [r] at hrowmod
  omega

end OMA.R_oeis_a054978_R1_H1_R1

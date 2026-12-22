import OMAReductions.R_oeis_a307812_R2

-- Credit: @kimihiro64
namespace OMA.R_oeis_a307812_R2_H2_R1

private def tri (n : Nat) : Nat := n * (n + 1) / 2

private theorem tri_mod (n : Nat) : tri n % 100 = tri (n % 200) % 100 := by
  let r := n % 200
  let q := n / 200
  have h : n = r + 200 * q := (Nat.mod_add_div n 200).symm
  have e : n * (n + 1) = r * (r + 1) + 200 * (200*q*q + 2*r*q + q) := by
    rw [h]
    ring
  unfold tri
  change n * (n + 1) / 2 % 100 = r * (r + 1) / 2 % 100
  omega

private theorem check_residue : ∀ i : Fin 200, i.val % 2 = 1 → 5 ∣ i.val →
    (tri i.val % 10) % 2 = 1 → (tri i.val / 10 % 10) % 2 = 1 →
    i.val % 20 = 5 ∧ (25 ∣ i.val → i.val = 125) := by
  unfold tri
  decide +kernel

theorem odd_suffix (n : Nat) (hn : 105 ≤ n) (ho : ¬ 2 ∣ n) (h5 : 5 ∣ n)
    (he : (Nat.digits 10 (tri n)).prod = n) :
    n % 20 = 5 ∧ (25 ∣ n → n % 200 = 125) := by
  have hlarge : n ≤ tri n := by
    apply (Nat.le_div_iff_mul_le (by decide : (0 : Nat) < 2)).mpr
    exact Nat.mul_le_mul_left n (by omega)
  have hpos : tri n ≠ 0 := by omega
  have hpos' : tri n / 10 ≠ 0 := by omega
  rw [Nat.digits_eq_cons_digits_div (by decide) hpos,
      Nat.digits_eq_cons_digits_div (by decide) hpos'] at he
  simp only [List.prod_cons] at he
  have ha : (tri n % 10) % 2 = 1 := by
    by_contra hh
    have hd : 2 ∣ tri n % 10 := by omega
    exact ho (he ▸ dvd_mul_of_dvd_left hd _)
  have hb : (tri n / 10 % 10) % 2 = 1 := by
    by_contra hh
    have hd : 2 ∣ tri n / 10 % 10 := by omega
    exact ho (he ▸ dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hd _) _)
  have hm := tri_mod n
  have hr1 : (n % 200) % 2 = 1 := by omega
  have hr5 : 5 ∣ n % 200 := by omega
  have hr0 : (tri (n % 200) % 10) % 2 = 1 := by omega
  have hr2 : (tri (n % 200) / 10 % 10) % 2 = 1 := by omega
  have check0 := check_residue ⟨n % 200, Nat.mod_lt _ (by decide)⟩ hr1 hr5 hr0 hr2
  change (n % 200) % 20 = 5 ∧ (25 ∣ n % 200 → n % 200 = 125) at check0
  exact ⟨by omega, fun hd => check0.2 (by omega)⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem finite_check : ∀ j : Fin 256,
    let n := 105 * (2*j.val + 1)
    (Nat.digits 10 (tri n)).prod ≠ n := by
  unfold tri
  decide +kernel

set_option maxHeartbeats 2000000 in
private theorem reduce
    (h1 : ∀ n : Nat, 53655 < n → 105 ∣ n → n % 20 = 5 → ¬ 25 ∣ n →
      (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n)
    (h2 : ∀ n : Nat, 53655 < n → 105 ∣ n → n % 200 = 125 →
      (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n) :
    OMA.R_oeis_a307812_R2.H2 := by
  intro n hn ho h5 h21 he
  have h105 : 105 ∣ n := by
    exact (show Nat.Coprime 5 21 by decide).mul_dvd_of_dvd_of_dvd h5 h21
  obtain ⟨q, hq⟩ := h105
  have hoq : q % 2 = 1 := by omega
  by_cases hsmall : n ≤ 53655
  · let j := q / 2
    have hj : j < 256 := by omega
    have hform : 105 * (2*j + 1) = n := by omega
    have hx := finite_check ⟨j, hj⟩
    change (Nat.digits 10 (tri (105 * (2*j + 1)))).prod ≠ 105 * (2*j + 1) at hx
    rw [hform] at hx
    exact hx he
  · have hh : 105 ≤ n := by omega
    have hp : (Nat.digits 10 (tri n)).prod = n := he
    obtain ⟨ht, ht'⟩ := odd_suffix n hh ho h5 hp
    by_cases hh' : 25 ∣ n
    · exact h2 n (by omega) ⟨q, hq⟩ (ht' hh') he
    · exact h1 n (by omega) ⟨q, hq⟩ ht hh' he

/-- Multiples of 105 above the checked block, with exactly one factor of 5. -/
def H1 : Prop := ∀ n : Nat, 53655 < n → 105 ∣ n → n % 20 = 5 → ¬ 25 ∣ n →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

/-- Multiples of 105 above the checked block, with at least two factors of 5. -/
def H2 : Prop := ∀ n : Nat, 53655 < n → 105 ∣ n → n % 200 = 125 →
  (Nat.digits 10 (n * (n + 1) / 2)).prod ≠ n

theorem main : H1 → H2 → OMA.R_oeis_a307812_R2.H2 := reduce

end OMA.R_oeis_a307812_R2_H2_R1

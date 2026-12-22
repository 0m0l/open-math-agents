import OMAStatements.S_oeis_a350542

open OMA.S_oeis_a350542

namespace OMA.P_oeis_a350542

lemma no_div {n k : ℕ} (h : Nat.Prime n) (hk : 2 ≤ k) (hn : k < n) :
    ¬ k ∣ n := by
  intro hd
  have he := (Nat.dvd_prime_two_le h hk).mp hd
  omega

lemma residues (m : ℕ) (hm : 6 < m) (ht : Twin m) :
    m % 30 = 0 ∨ m % 30 = 12 ∨ m % 30 = 18 := by
  obtain ⟨hp, hq⟩ := ht
  have h2 : ¬ 2 ∣ m - 1 := no_div hp (by omega) (by omega)
  have h3 : ¬ 3 ∣ m - 1 := no_div hp (by omega) (by omega)
  have h3' : ¬ 3 ∣ m + 1 := no_div hq (by omega) (by omega)
  have h5 : ¬ 5 ∣ m - 1 := no_div hp (by omega) (by omega)
  have h5' : ¬ 5 ∣ m + 1 := no_div hq (by omega) (by omega)
  have e2 : m % 2 = 0 := by
    by_contra he
    apply h2
    exact ⟨m / 2, by omega⟩
  have e31 : m % 3 ≠ 1 := by
    intro he
    apply h3
    exact ⟨m / 3, by omega⟩
  have e32 : m % 3 ≠ 2 := by
    intro he
    apply h3'
    exact ⟨m / 3 + 1, by omega⟩
  have e3 : m % 3 = 0 := by omega
  have e5 : m % 5 ≠ 1 := by
    intro he
    apply h5
    exact ⟨m / 5, by omega⟩
  have e5' : m % 5 ≠ 4 := by
    intro he
    apply h5'
    exact ⟨m / 5 + 1, by omega⟩
  rw [← Nat.mod_mod_of_dvd m (by decide : 2 ∣ 30)] at e2
  rw [← Nat.mod_mod_of_dvd m (by decide : 3 ∣ 30)] at e3
  rw [← Nat.mod_mod_of_dvd m (by decide : 5 ∣ 30)] at e5 e5'
  have hlt : m % 30 < 30 := Nat.mod_lt _ (by decide)
  interval_cases h : m % 30 <;> norm_num at *

lemma diff_mod {a b : ℕ} (hab : a < b) (h : b - a < 30) :
    a % 30 ≠ b % 30 := by
  omega

end OMA.P_oeis_a350542

open OMA.P_oeis_a350542

theorem OMA.solution : type_of% @OMA.S_oeis_a350542.main := by
  constructor
  · intro x y z w hx hs
    obtain ⟨htx, hty, htz, htw, hxy, hyz, hzw, _⟩ := hs
    by_contra h
    have rx := residues x hx htx
    have ry := residues y (by omega) hty
    have rz := residues z (by omega) htz
    have rw := residues w (by omega) htw
    have dxy := diff_mod hxy (by omega)
    have dxz := diff_mod (a := x) (b := z) (by omega) (by omega)
    have dxw := diff_mod (a := x) (b := w) (by omega) (by omega)
    have dyz := diff_mod hyz (by omega)
    have dyw := diff_mod (a := y) (b := w) (by omega) (by omega)
    have dzw := diff_mod hzw (by omega)
    omega
  · refine ⟨12, 18, 30, 42, ?_, ?_, ?_⟩
    · decide
    · unfold Successive Twin
      decide
    · decide

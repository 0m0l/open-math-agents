import OMAStatements.S_mo_139304
import Mathlib

open OMA.S_mo_139304 in
theorem volc139304 (m : ℕ) (s : Finset (V m)) : vol (complete m) s = s.card * (2 * m - 1) := by
  unfold vol complete
  rw [Finset.sum_congr rfl (fun v _ => by rw [Finset.card_erase_of_mem (Finset.mem_univ v)]),
    Finset.sum_const, smul_eq_mul]
  simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

open OMA.S_mo_139304 in
theorem cutc139304 (m : ℕ) (s : Finset (V m)) : cut (complete m) s = s.card * (2 * m - s.card) := by
  unfold cut complete
  rw [Finset.sum_congr rfl (fun v hv => by
      rw [show Finset.univ.erase v \ s = sᶜ by
        ext w; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
          Finset.mem_compl]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨fun e => h (e ▸ hv), h⟩]),
    Finset.sum_const, smul_eq_mul, Finset.card_compl]
  simp [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

open OMA.S_mo_139304 in
theorem hcomp139304 (m : ℕ) (hm : 2 ≤ m) : h (complete m) = (m : ℝ) / (2 * m - 1) := by
  apply IsLeast.csInf_eq
  have hcard : (Finset.univ : Finset (V m)).card = 2 * m := by
    simp [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]
  have h2m : (1 : ℝ) ≤ 2 * m - 1 := by
    have : (2 : ℝ) ≤ m := by exact_mod_cast hm
    linarith
  constructor
  · have hc : ((Finset.univ : Finset (Fin m)) ×ˢ ({true} : Finset Bool)).card = m := by simp
    refine ⟨(Finset.univ : Finset (Fin m)) ×ˢ ({true} : Finset Bool), ?_, ?_, ?_⟩
    · rw [volc139304, hc]; apply Nat.mul_pos (by omega); omega
    · rw [volc139304, volc139304, hc, hcard]; nlinarith
    · rw [volc139304, cutc139304, hc, show 2 * m - m = m by omega,
        Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ 2 * m)]
      push_cast
      field_simp
  · rintro x ⟨s, h1, h2, rfl⟩
    rw [volc139304] at h1
    rw [volc139304, volc139304, hcard] at h2
    rw [volc139304, cutc139304]
    have hk1 : 1 ≤ s.card := by
      rcases Nat.eq_zero_or_pos s.card with h | h
      · rw [h] at h1; simp at h1
      · exact h
    have hkm : s.card ≤ m := by
      have h3 : 0 < 2 * m - 1 := by omega
      have := Nat.le_of_mul_le_mul_right (by linarith : 2 * s.card * (2 * m - 1) ≤ 2 * m * (2 * m - 1)) h3
      omega
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega : s.card ≤ 2 * m),
      Nat.cast_sub (by omega : 1 ≤ 2 * m)]
    push_cast
    have hk : (1 : ℝ) ≤ s.card := by exact_mod_cast hk1
    have hkm' : (s.card : ℝ) ≤ m := by exact_mod_cast hkm
    rw [div_le_div_iff₀ (by linarith) (by nlinarith)]
    nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s.card) (by linarith : (0:ℝ) ≤ 2 * m - 1))
      (by linarith : (0:ℝ) ≤ m - s.card)]

open OMA.S_mo_139304 in
theorem hmatch139304 (m : ℕ) (hm : 2 ≤ m) : h (matching m) = 0 := by
  apply IsLeast.csInf_eq
  constructor
  · have h0 : 0 < m := by omega
    let s : Finset (V m) := {(⟨0, h0⟩, false), (⟨0, h0⟩, true)}
    have hvol : vol (matching m) s = 2 := by
      simp [s, vol, matching]
    have hvolu : vol (matching m) Finset.univ = 2 * m := by
      simp [vol, matching, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_bool, mul_comm]
    have hcut : cut (matching m) s = 0 := by
      simp [s, cut, matching]
    refine ⟨s, by rw [hvol]; norm_num, by rw [hvol, hvolu]; omega, ?_⟩
    rw [hcut]; simp
  · rintro x ⟨s, -, -, rfl⟩
    positivity

theorem OMA.solution : type_of% @OMA.S_mo_139304.main := by
  intro m hm p hp0 hp1 c
  simp only [OMA.S_mo_139304.avg, hcomp139304 m hm, hmatch139304 m hm]
  constructor <;> ring

import OMAReductions.R_oeis_a383131_R1

-- Reduction oeis-a383131.R1.H3.R1 of step oeis-a383131.R1.H3
-- Credit: @kimihiro64

namespace OMA.R_oeis_a383131_R1_H3_R1

open OMA.S_oeis_a383131 OMA.R_oeis_a383131_R1
open Function

theorem seven (t : ℤ) : f^[7] (16 * t + 15) = 27 * t + 25 := by
  have h1 : f (16 * t + 15) = 48 * t + 46 := by rw [f_odd (by omega)]; ring
  have h2 : f (48 * t + 46) = -24 * t - 23 := by rw [f_even (by omega)]; omega
  have h3 : f (-24 * t - 23) = -72 * t - 68 := by rw [f_odd (by omega)]; ring
  have h4 : f (-72 * t - 68) = 36 * t + 34 := by rw [f_even (by omega)]; omega
  have h5 : f (36 * t + 34) = -18 * t - 17 := by rw [f_even (by omega)]; omega
  have h6 : f (-18 * t - 17) = -54 * t - 50 := by rw [f_odd (by omega)]; ring
  have h7 : f (-54 * t - 50) = 27 * t + 25 := by rw [f_even (by omega)]; omega
  show f (f (f (f (f (f (f (16 * t + 15))))))) = _
  rw [h1,h2,h3,h4,h5,h6,h7]

private theorem f_four (x : ℤ) : f^[2] (4 * x) = x := by
  have h1 : f (4 * x) = -2 * x := by rw [f_even (by omega)]; omega
  have h2 : f (-2 * x) = x := by rw [f_even (by omega)]; omega
  show f (f (4 * x)) = _
  rw [h1,h2]

private theorem four_pow (a : ℕ) : f^[2 * a] ((4 : ℤ) ^ a) = 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [pow_succ', show 2 * (a + 1) = 2 * a + 2 by omega,
      Function.iterate_add_apply, f_four, ih]

theorem signed_power_entry {t : ℤ} {a : ℕ}
    (h : 27 * t + 25 = (4 : ℤ)^a ∨ 27 * t + 25 = -2 * (4 : ℤ)^a) :
    ∃ k : ℕ, f^[k] (16 * t + 15) = 1 := by
  rcases h with h | h
  · exact ⟨2*a+7, by rw [Function.iterate_add_apply, seven, h, four_pow]⟩
  · have hstep : f (-2 * (4 : ℤ)^a) = (4 : ℤ)^a := by
      rw [f_even (by omega)]
      omega
    exact ⟨(2*a+1)+7, by rw [Function.iterate_add_apply, seven, h,
      Function.iterate_add_apply]; simpa only [Function.iterate_one, hstep] using four_pow a⟩

theorem both_families (k : ℕ) :
    (∃ t : ℤ, 27*t+25 = (4 : ℤ)^(9*k+5) ∧ ∃ j : ℕ, f^[j] (16*t+15) = 1) ∧
    (∃ t : ℤ, 27*t+25 = -2*(4 : ℤ)^(9*k) ∧ ∃ j : ℕ, f^[j] (16*t+15) = 1) := by
  have hbase : (1 : ℤ) ≡ 4^9 [ZMOD 27] := by decide
  have hpow : (1 : ℤ) ≡ 4^(9*k) [ZMOD 27] := by
    rw [pow_mul]
    simpa using hbase.pow k
  have hp0 : (25 : ℤ) ≡ 4^5 [ZMOD 27] := by decide
  have hp1 : (25 : ℤ) ≡ 4^(9*k+5) [ZMOD 27] := hp0.trans (by
    simpa only [one_mul, pow_add] using hpow.mul_right ((4 : ℤ)^5))
  have hn0 : (25 : ℤ) ≡ -2 [ZMOD 27] := by decide
  have hn1 : (25 : ℤ) ≡ -2*4^(9*k) [ZMOD 27] := hn0.trans (by
    simpa only [mul_one] using hpow.mul_left (-2))
  obtain ⟨p,hp⟩ := hp1.dvd
  obtain ⟨q,hq⟩ := hn1.dvd
  have ep : 27*p+25 = (4 : ℤ)^(9*k+5) := by omega
  have eq : 27*q+25 = -2*(4 : ℤ)^(9*k) := by omega
  exact ⟨⟨p,ep,signed_power_entry (Or.inl ep)⟩,⟨q,eq,signed_power_entry (Or.inr eq)⟩⟩

private theorem block (b : ℤ) (T : Array ℕ)
    (h : ∀ i : Fin 128, f^[(T[i.val]?.getD 0)] (16*(b+i.val)+15) = 1)
    (t : ℤ) (hl : b ≤ t) (hu : t < b+128) :
    ∃ k : ℕ, f^[k] (16*t+15) = 1 := by
  let i : Fin 128 := ⟨(t-b).toNat, by omega⟩
  have hi : b + (i.val : ℤ) = t := by dsimp [i]; omega
  refine ⟨T[i.val]?.getD 0, ?_⟩
  simpa only [hi] using h i

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block0 (t : ℤ) (hl : 0 ≤ t) (hu : t < 128) :
    ∃ k : ℕ, f^[k] (16 * t + 15) = 1 := by
  let T : Array ℕ := #[53,23,65,68,58,22,74,25,64,28,41,67,31,31,119,70,83,96,109,122,73,24,37,99,37,50,138,76,76,27,102,102,115,53,66,141,79,17,92,30,43,43,56,118,118,56,131,144,69,82,82,95,33,95,33,46,108,46,59,121,59,59,134,147,147,85,98,85,36,23,36,98,36,111,36,111,49,49,49,124,137,62,75,137,75,75,75,88,88,26,88,39,101,101,101,101,52,39,114,39,114,52,52,52,65,52,65,140,65,65,65,140,91,78,78,78,29,29,153,29,91,91,104,104,104,42,104,104]
  have hv : ∀ i : Fin 128, f^[(T[i.val]?.getD 0)] (16 * ((0 : ℤ) + i.val) + 15) = 1 := by
    decide +kernel
  exact block 0 T hv t hl hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block1 (t : ℤ) (hl : -128 ≤ t) (hu : t < 0) :
    ∃ k : ℕ, f^[k] (16 * t + 15) = 1 := by
  let T : Array ℕ := #[86,135,60,135,60,60,60,60,47,60,122,47,60,60,246,47,109,109,47,171,96,34,96,34,83,83,158,83,83,83,145,70,70,70,132,57,132,57,44,44,44,57,106,44,106,31,168,93,93,31,80,80,80,80,142,67,129,67,54,54,41,41,41,103,41,28,90,90,28,28,77,77,64,64,126,126,51,38,175,100,38,38,87,87,74,74,61,61,123,61,110,97,97,84,84,71,71,58,182,32,94,19,81,68,55,42,29,91,78,65,127,52,88,75,49,49,23,59,46,69,30,66,89,37,34,18,48,2]
  have hv : ∀ i : Fin 128, f^[(T[i.val]?.getD 0)] (16 * ((-128 : ℤ) + i.val) + 15) = 1 := by
    decide +kernel
  exact block (-128) T hv t hl hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block2 (t : ℤ) (hl : 768 ≤ t) (hu : t < 896) :
    ∃ k : ℕ, f^[k] (16 * t + 15) = 1 := by
  let T : Array ℕ := #[86,73,73,73,73,210,86,73,73,73,73,148,73,73,148,73,86,86,86,73,73,86,148,73,148,73,148,148,148,86,148,86,99,86,148,86,86,24,161,161,161,86,86,86,86,86,223,86,86,161,86,86,161,86,161,161,86,37,99,99,99,99,161,99,86,99,86,99,99,37,37,37,161,161,99,99,99,161,99,99,37,99,174,174,37,99,99,99,99,99,99,99,99,174,174,99,174,99,99,99,99,50,112,50,112,112,112,50,50,37,99,112,112,37,174,50,37,112,174,112,112,125,174,112,112,50,125,50]
  have hv : ∀ i : Fin 128, f^[(T[i.val]?.getD 0)] (16 * ((768 : ℤ) + i.val) + 15) = 1 := by
    decide +kernel
  exact block 768 T hv t hl hu

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem block3 (t : ℤ) (hl : -896 ≤ t) (hu : t < -768) :
    ∃ k : ℕ, f^[k] (16 * t + 15) = 1 := by
  let T : Array ℕ := #[143,143,68,143,68,143,81,81,81,143,81,81,81,143,143,68,68,156,143,143,68,68,68,81,205,68,68,68,68,68,81,68,143,143,81,81,68,68,130,81,81,68,130,130,130,130,130,130,267,55,130,55,68,55,130,68,68,68,68,130,55,130,192,130,130,55,55,55,192,192,130,55,55,55,68,130,130,68,267,68,130,68,205,117,68,117,117,117,192,117,117,254,117,117,117,117,55,42,192,55,55,42,117,42,130,117,117,179,117,42,179,42,117,117,117,104,42,42,117,55,55,55,104,104,104,104,179,104]
  have hv : ∀ i : Fin 128, f^[(T[i.val]?.getD 0)] (16 * ((-896 : ℤ) + i.val) + 15) = 1 := by
    decide +kernel
  exact block (-896) T hv t hl hu

def H1 : Prop :=
  ∀ t : ℤ, 128 ≤ t → (t < 768 ∨ 896 ≤ t) →
    (∀ a : ℕ, 27*t+25 ≠ (4 : ℤ)^a ∧ 27*t+25 ≠ -2*(4 : ℤ)^a) →
    ∃ k : ℕ, f^[k] (16*t+15) = 1

def H2 : Prop :=
  ∀ t : ℤ, t < -128 → (t < -896 ∨ -768 ≤ t) →
    (∀ a : ℕ, 27*t+25 ≠ (4 : ℤ)^a ∧ 27*t+25 ≠ -2*(4 : ℤ)^a) →
    ∃ k : ℕ, f^[k] (16*t+15) = 1

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1.H3 := by
  intro h1 h2 n hn
  let t := n / 16
  have he : n = 16*t+15 := by dsimp [t]; omega
  rw [he]
  by_cases h : ∃ a : ℕ, 27*t+25 = (4 : ℤ)^a ∨ 27*t+25 = -2*(4 : ℤ)^a
  · obtain ⟨a, ha⟩ := h
    exact signed_power_entry ha
  have hnone (a : ℕ) : 27*t+25 ≠ (4 : ℤ)^a ∧ 27*t+25 ≠ -2*(4 : ℤ)^a :=
    ⟨fun e => h ⟨a,Or.inl e⟩, fun e => h ⟨a,Or.inr e⟩⟩
  by_cases hp : 0 ≤ t
  · by_cases hb : t < 128
    · exact block0 t hp hb
    by_cases hc : 768 ≤ t ∧ t < 896
    · exact block2 t hc.1 hc.2
    · exact h1 t (by omega) (by omega) hnone
  · by_cases hb : -128 ≤ t
    · exact block1 t hb (by omega)
    by_cases hc : -896 ≤ t ∧ t < -768
    · exact block3 t hc.1 hc.2
    · exact h2 t (by omega) (by omega) hnone

end OMA.R_oeis_a383131_R1_H3_R1

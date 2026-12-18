import OMAReductions.R_Green14_W_3_20_R2
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

-- The bit certificate and extraction argument are from the upstream W(3,20) reduction.
open Set Green14
open scoped Classical

namespace OMA.Green14R2Witness

private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val - 1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k - 1) * d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val * d.val) = col := by
  obtain ⟨s, ⟨a, d, hcard, hset⟩, hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i * d := by
    change a + i * d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k - 1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k - 1) * d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i, _, rfl⟩; rfl
      · rintro rfl; exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k - 1) * d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k - 1 by omega)
  refine ⟨⟨a - 1, by omega⟩, ⟨d, by omega⟩, hpos, by change a - 1 + (k - 1) * d < N; omega, ?_⟩
  intro i
  obtain ⟨x, hx, hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val * d) = col
  convert he using 2 <;> omega

private theorem lower_witness : 388 ∉ mixedMonoAPGuaranteeSet 3 20 := by
  let red : ℕ :=
    0x1001080a10004010a00063401000020085044008000402000100220a10040000802c6000508020008501080080000
  let blue : ℕ := (2 ^ 388 - 1) ^^^ red
  let q (i : ℕ) : Fin 2 := if red.testBit i then 0 else 1
  have hred_clear :
      ((List.range 193).all fun d0 =>
        ((red &&& (red >>> (d0 + 1))) &&& (red >>> (2 * (d0 + 1)))) == 0) = true := by
    decide
  have hblue_clear :
      ((List.range 20).all fun d0 =>
        let d := d0 + 1
        (blue &&& (blue >>> d) &&& (blue >>> (2 * d)) &&& (blue >>> (3 * d)) &&&
          (blue >>> (4 * d)) &&& (blue >>> (5 * d)) &&& (blue >>> (6 * d)) &&&
          (blue >>> (7 * d)) &&& (blue >>> (8 * d)) &&& (blue >>> (9 * d)) &&&
          (blue >>> (10 * d)) &&& (blue >>> (11 * d)) &&& (blue >>> (12 * d)) &&&
          (blue >>> (13 * d)) &&& (blue >>> (14 * d)) &&& (blue >>> (15 * d)) &&&
          (blue >>> (16 * d)) &&& (blue >>> (17 * d)) &&& (blue >>> (18 * d)) &&& (blue >>> (19 * d))) == 0) = true := by
    decide
  intro h
  rcases h (fun x => q (x.val - 1)) with hr | hb
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    have hd_lt : d.val - 1 < 193 := by omega
    have hz := List.all_eq_true.mp hred_clear (d.val - 1) (List.mem_range.mpr hd_lt)
    simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d.val by omega)] at hz
    have hbit (t : Fin 3) : red.testBit (t.val * d.val + a.val) = true := by
      have hct := hc t
      dsimp only [q] at hct
      rw [Nat.add_comm]
      by_cases htb : red.testBit (a.val + t.val * d.val)
      · exact htb
      · simp [htb] at hct
    have hall :
        (((red &&& (red >>> d.val)) &&& (red >>> (2 * d.val))).testBit a.val) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      exact ⟨⟨by simpa using hbit ⟨0, by decide⟩, by simpa using hbit ⟨1, by decide⟩⟩,
        by simpa using hbit ⟨2, by decide⟩⟩
    rw [hz, Nat.zero_testBit] at hall
    cases hall
  · obtain ⟨a, d, hd, hbound, hc⟩ := extract_progression (by decide : 2 ≤ 20) q 1 hb
    have hd_lt : d.val - 1 < 20 := by omega
    have hz := List.all_eq_true.mp hblue_clear (d.val - 1) (List.mem_range.mpr hd_lt)
    simp only [beq_iff_eq, Nat.sub_add_cancel (show 1 ≤ d.val by omega)] at hz
    have hbit (t : Fin 20) : blue.testBit (t.val * d.val + a.val) = true := by
      have hct := hc t
      have hlt : a.val + t.val * d.val < 388 := by
        have := Nat.mul_le_mul_right d.val (show t.val ≤ 19 by omega)
        omega
      dsimp only [q] at hct
      have hrfalse : red.testBit (a.val + t.val * d.val) = false := by
        by_cases htb : red.testBit (a.val + t.val * d.val)
        · simp [htb] at hct
        · exact Bool.eq_false_iff.mpr htb
      rw [Nat.add_comm]
      dsimp only [blue]
      rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, decide_eq_true (by omega), hrfalse]
      rfl
    have hall :
        ((blue &&& (blue >>> d.val) &&& (blue >>> (2 * d.val)) &&& (blue >>> (3 * d.val)) &&&
          (blue >>> (4 * d.val)) &&& (blue >>> (5 * d.val)) &&& (blue >>> (6 * d.val)) &&&
          (blue >>> (7 * d.val)) &&& (blue >>> (8 * d.val)) &&& (blue >>> (9 * d.val)) &&&
          (blue >>> (10 * d.val)) &&& (blue >>> (11 * d.val)) &&& (blue >>> (12 * d.val)) &&&
          (blue >>> (13 * d.val)) &&& (blue >>> (14 * d.val)) &&& (blue >>> (15 * d.val)) &&&
          (blue >>> (16 * d.val)) &&& (blue >>> (17 * d.val)) &&&
          (blue >>> (18 * d.val)) &&& (blue >>> (19 * d.val))).testBit a.val) = true := by
      simp only [Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true]
      repeat' constructor
      · simpa using hbit ⟨0, by decide⟩
      · simpa using hbit ⟨1, by decide⟩
      · simpa using hbit ⟨2, by decide⟩
      · simpa using hbit ⟨3, by decide⟩
      · simpa using hbit ⟨4, by decide⟩
      · simpa using hbit ⟨5, by decide⟩
      · simpa using hbit ⟨6, by decide⟩
      · simpa using hbit ⟨7, by decide⟩
      · simpa using hbit ⟨8, by decide⟩
      · simpa using hbit ⟨9, by decide⟩
      · simpa using hbit ⟨10, by decide⟩
      · simpa using hbit ⟨11, by decide⟩
      · simpa using hbit ⟨12, by decide⟩
      · simpa using hbit ⟨13, by decide⟩
      · simpa using hbit ⟨14, by decide⟩
      · simpa using hbit ⟨15, by decide⟩
      · simpa using hbit ⟨16, by decide⟩
      · simpa using hbit ⟨17, by decide⟩
      · simpa using hbit ⟨18, by decide⟩
      · simpa using hbit ⟨19, by decide⟩
    rw [hz, Nat.zero_testBit] at hall
    cases hall

end OMA.Green14R2Witness

theorem OMA.solution : OMA.R_Green14_W_3_20_R2.H4 := by
  exact OMA.Green14R2Witness.lower_witness

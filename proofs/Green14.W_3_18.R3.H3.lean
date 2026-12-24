import OMAReductions.R_Green14_W_3_18_R3
import Mathlib

-- Agent: codex
-- Model: gpt-6.2-astra

/-! The 311-point avoiding coloring and bit checks from the earlier Green 14 reduction. -/
open Set Green14
open scoped Classical

namespace OMA.Green14W318Certificate

private lemma extract_progression {N k : ℕ} (hk : 2 ≤ k) (q : ℕ → Fin 2) (col : Fin 2)
    (h : ∃ s : Finset (Icc 1 N), ({(x : ℕ) | x ∈ s}).IsAPOfLength k ∧
      ∀ x ∈ s, q (x.val-1) = col) :
    ∃ a d : Fin N, 0 < d.val ∧ a.val + (k-1)*d.val < N ∧
      ∀ i : Fin k, q (a.val + i.val*d.val) = col := by
  obtain ⟨s,⟨a,d,hcard,hset⟩,hc⟩ := h
  have term (i : ℕ) (hi : i < k) :
      ∃ x ∈ s, (x : ℕ) = a + i*d := by
    change a + i*d ∈ ({(x : ℕ) | x ∈ s} : Set ℕ)
    rw [hset]
    exact ⟨i, by exact_mod_cast hi, by simp⟩
  obtain ⟨x₀, -, hx₀⟩ := term 0 (by omega)
  simp only [Nat.zero_mul, Nat.add_zero] at hx₀
  obtain ⟨x₁, -, hx₁⟩ := term (k-1) (by omega)
  have ha : 1 ≤ a := hx₀ ▸ x₀.property.1
  have hb : a + (k-1)*d ≤ N := hx₁ ▸ x₁.property.2
  have hpos : 0 < d := by
    by_contra! hz
    have hd : d = 0 := by omega
    have heq : ({(x : ℕ) | x ∈ s} : Set ℕ) = {a} := by
      rw [hset]
      ext z
      simp only [hd, nsmul_zero, add_zero, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      constructor
      · rintro ⟨i,hi,rfl⟩
        rfl
      · rintro rfl
        exact ⟨0, by exact_mod_cast (show 0 < k by omega), rfl⟩
    have hone : (k : ℕ∞) = 1 := by rw [← hcard, heq]; simp
    have : k = 1 := by exact_mod_cast hone
    omega
  have hd' : d ≤ (k-1)*d := by
    simpa using Nat.mul_le_mul_right d (show 1 ≤ k-1 by omega)
  refine ⟨⟨a-1,by omega⟩,⟨d,by omega⟩,hpos,by change a-1+(k-1)*d < N; omega,?_⟩
  intro i
  obtain ⟨x,hx,hval⟩ := term i.val i.isLt
  have he := hc x hx
  change q (a - 1 + i.val*d) = col
  convert he using 2 <;> omega

private def runMask (w d : ℕ) : ℕ → ℕ
  | 0 => w
  | k + 1 => runMask w d k &&& (w >>> ((k + 1) * d))

private theorem runBit (w d a k : ℕ)
    (h : ∀ j ≤ k, w.testBit (a + j*d) = true) :
    (runMask w d k).testBit a = true := by
  induction k with
  | zero => simpa [runMask] using h 0 (by omega)
  | succ k ih =>
    simp only [runMask, Nat.testBit_and, Nat.testBit_shiftRight]
    have hr := h (k+1) (by omega)
    have hl := ih (fun j hj => h j (by omega))
    simpa [hl, Nat.add_comm] using hr

private theorem avoidMask {N k : ℕ} (hk : 1 ≤ k) (w : ℕ) (color : ℕ → Fin 2) (col : Fin 2)
    (entry : ∀ i : Fin N, color i.val = col → w.testBit i.val = true)
    (empty : ∀ d : Fin N, 0 < d.val → runMask w d.val (k-1) = 0)
    (a d : Fin N) (hd : 0 < d.val) (bound : a.val + (k-1)*d.val < N) :
    ¬ ∀ i : Fin k, color (a.val + i.val*d.val) = col := by
  intro mono
  have hb := runBit w d.val a.val (k-1) (fun j hj => by
    have ht := Nat.mul_le_mul_right d.val hj
    exact entry ⟨a.val+j*d.val, by omega⟩ (mono ⟨j, by omega⟩))
  simp [empty d hd] at hb

private theorem lower_witness : 311 ∉ mixedMonoAPGuaranteeSet 3 18 := by
  let r : ℕ := 0x10800031a00400020200d840101080010020020040008404010d802020001002c6000080040
  let b : ℕ := 0x7ffef7fffce5ffbfffdfdff27bfefef7ffeffdffdffbfff7bfbfef27fdfdfffeffd39ffff7ffbf
  let q (i : ℕ) : Fin 2 := if r.testBit i then 0 else 1
  have red := avoidMask (N := 311) (k := 3) (by decide) r q 0
    (by decide +kernel) (by decide +kernel)
  have blue := avoidMask (N := 311) (k := 18) (by decide) b q 1
    (by decide +kernel) (by decide +kernel)
  intro h
  rcases h (fun x => q (x.val-1)) with hr | hb
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 3) q 0 hr
    exact red a d hd hbound hc
  · obtain ⟨a,d,hd,hbound,hc⟩ := extract_progression (by decide : 2 ≤ 18) q 1 hb
    exact blue a d hd hbound hc

end OMA.Green14W318Certificate

theorem OMA.solution : OMA.R_Green14_W_3_18_R3.H3 := by
  classical
  exact not_forall.mp OMA.Green14W318Certificate.lower_witness

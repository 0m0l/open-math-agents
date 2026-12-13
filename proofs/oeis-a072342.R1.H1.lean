import OMAReductions.R_oeis_a072342_R1
import Mathlib

namespace OMA.R_oeis_a072342_R1.H1p

def go : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | f+1, d, m => if m < d*d then true else if m % d = 0 then false else go f (d+1) m

lemma go_sound : ∀ f d m, go f d m = true → m < (d+f)*(d+f) → 2 ≤ d →
    ∀ e, d ≤ e → e*e ≤ m → ¬ e ∣ m := by
  intro f
  induction f with
  | zero => intro d m _ h h2 e he hm hdv; simp at h; nlinarith
  | succ f ih =>
    intro d m h hm hd e he hem hdv
    simp only [go] at h
    split_ifs at h with h1 h2
    · nlinarith
    · rcases Nat.eq_or_lt_of_le he with rfl | hlt
      · exact absurd (Nat.mod_eq_zero_of_dvd hdv) h2
      · exact ih (d+1) m h (by have : d + 1 + f = d + (f+1) := by omega
                               rw [this]; exact hm) (by omega) e hlt hem hdv

def pb (m : ℕ) : Bool := decide (2 ≤ m) && go m 2 m

lemma pb_sound (m : ℕ) (h : pb m = true) : Nat.Prime m := by
  simp only [pb, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, h⟩ := h
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun e he hs hd => ?_⟩
  have := Nat.sqrt_le' m
  exact go_sound m 2 m h (by nlinarith) le_rfl e he (by nlinarith) hd

def rv (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

def chk (n : ℕ) : Bool := (List.range (n+1)).any fun k => pb (k * rv n + 1)

lemma chk_sound (n : ℕ) (h : chk n = true) :
    ∃ k : ℕ, k ≤ n ∧ Nat.Prime (k * OMA.S_oeis_a072342.reverseDigits n + 1) := by
  simp only [chk, List.any_eq_true, List.mem_range] at h
  obtain ⟨k, hk, hp⟩ := h
  exact ⟨k, by omega, pb_sound _ hp⟩

set_option maxRecDepth 100000 in
lemma c1 : ∀ n ∈ List.range' 1 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c2 : ∀ n ∈ List.range' 501 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c3 : ∀ n ∈ List.range' 1001 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c4 : ∀ n ∈ List.range' 1501 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c5 : ∀ n ∈ List.range' 2001 500, chk n = true := by decide +kernel
set_option maxRecDepth 100000 in
lemma c6 : ∀ n ∈ List.range' 2501 500, chk n = true := by decide +kernel

lemma all (n : ℕ) (h1 : 1 ≤ n) (h2 : n ≤ 3000) : chk n = true := by
  have : n ∈ List.range' 1 500 ∨ n ∈ List.range' 501 500 ∨ n ∈ List.range' 1001 500 ∨
      n ∈ List.range' 1501 500 ∨ n ∈ List.range' 2001 500 ∨ n ∈ List.range' 2501 500 := by
    simp only [List.mem_range'_1]; omega
  rcases this with h|h|h|h|h|h
  exacts [c1 n h, c2 n h, c3 n h, c4 n h, c5 n h, c6 n h]

end OMA.R_oeis_a072342_R1.H1p

theorem OMA.solution : OMA.R_oeis_a072342_R1.H1 := by
  intro n h1 h2
  exact OMA.R_oeis_a072342_R1.H1p.chk_sound n (OMA.R_oeis_a072342_R1.H1p.all n h1 h2)

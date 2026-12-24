import OMAReductions.R_oeis_a337143_R1
import Mathlib

namespace A337143W
open Finset

def memD (b : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | f + 1, k => if k = 0 then false else (k % b == b - 1) || memD b f (k / b)

lemma memD_spec (b : ℕ) (hb : 2 ≤ b) : ∀ f k, k ≤ f → (memD b f k = true ↔ b - 1 ∈ Nat.digits b k) := by
  intro f
  induction f with
  | zero => intro k hk; have : k = 0 := by omega
            subst this; simp [memD]
  | succ f ih =>
    intro k hk
    by_cases h0 : k = 0
    · subst h0; simp [memD]
    · rw [Nat.digits_def' (by omega) (by omega)]
      simp only [memD, h0, if_false, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
      rw [ih (k / b) (by have := Nat.div_lt_self (Nat.pos_of_ne_zero h0) (by omega : 1 < b); omega)]
      constructor <;> rintro (h | h) <;> first | exact Or.inl h.symm | exact Or.inr h

lemma key (k s d c : ℕ) (hs : s * s ≤ k ∧ k < (s + 1) * (s + 1)) (hd : (k + 1).divisors.card = d)
    (hc : ((Icc 2 (s + 1)).filter (fun b => (k + 1) % b != 0 && memD b k k)).card = c)
    (h4 : d + c = 4) (hk : 0 < k) :
    0 < k ∧ (k + 1).divisors.card + ((Icc 2 (k.sqrt + 1)).filter fun b => ¬ b ∣ k + 1 ∧ b - 1 ∈ Nat.digits b k).card = 4 := by
  refine ⟨hk, ?_⟩
  have hsq : k.sqrt = s := (Nat.eq_sqrt.mpr hs).symm
  rw [hsq, hd]
  have : (Icc 2 (s + 1)).filter (fun b => ¬ b ∣ k + 1 ∧ b - 1 ∈ Nat.digits b k) =
      (Icc 2 (s + 1)).filter (fun b => (k + 1) % b != 0 && memD b k k) := by
    apply Finset.filter_congr
    intro b hb
    have hb2 : 2 ≤ b := (Finset.mem_Icc.mp hb).1
    rw [Bool.and_eq_true, memD_spec b hb2 k k le_rfl, bne_iff_ne, ne_eq, Nat.dvd_iff_mod_eq_zero]
  rw [this, hc, h4]

end A337143W

theorem OMA.solution : OMA.R_oeis_a337143_R1.H1 := by
  intro k hk
  simp only [Finset.mem_insert, Finset.mem_singleton] at hk
  rcases hk with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact A337143W.key 5 2 4 0 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 6 2 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 8 2 3 1 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 9 3 4 0 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 12 3 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 16 4 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 18 4 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 28 5 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 37 6 4 0 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 81 9 4 0 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 85 9 4 0 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 88 9 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 130 11 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 150 12 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 262 16 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 810 28 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 1030 32 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 1032 32 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 4132 64 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 9828 99 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 9832 99 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 10662 103 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 10666 103 2 2 ⟨by norm_num, by norm_num⟩ (by decide +kernel) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 562576 750 2 2 ⟨by norm_num, by norm_num⟩ (by rw [Nat.Prime.divisors (by norm_num)]; exact Finset.card_pair (by norm_num)) (by decide +kernel) rfl (by norm_num)
  · exact A337143W.key 562578 750 2 2 ⟨by norm_num, by norm_num⟩ (by rw [Nat.Prime.divisors (by norm_num)]; exact Finset.card_pair (by norm_num)) (by decide +kernel) rfl (by norm_num)

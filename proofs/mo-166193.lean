import OMAStatements.S_mo_166193
import Mathlib
namespace OMA.P_mo_166193
open OMA.S_mo_166193
theorem expand_zero {K : Type} (add : K → K → K) (zero : K) (h0 : add zero zero = zero) :
    ∀ l : List K, (∀ t ∈ l, t = zero) → expand add zero l = zero
  | [], _ => rfl
  | x :: xs, h => by
    simp only [expand]
    rw [h x (by simp), expand_zero add zero h0 xs (fun t ht => h t (by simp [ht])), h0]

theorem sum_ge_length {X : Type} (d : X → Nat) (hd : ∀ x, 1 ≤ d x) :
    ∀ l : List X, l.length ≤ sum d l
  | [] => by simp [sum]
  | x :: xs => by
    simp only [sum, List.length_cons]
    have := sum_ge_length d hd xs; have := hd x; omega

theorem sum_pos_of_ne_nil (l : List Nat) (h : l ≠ []) : 0 < sum (fun j => j + 1) l := by
  cases l with
  | nil => exact absurd rfl h
  | cons x xs => simp only [sum]; omega
end OMA.P_mo_166193
/-- Nonempty bad lists give positive degrees; a nonzero expansion has a nonzero term, whose r factors give det ≥ sum of degrees ≥ r; the converse uses det q = deg i. -/
theorem OMA.solution : type_of% @OMA.S_mo_166193.main := by
  intro I Q K zero add deg bad rank det terms factors h0 hdeg hrank hexp hterm
  have part1 : (∀ i, bad i ≠ []) → ∀ q, rank q ≤ det q := by
    intro hb q
    have hd : ∀ i, 1 ≤ deg i := by
      intro i
      have := OMA.P_mo_166193.sum_pos_of_ne_nil _ (hb i)
      have := hdeg i
      omega
    by_cases hall : ∀ t ∈ terms q, t = zero
    · exact absurd (OMA.P_mo_166193.expand_zero add zero h0 _ hall) (hexp q)
    · push_neg at hall
      obtain ⟨t, ht, htz⟩ := hall
      obtain ⟨hl, z, hz⟩ := hterm q t ht htz
      have := OMA.P_mo_166193.sum_ge_length deg hd (factors q t)
      omega
  refine ⟨part1, fun hq => ⟨fun hpos i => ?_, fun hb q => ?_⟩⟩
  · intro hbi
    obtain ⟨q, hq⟩ := hq i
    have h := hdeg i
    rw [hbi] at h
    simp [OMA.S_mo_166193.sum] at h
    have := hpos q
    omega
  · have := part1 hb q; have := hrank q; omega

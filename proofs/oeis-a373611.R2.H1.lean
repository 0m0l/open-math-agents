import OMAReductions.R_oeis_a373611_R2
import Mathlib

namespace OMA.A373611P
open OMA.S_oeis_a373611

def R : List ℕ → ℕ
  | [] => 1
  | d :: l => R l ||| (R l <<< d)

lemma R_complete : ∀ (l : List ℕ) (s : Finset ℕ), s ⊆ l.toFinset →
    (R l).testBit (∑ i ∈ s, i) = true := by
  intro l
  induction l with
  | nil =>
    intro s hs
    have hs0 : s = ∅ := by simpa using hs
    subst hs0
    simp [R]
  | cons d l ih =>
    intro s hs
    simp only [R, Nat.testBit_or, Bool.or_eq_true]
    by_cases hd : d ∈ s
    · right
      have hsum : ∑ i ∈ s, i = d + ∑ i ∈ s.erase d, i := (Finset.add_sum_erase s (fun i => i) hd).symm
      rw [hsum, Nat.testBit_shiftLeft]
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      refine ⟨by omega, ?_⟩
      rw [Nat.add_sub_cancel_left]
      apply ih
      intro x hx
      have hx1 := Finset.mem_erase.mp hx
      have hx2 := hs hx1.2
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx2 ⊢
      rcases hx2 with h | h
      · exact absurd h hx1.1
      · exact h
    · left
      apply ih
      intro x hx
      have hx2 := hs hx
      simp only [List.toFinset_cons, Finset.mem_insert, List.mem_toFinset] at hx2 ⊢
      rcases hx2 with h | h
      · exact absurd (h ▸ hx) hd
      · exact h

def divs (p m : ℕ) : List ℕ :=
  (List.range (m + 1)).filter (fun d => decide (0 < d) && decide (d ∣ p))

lemma notPractical (p m : ℕ) (hm : m ≤ p) (h : (R (divs p m)).testBit m = false) :
    ¬ IsPractical p := by
  rintro ⟨hp0, hp⟩
  obtain ⟨s, hs, hsum⟩ := hp m hm
  have hsub : s ⊆ (divs p m).toFinset := by
    intro x hx
    have hxd := Nat.mem_divisors.mp (hs hx)
    have hxm : x ≤ m := hsum ▸ Finset.single_le_sum (f := fun i => i) (fun i _ => Nat.zero_le i) hx
    simp only [divs, List.mem_toFinset, List.mem_filter, List.mem_range, Bool.and_eq_true,
      decide_eq_true_eq]
    exact ⟨by omega, Nat.pos_of_dvd_of_pos hxd.1 hp0, hxd.1⟩
  have h2 := R_complete _ s hsub
  rw [hsum, h] at h2
  exact absurd h2 (by decide)

def W : List ℕ := [249, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 32, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 512, 2, 2, 121, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 64, 4, 2, 2, 4, 400, 2, 2, 8, 4, 2, 2, 4, 32, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 32, 4, 2, 2, 4, 8, 2, 2, 57, 4, 2, 2, 4, 64, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 121, 2, 2, 512, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 32, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 249, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 128, 2, 2, 16, 4, 2, 2, 4, 57, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 64, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 32, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 400, 4, 2, 2, 4, 16, 2, 2, 32, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 505, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 128, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 32, 2, 2, 121, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2, 2, 32, 4, 2, 2, 4, 57, 2, 2, 8, 4, 2, 2, 4, 256, 2, 2, 16, 4, 2, 2, 4, 8, 2, 2, 8, 4, 2, 2, 4, 16, 2]

def certAux (p m : ℕ) : Bool := decide (m ≤ p) && ((R (divs p m)).testBit m == false)

def cert (k : ℕ) : Bool := certAux (325808 - polygonal k) (W.getD k 0)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
lemma certs : ∀ k < 306, cert k = true := by decide +kernel

end OMA.A373611P

open OMA.A373611P OMA.S_oeis_a373611 in
theorem OMA.solution : OMA.R_oeis_a373611_R2.H1 := by
  intro h
  obtain ⟨p, k, hp, he⟩ := h
  have hk : k < 306 := by
    by_contra hk
    push_neg at hk
    have h1 : 306 * (7 * 306 - 5) ≤ k * (7 * k - 5) := Nat.mul_le_mul hk (by omega)
    have h2 : polygonal 306 ≤ polygonal k := Nat.div_le_div_right h1
    have h3 : polygonal 306 = 326961 := by decide
    omega
  have hc := certs k hk
  simp only [cert, certAux, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
  have hp' : p = 325808 - polygonal k := by omega
  subst hp'
  exact notPractical _ _ hc.1 hc.2 hp

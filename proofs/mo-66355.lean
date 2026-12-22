import OMAStatements.S_mo_66355
import Mathlib
-- Credit: @pankajarm

open Finset

namespace OMA.X66355
open OMA.S_mo_66355

theorem sum_supp (n : ℕ) (S : Finset ℕ) (g : ℕ → ℤ) (hS : ∀ i ∈ S, i < n)
    (h : ∀ i < n, i ∉ S → g i = 0) : ∑ i ∈ range n, g i = ∑ i ∈ S, g i :=
  (sum_subset (fun x hx => by simpa using hS x hx)
    (fun x hx hx' => h x (by simpa using hx) hx')).symm

theorem ofNat {n : ℕ} (A : Fin n → Fin n → ℤ) (AN : ℕ → ℕ → ℤ) (dN : ℕ → ℚ) (kN : ℕ → ℕ)
    (hA : ∀ i j : Fin n, A i j = AN i j)
    (h1 : ∀ i < n, AN i i = 2) (h2 : ∀ i < n, ∀ j < n, i ≠ j → AN i j ≤ 0)
    (h3 : ∀ i < n, 0 < dN i ∧ dN i ≤ 1) (h4 : ∃ i < n, dN i = 1)
    (h5 : ∀ i < n, ∀ j < n, dN i * (AN i j : ℚ) = dN j * (AN j i : ℚ))
    (h6 : ∀ i < n, 0 < kN i) (h7 : ∀ j < n, ∑ i ∈ range n, (kN i : ℤ) * AN i j = 0)
    (h8 : ∃ i < n, kN i = 1) :
    isAffineCartanData A (fun i => dN i.val) (fun i => kN i.val) := by
  refine ⟨fun i => by rw [hA]; exact h1 _ i.2, fun i j hij => by
      rw [hA]; exact h2 _ i.2 _ j.2 (fun h => hij (Fin.ext h)),
    fun i => h3 _ i.2, ?_, fun i j => by rw [hA, hA]; exact h5 _ i.2 _ j.2,
    fun i => h6 _ i.2, fun j => ?_, fun g hg => ?_⟩
  · obtain ⟨i, hi, h⟩ := h4; exact ⟨⟨i, hi⟩, h⟩
  · simp only [hA]
    rw [Fin.sum_univ_eq_sum_range (fun i => (kN i : ℤ) * AN i j) n]
    exact h7 _ j.2
  · obtain ⟨i, hi, h⟩ := h8
    have := hg ⟨i, hi⟩
    simp only [h] at this
    exact Nat.dvd_one.mp this

/-! Family A_m^(1) -/
def A1N (m : ℕ) (i j : ℕ) : ℤ :=
  if i = j then 2
  else if (i + 1 = j) ∨ (j + 1 = i) ∨ (i = 0 ∧ j = m) ∨ (i = m ∧ j = 0) then -1
  else 0

theorem A1_eq (m : ℕ) (i j : Fin (m + 1)) : cartanA_1 m i j = A1N m i j := by
  simp only [cartanA_1, A1N, Fin.ext_iff]

theorem A1_data (m : ℕ) (hm : 2 ≤ m) :
    isAffineCartanData (cartanA_1 m) (fun i => (fun _ => (1 : ℚ)) i.val)
      (fun i => (fun _ => 1) i.val) := by
  refine ofNat _ (A1N m) (fun _ => 1) (fun _ => 1) (A1_eq m) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _; simp [A1N]
  · intro i _ j _ hij; unfold A1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
  · intro i _; norm_num
  · exact ⟨0, by omega, rfl⟩
  · intro i _ j _; unfold A1N; split_ifs <;> first | omega | norm_num
  · intro i _; norm_num
  · intro j hj
    simp only [Nat.cast_one, one_mul]
    by_cases h0 : j = 0
    · 
      rw [sum_supp _ {0, 1, m} _ (by intro i hi; simp at hi; omega)
        (by intro i hi hS; simp at hS; unfold A1N; split_ifs <;> omega)]
      rw [sum_insert (by simp <;> omega), sum_insert (by simp <;> omega), sum_singleton]
      unfold A1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    by_cases hm' : j = m
    · 
      rw [sum_supp _ {0, j - 1, j} _ (by intro i hi; simp at hi; omega)
        (by intro i hi hS; simp at hS; unfold A1N; split_ifs <;> omega)]
      rw [sum_insert (by simp <;> omega), sum_insert (by simp <;> omega), sum_singleton]
      unfold A1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    · rw [sum_supp _ {j - 1, j, j + 1} _ (by intro i hi; simp at hi; omega)
        (by intro i hi hS; simp at hS; unfold A1N; split_ifs <;> omega)]
      rw [sum_insert (by simp <;> omega), sum_insert (by simp <;> omega), sum_singleton]
      unfold A1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
  · exact ⟨0, by omega, rfl⟩


theorem sum2 (n a b : ℕ) (g : ℕ → ℤ) (ha : a < n) (hb : b < n) (hab : a ≠ b)
    (h : ∀ i < n, i ≠ a → i ≠ b → g i = 0) : ∑ i ∈ range n, g i = g a + g b := by
  rw [sum_supp n {a, b} g (by intro i hi; simp at hi; omega)
    (by intro i hi hS; simp at hS; exact h i hi hS.1 hS.2)]
  rw [sum_insert (by simp; omega), sum_singleton]

theorem sum3 (n a b c : ℕ) (g : ℕ → ℤ) (ha : a < n) (hb : b < n) (hc : c < n)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (h : ∀ i < n, i ≠ a → i ≠ b → i ≠ c → g i = 0) :
    ∑ i ∈ range n, g i = g a + g b + g c := by
  rw [sum_supp n {a, b, c} g (by intro i hi; simp at hi; omega)
    (by intro i hi hS; simp at hS; exact h i hi hS.1 hS.2.1 hS.2.2)]
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_singleton, add_assoc]

theorem sum4 (n a b c e : ℕ) (g : ℕ → ℤ) (ha : a < n) (hb : b < n) (hc : c < n) (he : e < n)
    (hab : a ≠ b) (hac : a ≠ c) (hae : a ≠ e) (hbc : b ≠ c) (hbe : b ≠ e) (hce : c ≠ e)
    (h : ∀ i < n, i ≠ a → i ≠ b → i ≠ c → i ≠ e → g i = 0) :
    ∑ i ∈ range n, g i = g a + g b + g c + g e := by
  rw [sum_supp n {a, b, c, e} g (by intro i hi; simp at hi; omega)
    (by intro i hi hS; simp at hS; exact h i hi hS.1 hS.2.1 hS.2.2.1 hS.2.2.2)]
  rw [sum_insert (by simp; omega), sum_insert (by simp; omega), sum_insert (by simp; omega),
    sum_singleton]
  ring

theorem symm_of' (n : ℕ) (AN : ℕ → ℕ → ℤ) (dN : ℕ → ℚ)
    (hz : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → dN i * (AN i j : ℚ) = dN j * (AN j i : ℚ))
    (hadj : ∀ i, i + 1 < n → dN i * (AN i (i + 1) : ℚ) = dN (i + 1) * (AN (i + 1) i : ℚ)) :
    ∀ i < n, ∀ j < n, dN i * (AN i j : ℚ) = dN j * (AN j i : ℚ) := by
  intro i hi j hj
  by_cases h1 : i = j
  · subst h1; rfl
  by_cases h2 : i + 1 = j
  · subst h2; exact hadj i hj
  by_cases h3 : j + 1 = i
  · subst h3; exact (hadj j hi).symm
  exact hz i j h1 h2 h3

theorem symm_of (n : ℕ) (AN : ℕ → ℕ → ℤ) (dN : ℕ → ℚ)
    (hz : ∀ i j, i ≠ j → i + 1 ≠ j → j + 1 ≠ i → AN i j = 0)
    (hadj : ∀ i, i + 1 < n → dN i * (AN i (i + 1) : ℚ) = dN (i + 1) * (AN (i + 1) i : ℚ)) :
    ∀ i < n, ∀ j < n, dN i * (AN i j : ℚ) = dN j * (AN j i : ℚ) := by
  intro i hi j hj
  by_cases h1 : i = j
  · subst h1; rfl
  by_cases h2 : i + 1 = j
  · subst h2; exact hadj i hj
  by_cases h3 : j + 1 = i
  · subst h3; exact (hadj j hi).symm
  rw [hz i j h1 h2 h3, hz j i (Ne.symm h1) h3 h2]; simp

/-! Family A_{2r}^(2) -/
def A2rN (r : ℕ) (i j : ℕ) : ℤ :=
  if i = j then 2
  else if i = 0 ∧ j = 1 then -1
  else if i = 1 ∧ j = 0 then -2
  else if i + 1 = r ∧ j = r then -1
  else if i = r ∧ j + 1 = r then -2
  else if i + 1 = j ∨ j + 1 = i then -1
  else 0

def k2 (r i : ℕ) : ℕ := if i = r then 1 else 2

def d2 (r i : ℕ) : ℚ := if i = 0 then 1 else if i = r then 1 / 4 else 1 / 2

theorem A2r_eq (r : ℕ) (i j : Fin (r + 1)) : cartanA2r_2 r i j = A2rN r i j := by
  simp only [cartanA2r_2, A2rN, Fin.ext_iff]

set_option maxHeartbeats 2000000 in
theorem A2r_data (r : ℕ) (hr : 2 ≤ r) :
    isAffineCartanData (cartanA2r_2 r) (fun i => d2 r i.val) (fun i => k2 r i.val) := by
  refine ofNat _ (A2rN r) (d2 r) (k2 r) (A2r_eq r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _; unfold A2rN; rw [if_pos rfl]
  · intro i _ j _ hij; unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
  · intro i _; unfold d2; split_ifs <;> norm_num
  · exact ⟨0, by omega, by simp [d2]⟩
  · refine symm_of _ _ _ (fun i j h1 h2 h3 => by unfold A2rN; split_ifs <;> omega) ?_
    intro i hi
    rcases (show i = 0 ∨ (i ≠ 0 ∧ i + 1 = r) ∨ (i ≠ 0 ∧ i + 1 ≠ r) by omega) with h | h | h
    · have a1 : A2rN r i (i + 1) = -1 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rN r (i + 1) i = -2 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d2 r i = 1 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      have b2 : d2 r (i + 1) = 1 / 2 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      rw [a1, a2, b1, b2]; norm_num
    · have a1 : A2rN r i (i + 1) = -1 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rN r (i + 1) i = -2 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d2 r i = 1 / 2 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      have b2 : d2 r (i + 1) = 1 / 4 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      rw [a1, a2, b1, b2]; norm_num
    · have a1 : A2rN r i (i + 1) = -1 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rN r (i + 1) i = -1 := by unfold A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d2 r i = 1 / 2 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      have b2 : d2 r (i + 1) = 1 / 2 := by unfold d2; split_ifs <;> first | omega | rfl | contradiction | simp_all | (simp_all; omega)
      rw [a1, a2, b1, b2]
  · intro i _; unfold k2; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
  · intro j hj
    by_cases h0 : j = 0
    · rw [sum2 _ 0 1 _ (by omega) (by omega) (by omega)
        (by intro i hi h1 h2; unfold A2rN; split_ifs <;> omega)]
      have e1 : (k2 r 0 : ℤ) * A2rN r 0 j = 4 := by unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (k2 r 1 : ℤ) * A2rN r 1 j = -4 := by unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
    by_cases hr' : j = r
    · rw [sum2 _ (j - 1) j _ (by omega) (by omega) (by omega)
        (by intro i hi h1 h2; unfold A2rN; split_ifs <;> omega)]
      have e1 : (k2 r (j - 1) : ℤ) * A2rN r (j - 1) j = -2 := by
        unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (k2 r j : ℤ) * A2rN r j j = 2 := by unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
    · rw [sum3 _ (j - 1) j (j + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by intro i hi h1 h2 h3; unfold A2rN; split_ifs <;> omega)]
      have e1 : (k2 r (j - 1) : ℤ) * A2rN r (j - 1) j = -2 := by
        unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (k2 r j : ℤ) * A2rN r j j = 4 := by unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e3 : (k2 r (j + 1) : ℤ) * A2rN r (j + 1) j = -2 := by
        unfold k2 A2rN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
  · exact ⟨r, by omega, by simp [k2]⟩


/-! Family A_{2r-1}^(2) -/
def A2rm1N (r : ℕ) (i j : ℕ) : ℤ :=
  if i = j then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
  else if i + 1 = r ∧ j = r then -2
  else if i = r ∧ j + 1 = r then -1
  else if (2 ≤ i ∧ 2 ≤ j ∧ i < r ∧ j < r) ∧ (i + 1 = j ∨ j + 1 = i) then -1
  else 0

def k3 (i : ℕ) : ℕ := if i ≤ 1 then 1 else 2

def d3 (r i : ℕ) : ℚ := if i = r then 1 else 1 / 2

theorem A2rm1_eq (r : ℕ) (i j : Fin (r + 1)) : cartanA2rm1_2 r i j = A2rm1N r i j := by
  simp only [cartanA2rm1_2, A2rm1N, Fin.ext_iff]

set_option maxHeartbeats 2000000 in
theorem A2rm1_sym (r : ℕ) (hr : 3 ≤ r) :
    ∀ i < r + 1, ∀ j < r + 1, d3 r i * (A2rm1N r i j : ℚ) = d3 r j * (A2rm1N r j i : ℚ) := by
  refine symm_of' _ _ _ (fun i j h1 h2 h3 => ?_) ?_
  · by_cases hs : (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0)
    · have a1 : A2rm1N r i j = -1 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rm1N r j i = -1 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d3 r i = 1 / 2 := by unfold d3; split_ifs <;> first | omega | rfl
      have b2 : d3 r j = 1 / 2 := by unfold d3; split_ifs <;> first | omega | rfl
      rw [a1, a2, b1, b2]
    · have a1 : A2rm1N r i j = 0 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rm1N r j i = 0 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      rw [a1, a2]; simp
  · intro i hi
    rcases (show i = 0 ∨ (i ≠ 0 ∧ i + 1 = r) ∨ (i ≠ 0 ∧ i + 1 ≠ r) by omega) with h | h | h
    · have a1 : A2rm1N r i (i + 1) = 0 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rm1N r (i + 1) i = 0 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      rw [a1, a2]; simp
    · have a1 : A2rm1N r i (i + 1) = -2 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rm1N r (i + 1) i = -1 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d3 r i = 1 / 2 := by unfold d3; split_ifs <;> first | omega | rfl
      have b2 : d3 r (i + 1) = 1 := by unfold d3; split_ifs <;> first | omega | rfl
      rw [a1, a2, b1, b2]; norm_num
    · have a1 : A2rm1N r i (i + 1) = -1 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : A2rm1N r (i + 1) i = -1 := by unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : d3 r i = 1 / 2 := by unfold d3; split_ifs <;> first | omega | rfl
      have b2 : d3 r (i + 1) = 1 / 2 := by unfold d3; split_ifs <;> first | omega | rfl
      rw [a1, a2, b1, b2]

set_option maxHeartbeats 2000000 in
theorem A2rm1_col (r : ℕ) (hr : 3 ≤ r) :
    ∀ j < r + 1, ∑ i ∈ range (r + 1), (k3 i : ℤ) * A2rm1N r i j = 0 := by
  intro j hj
  by_cases h0 : j = 0
  · rw [sum2 _ 0 2 _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (k3 0 : ℤ) * A2rm1N r 0 j = 2 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (k3 2 : ℤ) * A2rm1N r 2 j = -2 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases h1 : j = 1
  · rw [sum2 _ 1 2 _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (k3 1 : ℤ) * A2rm1N r 1 j = 2 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (k3 2 : ℤ) * A2rm1N r 2 j = -2 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases h2 : j = 2
  · rw [sum4 _ 0 1 2 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)
      (by intro i hi h1 h2 h3 h4; unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (k3 0 : ℤ) * A2rm1N r 0 j = -1 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (k3 1 : ℤ) * A2rm1N r 1 j = -1 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e3 : (k3 2 : ℤ) * A2rm1N r 2 j = 4 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e4 : (k3 3 : ℤ) * A2rm1N r 3 j = -2 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases hr' : j = r
  · rw [sum2 _ (j - 1) j _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (k3 (j - 1) : ℤ) * A2rm1N r (j - 1) j = -4 := by
      unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (k3 j : ℤ) * A2rm1N r j j = 4 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  · rw [sum3 _ (j - 1) j (j + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by intro i hi h1 h2 h3; unfold A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (k3 (j - 1) : ℤ) * A2rm1N r (j - 1) j = -2 := by
      unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (k3 j : ℤ) * A2rm1N r j j = 4 := by unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e3 : (k3 (j + 1) : ℤ) * A2rm1N r (j + 1) j = -2 := by
      unfold k3 A2rm1N; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith

theorem A2rm1_data (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanA2rm1_2 r) (fun i => d3 r i.val) (fun i => k3 i.val) := by
  refine ofNat _ (A2rm1N r) (d3 r) k3 (A2rm1_eq r) ?_ ?_ ?_ ?_ (A2rm1_sym r hr) ?_
    (A2rm1_col r hr) ?_
  · intro i _; unfold A2rm1N; rw [if_pos rfl]
  · intro i _ j _ hij; unfold A2rm1N; split_ifs <;> omega
  · intro i _; unfold d3; split_ifs <;> norm_num
  · exact ⟨r, by omega, by simp [d3]⟩
  · intro i _; unfold k3; split_ifs <;> omega
  · exact ⟨0, by omega, by simp [k3]⟩

/-! Family D_{r+1}^(1) -/
def DuN (r : ℕ) (i j : ℕ) : ℤ :=
  if i = j then 2
  else if (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) then -1
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then -1
  else if (i = r ∧ j + 1 = r) ∨ (i + 1 = r ∧ j = r) then -1
  else if (i = r + 1 ∧ j + 1 = r) ∨ (i + 1 = r ∧ j = r + 1) then -1
  else if (2 ≤ i ∧ 2 ≤ j ∧ i < r ∧ j < r) ∧ (i + 1 = j ∨ j + 1 = i) then -1
  else 0

def ku (r i : ℕ) : ℕ := if i ≤ 1 ∨ r ≤ i then 1 else 2

theorem Du_eq (r : ℕ) (i j : Fin (r + 2)) : cartanDrp1_1 r i j = DuN r i j := by
  simp only [cartanDrp1_1, DuN, Fin.ext_iff]

set_option maxHeartbeats 4000000 in
theorem Du_col (r : ℕ) (hr : 3 ≤ r) :
    ∀ j < r + 2, ∑ i ∈ range (r + 2), (ku r i : ℤ) * DuN r i j = 0 := by
  intro j hj
  by_cases h0 : j = 0
  · rw [sum2 _ 0 2 _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r 0 : ℤ) * DuN r 0 j = 2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r 2 : ℤ) * DuN r 2 j = -2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases h1 : j = 1
  · rw [sum2 _ 1 2 _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r 1 : ℤ) * DuN r 1 j = 2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r 2 : ℤ) * DuN r 2 j = -2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases h2 : j = 2
  · by_cases h3 : r = 3
    · subst h3
      subst h2
      simp [Finset.sum_range_succ, ku, DuN]
    · rw [sum4 _ 0 1 2 3 _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega)
        (by intro i hi h1 h2 h3 h4; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
      have e1 : (ku r 0 : ℤ) * DuN r 0 j = -1 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (ku r 1 : ℤ) * DuN r 1 j = -1 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e3 : (ku r 2 : ℤ) * DuN r 2 j = 4 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e4 : (ku r 3 : ℤ) * DuN r 3 j = -2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
  by_cases hr' : j = r
  · rw [sum2 _ (j - 1) j _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r (j - 1) : ℤ) * DuN r (j - 1) j = -2 := by
      unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r j : ℤ) * DuN r j j = 2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases hr'' : j = r + 1
  · rw [sum2 _ (r - 1) j _ (by omega) (by omega) (by omega)
      (by intro i hi h1 h2; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r (r - 1) : ℤ) * DuN r (r - 1) j = -2 := by
      unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r j : ℤ) * DuN r j j = 2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  by_cases hr3 : j + 1 = r
  · rw [sum4 _ (j - 1) j r (r + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega)
      (by intro i hi h1 h2 h3 h4; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r (j - 1) : ℤ) * DuN r (j - 1) j = -2 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r j : ℤ) * DuN r j j = 4 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e3 : (ku r r : ℤ) * DuN r r j = -1 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e4 : (ku r (r + 1) : ℤ) * DuN r (r + 1) j = -1 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith
  · rw [sum3 _ (j - 1) j (j + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by intro i hi h1 h2 h3; unfold DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
    have e1 : (ku r (j - 1) : ℤ) * DuN r (j - 1) j = -2 := by
      unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e2 : (ku r j : ℤ) * DuN r j j = 4 := by unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    have e3 : (ku r (j + 1) : ℤ) * DuN r (j + 1) j = -2 := by
      unfold ku DuN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
    linarith

set_option maxHeartbeats 2000000 in
theorem Du_data (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_1 r) (fun i => (fun _ => (1 : ℚ)) i.val)
      (fun i => ku r i.val) := by
  refine ofNat _ (DuN r) (fun _ => 1) (ku r) (Du_eq r) ?_ ?_ ?_ ?_ ?_ ?_ (Du_col r hr) ?_
  · intro i _; unfold DuN; rw [if_pos rfl]
  · intro i _ j _ hij; unfold DuN; split_ifs <;> omega
  · intro i _; norm_num
  · exact ⟨0, by omega, rfl⟩
  · intro i _ j _
    have : DuN r i j = DuN r j i := by unfold DuN; split_ifs <;> omega
    simp [this]
  · intro i _; unfold ku; split_ifs <;> omega
  · exact ⟨0, by omega, by simp [ku]⟩

/-! Family D_{r+1}^(2) -/
def DtN (r : ℕ) (i j : ℕ) : ℤ :=
  if i = j then 2
  else if i = 0 ∧ j = 1 then -2
  else if i = 1 ∧ j = 0 then -1
  else if i + 1 = r ∧ j = r then -1
  else if i = r ∧ j + 1 = r then -2
  else if i + 1 = j ∨ j + 1 = i then -1
  else 0

def kt (r i : ℕ) : ℕ := if i = 0 ∨ i = r then 1 else 2

def dt (r i : ℕ) : ℚ := if i = 0 ∨ i = r then 1 / 2 else 1

theorem Dt_eq (r : ℕ) (i j : Fin (r + 1)) : cartanDrp1_2 r i j = DtN r i j := by
  simp only [cartanDrp1_2, DtN, Fin.ext_iff]

set_option maxHeartbeats 4000000 in
theorem Dt_data (r : ℕ) (hr : 3 ≤ r) :
    isAffineCartanData (cartanDrp1_2 r) (fun i => dt r i.val) (fun i => kt r i.val) := by
  refine ofNat _ (DtN r) (dt r) (kt r) (Dt_eq r) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro i _; unfold DtN; rw [if_pos rfl]
  · intro i _ j _ hij; unfold DtN; split_ifs <;> omega
  · intro i _; unfold dt; split_ifs <;> norm_num
  · exact ⟨1, by omega, by simp [dt]; omega⟩
  · refine symm_of _ _ _ (fun i j h1 h2 h3 => by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)) ?_
    intro i hi
    rcases (show i = 0 ∨ (i ≠ 0 ∧ i + 1 = r) ∨ (i ≠ 0 ∧ i + 1 ≠ r) by omega) with h | h | h
    · have a1 : DtN r i (i + 1) = -2 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : DtN r (i + 1) i = -1 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : dt r i = 1 / 2 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      have b2 : dt r (i + 1) = 1 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      rw [a1, a2, b1, b2]; norm_num
    · have a1 : DtN r i (i + 1) = -1 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : DtN r (i + 1) i = -2 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : dt r i = 1 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      have b2 : dt r (i + 1) = 1 / 2 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      rw [a1, a2, b1, b2]; norm_num
    · have a1 : DtN r i (i + 1) = -1 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have a2 : DtN r (i + 1) i = -1 := by unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have b1 : dt r i = 1 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      have b2 : dt r (i + 1) = 1 := by unfold dt; split_ifs <;> first | omega | rfl | simp_all
      rw [a1, a2, b1, b2]
  · intro i _; unfold kt; split_ifs <;> omega
  · intro j hj
    by_cases h0 : j = 0
    · rw [sum2 _ 0 1 _ (by omega) (by omega) (by omega)
        (by intro i hi h1 h2; unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
      have e1 : (kt r 0 : ℤ) * DtN r 0 j = 2 := by unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (kt r 1 : ℤ) * DtN r 1 j = -2 := by unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
    by_cases hr' : j = r
    · rw [sum2 _ (j - 1) j _ (by omega) (by omega) (by omega)
        (by intro i hi h1 h2; unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
      have e1 : (kt r (j - 1) : ℤ) * DtN r (j - 1) j = -2 := by
        unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (kt r j : ℤ) * DtN r j j = 2 := by unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
    · rw [sum3 _ (j - 1) j (j + 1) _ (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) (by intro i hi h1 h2 h3; unfold DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega))]
      have e1 : (kt r (j - 1) : ℤ) * DtN r (j - 1) j = -2 := by
        unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e2 : (kt r j : ℤ) * DtN r j j = 4 := by unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      have e3 : (kt r (j + 1) : ℤ) * DtN r (j + 1) j = -2 := by
        unfold kt DtN; split_ifs <;> first | omega | contradiction | simp_all | (simp_all; omega)
      linarith
  · exact ⟨0, by omega, by simp [kt]⟩

end OMA.X66355

namespace OMA.X66355
open OMA.S_mo_66355

theorem A2_data : isAffineCartanData cartanA2_2 ![1, 1 / 4] ![2, 1] := by
  refine ⟨by decide, by decide, ?_, ⟨0, rfl⟩, ?_, by decide, by decide, fun g hg => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cartanA2_2]
  · exact Nat.dvd_one.mp (by simpa using hg 1)

theorem D43_data : isAffineCartanData cartanD4_3 ![1 / 3, 1 / 3, 1] ![1, 2, 3] := by
  refine ⟨by decide, by decide, ?_, ⟨2, rfl⟩, ?_, by decide, by decide, fun g hg => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cartanD4_3]
  · exact Nat.dvd_one.mp (by simpa using hg 0)

theorem E61_data : isAffineCartanData cartanE6_1 (fun _ => 1) ![1, 2, 3, 2, 1, 2, 1] := by
  refine ⟨by decide, by decide, ?_, ⟨0, rfl⟩, ?_, by decide, by decide, fun g hg => ?_⟩
  · intro i; norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cartanE6_1]
  · exact Nat.dvd_one.mp (by simpa using hg 0)

theorem E62_data : isAffineCartanData cartanE6_2 ![1 / 2, 1 / 2, 1 / 2, 1, 1] ![1, 2, 3, 4, 2] := by
  refine ⟨by decide, by decide, ?_, ⟨3, rfl⟩, ?_, by decide, by decide, fun g hg => ?_⟩
  · intro i; fin_cases i <;> norm_num
  · intro i j; fin_cases i <;> fin_cases j <;> norm_num [cartanE6_2]
  · exact Nat.dvd_one.mp (by simpa using hg 0)

theorem fam1 :
    ∃ (du : Fin 3 → ℚ) (ksu : Fin 3 → ℕ) (dt : Fin 2 → ℚ) (kst : Fin 2 → ℕ),
      isAffineCartanData (cartanA_1 2) du ksu ∧ isAffineCartanData cartanA2_2 dt kst ∧
      kst 0 = 2 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 3 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  refine ⟨_, _, _, _, A1_data 2 le_rfl, A2_data, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dualCoxeter, twistRatio, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ] <;> norm_num

theorem fam5 :
    ∃ (du : Fin 5 → ℚ) (ksu : Fin 5 → ℕ) (dt : Fin 3 → ℚ) (kst : Fin 3 → ℕ),
      isAffineCartanData (cartanDrp1_1 3) du ksu ∧ isAffineCartanData cartanD4_3 dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 6 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 3 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 4 := by
  refine ⟨_, _, _, _, Du_data 3 le_rfl, D43_data, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dualCoxeter, twistRatio, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ, ku] <;>
    norm_num

theorem fam6 :
    ∃ (du : Fin 7 → ℚ) (ksu : Fin 7 → ℕ) (dt : Fin 5 → ℚ) (kst : Fin 5 → ℕ),
      isAffineCartanData cartanE6_1 du ksu ∧ isAffineCartanData cartanE6_2 dt kst ∧
      kst 0 = 1 ∧
      dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 12 ∧
      twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
      twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1728 := by
  refine ⟨_, _, _, _, E61_data, E62_data, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp [dualCoxeter, twistRatio, twistProd, Fin.sum_univ_succ, Fin.prod_univ_succ] <;>
    norm_num


theorem dc_range {n : ℕ} (f : ℕ → ℕ) :
    dualCoxeter (fun i : Fin n => f i.val) = ∑ i ∈ range n, f i :=
  Fin.sum_univ_eq_sum_range f n

theorem tp_range {n : ℕ} (f : ℕ → ℕ) (d : ℕ → ℚ) :
    twistProd (fun i : Fin n => d i.val) (fun i : Fin n => f i.val) =
      ∏ i ∈ range n, ((f i : ℚ) * d i) ^ f i :=
  Fin.prod_univ_eq_prod_range (fun i => ((f i : ℚ) * d i) ^ f i) n

theorem fam2 (r : ℕ) (hr : 2 ≤ r) :
      ∃ (du : Fin (2 * r + 1) → ℚ) (ksu : Fin (2 * r + 1) → ℕ)
        (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
        isAffineCartanData (cartanA_1 (2 * r)) du ksu ∧
        isAffineCartanData (cartanA2r_2 r) dt kst ∧
        kst 0 = 2 ∧
        dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r + 1 ∧
        twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
        twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 2 := ⟨r - 2, by omega⟩
  have hu : dualCoxeter (fun i : Fin (2 * (s + 2) + 1) => (fun _ => 1) i.val) = 2 * (s + 2) + 1 := by
    simp [dualCoxeter]
  have ht : dualCoxeter (fun i : Fin (s + 2 + 1) => k2 (s + 2) i.val) = 2 * (s + 2) + 1 := by
    rw [dc_range, sum_range_succ, sum_congr rfl (g := fun _ => 2)
      (fun i hi => by simp at hi; simp [k2]; omega)]
    simp [k2]; ring
  have pu : twistProd (fun i : Fin (2 * (s + 2) + 1) => (fun _ => (1 : ℚ)) i.val)
      (fun i : Fin (2 * (s + 2) + 1) => (fun _ => 1) i.val) = 1 := by
    simp [twistProd]
  have pt : twistProd (fun i : Fin (s + 2 + 1) => d2 (s + 2) i.val)
      (fun i : Fin (s + 2 + 1) => k2 (s + 2) i.val) = 1 := by
    rw [tp_range, prod_range_succ, prod_range_succ', prod_eq_one]
    · simp [k2, d2]; norm_num
    · intro i hi; simp at hi
      have h1 : i ≠ s + 1 := by omega
      simp [k2, d2, h1]
  refine ⟨_, _, _, _, A1_data (2 * (s + 2)) (by omega), A2r_data (s + 2) hr,
    by simp [k2], by rw [hu, ht], hu, by simp [twistRatio], ?_, by rw [pu, pt], pu⟩
  simp [twistRatio, k2, d2]

theorem fam3 (r : ℕ) (hr : 3 ≤ r) :
      ∃ (du : Fin (2 * r - 1 + 1) → ℚ) (ksu : Fin (2 * r - 1 + 1) → ℕ)
        (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
        isAffineCartanData (cartanA_1 (2 * r - 1)) du ksu ∧
        isAffineCartanData (cartanA2rm1_2 r) dt kst ∧
        kst 0 = 1 ∧
        dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r ∧
        twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
        twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = 1 := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have hu : dualCoxeter (fun i : Fin (2 * (s + 3) - 1 + 1) => (fun _ => 1) i.val) =
      2 * (s + 3) := by
    simp [dualCoxeter]; omega
  have ht : dualCoxeter (fun i : Fin (s + 3 + 1) => k3 i.val) = 2 * (s + 3) := by
    rw [dc_range, sum_range_succ, sum_range_succ', sum_range_succ',
      sum_congr rfl (g := fun _ => 2) (fun i hi => by simp [k3])]
    simp [k3]; ring
  have pu : twistProd (fun i : Fin (2 * (s + 3) - 1 + 1) => (fun _ => (1 : ℚ)) i.val)
      (fun i : Fin (2 * (s + 3) - 1 + 1) => (fun _ => 1) i.val) = 1 := by
    simp [twistProd]
  have pt : twistProd (fun i : Fin (s + 3 + 1) => d3 (s + 3) i.val)
      (fun i : Fin (s + 3 + 1) => k3 i.val) = 1 := by
    rw [tp_range, prod_range_succ, prod_range_succ', prod_range_succ', prod_eq_one]
    · simp [k3, d3]; norm_num
    · intro i hi; simp at hi
      have h1 : i ≠ s + 1 := by omega
      simp [k3, d3, h1]
  refine ⟨_, _, _, _, A1_data (2 * (s + 3) - 1) (by omega), A2rm1_data (s + 3) hr,
    by simp [k3], by rw [hu, ht], hu, by simp [twistRatio], ?_, by rw [pu, pt], pu⟩
  simp [twistRatio, k3, d3]

theorem fam4 (r : ℕ) (hr : 3 ≤ r) :
      ∃ (du : Fin (r + 2) → ℚ) (ksu : Fin (r + 2) → ℕ)
        (dt : Fin (r + 1) → ℚ) (kst : Fin (r + 1) → ℕ),
        isAffineCartanData (cartanDrp1_1 r) du ksu ∧
        isAffineCartanData (cartanDrp1_2 r) dt kst ∧
        kst 0 = 1 ∧
        dualCoxeter ksu = dualCoxeter kst ∧ dualCoxeter ksu = 2 * r ∧
        twistRatio 1 du ksu = 1 ∧ twistRatio 2 dt kst = 1 ∧
        twistProd du ksu = twistProd dt kst ∧ twistProd du ksu = (4 : ℚ) ^ (r - 2) := by
  obtain ⟨s, rfl⟩ : ∃ s, r = s + 3 := ⟨r - 3, by omega⟩
  have hu : dualCoxeter (fun i : Fin (s + 3 + 2) => ku (s + 3) i.val) = 2 * (s + 3) := by
    rw [dc_range, show s + 3 + 2 = s + 1 + 1 + 1 + 1 + 1 by ring, sum_range_succ,
      sum_range_succ, sum_range_succ', sum_range_succ',
      sum_congr rfl (g := fun _ => 2) (fun i hi => by simp at hi; simp [ku]; omega)]
    simp [ku]; ring
  have ht : dualCoxeter (fun i : Fin (s + 3 + 1) => kt (s + 3) i.val) = 2 * (s + 3) := by
    rw [dc_range, sum_range_succ, sum_range_succ',
      sum_congr rfl (g := fun _ => 2) (fun i hi => by simp at hi; simp [kt]; omega)]
    simp [kt]; ring
  have pu : twistProd (fun i : Fin (s + 3 + 2) => (fun _ => (1 : ℚ)) i.val)
      (fun i : Fin (s + 3 + 2) => ku (s + 3) i.val) = 4 ^ (s + 1) := by
    rw [tp_range (ku (s + 3)) (fun _ => (1 : ℚ)), show s + 3 + 2 = s + 1 + 1 + 1 + 1 + 1 by ring, prod_range_succ,
      prod_range_succ, prod_range_succ', prod_range_succ',
      prod_congr rfl (g := fun _ => (4 : ℚ)) (fun i hi => by
        simp at hi
        have h1 : ¬ (i + 1 + 1 ≤ 1 ∨ s + 3 ≤ i + 1 + 1) := by omega
        simp only [ku, h1, if_false]; norm_num)]
    simp [ku]
  have pt : twistProd (fun i : Fin (s + 3 + 1) => dt (s + 3) i.val)
      (fun i : Fin (s + 3 + 1) => kt (s + 3) i.val) = 4 ^ (s + 1) := by
    rw [tp_range, prod_range_succ, prod_range_succ',
      prod_congr rfl (g := fun _ => (4 : ℚ)) (fun i hi => by
        simp at hi
        have h1 : ¬ (i + 1 = 0 ∨ i + 1 = s + 3) := by omega
        simp only [kt, dt, h1, if_false]; norm_num)]
    simp [kt, dt]; ring
  refine ⟨_, _, _, _, Du_data (s + 3) hr, Dt_data (s + 3) hr,
    by simp [kt], by rw [hu, ht], hu, by simp [twistRatio, ku], ?_, by rw [pu, pt], ?_⟩
  · simp [twistRatio, kt, dt]
  · rw [pu]; congr 1

end OMA.X66355

theorem OMA.solution : type_of% @OMA.S_mo_66355.main :=
  ⟨OMA.X66355.fam1, OMA.X66355.fam2, OMA.X66355.fam3, OMA.X66355.fam4, OMA.X66355.fam5,
    OMA.X66355.fam6⟩

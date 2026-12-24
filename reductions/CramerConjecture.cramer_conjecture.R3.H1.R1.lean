import OMAReductions.R_CramerConjecture_cramer_conjecture_R3

namespace OMA.R_CramerConjecture_cramer_conjecture_R3_H1_R1
open Finset Filter

-- Uniform surplus, including the exceptional windows.
def H1 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let w := 1024 * k^2
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    let G (z : ℕ) := if z.Coprime (2^(2*k+2)).factorial then 7*k else 0
    let E (x : ℕ) := w + (∑ z ∈ Ioc x (x+w), F z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), G z) / (7*k)
    ∀ x ∈ Icc (2^(5*k)) (2^(5*k+6)), E x + k + 2 ≤ w

-- Count windows that miss the stronger surplus threshold.
def H2 : Prop :=
  ∀ᶠ k : ℕ in atTop,
    let w := 1024 * k^2
    let F (z : ℕ) := if z.Coprime k.factorial then 2 * Nat.log 2 k else 0
    let G (z : ℕ) := if z.Coprime (2^(2*k+2)).factorial then 7*k else 0
    let E (x : ℕ) := w + (∑ z ∈ Ioc x (x+w), F z) / (7*k) -
        (∑ z ∈ Ioc x (x+w), G z) / (7*k)
    ((Icc (2^(5*k)) (2^(5*k+6))).filter fun x => w ≤ E x + (5*k+6)).card ≤ 2^k

theorem necessary (s : Finset ℕ) (e : ℕ → ℕ) (w j : ℕ)
    (h : (∑ x ∈ s, 2 ^ e x) < 2 ^ w) :
    (s.filter fun x => w ≤ e x + j).card < 2 ^ j := by
  let b := s.filter fun x => w ≤ e x + j
  apply Nat.lt_of_mul_lt_mul_right (a := 2 ^ w)
  calc
    b.card * 2 ^ w = ∑ _x ∈ b, 2 ^ w := by simp
    _ ≤ ∑ x ∈ b, 2 ^ e x * 2 ^ j := by
      apply sum_le_sum
      intro x hx
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by decide) (mem_filter.mp hx).2
    _ = (∑ x ∈ b, 2 ^ e x) * 2 ^ j := by rw [sum_mul]
    _ ≤ (∑ x ∈ s, 2 ^ e x) * 2 ^ j := Nat.mul_le_mul_right _ (sum_le_sum_of_subset (filter_subset _ _))
    _ < 2 ^ j * 2 ^ w := by rw [Nat.mul_comm (2^j)]; exact Nat.mul_lt_mul_of_pos_right h (by exact Nat.pow_pos (by decide))

theorem budget (s : Finset ℕ) (e : ℕ → ℕ) (w j : ℕ)
    (hc : s.card ≤ 2 ^ j) (h : ∀ x ∈ s, e x + j + 1 ≤ w) :
    (∑ x ∈ s, 2 ^ e x) * 2 ≤ 2 ^ w := by
  by_cases he : s = ∅
  · simp [he]
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  have hw := h x hx
  calc
    _ ≤ (∑ _x ∈ s, 2 ^ (w - (j+1))) * 2 := by
      apply Nat.mul_le_mul_right
      apply sum_le_sum
      intro y hy
      have := h y hy
      exact Nat.pow_le_pow_right (by decide) (by omega)
    _ = s.card * 2 ^ (w - (j+1)) * 2 := by simp
    _ ≤ 2 ^ j * 2 ^ (w - (j+1)) * 2 := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hc)
    _ = 2 ^ w := by rw [← pow_add, ← pow_succ, show j + (w - (j+1)) + 1 = w by omega]

theorem sufficient (s : Finset ℕ) (e : ℕ → ℕ) (w j l : ℕ)
    (hc : s.card ≤ 2 ^ l) (h : ∀ x ∈ s, e x + j + 2 ≤ w)
    (hb : (s.filter fun x => w ≤ e x + l).card ≤ 2 ^ j) :
    (∑ x ∈ s, 2 ^ e x) < 2 ^ w := by
  have u := budget _ e w l (le_trans (filter_subset (fun x => ¬ w ≤ e x + l) s |> card_le_card) hc)
    (fun x hx => Nat.lt_of_not_ge (mem_filter.mp hx).2)
  by_cases he : (s.filter fun x => w ≤ e x + l) = ∅
  · rw [← sum_filter_add_sum_filter_not s (fun x => w ≤ e x + l), he, sum_empty]
    have hp : 0 < 2 ^ w := Nat.pow_pos (by decide)
    omega
  obtain ⟨x,hx⟩ := nonempty_iff_ne_empty.mpr he
  have hw := h x (mem_filter.mp hx).1
  have z := budget _ e (w-1) j hb (fun y hy => by have := h y (mem_filter.mp hy).1; omega)
  have hp : 2^(w-1) < 2^w := Nat.pow_lt_pow_right (by decide) (by omega)
  rw [← sum_filter_add_sum_filter_not s (fun x => w ≤ e x + l)]
  omega

theorem main : H1 → H2 → OMA.R_CramerConjecture_cramer_conjecture_R3.H1 := by
  intro h₁ h₂
  refine ⟨1024, by decide, ?_⟩
  unfold H1 at h₁
  unfold H2 at h₂
  apply (h₁.and h₂).mono
  intro k hk
  have hc : (Icc (2^(5*k) : ℕ) (2^(5*k+6))).card ≤ 2^(5*k+6) := by
    rw [Nat.card_Icc]
    have hp : 0 < (2:ℕ)^(5*k) := Nat.pow_pos (by decide)
    exact (Nat.sub_le_sub_left hp _).trans (by simp)
  exact sufficient _ _ _ k (5*k+6) hc hk.1 hk.2

end OMA.R_CramerConjecture_cramer_conjecture_R3_H1_R1

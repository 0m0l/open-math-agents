import OMAReductions.R_OeisA166944_conjecture_R2

/-! Modulo-three flow for the affine offset of A166944. -/

open scoped BigOperators
namespace OMA.R_OeisA166944_conjecture_R2_H2_R1

private theorem step (n c c' g : ℕ) (hg : 0 < g) (hc : c' = c + g - 1)
    (hodd : g % 3 = 0 → n % 2 ≠ 0 → c % 3 = 2)
    (heven : g % 3 = 0 → n % 2 = 0 → c % 3 = 1) :
    (if n % 2 ≠ 0 ∧ g % 3 = 0 then (1 : ℕ) else 0) + (if c % 3 = 2 ∧ g % 3 = 2 then (1 : ℕ) else 0) +
      (if c' % 3 = 2 then (1 : ℕ) else 0) =
      (if c % 3 = 1 ∧ g % 3 = 2 then (1 : ℕ) else 0) + (if c % 3 = 2 then (1 : ℕ) else 0) := by
  have hmod : c' % 3 = (c % 3 + g % 3 + 2) % 3 := by omega
  by_cases h₀ : g % 3 = 0
  · by_cases hn : n % 2 = 0
    · have h₁ := heven h₀ hn
      simp [hn, h₀, h₁, hmod]
    · have h₂ := hodd h₀ hn
      simp [hn, h₀, h₂, hmod]
  · by_cases h₂ : g % 3 = 2
    · by_cases hc₁ : c % 3 = 1 <;> by_cases hc₂ : c % 3 = 2 <;>
        simp [h₂, hc₁, hc₂] <;> omega
    · have h₁ : g % 3 = 1 := by omega
      have heq : c' % 3 = c % 3 := by omega
      simp [h₁, heq]

private theorem window (c g : ℕ → ℕ) (b e : ℕ) (hbe : b ≤ e)
    (h : ∀ n ∈ Finset.Ioc b e, 0 < g n ∧ c n = c (n - 1) + g n - 1 ∧
      (g n % 3 = 0 → n % 2 ≠ 0 → c (n - 1) % 3 = 2) ∧
      (g n % 3 = 0 → n % 2 = 0 → c (n - 1) % 3 = 1)) :
    (∑ n ∈ Finset.Ioc b e, (if n % 2 ≠ 0 ∧ g n % 3 = 0 then (1 : ℕ) else 0)) +
      (∑ n ∈ Finset.Ioc b e, (if c (n - 1) % 3 = 2 ∧ g n % 3 = 2 then (1 : ℕ) else 0)) +
      (if c e % 3 = 2 then (1 : ℕ) else 0) =
      (∑ n ∈ Finset.Ioc b e, (if c (n - 1) % 3 = 1 ∧ g n % 3 = 2 then (1 : ℕ) else 0)) +
      (if c b % 3 = 2 then (1 : ℕ) else 0) := by
  induction e, hbe using Nat.le_induction with
  | base => simp
  | succ e hbe ih =>
    have hI : Finset.Ioc b (e + 1) = insert (e + 1) (Finset.Ioc b e) := by
      ext n
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    rw [hI] at h ⊢
    have hs := h (e + 1) (Finset.mem_insert_self ..)
    obtain ⟨hg, hc, hodd, heven⟩ := hs
    have hstep := step (e + 1) (c (e + 1 - 1)) (c (e + 1)) (g (e + 1))
      hg hc hodd heven
    simp only [Nat.add_sub_cancel] at hstep
    have hprev := ih (fun n hn => h n (Finset.mem_insert_of_mem hn))
    have hn : e + 1 ∉ Finset.Ioc b e := by simp
    simp only [Finset.sum_insert hn, Nat.add_sub_cancel]
    omega

open OeisA166944

private theorem recurrence {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

private theorem le_a {n : ℕ} (hn : 2 ≤ n) : n ≤ a n := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hd : 0 < (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2) := by
      split <;> omega
    have hp := Nat.gcd_pos_of_pos_left (a (n + 1 - 1)) hd
    have he := recurrence (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at he hp
    omega

private theorem oeis_window (b e : ℕ) (hb : 2 ≤ b) (hbe : b ≤ e) :
    (∑ n ∈ Finset.Ioc b e, (if n % 2 ≠ 0 ∧ d n % 3 = 0 then (1 : ℕ) else 0)) +
      (∑ n ∈ Finset.Ioc b e, (if (a (n - 1) - (n - 1)) % 3 = 2 ∧ d n % 3 = 2 then (1 : ℕ) else 0)) +
      (if (a e - e) % 3 = 2 then (1 : ℕ) else 0) =
      (∑ n ∈ Finset.Ioc b e, (if (a (n - 1) - (n - 1)) % 3 = 1 ∧ d n % 3 = 2 then (1 : ℕ) else 0)) +
      (if (a b - b) % 3 = 2 then (1 : ℕ) else 0) := by
  apply window (fun n => a n - n) d b e hbe
  intro n hn
  have hbn := (Finset.mem_Ioc.mp hn).1
  let k := if n % 2 = 0 then n else n - 2
  have hrec : a n = a (n - 1) + k.gcd (a (n - 1)) := recurrence (by omega)
  have hd : d n = k.gcd (a (n - 1)) := by
    unfold d
    rw [hrec, Nat.add_sub_cancel_left]
  have hk : 0 < k := by dsimp [k]; split <;> omega
  have hp : 0 < d n := hd ▸ Nat.gcd_pos_of_pos_left (a (n - 1)) hk
  have ha := le_a (n := n - 1) (by omega)
  have hshift : (a n - n) = (a (n - 1) - (n - 1)) + d n - 1 := by omega
  have hm (h : d n % 3 = 0) : k % 3 = 0 ∧ a (n - 1) % 3 = 0 := by
    rw [hd] at h
    have hh := Nat.dvd_of_mod_eq_zero h
    exact ⟨Nat.mod_eq_zero_of_dvd (hh.trans (Nat.gcd_dvd_left ..)),
      Nat.mod_eq_zero_of_dvd (hh.trans (Nat.gcd_dvd_right ..))⟩
  refine ⟨hp, hshift, ?_, ?_⟩ <;> intro h hnpar <;>
    obtain ⟨h₁, h₂⟩ := hm h <;> simp [k, hnpar] at h₁ <;> omega

/- Rewriting odd-jump bounds using the modulo-three offset flow. -/

private theorem card_filter_eq_sum (s : Finset ℕ) (p : ℕ → Prop) [DecidablePred p] :
    (s.filter p).card = ∑ x ∈ s, (if p x then (1 : ℕ) else 0) := by
  rw [← Finset.sum_filter]
  simp

private theorem odd_jump_bound_iff (b e B : ℕ) (hb : 2 ≤ b) (hbe : b ≤ e) :
    (((Finset.Ioc b e).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 ≠ 0)).card ≤ B ↔
    ((Finset.Ioc b e).filter
      (fun n => n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0)).card +
      ((Finset.Ioc b e).filter (fun n => (a (n - 1) - (n - 1)) % 3 = 1 ∧ d n % 3 = 2)).card +
      (if (a b - b) % 3 = 2 then (1 : ℕ) else 0) ≤
    B + ((Finset.Ioc b e).filter (fun n => (a (n - 1) - (n - 1)) % 3 = 2 ∧ d n % 3 = 2)).card +
      (if (a e - e) % 3 = 2 then (1 : ℕ) else 0) := by
  have hflow := oeis_window b e hb hbe
  rw [Finset.filter_filter]
  simp only [card_filter_eq_sum]
  have hsplit :
      (∑ n ∈ Finset.Ioc b e, (if 1 < d n ∧ n % 2 ≠ 0 then (1 : ℕ) else 0)) =
      (∑ n ∈ Finset.Ioc b e, (if n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0 then (1 : ℕ) else 0)) +
      (∑ n ∈ Finset.Ioc b e, (if n % 2 ≠ 0 ∧ d n % 3 = 0 then (1 : ℕ) else 0)) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro n hn
    have hg : 0 < d n := by
      have hbn := (Finset.mem_Ioc.mp hn).1
      have hrec : a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
        obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
        simp only [a, Nat.add_sub_cancel]
        split <;> rfl
      unfold d
      rw [hrec, Nat.add_sub_cancel_left]
      apply Nat.gcd_pos_of_pos_left
      split <;> omega
    by_cases ho : n % 2 ≠ 0 <;> by_cases hm : d n % 3 = 0 <;>
      by_cases hd : 1 < d n <;> simp [ho, hm, hd]
    omega
  omega

/-- On the parent window, count the nonunit odd-indexed increments whose
values are not divisible by three, and bound this count by the odd budget. -/
def H1 : Prop := ∀ r : ℕ, 661 ≤ r → d (r + 2) = r →
  let blocks := (r - 2) / (2 * (4 * r + 1).sqrt)
  ((Finset.Ioc (r + 2) (2 * r)).filter
    (fun n => n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0)).card ≤ blocks - 2 * blocks / 3

/-- On the same window, bound the flow into offset residue two from
increments of residue two. The bound includes the unused odd budget,
the corresponding flow out of residue two, and the endpoint indicators. -/
def H2 : Prop := ∀ r : ℕ, 661 ≤ r → d (r + 2) = r →
  let blocks := (r - 2) / (2 * (4 * r + 1).sqrt)
  let budget := blocks - 2 * blocks / 3
  let uncovered := ((Finset.Ioc (r + 2) (2 * r)).filter
    (fun n => n % 2 ≠ 0 ∧ 1 < d n ∧ d n % 3 ≠ 0)).card
  let gains := ((Finset.Ioc (r + 2) (2 * r)).filter
    (fun n => (a (n - 1) - (n - 1)) % 3 = 1 ∧ d n % 3 = 2)).card
  let losses := ((Finset.Ioc (r + 2) (2 * r)).filter
    (fun n => (a (n - 1) - (n - 1)) % 3 = 2 ∧ d n % 3 = 2)).card
  let startIndicator := if (a (r + 2) - (r + 2)) % 3 = 2 then 1 else 0
  let endIndicator := if (a (2 * r) - 2 * r) % 3 = 2 then 1 else 0
  gains + startIndicator ≤ (budget - uncovered) + losses + endIndicator

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R2.H2 := by
  intro h1 h2 r hr hd
  dsimp only
  apply (odd_jump_bound_iff (r + 2) (2 * r) _ (by omega) (by omega)).2
  have hu := h1 r hr hd
  have hf := h2 r hr hd
  dsimp only at hu hf
  omega

/-- The original odd bound implies each of the two new bounds. -/
theorem converse (parent : OMA.R_OeisA166944_conjecture_R2.H2) : H1 ∧ H2 := by
  constructor
  · intro r hr hd
    have hp := parent r hr hd
    dsimp only at hp ⊢
    refine le_trans (Finset.card_le_card ?_) hp
    intro n hn
    rcases Finset.mem_filter.mp hn with ⟨hw, ho, hgt, _⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hw, hgt⟩, ho⟩
  · intro r hr hd
    have hp := parent r hr hd
    dsimp only at hp ⊢
    have hf := (odd_jump_bound_iff (r + 2) (2 * r) _ (by omega) (by omega)).1 hp
    omega

end OMA.R_OeisA166944_conjecture_R2_H2_R1

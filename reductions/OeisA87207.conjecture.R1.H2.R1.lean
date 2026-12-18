import OMAReductions.R_OeisA87207_conjecture_R1

/-!
Normalize each prime support by subtracting its least prime index.
Only two seeds need to terminate for either normalized mask: the odd mask
and its double. The capped search verifies many masks, including the
prime-index gaps 5, 6, and 9. Testing the squarefree kernel of an odd mask
extends the check to masks with the same prime support.
-/

namespace OMA.R_OeisA87207_conjecture_R1_H2_R1

open OeisA87207

private def Reaches (n : ℕ) : Prop := ∃ k : ℕ, (a^[k]) n = 0

private theorem backwards {n : ℕ} (h : Reaches (a n)) : Reaches n := by
  obtain ⟨k, hk⟩ := h
  exact ⟨k + 1, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem zero : Reaches 0 := ⟨0, rfl⟩

private theorem one : Reaches 1 := by
  apply backwards
  rw [a_1]
  exact zero

private theorem power_two (e : ℕ) : Reaches (2 ^ e) := by
  cases e with
  | zero => exact one
  | succ e =>
    apply backwards
    unfold a
    rw [Nat.support_factorization, Nat.primeFactors_pow_succ,
      Nat.prime_two.primeFactors, Finset.sum_singleton]
    exact one

private theorem small_support {n : ℕ} (h : n.primeFactors.card ≤ 1) : Reaches n := by
  apply backwards
  rcases Nat.eq_zero_or_pos n.primeFactors.card with h0 | h1
  · simp [a, Finset.card_eq_zero.mp h0, zero]
  · obtain ⟨p, hp⟩ := Finset.card_eq_one.mp (by omega : n.primeFactors.card = 1)
    simpa only [a, Nat.support_factorization, hp, Finset.sum_singleton] using
      power_two (p.primeCounting - 1)

private theorem a_shift {c e : ℕ} (hc : c ≠ 0) (he : e ≠ 0) :
    a (2 ^ e * c) = a (2 * c) := by
  unfold a
  rw [Nat.support_factorization, Nat.support_factorization,
    Nat.primeFactors_mul (by positivity) hc, Nat.primeFactors_mul (by norm_num) hc,
    Nat.primeFactors_pow _ he]

private theorem all_shifts_iff {c : ℕ} (hc : c ≠ 0) :
    (∀ e : ℕ, Reaches (2 ^ e * c)) ↔ Reaches c ∧ Reaches (2 * c) := by
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨h0, h1⟩ e
    rcases e with _ | e
    · simpa using h0
    obtain ⟨k, hk⟩ := h1
    cases k with
    | zero =>
      change 2 * c = 0 at hk
      omega
    | succ k =>
      apply backwards
      rw [a_shift hc (by omega)]
      exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩

/-- An empty or singleton prime support terminates. Larger supports are
iterated only while every prime stays at or below the cap. -/
private def checkOrbit (cap : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n = 0)
  | fuel + 1, n =>
    if n.primeFactors.card ≤ 1 then true
    else if n.primeFactors ⊆ Finset.range (cap + 1) then checkOrbit cap fuel (a n)
    else false

private theorem checkOrbit_sound {cap fuel n : ℕ}
    (h : checkOrbit cap fuel n = true) : Reaches n := by
  induction fuel generalizing n with
  | zero =>
    have hn : n = 0 := of_decide_eq_true h
    subst n
    exact zero
  | succ fuel ih =>
    rw [checkOrbit] at h
    split_ifs at h with hs hb
    · exact small_support hs
    · exact backwards (ih h)

private def checked (cap fuel c : ℕ) : Bool :=
  decide (c ≠ 0) && checkOrbit cap fuel c && checkOrbit cap fuel (2 * c)

private theorem checked_shifts {cap fuel c : ℕ} (h : checked cap fuel c = true) :
    ∀ e : ℕ, Reaches (2 ^ e * c) := by
  simp only [checked, Bool.and_eq_true, decide_eq_true_eq] at h
  exact (all_shifts_iff h.1.1).2 ⟨checkOrbit_sound h.1.2, checkOrbit_sound h.2⟩

private theorem reaches_pair {n p q d : ℕ} (hpq : p < q) (hs : n.primeFactors = {p, q})
    (hd : d = q.primeCounting - p.primeCounting)
    (h : ∀ e : ℕ, Reaches (2 ^ e * (1 + 2 ^ d))) : Reaches n := by
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (n := n) (by simp [hs])
  have hlow : 1 ≤ p.primeCounting := Nat.monotone_primeCounting hp.two_le
  have hmono := Nat.monotone_primeCounting hpq.le
  have hindex : q.primeCounting - 1 = p.primeCounting - 1 + d := by omega
  apply backwards
  have he : a n = 2 ^ (p.primeCounting - 1) * (1 + 2 ^ d) := by
    simp [a, Nat.support_factorization, hs, hpq.ne, hindex, pow_add, Nat.mul_add]
  rw [he]
  exact h _

private def radical (c : ℕ) : ℕ := ∏ p ∈ c.primeFactors, p

private def recognized (c : ℕ) : Bool :=
  checked 53 6 (radical c)

private theorem reaches_of_image_eq {m n : ℕ} (h : a n = a m) (hm : Reaches m) : Reaches n := by
  obtain ⟨k, hk⟩ := hm
  cases k with
  | zero =>
    change m = 0 at hk
    apply backwards
    rw [h, hk, a_0]
    exact zero
  | succ k =>
    apply backwards
    rw [h]
    exact ⟨k, by simpa only [Function.iterate_succ_apply] using hk⟩

private theorem shifts_of_recognized {c : ℕ} (hc : c ≠ 0) (h : recognized c = true) :
    ∀ e : ℕ, Reaches (2 ^ e * c) := by
  intro e
  have hr : radical c ≠ 0 := ne_of_gt
    (Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos)
  apply reaches_of_image_eq (m := 2 ^ e * radical c) ?_ (checked_shifts h e)
  rw [a, a, Nat.support_factorization, Nat.support_factorization,
    Nat.primeFactors_mul (by positivity) hc, Nat.primeFactors_mul (by positivity) hr,
    radical, Nat.primeFactors_prod_primeFactors]

private theorem shifts_or {c : ℕ} (hc : c ≠ 0)
    (h : recognized c = false → Reaches c ∧ Reaches (2 * c)) :
    ∀ e : ℕ, Reaches (2 ^ e * c) := by
  cases hcheck : recognized c with
  | false => exact (all_shifts_iff hc).2 (h hcheck)
  | true => exact shifts_of_recognized hc hcheck

private def index (p : ℕ) : ℕ := p.primeCounting - 1

private def mask (I : Finset ℕ) : ℕ := ∑ i ∈ I, 2 ^ i

private theorem index_injective {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (h : index p = index q) : p = q := by
  unfold index Nat.primeCounting Nat.primeCounting' at h
  rw [Nat.count_succ_eq_succ_count hp, Nat.count_succ_eq_succ_count hq,
    Nat.add_sub_cancel, Nat.add_sub_cancel] at h
  simpa only [Nat.nth_count hp, Nat.nth_count hq] using
    congrArg (Nat.nth Nat.Prime) h

/-- The remaining gaps in the two-prime case. -/
def H1 : Prop := ∀ d : ℕ, 4 < d → recognized (1 + 2 ^ d) = false →
  Reaches (1 + 2 ^ d) ∧ Reaches (2 * (1 + 2 ^ d))

/-- The remaining normalized masks with at least three set bits. -/
def H2 : Prop := ∀ I : Finset ℕ, 3 ≤ I.card → 0 ∈ I → recognized (mask I) = false →
  Reaches (mask I) ∧ Reaches (2 * mask I)

theorem main : H1 → H2 → OMA.R_OeisA87207_conjecture_R1.H2 := by
  intro pairs larger s hs hsize hgap
  let n := ∏ p ∈ s, p
  have hn : n.primeFactors = s := Nat.primeFactors_prod hs
  change Reaches n
  by_cases hcard : s.card = 2
  · have pair {p q : ℕ} (hpq : p < q) (hpqs : s = {p, q}) : Reaches n := by
      apply reaches_pair hpq (hn.trans hpqs) rfl
      exact shifts_or (by positivity) (pairs _ (hgap p q hpq hpqs))
    obtain ⟨p, q, hpq, h⟩ := Finset.card_eq_two.mp hcard
    rcases lt_or_gt_of_ne hpq with hl | hl
    · exact pair hl h
    · exact pair hl (h.trans (Finset.pair_comm _ _))
  · have hnon : (s.image index).Nonempty :=
      (Finset.card_pos.mp (by omega : 0 < s.card)).image _
    let e := (s.image index).min' hnon
    let f := fun p => index p - e
    let I := s.image f
    have lower (p : ℕ) (hp : p ∈ s) : e ≤ index p :=
      Finset.min'_le _ _ (Finset.mem_image_of_mem _ hp)
    have hinj : Set.InjOn f (↑s : Set ℕ) := by
      intro p hp q hq heq
      apply index_injective (hs p hp) (hs q hq)
      dsimp [f] at heq
      have hp' := lower p hp
      have hq' := lower q hq
      omega
    have hI : 3 ≤ I.card := by
      change 3 ≤ (s.image f).card
      rw [Finset.card_image_of_injOn hinj]
      omega
    have hzero : 0 ∈ I := by
      obtain ⟨p, hp, he⟩ := Finset.mem_image.mp (Finset.min'_mem _ hnon)
      exact Finset.mem_image.mpr ⟨p, hp, by change index p - e = 0; rw [he, Nat.sub_self]⟩
    have hmask : mask I ≠ 0 := ne_of_gt
      (lt_of_lt_of_le (by simp : 0 < 2 ^ (0 : ℕ))
        (Finset.single_le_sum (fun i _ => Nat.zero_le (2 ^ i)) hzero))
    apply backwards
    have ha : a n = 2 ^ e * mask I := by
      rw [a, Nat.support_factorization, hn, mask, Finset.mul_sum, Finset.sum_image hinj]
      apply Finset.sum_congr rfl
      intro p hp
      change 2 ^ index p = 2 ^ e * 2 ^ (index p - e)
      rw [← pow_add, Nat.add_sub_of_le (lower p hp)]
    rw [ha]
    exact shifts_or hmask (larger I hI hzero) e

end OMA.R_OeisA87207_conjecture_R1_H2_R1

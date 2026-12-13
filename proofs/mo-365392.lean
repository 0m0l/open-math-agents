import OMAStatements.S_mo_365392
import Mathlib

-- Proof against the statement in pull request 126020.

namespace OMA.S_mo_365392.W
open OMA.S_mo_365392

theorem chain_prime {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) : p.Prime := by
  cases h with
  | single _ hp _ => exact hp
  | step hp _ _ _ _ _ => exact hp

theorem chain_sum {p s : ℕ} {ks : List ℕ} (h : GapChain p s ks) :
    s = p + 2 * ks.sum ∧ ∀ k ∈ ks, 0 < k := by
  induction h with
  | single p _ _ => simp
  | step hp ho hk he hgap tail ih =>
    obtain ⟨ih1, ih2⟩ := ih
    refine ⟨by rw [ih1, he, List.sum_cons]; ring, ?_⟩
    intro k hk'
    rcases List.mem_cons.mp hk' with rfl | h
    · exact hk
    · exact ih2 k h

theorem w_ge (h : ℕ) (hh : 0 < h) : h + 1 ≤ gapWeight h := by
  unfold gapWeight
  have := Nat.add_two_le_nth_prime (h - 1)
  omega

theorem w_ge3 (h : ℕ) (hh : 3 ≤ h) : h + 2 ≤ gapWeight h := by
  unfold gapWeight
  have hm : StrictMono (Nat.nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOf_prime
  have : ∀ j, Nat.nth Nat.Prime 2 + j ≤ Nat.nth Nat.Prime (2 + j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      have := hm (show 2 + j < 2 + (j + 1) by omega)
      omega
  have := this (h - 3)
  rw [Nat.nth_prime_two_eq_five, show 2 + (h - 3) = h - 1 by omega] at this
  omega

theorem w1 : gapWeight 1 = 2 := by unfold gapWeight; simp [Nat.nth_prime_zero_eq_two]
theorem w2 : gapWeight 2 = 3 := by unfold gapWeight; simp [Nat.nth_prime_one_eq_three]

theorem w_prime (h : ℕ) : (gapWeight h).Prime := Nat.prime_nth_prime _

theorem aux (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) : ∀ rest : List ℕ,
    (∀ k ∈ rest, 0 < k) →
    2 * (a + (b + (c + rest.sum))) < (a + 1) * ((b + 1) * ((c + 1) * (rest.map (fun h => h + 1)).prod)) := by
  intro rest
  induction rest with
  | nil =>
    intro _
    simp only [List.map_nil, List.prod_nil, List.sum_nil, add_zero, mul_one]
    nlinarith [mul_pos ha hb, mul_pos (mul_pos ha hb) hc]
  | cons d rest ih =>
    intro hr
    have hd := hr d (by simp)
    have h1 := ih (fun k hk => hr k (by simp [hk]))
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    set P := (List.map (fun h => h + 1) rest).prod
    set S := rest.sum
    have e : (a + 1) * ((b + 1) * ((c + 1) * ((d + 1) * P))) =
        (d + 1) * ((a + 1) * ((b + 1) * ((c + 1) * P))) := by ring
    rw [e]
    nlinarith

theorem prod_big : ∀ (l : List ℕ), (∀ k ∈ l, 0 < k) → 3 ≤ l.length →
    2 * l.sum < (l.map (fun h => h + 1)).prod := by
  intro l hl hlen
  match l, hl, hlen with
  | a :: b :: c :: rest, hl, _ =>
    have := aux a b c (hl a (by simp)) (hl b (by simp)) (hl c (by simp)) rest
      (fun k hk => hl k (by simp [hk]))
    simpa only [List.map_cons, List.prod_cons, List.sum_cons] using this
theorem prod_le_w (l : List ℕ) (hl : ∀ k ∈ l, 0 < k) :
    (l.map (fun h => h + 1)).prod ≤ (l.map gapWeight).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons]
    exact Nat.mul_le_mul (w_ge a (hl a (by simp))) (ih (fun k hk => hl k (by simp [hk])))

/-- the possible half-gap lists of a fixed point -/
theorem cases_list (l : List ℕ) (hl : ∀ k ∈ l, 0 < k) (hp : (l.map gapWeight).prod = 2 * l.sum) :
    l = [1] ∨ l = [1, 1] ∨ l = [1, 2] ∨ l = [2, 1] := by
  rcases Nat.lt_or_ge l.length 3 with hlen | hlen
  · match l, hl, hp, hlen with
    | [], _, hp, _ => simp at hp
    | [a], hl, hp, _ =>
      left
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at hp
      have h2 : 2 ∣ gapWeight a := ⟨a, hp⟩
      have := (Nat.Prime.even_iff (w_prime a)).mp (even_iff_two_dvd.mpr h2)
      rw [this] at hp
      have : a = 1 := by omega
      rw [this]
    | [a, b], hl, hp, _ =>
      have ha := hl a (by simp)
      have hb := hl b (by simp)
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        List.sum_cons, List.sum_nil, add_zero] at hp
      have hwa := w_ge a ha
      have hwb := w_ge b hb
      have h1 : a = 1 ∨ b = 1 := by
        by_contra hc
        push_neg at hc
        have : (a + 1) * (b + 1) ≤ gapWeight a * gapWeight b := Nat.mul_le_mul hwa hwb
        have ha2 : 2 ≤ a := by omega
        have hb2 : 2 ≤ b := by omega
        nlinarith
      rcases h1 with rfl | rfl
      · rw [w1] at hp
        have : gapWeight b = b + 1 := by omega
        rcases Nat.lt_or_ge b 3 with h3 | h3
        · interval_cases b
          · right; left; rfl
          · right; right; left; rfl
        · have := w_ge3 b h3; omega
      · rw [w1] at hp
        have : gapWeight a = a + 1 := by omega
        rcases Nat.lt_or_ge a 3 with h3 | h3
        · interval_cases a
          · right; left; rfl
          · right; right; right; rfl
        · have := w_ge3 a h3; omega
    | _ :: _ :: _ :: _, _, _, hlen => simp at hlen; omega
  · exfalso
    have h1 := prod_big l hl hlen
    have h2 := prod_le_w l hl
    omega

theorem step_inv {p s k : ℕ} {ks : List ℕ} (h : GapChain p s (k :: ks)) :
    p.Prime ∧ GapChain (p + 2 * k) s ks := by
  cases h with
  | step hp _ _ he _ tail => subst he; exact ⟨hp, tail⟩

theorem fixed_twin (n : ℕ) (hn : FixedPoint n) : ∃ p, n ≤ p + 3 ∧ p.Prime ∧ (p + 2).Prime := by
  obtain ⟨h4, hnp, r, hs, hr, hc, hprod⟩ := hn
  obtain ⟨hsum, hpos⟩ := chain_sum hc
  have hr0 : 0 < r := hr.1.1
  have hrn : r ≤ n := by
    by_contra h
    push_neg at h
    have := hr.1.2.1
    rw [Nat.sub_eq_zero_of_le h.le] at this
    exact Nat.not_prime_zero this
  have hsum' : hs.sum = r := by omega
  rw [← hsum'] at hprod
  rcases cases_list hs hpos hprod with rfl | rfl | rfl | rfl
  · -- [1]: n - r, n - r + 2
    simp at hsum'
    subst hsum'
    refine ⟨n - 1, by omega, chain_prime hc, ?_⟩
    have := hr.1.2.2
    rwa [show n - 1 + 2 = n + 1 by omega]
  · -- [1, 1]: n - r, n, n + r with n prime: impossible
    simp at hsum'
    subst hsum'
    exfalso
    obtain ⟨-, tail⟩ := step_inv hc
    have := chain_prime tail
    rw [show n - 2 + 2 * 1 = n by omega] at this
    exact hnp this
  · -- [1, 2]
    simp at hsum'
    subst hsum'
    obtain ⟨hp, tail⟩ := step_inv hc
    exact ⟨n - 3, by omega, hp, chain_prime tail⟩
  · -- [2, 1]
    simp at hsum'
    subst hsum'
    obtain ⟨-, tail⟩ := step_inv hc
    obtain ⟨hq, tail2⟩ := step_inv tail
    exact ⟨n - 3 + 2 * 2, by omega, hq, chain_prime tail2⟩

theorem twin_fixed (p : ℕ) (hp : p.Prime) (hp2 : (p + 2).Prime) (h3 : 3 ≤ p) : FixedPoint (p + 1) := by
  have hodd : ¬ 2 ∣ p := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp).mp h
    omega
  refine ⟨by omega, ?_, 1, [1], ?_, ?_, ?_⟩
  · intro h
    have := h.eq_one_or_self_of_dvd 2 (by omega)
    omega
  · refine ⟨⟨by norm_num, by simpa using hp, by simpa [show p + 1 + 1 = p + 2 by ring] using hp2⟩, ?_⟩
    intro s hs
    exact hs.1
  · simp only [Nat.add_sub_cancel]
    refine GapChain.step hp h3 (k := 1) (q := p + 2) (by norm_num) (by ring) ?_ ?_
    · intro j hj1 hj2 hj
      have hj' : j = p + 1 := by omega
      subst hj'
      have := hj.eq_one_or_self_of_dvd 2 (by omega)
      omega
    · rw [show p + 1 + 1 = p + 2 by ring]
      exact GapChain.single (p + 2) hp2 (by omega)
  · simp [w1]

theorem sol :
    (∀ N : ℕ, ∃ n ≥ N, FixedPoint n) ↔
    (∀ N : ℕ, ∃ p ≥ N, p.Prime ∧ (p + 2).Prime) := by
  constructor
  · intro h N
    obtain ⟨n, hn, hf⟩ := h (N + 3)
    obtain ⟨p, hp, hpp, hp2⟩ := fixed_twin n hf
    exact ⟨p, by omega, hpp, hp2⟩
  · intro h N
    obtain ⟨p, hp, hpp, hp2⟩ := h (N + 3)
    exact ⟨p + 1, by omega, twin_fixed p hpp hp2 (by omega)⟩

end OMA.S_mo_365392.W

theorem OMA.solution : type_of% @OMA.S_mo_365392.main := OMA.S_mo_365392.W.sol

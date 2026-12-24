import OMAStatements.S_oeis_a163873
import Mathlib

namespace OMA.A163873proof

open OMA.S_oeis_a163873

/-- Hofstadter G-sequence. -/
def G : ℕ → ℕ
  | 0 => 0
  | n + 1 => n + 1 - G (min (G n) n)
termination_by n => n
decreasing_by
  all_goals omega

theorem G_le (n : ℕ) : G n ≤ n := by
  cases n with
  | zero => rw [G.eq_1]
  | succ n => rw [G.eq_2]; omega

theorem G_zero : G 0 = 0 := by rw [G.eq_1]

theorem G_succ (n : ℕ) : G (n + 1) = n + 1 - G (G n) := by
  rw [G.eq_2, min_eq_left (G_le n)]


/-- monotone with unit steps -/
theorem G_step : ∀ n : ℕ, G n ≤ G (n + 1) ∧ G (n + 1) ≤ G n + 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases n with _ | n
    · rw [G_succ, G_zero, G_zero]; omega
    · -- G (n+2) = n+2 - G (G (n+1)), G (n+1) = n+1 - G (G n)
      have h1 := G_succ (n + 1)
      have h0 := G_succ n
      obtain ⟨hA, hB⟩ := ih n (by omega)
      have hu := G_le (n + 1)
      have hw := G_le n
      have hGu := G_le (G (n + 1))
      have hGw := G_le (G n)
      rcases (by omega : G (n + 1) = G n ∨ G (n + 1) = G n + 1) with he | he
      · rw [he] at h1
        omega
      · obtain ⟨hC, hD⟩ := ih (G n) (by omega)
        rw [he] at h1 hGu
        omega

theorem G_mono {i j : ℕ} (h : i ≤ j) : G i ≤ G j := by
  induction j, h using Nat.le_induction with
  | base => exact le_refl _
  | succ j _ ih => exact le_trans ih (G_step j).1

noncomputable def δ (i : ℕ) : ℕ := G i - G (i - 1)

theorem δ_le (i : ℕ) : δ i ≤ 1 := by
  unfold δ
  rcases i with _ | i
  · simp
  · have := G_step i; simp only [Nat.add_sub_cancel]; omega

/-- the δ rule -/
theorem δ_rule (i : ℕ) (hi : 1 ≤ i) : δ i = 1 - δ (i - 1) * δ (G (i - 1)) := by
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  unfold δ
  rcases n with _ | n
  · simp [G_succ, G_zero]
  · simp only [Nat.add_sub_cancel]
    have h1 := G_succ (n + 1)
    have h0 := G_succ n
    have s1 := G_step n
    have hu := G_le (n + 1)
    have hGu := G_le (G (n + 1))
    have hGw := G_le (G n)
    rcases (by omega : G (n + 1) = G n ∨ G (n + 1) = G n + 1) with he | he
    · rw [he] at h1 ⊢
      simp
      omega
    · have s2 := G_step (G n)
      rw [he] at h1 ⊢
      simp only [Nat.add_sub_cancel]
      rcases (by omega : G (G n + 1) = G (G n) ∨ G (G n + 1) = G (G n) + 1) with hf | hf
      · rw [hf] at h1 ⊢; simp; omega
      · rw [hf] at h1 ⊢; simp; omega

theorem G_one : G 1 = 1 := by rw [G_succ, G_zero, G_zero]

theorem G_two : G 2 = 1 := by rw [G_succ, G_one, G_one]

theorem G_succ_cases (n : ℕ) : G (n + 1) = G n ∨ G (n + 1) = G n + 1 := by
  have := G_step n; omega

theorem G_two_steps (n : ℕ) : G n + 1 ≤ G (n + 2) := by
  rcases G_succ_cases n with h | h
  · have hr := δ_rule (n + 2) (by omega)
    simp only [show n + 2 - 1 = n + 1 by omega] at hr
    have h0 : δ (n + 1) = 0 := by unfold δ; simp only [Nat.add_sub_cancel]; omega
    rw [h0, zero_mul] at hr
    unfold δ at hr
    simp only [show n + 2 - 1 = n + 1 by omega] at hr
    have := G_step (n + 1)
    omega
  · have h2 := (G_step (n + 1)).1
    rw [show n + 1 + 1 = n + 2 from rfl] at h2
    omega

theorem G_ge_half (t : ℕ) : t ≤ G (2 * t) := by
  induction t with
  | zero => simp [G_zero]
  | succ t ih =>
    have := G_two_steps (2 * t)
    rw [show 2 * (t + 1) = 2 * t + 2 by ring]
    omega

theorem δ_eq (i : ℕ) (hi : 1 ≤ i) : G i = G (i - 1) + δ i := by
  unfold δ
  obtain ⟨n, rfl⟩ : ∃ n, i = n + 1 := ⟨i - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have := G_step n; omega

/-- first preimage and the block structure -/
theorem preimage (m : ℕ) (hm : 1 ≤ m) : ∃ j : ℕ, 1 ≤ j ∧ G j = m ∧ G (j - 1) + 1 = m ∧
    ∀ i : ℕ, G i = m ↔ (i = j ∨ (i = j + 1 ∧ δ m = 1)) := by
  classical
  have hex : ∃ i, m ≤ G i := ⟨2 * m, G_ge_half m⟩
  set j := Nat.find hex with hj
  have hjs : m ≤ G j := Nat.find_spec hex
  have hj1 : 1 ≤ j := by
    by_contra h0
    have : j = 0 := by omega
    rw [this, G_zero] at hjs; omega
  have hprev : ¬ m ≤ G (j - 1) := Nat.find_min hex (by omega)
  have hstep := G_succ_cases (j - 1)
  rw [show j - 1 + 1 = j by omega] at hstep
  have hGj : G j = m := by omega
  have hGj1 : G (j - 1) + 1 = m := by omega
  have hδj : δ j = 1 := by unfold δ; omega
  have hδj1 : δ (j + 1) = 1 - δ m := by
    have := δ_rule (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [this, hδj, hGj, one_mul]
  refine ⟨j, hj1, hGj, hGj1, fun i => ⟨fun hi => ?_, fun hi => ?_⟩⟩
  · rcases lt_trichotomy i j with hlt | heq | hgt
    · have := G_mono (show i ≤ j - 1 by omega); omega
    · exact Or.inl heq
    · rcases (by omega : i = j + 1 ∨ j + 2 ≤ i) with h1 | h2
      · subst h1
        have e := δ_eq (j + 1) (by omega)
        simp only [Nat.add_sub_cancel] at e
        have := δ_le m
        right; refine ⟨rfl, by omega⟩
      · have := G_two_steps j
        have := G_mono h2
        omega
  · rcases hi with rfl | ⟨rfl, hd⟩
    · exact hGj
    · have e := δ_eq (j + 1) (by omega)
      simp only [Nat.add_sub_cancel] at e
      omega

theorem a_le (n : ℕ) : a n ≤ n := by
  match n with
  | 0 => rw [a.eq_1]
  | 1 => rw [a.eq_2]; omega
  | n + 2 => rw [a.eq_3]; omega

theorem a_rec (n : ℕ) : a (n + 2) = n + 2 - a (a n) := by
  rw [a.eq_3, min_eq_left (by have := a_le n; omega)]

theorem δ_zero : δ 0 = 0 := by simp [δ]

/-- closed form for k = 2 -/
theorem closed2 : ∀ n : ℕ, a n = 2 * G (n / 2) + (n % 2) * δ (n / 2) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, ih with
    | 0, _ => rw [a.eq_1]; simp [G_zero]
    | 1, _ => rw [a.eq_2]; simp [G_zero, δ_zero]
    | m + 2, ih =>
      obtain ⟨q, s, hm, hs⟩ : ∃ q s, m = 2 * q + s ∧ s < 2 := ⟨m / 2, m % 2, by omega, by omega⟩
      subst hm
      have IH1 := ih (2 * q + s) (by omega)
      rw [show (2 * q + s) / 2 = q by omega, show (2 * q + s) % 2 = s by omega] at IH1
      have IH2 := ih (a (2 * q + s)) (by have := a_le (2 * q + s); omega)
      have hd := δ_le q
      have hsd : s * δ q ≤ 1 := by
        calc s * δ q ≤ 1 * 1 := Nat.mul_le_mul (by omega) hd
          _ = 1 := rfl
      rw [a_rec, IH2, IH1, show (2 * q + s + 2) / 2 = q + 1 by omega,
        show (2 * q + s + 2) % 2 = s by omega,
        show (2 * G q + s * δ q) / 2 = G q by omega,
        show (2 * G q + s * δ q) % 2 = s * δ q by omega]
      have hr := δ_rule (q + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hr
      rw [hr, G_succ q]
      have hP : δ q * δ (G q) ≤ 1 := by
        calc δ q * δ (G q) ≤ 1 * 1 := Nat.mul_le_mul hd (δ_le _)
          _ = 1 := rfl
      have g1 := G_le q
      have g2 := G_le (G q)
      rcases (by omega : s = 0 ∨ s = 1) with h | h <;> rw [h]
      · simp only [zero_mul, add_zero]; omega
      · simp only [one_mul]; omega

theorem facts (n : ℕ) :
    ((n % 2 = 0 ∧ a n = 2 * G (n / 2)) ∨ (n % 2 = 1 ∧ a n = 2 * G (n / 2) + δ (n / 2))) ∧
    δ (n / 2) ≤ 1 ∧ (n / 2 = 0 → G (n / 2) = 0 ∧ δ (n / 2) = 0) ∧
    (1 ≤ n / 2 → 1 ≤ G (n / 2)) := by
  refine ⟨?_, δ_le _, fun h => by rw [h]; exact ⟨G_zero, δ_zero⟩, fun h => ?_⟩
  · rw [closed2]
    rcases Nat.mod_two_eq_zero_or_one n with h | h
    · left; rw [h]; simp
    · right; rw [h]; simp
  · have := G_mono h
    rw [G_one] at this
    exact this

theorem pre2 (m : ℕ) (hm : 1 ≤ m) : ∃ j, G j = m ∧ δ j = 1 ∧ δ (j + 1) = 1 - δ m ∧
    ∀ i, G i = m ↔ (i = j ∨ (i = j + 1 ∧ δ m = 1)) := by
  obtain ⟨j, hj1, hGj, hGj1, hiff⟩ := preimage m hm
  have hδj : δ j = 1 := by have := δ_eq j hj1; omega
  have hδj1 : δ (j + 1) = 1 - δ m := by
    have := δ_rule (j + 1) (by omega)
    simp only [Nat.add_sub_cancel] at this
    rw [this, hδj, hGj, one_mul]
  exact ⟨j, hGj, hδj, hδj1, hiff⟩

theorem pos0 : positions 0 = {0, 1} := by
  ext n
  simp only [positions, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  obtain ⟨f1, f2, f3, f4⟩ := facts n
  omega

theorem classify (v : ℕ) (hv : v ≠ 0) : positions v = ∅ ∨ (∃ p, positions v = {p}) ∨
    (∃ p, positions v = {p, p + 2, p + 3} ∧ a (p + 1) = v + 1) := by
  obtain ⟨m, r, hvm, hr⟩ : ∃ m r, v = 2 * m + r ∧ r < 2 := ⟨v / 2, v % 2, by omega, by omega⟩
  subst hvm
  rcases (by omega : r = 1 ∧ m = 0 ∨ 1 ≤ m) with h0 | hm
  · left
    obtain ⟨rfl, rfl⟩ := h0
    ext n
    simp only [positions, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
    obtain ⟨f1, f2, f3, f4⟩ := facts n
    omega
  obtain ⟨j, hGj, hδj, hδj1, hiff⟩ := pre2 m hm
  have hdm := δ_le m
  have tpl : ∀ n : ℕ, ∃ e1 : n / 2 = j → δ (n / 2) = 1, ∃ e2 : n / 2 = j + 1 → δ (n / 2) = 1 - δ m,
      True := fun n => ⟨fun h => by rw [h]; exact hδj, fun h => by rw [h]; exact hδj1, trivial⟩
  rcases (by omega : r = 1 ∨ r = 0) with rfl | rfl
  · right; left
    refine ⟨2 * j + 1, ?_⟩
    ext n
    simp only [positions, Set.mem_setOf_eq, Set.mem_singleton_iff]
    obtain ⟨f1, f2, f3, f4⟩ := facts n
    obtain ⟨e1, e2, -⟩ := tpl n
    have hi := hiff (n / 2)
    omega
  · by_cases hD : δ m = 1
    · right; right
      refine ⟨2 * j, ?_, ?_⟩
      · ext n
        simp only [positions, Set.mem_setOf_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        obtain ⟨f1, f2, f3, f4⟩ := facts n
        obtain ⟨e1, e2, -⟩ := tpl n
        have hi := hiff (n / 2)
        omega
      · have := (facts (2 * j + 1)).1
        rw [show (2 * j + 1) / 2 = j by omega, hGj, hδj] at this
        omega
    · right; left
      refine ⟨2 * j, ?_⟩
      ext n
      simp only [positions, Set.mem_setOf_eq, Set.mem_singleton_iff]
      obtain ⟨f1, f2, f3, f4⟩ := facts n
      obtain ⟨e1, e2, -⟩ := tpl n
      have hi := hiff (n / 2)
      omega

theorem mainT :
    (positions 0).ncard = 2 ∧
    (∀ n : ℕ, a n ≠ 0 → (positions (a n)).ncard = 1 ∨ (positions (a n)).ncard = 3) ∧
    (∀ v : ℕ, v ≠ 0 → (positions v).ncard = 3 →
      ∃ p : ℕ, positions v = {p, p + 2, p + 3} ∧ a (p + 1) = v + 1) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pos0]; exact Set.ncard_pair (by omega)
  · intro n hn
    have hmem : n ∈ positions (a n) := by simp only [positions, Set.mem_setOf_eq]
    rcases classify (a n) hn with h | ⟨p, h⟩ | ⟨p, h, -⟩
    · rw [h] at hmem; simp at hmem
    · left; rw [h]; exact Set.ncard_singleton p
    · right; rw [h]
      exact Set.ncard_eq_three.mpr ⟨p, p + 2, p + 3, by omega, by omega, by omega, rfl⟩
  · intro v hv h3
    rcases classify v hv with h | ⟨p, h⟩ | hh
    · rw [h, Set.ncard_empty] at h3; omega
    · rw [h, Set.ncard_singleton] at h3; omega
    · exact hh

end OMA.A163873proof

theorem OMA.solution : type_of% @OMA.S_oeis_a163873.main := OMA.A163873proof.mainT

import OMAStatements.S_oeis_a163875

-- Adapted from the merged proof at upstream commit 4271396052279e720cd947a4f80c161c6a255cda (proofs/oeis-a163875.lean).
open OMA.S_oeis_a163875

namespace A163875Proof

def gAux (n : ℕ) : {v : ℕ // v ≤ n} :=
  if h : n = 0 then ⟨0, by omega⟩
  else
    let x := gAux (n - 1)
    let y := gAux x.1
    ⟨n - y.1, Nat.sub_le _ _⟩
termination_by n
decreasing_by
  · omega
  · exact lt_of_le_of_lt x.2 (by omega)

def g (n : ℕ) : ℕ := (gAux n).1

lemma g_le (n : ℕ) : g n ≤ n := (gAux n).2

lemma g_zero : g 0 = 0 := by
  unfold g
  rw [gAux]
  rfl

lemma g_succ (n : ℕ) : g (n + 1) = n + 1 - g (g n) := by
  unfold g
  conv_lhs => rw [gAux]
  simp

lemma g_add (n : ℕ) : g (n + 1) + g (g n) = n + 1 := by
  rw [g_succ]
  have h := g_le n
  have h' := g_le (g n)
  omega

lemma a_small (n : ℕ) (h : n ≤ 3) : a n = 0 := by
  unfold a aAux
  rw [Nat.strongRecOn_eq]
  simp [h]

lemma a_step (n : ℕ) (h : 4 ≤ n) : a n = n - a (a (n - 4)) := by
  unfold a
  conv_lhs =>
    unfold aAux
    rw [Nat.strongRecOn_eq]
  simp [show ¬ n ≤ 3 by omega]
  rfl

lemma g_steps (n : ℕ) : g n ≤ g (n + 1) ∧ g (n + 1) ≤ g n + 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [g_succ, g_zero]
    | succ n =>
      have h := ih n (by omega)
      have h₁ := g_add n
      have h₂ := g_add (n + 1)
      rcases (show g (n + 1) = g n ∨ g (n + 1) = g n + 1 by omega) with he | he
      · rw [he] at h₂
        omega
      · have hh := ih (g n) (by have := g_le n; omega)
        rw [he] at h₂
        omega

lemma g_mono : Monotone g := monotone_nat_of_le_succ fun n => (g_steps n).1

def d (n : ℕ) : ℕ := g n - g (n - 1)

lemma d_add (n : ℕ) : g n + d (n + 1) = g (n + 1) := by
  have h := (g_steps n).1
  simp only [d, Nat.add_sub_cancel]
  omega

lemma d_le (n : ℕ) : d n ≤ 1 := by
  cases n with
  | zero => simp [d]
  | succ n =>
    have h := (g_steps n).2
    have h' := d_add n
    omega

lemma d_next (n : ℕ) : d (n + 1) = 1 - d n * d (g n) := by
  cases n with
  | zero => simp [d, g_succ, g_zero]
  | succ n =>
    have h₁ := g_add n
    have h₂ := g_add (n + 1)
    have h₃ := d_add n
    have h₄ := d_add (n + 1)
    have h₅ := d_le (n + 1)
    rcases (show d (n + 1) = 0 ∨ d (n + 1) = 1 by omega) with hd | hd
    · have he : g (n + 1) = g n := by omega
      rw [hd, Nat.zero_mul]
      rw [he] at h₂
      omega
    · have he : g (n + 1) = g n + 1 := by omega
      have hh := d_add (g n)
      rw [he] at h₂
      rw [hd, Nat.one_mul, he]
      omega

lemma a_block (k r : ℕ) (hr : r < 4) :
    a (4 * k + r) = 4 * g k + r * d k := by
  induction k using Nat.strong_induction_on generalizing r with
  | h k ih =>
    cases k with
    | zero => simpa [g_zero, d] using a_small r (by omega)
    | succ k =>
      have h₁ := ih k (by omega) r hr
      have h₂ := d_le k
      have h₃ : r * d k < 4 := by
        have := Nat.mul_le_mul_left r h₂
        omega
      have h₄ := ih (g k) (by have := g_le k; omega) (r * d k) h₃
      have h₅ := g_add k
      have h₆ := d_next k
      rw [a_step _ (by omega), show 4 * (k + 1) + r - 4 = 4 * k + r by omega, h₁, h₄]
      rcases (show d k = 0 ∨ d k = 1 by omega) with hd | hd
      · simp [hd] at h₆ ⊢
        rw [h₆]
        omega
      · have hb := d_le (g k)
        rcases (show d (g k) = 0 ∨ d (g k) = 1 by omega) with hg | hg <;> simp [hd, hg] at h₆ ⊢ <;> rw [h₆] <;> omega

lemma g_level (q : ℕ) (hq : 0 < q) :
    ∃ k, g k = q ∧ d k = 1 ∧
      ∀ j, g j = q → j = k ∨ (j = k + 1 ∧ d (k + 1) = 0) := by
  have hex : ∃ n, q ≤ g n := by
    refine ⟨2 * q + 1, ?_⟩
    have h₁ := g_add (2 * q)
    have h₂ := g_le (g (2 * q))
    have h₃ := (g_steps (2 * q)).1
    omega
  let k := Nat.find hex
  have hk : q ≤ g k := Nat.find_spec hex
  have hm : ∀ j < k, g j < q := fun j hj => lt_of_not_ge (Nat.find_min hex hj)
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, g_zero] at hk
    omega
  have prev := hm (k - 1) (by omega)
  have hkq : g k = q := by
    have h₂ := (g_steps (k - 1)).2
    rw [show k - 1 + 1 = k by omega] at h₂
    omega
  have hdk : d k = 1 := by
    have h₂ := d_le k
    unfold d at *
    omega
  refine ⟨k, hkq, hdk, ?_⟩
  intro j hj
  have hkj : k ≤ j := le_of_not_gt fun h => (hm j h).ne hj
  have hupper : j < k + 2 := by
    by_contra! h
    have h₁ := g_mono h
    change g (k + 1 + 1) ≤ g j at h₁
    have h₂ := d_add k
    have h₃ := d_add (k + 1)
    have h₄ := d_next (k + 1)
    have hh : d (k + 1) = 0 := by omega
    rw [hh, Nat.zero_mul] at h₄
    omega
  rcases (show j = k ∨ j = k + 1 by omega) with he | he
  · exact Or.inl he
  · refine Or.inr ⟨he, ?_⟩
    have hh := d_add k
    rw [he] at hj
    omega

lemma a_fiber (v k : ℕ) (hk : g k = v / 4) (hd : d k = 1)
    (hl : ∀ j, g j = v / 4 → j = k ∨ (j = k + 1 ∧ d (k + 1) = 0)) (n : ℕ) :
    a n = v ↔ n = 4 * k + v % 4 ∨
      (d (k + 1) = 0 ∧ v % 4 = 0 ∧ 4 * (k + 1) ≤ n ∧ n < 4 * (k + 1) + 4) := by
  have hb := a_block (n / 4) (n % 4) (Nat.mod_lt _ (by decide))
  rw [Nat.div_add_mod] at hb
  constructor
  · intro hv
    have hr := Nat.mul_le_mul_left (n % 4) (d_le (n / 4))
    rw [Nat.mul_one] at hr
    have hg : g (n / 4) = v / 4 := by omega
    rcases hl (n / 4) hg with he | ⟨he, hz⟩
    · left
      rw [he, hk, hd, Nat.mul_one] at hb
      omega
    · right
      rw [he, hz, Nat.mul_zero] at hb
      rw [he] at hg
      exact ⟨hz, by omega, by omega, by omega⟩
  · rintro (he | ⟨hz, hv, hlower, hupper⟩)
    · rw [he, a_block _ _ (by omega), hk, hd, Nat.mul_one]
      omega
    · have he : n / 4 = k + 1 := by omega
      have hh := d_add k
      rw [he, hz, Nat.mul_zero] at hb
      omega

end A163875Proof

open A163875Proof

theorem OMA.solution : type_of% @OMA.S_oeis_a163875.main := by
  intro v hv
  obtain ⟨k, hk, hd, hl⟩ := g_level (v / 4) (by omega)
  by_cases hp : d (k + 1) = 0 ∧ v % 4 = 0
  · right
    let I := Finset.Ico (4 * (k + 1)) (4 * (k + 1) + 4)
    have hEq : {n : ℕ | a n = v} = ↑(insert (4 * k + v % 4) I) := by
      ext n
      simp [I, a_fiber v k hk hd hl n, hp.1, hp.2]
    rw [hEq, Set.ncard_coe_finset, Finset.card_insert_of_notMem (by simp [I]; omega)]
    simp [I, Nat.card_Ico]
  · left
    have hEq : {n : ℕ | a n = v} = ({4 * k + v % 4} : Set ℕ) := by
      ext n
      change a n = v ↔ n = 4 * k + v % 4
      rw [a_fiber v k hk hd hl n]
      tauto
    rw [hEq, Set.ncard_singleton]

import OMAStatements.S_arxiv_1810_08963
import Mathlib

namespace W291A
open OMA.S_arxiv_1810_08963

theorem op_le (x y : ℕ) : op x y ≤ 7 := by
  unfold op
  apply Finset.sup_le
  intro c hc
  have := (Finset.mem_filter.1 hc).1
  simp [S] at this
  simp only [id]
  omega

theorem times_one (n : ℕ) : times (n + 1) 1 = 1 := by
  induction n with
  | zero => rfl
  | succ k ih => show op (times (k + 1) 1) 1 = 1; rw [ih]; decide

theorem times_le (n a : ℕ) (h : 2 ≤ n) : times n a ≤ 7 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact op_le _ _

theorem arch_iff (a b : ℕ) (ha : a ∈ S) (hb : b ∈ S) :
    (∃ n, 1 ≤ n ∧ b ≤ times n a) ↔ b ≤ times 7 a := by
  constructor
  · rintro ⟨n, hn, hb'⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
      rw [times_one] at hb'
      show b ≤ times (6 + 1) 1
      rw [times_one]; exact hb'
    all_goals
      first
        | (have e7 : times 7 3 = 7 := by decide); rw [e7]; omega
        | (have e7 : times 7 4 = 7 := by decide); rw [e7]; omega
        | (have e7 : times 7 6 = 7 := by decide); rw [e7]; omega
        | (have e7 : times 7 7 = 7 := by decide); rw [e7]; omega
  · intro h; exact ⟨7, by omega, h⟩

abbrev ArchD (B : Finset ℕ) : Prop :=
  B ⊆ S ∧ (∀ a ∈ B, ∀ b ∈ B, op a b ∈ B) ∧ (∀ a ∈ B, ∀ b ∈ B, b ≤ times 7 a)

theorem arch_eq (B : Finset ℕ) : IsArchSubsemigroup B ↔ ArchD B := by
  unfold IsArchSubsemigroup ArchD
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb => (arch_iff a b (h1 ha) (h1 hb)).1 (h3 a ha b hb)⟩
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, h2, fun a ha b hb => (arch_iff a b (h1 ha) (h1 hb)).2 (h3 a ha b hb)⟩

theorem fin_check : ∀ B ∈ S.powerset,
    ((ArchD B ∧ ∀ B' ∈ S.powerset, ArchD B' → B ⊆ B' → B' = B) ↔
      (B = {1} ∨ B = {3, 4, 6, 7})) := by decide

theorem block_iff (B : Finset ℕ) : IsBlock B ↔ (B = {1} ∨ B = {3, 4, 6, 7}) := by
  by_cases hB : B ⊆ S
  · rw [← fin_check B (Finset.mem_powerset.2 hB)]
    unfold IsBlock
    simp only [arch_eq]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun B' _ hB' hsub => h2 B' hB' hsub⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, fun B' hB' hsub => h2 B' (Finset.mem_powerset.2 hB'.1) hB' hsub⟩
  · constructor
    · intro h; exact absurd h.1.1 hB
    · rintro (rfl | rfl) <;> exact absurd (by decide) hB

theorem vals : ∀ a ∈ S, ∀ b ∈ S, ¬ a ≤ 1 → ¬ b ≤ 1 → a ≤ op 1 b → b ≤ op 1 a →
    ((a = 3 ∨ a = 4) ↔ (b = 3 ∨ b = 4)) := by decide

theorem one_of (a : ℕ) (h : a ∈ S) (h1 : a ≤ 1) : a = 1 := by
  simp [S] at h; omega

theorem six_seven (a : ℕ) (h : a ∈ S) (h1 : ¬ a ≤ 1) (h2 : ¬ (a = 3 ∨ a = 4)) :
    a = 6 ∨ a = 7 := by
  simp [S] at h; omega

section
variable {A : Type} {d : A → A → ℕ}

theorem sim_symm (hd : IsSMetric d) {u v : A} (h : sim1 d u v) : sim1 d v u := by
  rcases h with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [hd.2.1]; exact h)

theorem sim_trans (hd : IsSMetric d) {a b c : A} (h1 : sim1 d a b) (h2 : sim1 d b c) :
    sim1 d a c := by
  rcases h1 with rfl | h1
  · exact h2
  rcases h2 with rfl | h2
  · exact Or.inr h1
  by_cases hab : a = b
  · subst hab; exact Or.inr h2
  by_cases hbc : b = c
  · subst hbc; exact Or.inr h1
  by_cases hac : a = c
  · exact Or.inl hac
  right
  have e1 := one_of _ (hd.1 a b hab) h1
  have e2 := one_of _ (hd.1 b c hbc) h2
  have := hd.2.2 a b c hab hbc hac
  rw [e1, e2] at this
  have h11 : op 1 1 = 1 := by decide
  omega

theorem L (hd : IsSMetric d) {x y y' : A} (h : sim1 d y y') (hy : ¬ sim1 d y x)
    (hy' : ¬ sim1 d y' x) :
    ((d y x = 3 ∨ d y x = 4) ↔ (d y' x = 3 ∨ d y' x = 4)) := by
  rcases h with rfl | h
  · exact Iff.rfl
  have hyx : y ≠ x := fun e => hy (Or.inl e)
  have hy'x : y' ≠ x := fun e => hy' (Or.inl e)
  have hn : ¬ d y x ≤ 1 := fun e => hy (Or.inr e)
  have hn' : ¬ d y' x ≤ 1 := fun e => hy' (Or.inr e)
  by_cases hyy : y = y'
  · subst hyy; exact Iff.rfl
  have e1 := one_of _ (hd.1 y y' hyy) h
  have t1 := hd.2.2 y y' x hyy hy'x hyx
  have t2 := hd.2.2 y' y x (Ne.symm hyy) hyx hy'x
  rw [hd.2.1 y' y, e1] at t2
  rw [e1] at t1
  exact vals _ (hd.1 y x hyx) _ (hd.1 y' x hy'x) hn hn' t1 t2

theorem ball_eq (hd : IsSMetric d) {u v : A} (h : sim1 d u v) : ball d u = ball d v := by
  ext w
  constructor
  · intro hw; exact sim_trans hd (sim_symm hd h) hw
  · intro hw; exact sim_trans hd h hw

theorem part4 (hd : IsSMetric d) (u0 v0 : A) (hne : ball d u0 ≠ ball d v0) :
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 3 ∨ d u v = 4) ∨
    (∀ u ∈ ball d u0, ∀ v ∈ ball d v0, d u v = 6 ∨ d u v = 7) := by
  have ns : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0, ¬ sim1 d u v := by
    intro u hu v hv h
    apply hne
    apply ball_eq hd
    exact sim_trans hd (sim_trans hd hu h) (sim_symm hd hv)
  have key : ∀ u ∈ ball d u0, ∀ v ∈ ball d v0,
      ((d u v = 3 ∨ d u v = 4) ↔ (d u0 v0 = 3 ∨ d u0 v0 = 4)) := by
    intro u hu v hv
    have hu0 : u0 ∈ ball d u0 := Or.inl rfl
    have hv0 : v0 ∈ ball d v0 := Or.inl rfl
    have i1 := L hd (x := v) (y := u0) (y' := u) hu (ns u0 hu0 v hv) (ns u hu v hv)
    have i2 := L hd (x := u0) (y := v0) (y' := v) hv
      (fun h => ns u0 hu0 v0 hv0 (sim_symm hd h)) (fun h => ns u0 hu0 v hv (sim_symm hd h))
    rw [hd.2.1 v u0, hd.2.1 v0 u0] at i2
    exact i1.symm.trans i2.symm
  by_cases hc : d u0 v0 = 3 ∨ d u0 v0 = 4
  · left
    intro u hu v hv
    exact (key u hu v hv).2 hc
  · right
    intro u hu v hv
    have huv : u ≠ v := fun e => ns u hu v hv (Or.inl e)
    exact six_seven _ (hd.1 u v huv) (fun e => ns u hu v hv (Or.inr e))
      (fun e => hc ((key u hu v hv).1 e))

end
end W291A

open OMA.S_arxiv_1810_08963 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_08963.main :=
  ⟨by decide, by decide, W291A.block_iff, fun _ _ hd u0 v0 hne => W291A.part4 hd u0 v0 hne⟩

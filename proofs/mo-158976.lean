import OMAStatements.S_mo_158976

open OMA.S_mo_158976
open scoped BigOperators

namespace OMA.P_mo_158976

lemma ample : AnticanonicalAmple := by
  intro i j b
  let t : ℤ := if b then 1 else -1
  let u : Ray → ℤ :=
    Sum.elim
      (Sum.elim (fun k => (if k = i then 7 + 6*t else 0) - 1)
        (fun k => (if k = j then 2 - t else 0) - 1))
      (fun c => if c then t else -t)
  refine ⟨u, ?_, ?_, ?_, ?_, ?_⟩
  · unfold CharacterValues
    simp [u, wide, narrow, fiber, Finset.sum_sub_distrib]
  · cases b <;> norm_num [u, wide, t]
  · cases b <;> norm_num [u, narrow, t]
  · cases b <;> norm_num [u, fiber, t]
  · intro a hi hj hb
    rcases a with (a | c)
    · rcases a with (k | k)
      · have h : k ≠ i := fun e => hi (by subst k; rfl)
        simp [u, h]
      · have h : k ≠ j := fun e => hj (by subst k; rfl)
        simp [u, h]
    · have h : c ≠ b := fun e => hb (by subst c; rfl)
      cases b <;> cases c <;> simp_all [u, t]

lemma root_flip {α : Type*} [Fintype α] [DecidableEq α]
    (f : α → ℤ) (a : α) (ha : f a = -1) (hn : ∀ b, b ≠ a → 0 ≤ f b)
    (hs : ∑ b, f b = 0) :
    ∃ c, -f c = -1 ∧ ∀ b, b ≠ c → 0 ≤ -f b := by
  have hsum := Finset.sum_erase_add Finset.univ f (Finset.mem_univ a)
  rw [hs, ha] at hsum
  have hc : ∃ c ∈ Finset.univ.erase a, 0 < f c := by
    by_contra! h
    have hh : ∑ b ∈ Finset.univ.erase a, f b ≤ 0 :=
      Finset.sum_nonpos h
    omega
  obtain ⟨c, hca, hc⟩ := hc
  have hle : f c ≤ ∑ b ∈ Finset.univ.erase a, f b :=
    Finset.single_le_sum (fun b hb => hn b (Finset.mem_erase.mp hb).1) hca
  have he : f c = 1 := by omega
  have hrest := Finset.sum_erase_add (Finset.univ.erase a) f hca
  refine ⟨c, by omega, ?_⟩
  intro b hb
  by_cases hba : b = a
  · subst b
    omega
  · have hmem : b ∈ (Finset.univ.erase a).erase c := by simp [hb, hba]
    have hbb : f b ≤ ∑ k ∈ (Finset.univ.erase a).erase c, f k :=
      Finset.single_le_sum (fun k hk => hn k (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1) hmem
    omega

lemma reductive : Reductive := by
  classical
  intro u hu
  obtain ⟨⟨hw, hn, hf⟩, a, ha, hnon⟩ := hu
  have hneqt : fiber true ≠ a := by
    intro e
    have ht : u (fiber true) = -1 := e ▸ ha
    have h : 0 ≤ ∑ i, u (wide i) := by
      apply Finset.sum_nonneg
      intro i _
      apply hnon
      rw [← e]
      simp [wide, fiber]
    omega
  have hneqf : fiber false ≠ a := by
    intro e
    have ht : u (fiber false) = -1 := e ▸ ha
    have h : 0 ≤ ∑ j, u (narrow j) := by
      apply Finset.sum_nonneg
      intro j _
      apply hnon
      rw [← e]
      simp [narrow, fiber]
    omega
  have ht := hnon _ hneqt
  have hfalse := hnon _ hneqf
  have hzero : u (fiber true) = 0 := by omega
  have hzerof : u (fiber false) = 0 := by omega
  have hs : ∑ b, u b = 0 := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_bool]
    change (∑ i, u (wide i)) + (∑ j, u (narrow j)) +
      (u (fiber true) + u (fiber false)) = 0
    omega
  refine ⟨?_, root_flip u a ha hnon hs⟩
  unfold CharacterValues
  simp only [Finset.sum_neg_distrib]
  exact ⟨by omega, by omega, by omega⟩

end OMA.P_mo_158976

theorem OMA.solution : type_of% @OMA.S_mo_158976.main := by
  refine ⟨OMA.P_mo_158976.ample, OMA.P_mo_158976.reductive, ?_⟩
  decide

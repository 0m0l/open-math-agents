import OMAStatements.S_mo_66390
import Mathlib.Data.Nat.Pairing

open Set OMA.S_mo_66390

private lemma isSigma_inter_and_union {α : Type*} [TopologicalSpace α] :
    ∀ k, (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∩ t)) ∧
         (∀ s t : Set α, IsSigma k s → IsSigma k t → IsSigma k (s ∪ t))
  | 0 => ⟨fun _ _ hs ht => hs.inter ht, fun _ _ hs ht => hs.union ht⟩
  | k + 1 => by
    obtain ⟨ih_inter, ih_union⟩ := isSigma_inter_and_union (α := α) k
    refine ⟨?_, ?_⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun m => A (Nat.unpair m).1 ∩ B (Nat.unpair m).2, ?_, ?_⟩
      · intro m
        rw [compl_inter]
        exact ih_union _ _ (hA _) (hB _)
      · ext x
        simp only [mem_inter_iff, mem_iUnion]
        constructor
        · rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
          exact ⟨Nat.pair i j, by simp [Nat.unpair_pair, hi, hj]⟩
        · rintro ⟨m, h1, h2⟩
          exact ⟨⟨(Nat.unpair m).1, h1⟩, ⟨(Nat.unpair m).2, h2⟩⟩
    · rintro s t ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩
      refine ⟨fun m => if m % 2 = 0 then A (m / 2) else B (m / 2), ?_, ?_⟩
      · intro m
        dsimp only
        split_ifs
        · exact hA _
        · exact hB _
      · ext x
        simp only [mem_union, mem_iUnion]
        constructor
        · rintro (⟨i, hi⟩ | ⟨j, hj⟩)
          · exact ⟨2 * i, by simp [hi]⟩
          · exact ⟨2 * j + 1, by
              have h2 : (2 * j + 1) / 2 = j := by omega
              simp [h2, hj]⟩
        · rintro ⟨m, hm⟩
          split_ifs at hm
          · exact Or.inl ⟨m / 2, hm⟩
          · exact Or.inr ⟨m / 2, hm⟩

private lemma isDelta_compl {α : Type*} [TopologicalSpace α] {n : ℕ} {s : Set α}
    (hs : IsDelta n s) : IsDelta n sᶜ :=
  ⟨hs.2, by simpa only [compl_compl] using hs.1⟩

private lemma isDelta_union {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s ∪ t) :=
  ⟨(isSigma_inter_and_union (n - 1)).2 s t hs.1 ht.1,
    by rw [compl_union]; exact (isSigma_inter_and_union (n - 1)).1 sᶜ tᶜ hs.2 ht.2⟩

private lemma isDelta_diff {α : Type*} [TopologicalSpace α] {n : ℕ} {s t : Set α}
    (hs : IsDelta n s) (ht : IsDelta n t) : IsDelta n (s \ t) :=
  ⟨(isSigma_inter_and_union (n - 1)).1 s tᶜ hs.1 ht.2,
    by rw [sdiff_eq, compl_inter, compl_compl]; exact (isSigma_inter_and_union (n - 1)).2 sᶜ t hs.2 ht.1⟩

theorem OMA.solution : type_of% @OMA.S_mo_66390.main := by
  intro n _ S X Y hXδ hYδ hSX hSY
  let Z : ℕ → ℕ → Set (ℕ → ℕ) := fun i j =>
    if i % 2 = 0 then
      match j with
      | 0 => X (i / 2) 0
      | j + 1 => (X (i / 2) j)ᶜ ∪ X (i / 2) (j + 1)
    else
      match j with
      | 0 => Y (i / 2) 0
      | j + 1 => Y (i / 2) (j + 1) \ Y (i / 2) j
  have hZ_even0 : ∀ a, Z (2 * a) 0 = X a 0 := fun a => by simp [Z]
  have hZ_evenS : ∀ a j, Z (2 * a) (j + 1) = (X a j)ᶜ ∪ X a (j + 1) := fun a j => by simp [Z]
  have hZ_odd0 : ∀ b, Z (2 * b + 1) 0 = Y b 0 := fun b => by
    have h2 : (2 * b + 1) / 2 = b := by omega
    simp [Z, h2]
  have hZ_oddS : ∀ b j, Z (2 * b + 1) (j + 1) = Y b (j + 1) \ Y b j := fun b j => by
    have h2 : (2 * b + 1) / 2 = b := by omega
    simp [Z, h2]
  refine ⟨Z, ?_, ?_, ?_⟩
  · intro i j
    dsimp only [Z]
    split_ifs
    · cases j with
      | zero => exact hXδ (i / 2) 0
      | succ j => exact isDelta_union (isDelta_compl (hXδ (i / 2) j)) (hXδ (i / 2) (j + 1))
    · cases j with
      | zero => exact hYδ (i / 2) 0
      | succ j => exact isDelta_diff (hYδ (i / 2) (j + 1)) (hYδ (i / 2) j)
  · rw [hSX]
    ext x
    simp only [mem_iUnion, mem_iInter]
    constructor
    · rintro ⟨a, ha⟩
      refine ⟨2 * a, fun j => ?_⟩
      cases j with
      | zero => rw [hZ_even0]; exact ha 0
      | succ j => rw [hZ_evenS]; exact Or.inr (ha (j + 1))
    · rintro ⟨i, hi⟩
      by_cases he : i % 2 = 0
      · refine ⟨i / 2, fun j => ?_⟩
        have hie : i = 2 * (i / 2) := by omega
        induction j with
        | zero =>
          have h0 := hi 0
          rwa [hie, hZ_even0] at h0
        | succ j ih =>
          have hS := hi (j + 1)
          rw [hie, hZ_evenS] at hS
          exact hS.resolve_left (fun h => h ih)
      · have hio : i = 2 * (i / 2) + 1 := by omega
        have h0 := hi 0
        have h1 := hi 1
        rw [hio, hZ_odd0] at h0
        rw [hio, hZ_oddS] at h1
        exact absurd h0 h1.2
  · rw [hSY]
    ext x
    simp only [mem_iInter, mem_iUnion]
    constructor
    · intro hS i
      by_cases he : i % 2 = 0
      · have hie : i = 2 * (i / 2) := by omega
        by_cases hx : x ∈ X (i / 2) 0
        · exact ⟨0, by rw [hie, hZ_even0]; exact hx⟩
        · exact ⟨1, by rw [hie, hZ_evenS]; exact Or.inl hx⟩
      · have hio : i = 2 * (i / 2) + 1 := by omega
        obtain ⟨j, hj⟩ := hS (i / 2)
        have hex : ∀ j, x ∈ Y (i / 2) j → ∃ m, x ∈ Z (2 * (i / 2) + 1) m := by
          intro j
          induction j with
          | zero =>
            intro h0
            exact ⟨0, by rw [hZ_odd0]; exact h0⟩
          | succ j ih =>
            intro hS'
            by_cases hprev : x ∈ Y (i / 2) j
            · exact ih hprev
            · exact ⟨j + 1, by rw [hZ_oddS]; exact ⟨hS', hprev⟩⟩
        rw [hio]
        exact hex j hj
    · intro hZ b
      obtain ⟨j, hj⟩ := hZ (2 * b + 1)
      cases j with
      | zero =>
        rw [hZ_odd0] at hj
        exact ⟨0, hj⟩
      | succ j =>
        rw [hZ_oddS] at hj
        exact ⟨j + 1, hj.1⟩

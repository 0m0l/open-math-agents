import OMAStatements.S_mo_512148

namespace OMA512148

abbrev Pt : Type := Fin 3 × Bool × ℕ

def SA : Set Pt := {x | x.2.1 = false}

def F (f : Fin 3) (k : Fin 250) : Set Pt :=
  {x | x = (f, false, k.val / 50) ∨ (x.2.1 = true ∧ x ≠ (f, true, k.val % 50))}

lemma mem_F_false (f g : Fin 3) (n : ℕ) (k : Fin 250) :
    ((f, false, n) : Pt) ∈ F g k ↔ f = g ∧ n = k.val / 50 := by
  simp [F]

lemma mem_F_true (f g : Fin 3) (n : ℕ) (k : Fin 250) :
    ((f, true, n) : Pt) ∈ F g k ↔ ¬ (f = g ∧ n = k.val % 50) := by
  simp [F]

lemma mem_SA (f : Fin 3) (b : Bool) (n : ℕ) : ((f, b, n) : Pt) ∈ SA ↔ b = false := by
  simp [SA]

lemma F_inj (f : Fin 3) : Function.Injective (F f) := by
  intro k k' h
  have h1 : ((f, false, k.val / 50) : Pt) ∈ F f k' := by
    rw [← h, mem_F_false]; exact ⟨rfl, rfl⟩
  have h2 : ¬ ((f, true, k.val % 50) : Pt) ∈ F f k' := by
    rw [← h, mem_F_true]; simp
  rw [mem_F_false] at h1
  rw [mem_F_true] at h2
  have h3 : k.val % 50 = k'.val % 50 := by
    by_contra hne
    exact h2 (fun hh => hne hh.2)
  have h4 := h1.2
  apply Fin.ext
  omega

lemma A_not_sub (f : Fin 3) (k : Fin 250) : ¬ SA ⊆ F f k := by
  intro h
  have h1 : ((f, false, k.val / 50 + 1) : Pt) ∈ F f k := h (by rw [mem_SA])
  rw [mem_F_false] at h1
  omega

lemma F_not_sub_A (f : Fin 3) (k : Fin 250) : ¬ F f k ⊆ SA := by
  intro h
  have h1 : ((f, true, k.val % 50 + 1) : Pt) ∈ F f k := by
    rw [mem_F_true]; intro hh; omega
  have h2 := h h1
  rw [mem_SA] at h2
  exact Bool.noConfusion h2

lemma F_not_sub (f g : Fin 3) (hfg : f ≠ g) (i j : Fin 250) : ¬ F f i ⊆ F g j := by
  intro h
  have h1 : ((f, false, i.val / 50) : Pt) ∈ F g j := h (by rw [mem_F_false]; exact ⟨rfl, rfl⟩)
  rw [mem_F_false] at h1
  exact hfg h1.1

lemma F_ne (f g : Fin 3) (hfg : f ≠ g) (i j : Fin 250) : F f i ≠ F g j := by
  intro h
  exact F_not_sub f g hfg i j (h ▸ subset_rfl)

lemma range_disj (f g : Fin 3) (hfg : f ≠ g) : Set.range (F f) ∩ Set.range (F g) = ∅ := by
  ext X
  simp only [Set.mem_inter_iff, Set.mem_range, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
  exact F_ne f g hfg i j (hi.trans hj.symm)

lemma inter_empty (f g : Fin 3) (hfg : f ≠ g) (i j : Fin 250) :
    SA ∩ F f i ∩ F g j = ∅ := by
  ext x
  obtain ⟨a, b, n⟩ := x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  rintro ⟨⟨h1, h2⟩, h3⟩
  rw [mem_SA] at h1
  subst h1
  rw [mem_F_false] at h2 h3
  exact hfg (h2.1.symm.trans h3.1)

lemma un_ne (f g f' g' : Fin 3) (hf : f ≠ f') (hg : f ≠ g') (i j r s : Fin 250) :
    F f i ∪ F g j ≠ F f' r ∪ F g' s := by
  intro h
  have h0 : ((f, false, i.val / 50) : Pt) ∈ F f i ∪ F g j :=
    Or.inl (by rw [mem_F_false]; exact ⟨rfl, rfl⟩)
  rw [h] at h0
  rcases h0 with h1 | h1 <;> rw [mem_F_false] at h1
  · exact hf h1.1
  · exact hg h1.1

def P (p : Fin 3 × Fin 50) : Set Pt :=
  {x | x.2.1 = false ∨ x ≠ (p.1, true, p.2.val)}

def Q (f g : Fin 3) (p : Fin 5 × Fin 5) : Set Pt :=
  {x | x = (f, false, p.1.val) ∨ x = (g, false, p.2.val) ∨ x.2.1 = true}

lemma AF_eq (f : Fin 3) (k : Fin 250) :
    SA ∪ F f k = P (f, ⟨k.val % 50, Nat.mod_lt _ (by norm_num)⟩) := by
  ext x
  obtain ⟨a, b, n⟩ := x
  cases b
  · simp [SA, P]
  · simp [SA, P, F]

lemma FF_eq (f g : Fin 3) (hfg : f ≠ g) (i j : Fin 250) :
    F f i ∪ F g j = Q f g (⟨i.val / 50, by omega⟩, ⟨j.val / 50, by omega⟩) := by
  ext x
  obtain ⟨a, b, n⟩ := x
  cases b
  · simp [Q, F]
  · have : ((a, true, n) : Pt) ∈ F f i ∪ F g j := by
      by_cases h : a = f
      · right
        rw [mem_F_true]
        intro hh
        exact hfg (h.symm.trans hh.1)
      · left
        rw [mem_F_true]
        intro hh
        exact h hh.1
    simp [Q, this]

abbrev Idx : Type := (Fin 3 × Fin 50) ⊕ (Fin 3 × Fin 5 × Fin 5)

def G : Idx → Set Pt
  | Sum.inl p => P p
  | Sum.inr (0, q) => Q 0 1 q
  | Sum.inr (1, q) => Q 0 2 q
  | Sum.inr (2, q) => Q 1 2 q

lemma gen_sub :
    OMA.S_mo_512148.genFamily SA (F 0) (F 1) (F 2) ⊆ Set.range G := by
  intro X hX
  rcases hX with ⟨i, h | h | h⟩ | ⟨i, j, h | h | h⟩
  · exact ⟨Sum.inl _, (h.trans (AF_eq 0 i)).symm⟩
  · exact ⟨Sum.inl _, (h.trans (AF_eq 1 i)).symm⟩
  · exact ⟨Sum.inl _, (h.trans (AF_eq 2 i)).symm⟩
  · exact ⟨Sum.inr (0, _), (h.trans (FF_eq 0 1 (by decide) i j)).symm⟩
  · exact ⟨Sum.inr (1, _), (h.trans (FF_eq 0 2 (by decide) i j)).symm⟩
  · exact ⟨Sum.inr (2, _), (h.trans (FF_eq 1 2 (by decide) i j)).symm⟩

lemma gen_card :
    (OMA.S_mo_512148.genFamily SA (F 0) (F 1) (F 2)).ncard ≤ 225 := by
  refine (Set.ncard_le_ncard gen_sub (Set.finite_range G)).trans ?_
  rw [← Set.image_univ]
  refine (Set.ncard_image_le Set.finite_univ).trans ?_
  rw [Set.ncard_univ, Nat.card_eq_fintype_card]
  simp [Fintype.card_sum, Fintype.card_prod]

lemma key : (37.5 : ℝ) < (250 : ℝ) ^ ((2 : ℝ) / 3) := by
  by_contra h
  rw [not_lt] at h
  have h0 : (0 : ℝ) ≤ (250 : ℝ) ^ ((2 : ℝ) / 3) := by positivity
  have h1 := pow_le_pow_left₀ h0 h 3
  have h2 : ((250 : ℝ) ^ ((2 : ℝ) / 3)) ^ 3 = 250 ^ 2 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    norm_num
  rw [h2] at h1
  norm_num at h1

end OMA512148

open OMA512148 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_512148.main) := by
  intro h
  have h1 := h Pt 250 SA (F 0) (F 1) (F 2) (F_inj 0) (F_inj 1) (F_inj 2)
    (fun i => ⟨fun e => A_not_sub 0 i (e ▸ subset_rfl), fun e => A_not_sub 1 i (e ▸ subset_rfl),
      fun e => A_not_sub 2 i (e ▸ subset_rfl)⟩)
    (fun i j => ⟨inter_empty 0 1 (by decide) i j, inter_empty 0 2 (by decide) i j,
      inter_empty 1 2 (by decide) i j⟩)
    (fun i => ⟨⟨A_not_sub 0 i, F_not_sub_A 0 i⟩, ⟨A_not_sub 1 i, F_not_sub_A 1 i⟩,
      ⟨A_not_sub 2 i, F_not_sub_A 2 i⟩⟩)
    (fun i j => ⟨fun _ => ⟨F_not_sub 0 1 (by decide) i j, F_not_sub 1 0 (by decide) j i⟩,
      fun _ => ⟨F_not_sub 0 2 (by decide) i j, F_not_sub 2 0 (by decide) j i⟩,
      fun _ => ⟨F_not_sub 1 2 (by decide) i j, F_not_sub 2 1 (by decide) j i⟩⟩)
    (by
      simp [range_disj 0 1 (by decide), range_disj 0 2 (by decide), range_disj 1 2 (by decide)])
    (by
      intro i j r s E
      refine ⟨fun e => ?_, fun e => ?_, fun e => ?_⟩
      · exact (un_ne 0 1 1 2 (by decide) (by decide) i j r s e).elim
      · exact (un_ne 0 2 1 2 (by decide) (by decide) i j r s e).elim
      · exact (un_ne 2 0 0 1 (by decide) (by decide) j i r s
          ((Set.union_comm _ _).trans e)).elim)
  have h2 : ((OMA.S_mo_512148.genFamily SA (F 0) (F 1) (F 2)).ncard : ℝ) ≤ 225 := by
    exact_mod_cast gen_card
  have h3 := key
  have h5 : ((250 : ℕ) : ℝ) = 250 := by norm_num
  rw [h5] at h1
  rcases min_le_iff.mp h1 with h4 | h4
  · linarith
  · linarith

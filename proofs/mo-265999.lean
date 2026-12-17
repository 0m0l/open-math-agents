import OMAStatements.S_mo_265999

open scoped BigOperators
open Finset

namespace OMA.S_mo_265999

section
variable {a b q : ℕ}

def IsMat (A : Fin a → Fin b → Bool) (M : Finset (Fin a × Fin b)) : Prop :=
  (∀ e ∈ M, A e.1 e.2 = true) ∧ ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2

lemma card_le_left {A : Fin a → Fin b → Bool} {M} (h : IsMat A M) : M.card ≤ a := by
  have := Finset.card_le_card_of_injOn Prod.fst (s := M) (t := (univ : Finset (Fin a)))
    (by intro x _; simp) ?_
  · simpa using this
  · intro e he f hf hef
    by_contra hne
    exact (h.2 e he f hf hne).1 hef

lemma card_img_snd {A : Fin a → Fin b → Bool} {M} (h : IsMat A M) :
    (M.image Prod.snd).card = M.card := by
  apply Finset.card_image_of_injOn
  intro e he f hf hef
  by_contra hne
  exact (h.2 e he f hf hne).2 hef

lemma card_le_right {A : Fin a → Fin b → Bool} {M} (h : IsMat A M) : M.card ≤ b := by
  rw [← card_img_snd h]
  simpa using Finset.card_le_univ (M.image Prod.snd)

def Resp (M : Finset (Fin a × Fin b)) (c : Fin a ⊕ Fin b → Fin q) : Prop :=
  Function.Injective (fun i => c (Sum.inl i)) ∧
  Function.Injective (fun j => c (Sum.inr j)) ∧
  ∀ i j, c (Sum.inl i) = c (Sum.inr j) ↔ (i, j) ∈ M

abbrev Unm (M : Finset (Fin a × Fin b)) := {j : Fin b // j ∉ M.image Prod.snd}

noncomputable def toEmb (M : Finset (Fin a × Fin b))
    (c : {c : Fin a ⊕ Fin b → Fin q // Resp M c}) : (Fin a ⊕ Unm M) ↪ Fin q where
  toFun := Sum.elim (fun i => c.1 (Sum.inl i)) (fun u => c.1 (Sum.inr u.1))
  inj' := by
    rintro (i|u) (i'|u') h
    · simp at h; exact congrArg _ (c.2.1 h)
    · simp at h; exact absurd (Finset.mem_image.2 ⟨(i, u'.1), (c.2.2.2 _ _).1 h, rfl⟩) u'.2
    · simp at h; exact absurd (Finset.mem_image.2 ⟨(i', u.1), (c.2.2.2 _ _).1 h.symm, rfl⟩) u.2
    · simp at h; exact congrArg _ (Subtype.ext (c.2.2.1 h))

noncomputable def ofEmb (M : Finset (Fin a × Fin b)) (e : (Fin a ⊕ Unm M) ↪ Fin q) :
    Fin a ⊕ Fin b → Fin q :=
  Sum.elim (fun i => e (Sum.inl i)) (fun j =>
    if h : j ∈ M.image Prod.snd then e (Sum.inl (Classical.choose (Finset.mem_image.1 h)).1)
    else e (Sum.inr ⟨j, h⟩))

lemma ofEmb_mem {A : Fin a → Fin b → Bool} {M} (hM : IsMat A M)
    (e : (Fin a ⊕ Unm M) ↪ Fin q) {i j} (h : (i, j) ∈ M) :
    ofEmb M e (Sum.inr j) = e (Sum.inl i) := by
  have hj : j ∈ M.image Prod.snd := Finset.mem_image.2 ⟨_, h, rfl⟩
  simp only [ofEmb, Sum.elim_inr, dif_pos hj]
  have hs := Classical.choose_spec (Finset.mem_image.1 hj)
  congr 2
  set e0 := Classical.choose (Finset.mem_image.1 hj)
  by_contra hne
  have : e0 ≠ (i, j) := by
    intro h'; rw [h'] at hne; exact hne rfl
  exact (hM.2 _ hs.1 _ h this).2 hs.2

lemma ofEmb_nmem (M : Finset (Fin a × Fin b))
    (e : (Fin a ⊕ Unm M) ↪ Fin q) {j} (h : j ∉ M.image Prod.snd) :
    ofEmb M e (Sum.inr j) = e (Sum.inr ⟨j, h⟩) := by
  simp only [ofEmb, Sum.elim_inr, dif_neg h]

lemma ofEmb_resp {A : Fin a → Fin b → Bool} {M} (hM : IsMat A M)
    (e : (Fin a ⊕ Unm M) ↪ Fin q) : Resp M (ofEmb M e) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i i' h
    simpa [ofEmb] using e.injective h
  · intro j j' h
    simp only at h
    by_cases hj : j ∈ M.image Prod.snd <;> by_cases hj' : j' ∈ M.image Prod.snd
    · obtain ⟨⟨i, j1⟩, hi, rfl⟩ := Finset.mem_image.1 hj
      obtain ⟨⟨i', j1'⟩, hi', rfl⟩ := Finset.mem_image.1 hj'
      rw [ofEmb_mem hM e hi, ofEmb_mem hM e hi'] at h
      have hii : i = i' := by simpa using e.injective h
      subst hii
      by_contra hne
      have : (i, j1) ≠ (i, j1') := by intro h'; exact hne (by simpa using h')
      exact (hM.2 _ hi _ hi' this).1 rfl
    · obtain ⟨⟨i, j1⟩, hi, rfl⟩ := Finset.mem_image.1 hj
      rw [ofEmb_mem hM e hi, ofEmb_nmem M e hj'] at h
      exact absurd (e.injective h) (by simp)
    · obtain ⟨⟨i', j1'⟩, hi', rfl⟩ := Finset.mem_image.1 hj'
      rw [ofEmb_mem hM e hi', ofEmb_nmem M e hj] at h
      exact absurd (e.injective h) (by simp)
    · rw [ofEmb_nmem M e hj, ofEmb_nmem M e hj'] at h
      have := e.injective h
      simpa using this
  · intro i j
    by_cases hj : j ∈ M.image Prod.snd
    · obtain ⟨⟨i0, j1⟩, hi, rfl⟩ := Finset.mem_image.1 hj
      rw [ofEmb_mem hM e hi]
      simp only [ofEmb, Sum.elim_inl]
      constructor
      · intro h
        have : i = i0 := by simpa using e.injective h
        subst this; exact hi
      · intro h
        have : i = i0 := by
          by_contra hne
          have hne' : (i, j1) ≠ (i0, j1) := by intro h'; exact hne (by simpa using h')
          exact (hM.2 _ h _ hi hne').2 rfl
        subst this; rfl
    · rw [ofEmb_nmem M e hj]
      simp only [ofEmb, Sum.elim_inl]
      constructor
      · intro h; exact absurd (e.injective h) (by simp)
      · intro h; exact absurd (Finset.mem_image.2 ⟨_, h, rfl⟩) hj

noncomputable def respEquiv {A : Fin a → Fin b → Bool} {M} (hM : IsMat A M) :
    {c : Fin a ⊕ Fin b → Fin q // Resp M c} ≃ ((Fin a ⊕ Unm M) ↪ Fin q) where
  toFun := toEmb M
  invFun e := ⟨ofEmb M e, ofEmb_resp hM e⟩
  left_inv c := by
    apply Subtype.ext
    funext x
    rcases x with i | j
    · rfl
    · by_cases hj : j ∈ M.image Prod.snd
      · obtain ⟨⟨i, j1⟩, hi, rfl⟩ := Finset.mem_image.1 hj
        simp only
        rw [ofEmb_mem hM _ hi]
        exact (c.2.2.2 i j1).2 hi
      · simp only
        rw [ofEmb_nmem M _ hj]
        rfl
  right_inv e := by
    apply DFunLike.ext; intro x
    rcases x with i | u
    · rfl
    · show ofEmb M e (Sum.inr u.1) = e (Sum.inr u)
      rw [ofEmb_nmem M e u.2]

lemma card_resp {A : Fin a → Fin b → Bool} {M} (hM : IsMat A M) :
    Nat.card {c : Fin a ⊕ Fin b → Fin q // Resp M c} = q.descFactorial (a + b - M.card) := by
  rw [Nat.card_congr (respEquiv hM), Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
  simp only [Fintype.card_sum, Fintype.card_fin]
  have h1 : Fintype.card (Unm M) = b - M.card := by
    rw [Fintype.card_subtype_compl, Fintype.card_coe, card_img_snd hM, Fintype.card_fin]
  rw [h1]
  have := card_le_right hM
  congr 1
  omega

def matchOf (c : Fin a ⊕ Fin b → Fin q) : Finset (Fin a × Fin b) :=
  univ.filter fun e => c (Sum.inl e.1) = c (Sum.inr e.2)

lemma proper_isMat {A : Fin a → Fin b → Bool} {c : Fin a ⊕ Fin b → Fin q}
    (h : Proper A c) : IsMat A (matchOf c) := by
  refine ⟨?_, ?_⟩
  · intro e he
    simp only [matchOf, mem_filter, mem_univ, true_and] at he
    exact h.2.2 _ _ he
  · intro e he f hf hne
    simp only [matchOf, mem_filter, mem_univ, true_and] at he hf
    constructor
    · intro h1
      apply hne
      have : e.2 = f.2 := h.2.1 (by simp only; rw [← he, ← hf, h1])
      exact Prod.ext h1 this
    · intro h2
      apply hne
      have : e.1 = f.1 := h.1 (by simp only; rw [he, hf, h2])
      exact Prod.ext this h2

lemma fiber_iff {A : Fin a → Fin b → Bool} {M} (hM : IsMat A M) (c : Fin a ⊕ Fin b → Fin q) :
    (Proper A c ∧ matchOf c = M) ↔ Resp M c := by
  constructor
  · rintro ⟨hp, rfl⟩
    refine ⟨hp.1, hp.2.1, ?_⟩
    intro i j
    simp [matchOf]
  · intro hr
    have hm : matchOf c = M := by
      ext ⟨i, j⟩
      simp only [matchOf, mem_filter, mem_univ, true_and]
      exact hr.2.2 i j
    refine ⟨⟨hr.1, hr.2.1, ?_⟩, hm⟩
    intro i j h
    exact hM.1 _ ((hr.2.2 i j).1 h)

theorem part1 (A : Fin a → Fin b → Bool) :
    coloringCount A q =
      ∑ k ∈ Finset.range (min a b + 1), matchingCount A k * q.descFactorial (a + b - k) := by
  classical
  set T := (univ : Finset (Fin a × Fin b)).powerset.filter (IsMat A) with hTdef
  have hT : ∀ c ∈ (univ.filter (Proper (q := q) A)), matchOf c ∈ T := by
    intro c hc
    simp only [mem_filter, mem_univ, true_and] at hc
    simp only [hTdef, mem_filter, mem_powerset, subset_univ, true_and]
    exact proper_isMat hc
  have h0 : coloringCount A q = (univ.filter (Proper (q := q) A)).card := by
    unfold coloringCount; convert rfl
  rw [h0, card_eq_sum_card_fiberwise (f := matchOf) (t := T) hT]
  have hfib : ∀ M ∈ T, ((univ.filter (Proper (q := q) A)).filter (fun c => matchOf c = M)).card
      = q.descFactorial (a + b - M.card) := by
    intro M hM
    simp only [hTdef, mem_filter] at hM
    rw [filter_filter, ← Fintype.card_subtype, ← Nat.card_eq_fintype_card,
      Nat.card_congr (Equiv.subtypeEquivRight (fiber_iff hM.2)), card_resp hM.2]
  rw [sum_congr rfl hfib]
  have hmap : ∀ M ∈ T, M.card ∈ range (min a b + 1) := by
    intro M hM
    simp only [hTdef, mem_filter] at hM
    have := card_le_left hM.2
    have := card_le_right hM.2
    simp only [mem_range]; omega
  rw [← sum_fiberwise_of_maps_to hmap]
  apply sum_congr rfl
  intro k _
  rw [sum_congr rfl (fun M hM => by rw [(mem_filter.1 hM).2]), sum_const, smul_eq_mul]
  congr 1
  unfold matchingCount
  rw [hTdef, filter_filter]
  apply Finset.card_bij (fun M _ => M)
  · intro M hM
    rw [Finset.mem_filter] at hM ⊢
    unfold IsMat at *
    tauto
  · intro _ _ _ _ h; exact h
  · intro M hM
    refine ⟨M, ?_, rfl⟩
    rw [Finset.mem_filter] at hM ⊢
    unfold IsMat at *
    tauto

end

theorem perm_eq {n : ℕ} (A : Fin n → Fin n → Bool) : matchingCount A n = permanent A := by
  have h1 : matchingCount A n = ((univ : Finset (Finset (Fin n × Fin n))).filter
      fun M : Finset (Fin n × Fin n) => M.card = n ∧ (∀ e ∈ M, A e.1 e.2 = true) ∧
        ∀ e ∈ M, ∀ f ∈ M, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2).card := by
    unfold matchingCount; rw [Finset.powerset_univ]; convert rfl
  have h2 : permanent A = ((univ : Finset (Equiv.Perm (Fin n))).filter
      fun σ => ∀ i, A i (σ i) = true).card := by
    unfold permanent; convert rfl
  rw [h1, h2]
  symm
  apply Finset.card_bij (fun σ _ => univ.image (fun i => (i, σ i)))
  · intro σ hσ
    rw [Finset.mem_filter] at hσ ⊢
    refine ⟨mem_univ _, ?_, ?_, ?_⟩
    · rw [card_image_of_injective _ (fun x y h => by simpa using congrArg Prod.fst h)]
      simp
    · intro e he
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      exact hσ.2 i
    · intro e he f hf hne
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
      obtain ⟨i', -, rfl⟩ := Finset.mem_image.1 hf
      have hii : i ≠ i' := by rintro rfl; exact hne rfl
      exact ⟨hii, fun h => hii (σ.injective h)⟩
  · intro σ _ τ _ h
    ext i
    have : (i, σ i) ∈ univ.image (fun i => (i, τ i)) := by
      rw [← h]; exact Finset.mem_image.2 ⟨i, mem_univ _, rfl⟩
    obtain ⟨i', -, hi'⟩ := Finset.mem_image.1 this
    simp only [Prod.mk.injEq] at hi'
    obtain ⟨rfl, h2⟩ := hi'
    rw [h2]
  · intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨-, hcard, hA, hmat⟩ := hM
    have himg : M.image Prod.fst = univ := by
      apply Finset.eq_univ_of_card
      rw [Finset.card_image_of_injOn, hcard, Fintype.card_fin]
      intro e he f hf hef
      by_contra hne
      exact (hmat e he f hf hne).1 hef
    have hex : ∀ i, ∃ e ∈ M, e.1 = i := by
      intro i
      have : i ∈ M.image Prod.fst := by rw [himg]; exact mem_univ _
      exact Finset.mem_image.1 this
    let g : Fin n → Fin n × Fin n := fun i => Classical.choose (hex i)
    have hg : ∀ i, g i ∈ M ∧ (g i).1 = i := fun i => Classical.choose_spec (hex i)
    have huniq : ∀ e ∈ M, g e.1 = e := by
      intro e he
      by_contra hne
      exact (hmat _ (hg e.1).1 _ he hne).1 (hg e.1).2
    have hinj : Function.Injective (fun i => (g i).2) := by
      intro i i' h
      simp only at h
      by_contra hne
      have : g i ≠ g i' := by
        intro h'; apply hne; rw [← (hg i).2, ← (hg i').2, h']
      exact (hmat _ (hg i).1 _ (hg i').1 this).2 h
    let σ : Equiv.Perm (Fin n) := Equiv.ofBijective _ (Finite.injective_iff_bijective.1 hinj)
    have hσ : ∀ i, (i, σ i) = g i := by
      intro i
      exact Prod.ext (hg i).2.symm rfl
    refine ⟨σ, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨mem_univ _, fun i => ?_⟩
      have := hA _ (hg i).1
      rw [← hσ i] at this
      exact this
    · ext e
      constructor
      · intro he
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 he
        rw [hσ i]; exact (hg i).1
      · intro he
        refine Finset.mem_image.2 ⟨e.1, mem_univ _, ?_⟩
        rw [hσ, huniq e he]

end OMA.S_mo_265999

theorem OMA.solution : type_of% @OMA.S_mo_265999.main := by
  refine ⟨fun a b q A => OMA.S_mo_265999.part1 A, fun n A => ?_⟩
  rw [OMA.S_mo_265999.part1, min_self, Finset.sum_range_succ, Finset.sum_eq_zero,
    OMA.S_mo_265999.perm_eq]
  · have : n + n - n = n := by omega
    rw [this, Nat.descFactorial_self]
    ring
  · intro k hk
    rw [Finset.mem_range] at hk
    rw [Nat.descFactorial_eq_zero_iff_lt.2 (by omega), mul_zero]

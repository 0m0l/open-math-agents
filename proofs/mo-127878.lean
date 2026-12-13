import OMAStatements.S_mo_127878

namespace MO127878

variable {α : Type} [Fintype α] [DecidableEq α]

-- Reduced words of length n + 1 whose first letter is x.
def W : ℕ → (α × Bool) → Finset (List (α × Bool))
  | 0, x => {[x]}
  | n + 1, x => (Finset.univ.filter (fun y : α × Bool => x.1 = y.1 → x.2 = y.2)).biUnion
      (fun y => (W n y).image (List.cons x))

theorem mem_W (n : ℕ) : ∀ (x : α × Bool) (L : List (α × Bool)),
    L ∈ W n x ↔ ∃ T, L = x :: T ∧ FreeGroup.IsReduced L ∧ T.length = n := by
  induction n with
  | zero =>
    intro x L
    simp only [W, Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨[], rfl, FreeGroup.IsReduced.singleton, rfl⟩
    · rintro ⟨T, rfl, -, hT⟩
      rw [List.length_eq_zero_iff] at hT
      rw [hT]
  | succ n ih =>
    intro x L
    simp only [W, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image]
    constructor
    · rintro ⟨y, hxy, M, hM, rfl⟩
      obtain ⟨T, rfl, hred, hlen⟩ := (ih y M).1 hM
      exact ⟨y :: T, rfl, FreeGroup.isReduced_cons_cons.2 ⟨hxy, hred⟩, by simp [hlen]⟩
    · rintro ⟨T, rfl, hred, hlen⟩
      cases T with
      | nil => simp at hlen
      | cons y T' =>
        have h := FreeGroup.isReduced_cons_cons.1 hred
        exact ⟨y, h.1, y :: T', (ih y (y :: T')).2 ⟨T', rfl, h.2, by simpa using hlen⟩, rfl⟩

theorem card_filter (x : α × Bool) :
    (Finset.univ.filter (fun y : α × Bool => x.1 = y.1 → x.2 = y.2)).card
      = 2 * Fintype.card α - 1 := by
  have h : Finset.univ.filter (fun y : α × Bool => x.1 = y.1 → x.2 = y.2)
      = Finset.univ.erase (x.1, !x.2) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true, ne_eq]
    constructor
    · intro h hy
      rw [hy] at h
      have h' := h rfl
      simp at h'
    · intro h h1
      by_contra h2
      apply h
      refine Prod.ext h1.symm ?_
      show y.2 = !x.2
      cases hx : x.2 <;> cases hy : y.2 <;> simp_all
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_prod,
    Fintype.card_bool, mul_comm]

theorem card_W (n : ℕ) : ∀ x : α × Bool, (W n x).card = (2 * Fintype.card α - 1) ^ n := by
  induction n with
  | zero =>
    intro x
    simp [W]
  | succ n ih =>
    intro x
    have h1 : ∀ y ∈ Finset.univ.filter (fun y : α × Bool => x.1 = y.1 → x.2 = y.2),
        ((W n y).image (List.cons x)).card = (2 * Fintype.card α - 1) ^ n := by
      intro y _
      rw [Finset.card_image_of_injective _ List.cons_injective, ih y]
    rw [W, Finset.card_biUnion]
    · rw [Finset.sum_congr rfl h1, Finset.sum_const, card_filter, smul_eq_mul, pow_succ, mul_comm]
    · intro y _ y' _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro L hL hL'
      simp only [Finset.mem_image] at hL hL'
      obtain ⟨M, hM, rfl⟩ := hL
      obtain ⟨M', hM', h⟩ := hL'
      obtain ⟨T, rfl, -, -⟩ := (mem_W n y M).1 hM
      obtain ⟨T', rfl, -, -⟩ := (mem_W n y' M').1 hM'
      simp only [List.cons.injEq, true_and] at h
      exact hne h.1.symm

theorem count_reduced (n : ℕ) :
    Set.ncard {L : List (α × Bool) | FreeGroup.IsReduced L ∧ L.length = n + 1}
      = 2 * Fintype.card α * (2 * Fintype.card α - 1) ^ n := by
  have hset : {L : List (α × Bool) | FreeGroup.IsReduced L ∧ L.length = n + 1}
      = ↑(Finset.univ.biUnion (fun x : α × Bool => W n x)) := by
    ext L
    rw [Finset.mem_coe, Finset.mem_biUnion]
    constructor
    · rintro ⟨hred, hlen⟩
      cases L with
      | nil => simp at hlen
      | cons x T =>
        exact ⟨x, Finset.mem_univ _, (mem_W n x _).2 ⟨T, rfl, hred, by simpa using hlen⟩⟩
    · rintro ⟨x, -, hx⟩
      obtain ⟨T, rfl, hred, hlen⟩ := (mem_W n x L).1 hx
      exact ⟨hred, by simp [hlen]⟩
  rw [hset, Set.ncard_coe_finset, Finset.card_biUnion]
  · rw [Finset.sum_congr rfl (fun x _ => card_W n x), Finset.sum_const, Finset.card_univ,
      Fintype.card_prod, Fintype.card_bool, smul_eq_mul, mul_comm (Fintype.card α) 2]
  · intro x _ x' _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro L hL hL'
    obtain ⟨T, rfl, -, -⟩ := (mem_W n x L).1 hL
    obtain ⟨T', h, -, -⟩ := (mem_W n x' _).1 hL'
    simp only [List.cons.injEq] at h
    exact hne h.1

end MO127878

theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have himg : (FreeGroup.toWord '' {g : FreeGroup (Fin k) | g.norm = m + 1})
      = {L : List (Fin k × Bool) | FreeGroup.IsReduced L ∧ L.length = m + 1} := by
    ext L
    constructor
    · rintro ⟨g, hg, rfl⟩
      exact ⟨FreeGroup.isReduced_toWord, hg⟩
    · rintro ⟨hred, hlen⟩
      refine ⟨FreeGroup.mk L, ?_, ?_⟩
      · show (FreeGroup.mk L).norm = m + 1
        rw [FreeGroup.norm, FreeGroup.toWord_mk, hred.reduce_eq, hlen]
      · rw [FreeGroup.toWord_mk, hred.reduce_eq]
  rw [← Set.ncard_image_of_injective _ FreeGroup.toWord_injective, himg,
    MO127878.count_reduced]
  simp

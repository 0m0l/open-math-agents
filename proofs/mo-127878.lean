import OMAStatements.S_mo_127878
import Mathlib
open Classical in
noncomputable def S127878 (k : ℕ) : ℕ → Finset (List (Fin k × Bool))
  | 0 => {[]}
  | n + 1 => (((S127878 k n) ×ˢ (Finset.univ : Finset (Fin k × Bool))).filter
      (fun p => FreeGroup.IsReduced (p.2 :: p.1))).image (fun p => p.2 :: p.1)

theorem memS127878 (k : ℕ) : ∀ n (L : List (Fin k × Bool)),
    L ∈ S127878 k n ↔ FreeGroup.IsReduced L ∧ L.length = n := by
  intro n
  induction n with
  | zero =>
    intro L
    simp only [S127878, Finset.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; exact ⟨FreeGroup.IsReduced.nil, rfl⟩
    · rintro ⟨_, h⟩; exact h
  | succ n ih =>
    intro L
    simp only [S127878, Finset.mem_image, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
      and_true]
    constructor
    · rintro ⟨⟨L', a⟩, ⟨hL', hred⟩, rfl⟩
      exact ⟨hred, by simp [((ih L').1 hL').2]⟩
    · rintro ⟨hred, hlen⟩
      cases L with
      | nil => simp at hlen
      | cons a L' =>
        refine ⟨(L', a), ⟨(ih L').2 ⟨?_, by simpa using hlen⟩, hred⟩, rfl⟩
        exact List.IsChain.tail hred

theorem cardS127878 (k : ℕ) : ∀ n, 1 ≤ n → (S127878 k n).card = 2 * k * (2 * k - 1) ^ (n - 1) := by
  classical
  have hcard : Fintype.card (Fin k × Bool) = 2 * k := by simp [Fintype.card_prod]; ring
  have step : ∀ n, (S127878 k (n + 1)).card =
      ∑ L ∈ S127878 k n, (Finset.univ.filter (fun a : Fin k × Bool => FreeGroup.IsReduced (a :: L))).card := by
    intro n
    simp only [S127878]
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_filter, Finset.sum_product]
      apply Finset.sum_congr rfl
      intro L _
      rw [Finset.card_filter]
    · rintro ⟨L1, a1⟩ ⟨L2, a2⟩ h
      simp only [List.cons.injEq] at h
      rw [h.1, h.2]
  intro n hn
  induction n with
  | zero => omega
  | succ n ih =>
    rw [step]
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp only [S127878, Finset.sum_singleton]
      rw [Finset.filter_true_of_mem (fun a _ => FreeGroup.IsReduced.singleton), Finset.card_univ, hcard]
      simp
    · have : ∀ L ∈ S127878 k n,
          (Finset.univ.filter (fun a : Fin k × Bool => FreeGroup.IsReduced (a :: L))).card = 2 * k - 1 := by
        intro L hL
        obtain ⟨hred, hlen⟩ := (memS127878 k n L).1 hL
        cases L with
        | nil => simp at hlen; omega
        | cons h t =>
          have e : Finset.univ.filter (fun a : Fin k × Bool => FreeGroup.IsReduced (a :: h :: t)) =
              Finset.univ.erase (h.1, !h.2) := by
            ext a
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
            unfold FreeGroup.IsReduced
            rw [List.isChain_cons_cons]
            have : List.IsChain (fun a b : Fin k × Bool => a.1 = b.1 → a.2 = b.2) (h :: t) := hred
            simp only [this, and_true]
            obtain ⟨a1, a2⟩ := a
            obtain ⟨h1, h2⟩ := h
            simp only [ne_eq, Prod.mk.injEq, not_and]
            cases a2 <;> cases h2 <;> simp
          rw [e, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, hcard]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, ih hpos]
      have : n + 1 - 1 = (n - 1) + 1 := by omega
      rw [this, pow_succ]
      ring
theorem OMA.solution : type_of% @OMA.S_mo_127878.main := by
  intro k n hn
  classical
  have himg : {g : FreeGroup (Fin k) | g.norm = n} =
      (fun L => FreeGroup.mk L) '' (↑(S127878 k n) : Set (List (Fin k × Bool))) := by
    ext g
    simp only [Set.mem_setOf_eq, Set.mem_image, Finset.mem_coe]
    constructor
    · intro hg
      refine ⟨g.toWord, (memS127878 k n _).2 ⟨FreeGroup.isReduced_toWord, hg⟩, FreeGroup.mk_toWord⟩
    · rintro ⟨L, hL, rfl⟩
      obtain ⟨hred, hlen⟩ := (memS127878 k n L).1 hL
      unfold FreeGroup.norm
      rw [FreeGroup.toWord_mk, hred.reduce_eq, hlen]
  rw [himg, Set.ncard_image_of_injOn, Set.ncard_coe_finset, cardS127878 k n hn]
  intro L1 h1 L2 h2 h
  have r1 := ((memS127878 k n L1).1 h1).1
  have r2 := ((memS127878 k n L2).1 h2).1
  have := congrArg FreeGroup.toWord h
  simp only [FreeGroup.toWord_mk] at this
  rwa [r1.reduce_eq, r2.reduce_eq] at this

import OMAStatements.S_mo_176061
import Mathlib
-- Credit: @pankajarm


namespace OMA.S_mo_176061.Aux
open OMA.S_mo_176061 Finset Relation

lemma mem_inv {n : ℕ} (p : Equiv.Perm (Fin n)) (a b : Fin n) :
    (a, b) ∈ inversions p ↔ a < b ∧ p.symm b < p.symm a := by
  simp [inversions]

lemma swap_lt_iff {n : ℕ} (i j α β : Fin n) (hij : j.val = i.val + 1)
    (h1 : ¬ (α = i ∧ β = j)) (h2 : ¬ (α = j ∧ β = i)) :
    Equiv.swap i j β < Equiv.swap i j α ↔ β < α := by
  rw [Equiv.swap_apply_def, Equiv.swap_apply_def]
  simp only [Fin.lt_def, Fin.ext_iff] at *
  split_ifs <;> (try simp only [Fin.ext_iff] at *) <;> omega

lemma inv_step {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) (hij : j.val = i.val + 1)
    (hp : p i < p j) :
    inversions ((Equiv.swap i j).trans p) = insert (p i, p j) (inversions p) := by
  ext ⟨a, b⟩
  obtain ⟨α, rfl⟩ := p.surjective a
  obtain ⟨β, rfl⟩ := p.surjective b
  rw [Finset.mem_insert, mem_inv, mem_inv]
  simp only [Equiv.symm_trans_apply, Equiv.symm_apply_apply, Equiv.symm_swap, Prod.mk.injEq,
    EmbeddingLike.apply_eq_iff_eq]
  have hne : i ≠ j := by intro h; rw [Fin.ext_iff] at h; omega
  by_cases h1 : α = i ∧ β = j
  · obtain ⟨rfl, rfl⟩ := h1
    simp only [Equiv.swap_apply_left, Equiv.swap_apply_right, true_and, true_or, iff_true]
    refine ⟨hp, ?_⟩
    rw [Fin.lt_def]; omega
  · by_cases h2 : α = j ∧ β = i
    · obtain ⟨rfl, rfl⟩ := h2
      constructor
      · intro h; exact absurd hp (lt_asymm h.1)
      · rintro (h | h)
        · exact absurd h.1 hne.symm
        · exact absurd hp (lt_asymm h.1)
    · rw [swap_lt_iff i j α β hij h1 h2]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · exact absurd h h1
        · exact h

lemma step_ssubset {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : descends p q) :
    inversions p ⊂ inversions q := by
  obtain ⟨i, j, hij, hp, rfl⟩ := h
  rw [inv_step p i j hij hp]
  apply Finset.ssubset_insert
  rw [mem_inv]
  rintro ⟨-, h⟩
  simp only [Equiv.symm_apply_apply, Fin.lt_def] at h
  omega

lemma strictMono_of_adj {n : ℕ} (g : Fin n → Fin n)
    (hg : ∀ k l : Fin n, l.val = k.val + 1 → g k < g l) : StrictMono g := by
  have key : ∀ d : ℕ, ∀ a b : Fin n, b.val = a.val + d + 1 → g a < g b := by
    intro d
    induction d with
    | zero => intro a b h; exact hg a b (by omega)
    | succ d ih =>
      intro a b h
      have hc : a.val + d + 1 < n := by have := b.2; omega
      exact lt_trans (ih a ⟨a.val + d + 1, hc⟩ rfl) (hg _ _ (by simp; omega))
  intro a b hab
  rw [Fin.lt_def] at hab
  exact key (b.val - a.val - 1) a b (by omega)

/-- If `q⁻¹ ∘ p` is strictly monotone, then `inversions q ⊆ inversions p`. -/
lemma inv_sub_of_mono {n : ℕ} (p q : Equiv.Perm (Fin n))
    (hg : StrictMono (fun k => q.symm (p k))) : inversions q ⊆ inversions p := by
  rintro ⟨a, b⟩ h
  obtain ⟨α, rfl⟩ := p.surjective a
  obtain ⟨β, rfl⟩ := p.surjective b
  rw [mem_inv] at h ⊢
  refine ⟨h.1, ?_⟩
  simp only [Equiv.symm_apply_apply]
  exact hg.lt_iff_lt.mp h.2

lemma order_pres {n : ℕ} (p q : Equiv.Perm (Fin n)) (hsub : inversions p ⊆ inversions q)
    (k l : Fin n) (hkl : k < l) (hasc : p l < p k) : q.symm (p k) < q.symm (p l) := by
  have : (p l, p k) ∈ inversions p := by
    rw [mem_inv]; simpa using ⟨hasc, hkl⟩
  exact ((mem_inv _ _ _).mp (hsub this)).2

lemma key_adj {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : inversions p ⊂ inversions q) :
    ∃ i j : Fin n, j.val = i.val + 1 ∧ p i < p j ∧ (p i, p j) ∈ inversions q := by
  by_contra hcon
  push_neg at hcon
  apply h.2
  apply inv_sub_of_mono
  apply strictMono_of_adj
  intro k l hkl
  have hkl' : k < l := by rw [Fin.lt_def]; omega
  have hne : p k ≠ p l := fun e => by
    have := p.injective e; rw [this] at hkl'; exact lt_irrefl _ hkl'
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have := hcon k l hkl hlt
    rw [mem_inv] at this
    push_neg at this
    rcases (this hlt).lt_or_eq with h1 | h1
    · exact h1
    · exact absurd (q.symm.injective h1) hne
  · exact order_pres p q h.1 k l hkl' hgt

lemma eq_of_inv_eq {n : ℕ} (p q : Equiv.Perm (Fin n)) (h : inversions p = inversions q) :
    p = q := by
  have hm : StrictMono (fun k => q.symm (p k)) := by
    intro k l hkl
    have hne : p k ≠ p l := fun e => by
      have := p.injective e; rw [this] at hkl; exact lt_irrefl _ hkl
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h1 : (p k, p l) ∉ inversions q := by
        rw [← h, mem_inv]; rintro ⟨-, h2⟩; simp at h2; exact lt_asymm h2 hkl
      rw [mem_inv] at h1; push_neg at h1
      rcases (h1 hlt).lt_or_eq with h3 | h3
      · exact h3
      · exact absurd (q.symm.injective h3) hne
    · exact order_pres p q h.le k l hkl hgt
  have := hm.eq_id
  ext k
  have hk := congrFun this k
  simp only [id] at hk
  rw [Equiv.symm_apply_eq] at hk
  rw [hk]

lemma reach {n : ℕ} : ∀ m : ℕ, ∀ p q : Equiv.Perm (Fin n),
    (inversions q \ inversions p).card = m → inversions p ⊂ inversions q →
    TransGen descends p q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro p q hm h
    obtain ⟨i, j, hij, hp, hq⟩ := key_adj p q h
    set p' := (Equiv.swap i j).trans p with hp'
    have hd : descends p p' := ⟨i, j, hij, hp, rfl⟩
    have hI := inv_step p i j hij hp
    have hsub : inversions p' ⊆ inversions q := by
      rw [hI]; exact Finset.insert_subset hq h.1
    by_cases he : inversions p' = inversions q
    · rw [eq_of_inv_eq p' q he] at hd
      exact TransGen.single hd
    · have hss : inversions p' ⊂ inversions q := ⟨hsub, fun h' => he (le_antisymm hsub h')⟩
      refine TransGen.head hd (ih _ ?_ p' q rfl hss)
      rw [← hm]
      apply Finset.card_lt_card
      rw [hI]
      refine ⟨Finset.sdiff_subset_sdiff (le_refl _) (Finset.subset_insert _ _), ?_⟩
      intro hc
      have hmem : (p i, p j) ∈ inversions q \ inversions p := by
        rw [Finset.mem_sdiff]; refine ⟨hq, ?_⟩
        rw [mem_inv]; rintro ⟨-, h2⟩
        simp only [Equiv.symm_apply_apply, Fin.lt_def] at h2; omega
      have := hc hmem
      rw [Finset.mem_sdiff] at this
      exact this.2 (Finset.mem_insert_self _ _)

lemma char {n : ℕ} (p q : Equiv.Perm (Fin n)) :
    TransGen descends p q ↔ inversions p ⊂ inversions q := by
  constructor
  · intro h
    induction h with
    | single h => exact step_ssubset _ _ h
    | tail _ h ih => exact ih.trans (step_ssubset _ _ h)
  · intro h; exact reach _ p q rfl h

end OMA.S_mo_176061.Aux

open OMA.S_mo_176061 OMA.S_mo_176061.Aux in
theorem OMA.solution : type_of% @OMA.S_mo_176061.main := by
  intro n
  refine ⟨char, ?_⟩
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, comparableCount]
  congr 1
  ext pq
  simp [char]

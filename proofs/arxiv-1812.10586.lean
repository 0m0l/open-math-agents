import OMAStatements.S_arxiv_1812_10586
import Mathlib

theorem mg1812_lower {m : ℕ} (P : Fin m → Prop) [DecidablePred P]
    (hP : ∀ a b : Fin m, a ≤ b → P b → P a) (i : Fin m) :
    P i ↔ i.val < (Finset.univ.filter P).card := by
  constructor
  · intro h
    have hs : Finset.Iic i ⊆ Finset.univ.filter P := by
      intro a ha
      simp only [Finset.mem_Iic] at ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hP a i ha h
    have := Finset.card_le_card hs
    rw [Fin.card_Iic] at this; omega
  · intro h
    by_contra hn
    have hs : Finset.univ.filter P ⊆ Finset.Iio i := by
      intro a ha
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha
      simp only [Finset.mem_Iio]
      by_contra hle
      exact hn (hP i a (not_lt.mp hle) ha)
    have := Finset.card_le_card hs
    rw [Fin.card_Iio] at this; omega

theorem mg1812_le {m : ℕ} (a b : Fin (m+1))
    (h : ∀ i : Fin m, i.val < a.val → i.val < b.val) : a.val ≤ b.val := by
  by_contra hc
  have hb : b.val < m := by have := a.isLt; omega
  have := h ⟨b.val, hb⟩ (by simp only; omega)
  exact lt_irrefl _ this

theorem mg1812_le2 {n : ℕ} (a b : Fin n)
    (h : ∀ j : Fin (n+1), a.val < j.val → b.val < j.val) : b.val ≤ a.val := by
  have := h ⟨a.val + 1, by have := a.isLt; omega⟩ (by simp only; omega)
  simp only at this; omega

open OMA.S_arxiv_1812_10586 in
theorem mg1812_p1 : ∀ m n, ∀ f : Singular m n, ∃! g : Regular n m, IsDual f g := by
  intro m n f
  classical
  let G : Fin (n+1) → Fin (m+1) := fun j =>
    ⟨(Finset.univ.filter (fun i : Fin m => (f i).val < j.val)).card, by
      have := Finset.card_filter_le Finset.univ (fun i : Fin m => (f i).val < j.val)
      simp only [Finset.card_univ, Fintype.card_fin] at this; omega⟩
  have hG : ∀ i : Fin m, ∀ j, (f i).val < j.val ↔ i.val < (G j).val := fun i j =>
    mg1812_lower (fun i : Fin m => (f i).val < j.val)
      (fun a b hab hb => lt_of_le_of_lt (Fin.le_iff_val_le_val.mp (f.monotone hab)) hb) i
  have hmono : Monotone G := by
    intro j j' hjj'
    rw [Fin.le_iff_val_le_val] at hjj' ⊢
    apply mg1812_le
    intro i hi
    rw [← hG] at hi ⊢; omega
  have h0 : G 0 = 0 := by
    apply Fin.ext
    have := mg1812_le (G 0) 0 (fun i hi => by rw [← hG] at hi; simp at hi)
    simp only [Fin.val_zero] at this ⊢; omega
  have hl : G (Fin.last n) = Fin.last m := by
    apply Fin.ext
    have h1 := mg1812_le (Fin.last m) (G (Fin.last n)) (fun i hi => by
      rw [← hG]; simp only [Fin.val_last]; exact (f i).isLt)
    have h2 := (G (Fin.last n)).isLt
    simp only [Fin.val_last] at h1 h2 ⊢; omega
  refine ⟨⟨⟨G, hmono⟩, h0, hl⟩, fun i j => hG i j, ?_⟩
  intro g' hg'
  apply Subtype.ext
  apply OrderHom.ext
  funext j
  apply Fin.ext
  apply le_antisymm
  · apply mg1812_le
    intro i hi
    have := (hg' i j).mpr hi
    exact (hG i j).mp this
  · apply mg1812_le
    intro i hi
    exact (hg' i j).mp ((hG i j).mpr hi)

open OMA.S_arxiv_1812_10586 in
theorem mg1812_p2 : ∀ m n, ∀ g : Regular n m, ∃! f : Singular m n, IsDual f g := by
  intro m n g
  classical
  let c : Fin m → ℕ := fun i =>
    (Finset.univ.filter (fun j : Fin (n+1) => (g.val j).val ≤ i.val)).card
  have hc : ∀ i : Fin m, ∀ j : Fin (n+1), (g.val j).val ≤ i.val ↔ j.val < c i := fun i j =>
    mg1812_lower (fun j : Fin (n+1) => (g.val j).val ≤ i.val)
      (fun a b hab hb => le_trans (Fin.le_iff_val_le_val.mp (g.val.monotone hab)) hb) j
  have hc1 : ∀ i : Fin m, 1 ≤ c i := by
    intro i
    have h := (hc i 0).mp (by rw [g.property.1]; simp)
    simp only [Fin.val_zero] at h; omega
  have hcn : ∀ i : Fin m, c i ≤ n := by
    intro i
    by_contra h
    have := (hc i (Fin.last n)).mpr (by simp only [Fin.val_last]; omega)
    rw [g.property.2] at this
    simp only [Fin.val_last] at this
    have := i.isLt; omega
  let F : Fin m → Fin n := fun i => ⟨c i - 1, by have := hc1 i; have := hcn i; omega⟩
  have hF : ∀ i : Fin m, ∀ j : Fin (n+1), (F i).val < j.val ↔ i.val < (g.val j).val := by
    intro i j
    have h1 := hc i j
    have h2 := hc1 i
    show c i - 1 < j.val ↔ _
    constructor
    · intro h; by_contra h'; have := h1.mp (not_lt.mp h'); omega
    · intro h; by_contra h'; have := h1.mpr (by omega); omega
  have hmono : Monotone F := by
    intro i i' hii'
    rw [Fin.le_iff_val_le_val] at hii' ⊢
    show c i - 1 ≤ c i' - 1
    have : c i ≤ c i' := Finset.card_le_card (fun j hj => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; omega)
    omega
  refine ⟨⟨F, hmono⟩, fun i j => hF i j, ?_⟩
  intro f' hf'
  apply OrderHom.ext
  funext i
  apply Fin.ext
  apply le_antisymm
  · apply mg1812_le2
    intro j hj
    exact (hf' i j).mpr ((hF i j).mp hj)
  · apply mg1812_le2
    intro j hj
    exact (hF i j).mpr ((hf' i j).mp hj)

open OMA.S_arxiv_1812_10586 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1812_10586.main := by
  refine ⟨mg1812_p1, mg1812_p2, fun m i j => Iff.rfl, ?_⟩
  intro m n k f g f' g' h h' i j
  show (f' (f i)).val < j.val ↔ i.val < (g.val (g'.val j)).val
  rw [h' (f i) j]
  exact h i (g'.val j)

import OMAStatements.S_arxiv_1907_03194
import Mathlib
-- Credit: @pankajarm

namespace OMA.X135w5K
open OMA.S_arxiv_1907_03194

def cntAll (f : Fin 7 → ZMod 15) (δ : ZMod 15) : ℕ :=
  ((Finset.univ : Finset (Fin 7 × Fin 7)).filter fun p => f p.1 - f p.2 = δ).card

/-- The disjoint union of a triangle on 0, 1, 2 and a square on 3, 4, 5, 6. -/
def adjC (u w : Fin 7) : Bool :=
  decide ((u.val, w.val) ∈ [(0, 1), (1, 0), (1, 2), (2, 1), (2, 0), (0, 2), (3, 4), (4, 3),
    (4, 5), (5, 4), (5, 6), (6, 5), (6, 3), (3, 6)])

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma chunk1 : ∀ z : ZMod 15, z = 0 → ∀ A : ZMod 15, A = 1 → (z ≠ A) →
    ∀ b : ZMod 15, (z ≠ b ∧ A ≠ b ∧ (z - A) ≠ (A - b) ∧ (z - A) ≠ (b - A) ∧ (z - A) ≠ (b - z) ∧ (z - A) ≠ (z - b) ∧ (A - b) ≠ (b - z) ∧ (A - b) ≠ (z - b)) → ∀ c : ZMod 15, (z ≠ c ∧ A ≠ c ∧ b ≠ c) →
    ∀ d : ZMod 15, (z ≠ d ∧ A ≠ d ∧ b ≠ d ∧ c ≠ d ∧ (z - A) ≠ (c - d) ∧ (z - A) ≠ (d - c) ∧ (A - b) ≠ (c - d) ∧ (A - b) ≠ (d - c) ∧ (b - z) ≠ (c - d) ∧ (b - z) ≠ (d - c)) → ∀ e : ZMod 15, (z ≠ e ∧ A ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ (z - A) ≠ (d - e) ∧ (z - A) ≠ (e - d) ∧ (A - b) ≠ (d - e) ∧ (A - b) ≠ (e - d) ∧ (b - z) ≠ (d - e) ∧ (b - z) ≠ (e - d) ∧ (c - d) ≠ (d - e) ∧ (c - d) ≠ (e - d)) →
    ∀ h : ZMod 15, (z ≠ h ∧ A ≠ h ∧ b ≠ h ∧ c ≠ h ∧ d ≠ h ∧ e ≠ h ∧ (z - A) ≠ (e - h) ∧ (z - A) ≠ (h - e) ∧ (z - A) ≠ (h - c) ∧ (z - A) ≠ (c - h) ∧ (A - b) ≠ (e - h) ∧ (A - b) ≠ (h - e) ∧ (A - b) ≠ (h - c) ∧ (A - b) ≠ (c - h) ∧ (b - z) ≠ (e - h) ∧ (b - z) ≠ (h - e) ∧ (b - z) ≠ (h - c) ∧ (b - z) ≠ (c - h) ∧ (c - d) ≠ (e - h) ∧ (c - d) ≠ (h - e) ∧ (c - d) ≠ (h - c) ∧ (c - d) ≠ (c - h) ∧ (d - e) ≠ (e - h) ∧ (d - e) ≠ (h - e) ∧ (d - e) ≠ (h - c) ∧ (d - e) ≠ (c - h) ∧ (e - h) ≠ (h - c) ∧ (e - h) ≠ (c - h)) →
    ¬ (∀ δ : ZMod 15, δ ≠ 0 → cntAll ![z, A, b, c, d, e, h] δ = 3) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma chunk3 : ∀ z : ZMod 15, z = 0 → ∀ A : ZMod 15, A = 3 → (z ≠ A) →
    ∀ b : ZMod 15, (z ≠ b ∧ A ≠ b ∧ (z - A) ≠ (A - b) ∧ (z - A) ≠ (b - A) ∧ (z - A) ≠ (b - z) ∧ (z - A) ≠ (z - b) ∧ (A - b) ≠ (b - z) ∧ (A - b) ≠ (z - b)) → ∀ c : ZMod 15, (z ≠ c ∧ A ≠ c ∧ b ≠ c) →
    ∀ d : ZMod 15, (z ≠ d ∧ A ≠ d ∧ b ≠ d ∧ c ≠ d ∧ (z - A) ≠ (c - d) ∧ (z - A) ≠ (d - c) ∧ (A - b) ≠ (c - d) ∧ (A - b) ≠ (d - c) ∧ (b - z) ≠ (c - d) ∧ (b - z) ≠ (d - c)) → ∀ e : ZMod 15, (z ≠ e ∧ A ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ (z - A) ≠ (d - e) ∧ (z - A) ≠ (e - d) ∧ (A - b) ≠ (d - e) ∧ (A - b) ≠ (e - d) ∧ (b - z) ≠ (d - e) ∧ (b - z) ≠ (e - d) ∧ (c - d) ≠ (d - e) ∧ (c - d) ≠ (e - d)) →
    ∀ h : ZMod 15, (z ≠ h ∧ A ≠ h ∧ b ≠ h ∧ c ≠ h ∧ d ≠ h ∧ e ≠ h ∧ (z - A) ≠ (e - h) ∧ (z - A) ≠ (h - e) ∧ (z - A) ≠ (h - c) ∧ (z - A) ≠ (c - h) ∧ (A - b) ≠ (e - h) ∧ (A - b) ≠ (h - e) ∧ (A - b) ≠ (h - c) ∧ (A - b) ≠ (c - h) ∧ (b - z) ≠ (e - h) ∧ (b - z) ≠ (h - e) ∧ (b - z) ≠ (h - c) ∧ (b - z) ≠ (c - h) ∧ (c - d) ≠ (e - h) ∧ (c - d) ≠ (h - e) ∧ (c - d) ≠ (h - c) ∧ (c - d) ≠ (c - h) ∧ (d - e) ≠ (e - h) ∧ (d - e) ≠ (h - e) ∧ (d - e) ≠ (h - c) ∧ (d - e) ≠ (c - h) ∧ (e - h) ≠ (h - c) ∧ (e - h) ≠ (c - h)) →
    ¬ (∀ δ : ZMod 15, δ ≠ 0 → cntAll ![z, A, b, c, d, e, h] δ = 3) := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
lemma chunk5 : ∀ z : ZMod 15, z = 0 → ∀ A : ZMod 15, A = 5 → (z ≠ A) →
    ∀ b : ZMod 15, (z ≠ b ∧ A ≠ b ∧ (z - A) ≠ (A - b) ∧ (z - A) ≠ (b - A) ∧ (z - A) ≠ (b - z) ∧ (z - A) ≠ (z - b) ∧ (A - b) ≠ (b - z) ∧ (A - b) ≠ (z - b)) → ∀ c : ZMod 15, (z ≠ c ∧ A ≠ c ∧ b ≠ c) →
    ∀ d : ZMod 15, (z ≠ d ∧ A ≠ d ∧ b ≠ d ∧ c ≠ d ∧ (z - A) ≠ (c - d) ∧ (z - A) ≠ (d - c) ∧ (A - b) ≠ (c - d) ∧ (A - b) ≠ (d - c) ∧ (b - z) ≠ (c - d) ∧ (b - z) ≠ (d - c)) → ∀ e : ZMod 15, (z ≠ e ∧ A ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ (z - A) ≠ (d - e) ∧ (z - A) ≠ (e - d) ∧ (A - b) ≠ (d - e) ∧ (A - b) ≠ (e - d) ∧ (b - z) ≠ (d - e) ∧ (b - z) ≠ (e - d) ∧ (c - d) ≠ (d - e) ∧ (c - d) ≠ (e - d)) →
    ∀ h : ZMod 15, (z ≠ h ∧ A ≠ h ∧ b ≠ h ∧ c ≠ h ∧ d ≠ h ∧ e ≠ h ∧ (z - A) ≠ (e - h) ∧ (z - A) ≠ (h - e) ∧ (z - A) ≠ (h - c) ∧ (z - A) ≠ (c - h) ∧ (A - b) ≠ (e - h) ∧ (A - b) ≠ (h - e) ∧ (A - b) ≠ (h - c) ∧ (A - b) ≠ (c - h) ∧ (b - z) ≠ (e - h) ∧ (b - z) ≠ (h - e) ∧ (b - z) ≠ (h - c) ∧ (b - z) ≠ (c - h) ∧ (c - d) ≠ (e - h) ∧ (c - d) ≠ (h - e) ∧ (c - d) ≠ (h - c) ∧ (c - d) ≠ (c - h) ∧ (d - e) ≠ (e - h) ∧ (d - e) ≠ (h - e) ∧ (d - e) ≠ (h - c) ∧ (d - e) ≠ (c - h) ∧ (e - h) ≠ (h - c) ∧ (e - h) ≠ (c - h)) →
    ¬ (∀ δ : ZMod 15, δ ≠ 0 → cntAll ![z, A, b, c, d, e, h] δ = 3) := by
  decide +kernel


lemma adjC_irr : ∀ u : Fin 7, adjC u u = false := by decide

lemma adjC_symm : ∀ u w : Fin 7, adjC u w = adjC w u := by decide

lemma adjC_deg : ∀ u : Fin 7, (Finset.univ.filter fun w => adjC u w = true).card = 2 * 1 := by
  decide

lemma units_cover : ∀ x : ZMod 15, x ≠ 0 → ∃ w w' : ZMod 15, w * w' = 1 ∧
    (w * x = 1 ∨ w * x = 3 ∨ w * x = 5) := by
  decide

lemma cnt_image (D : Finset (ZMod 15)) (f : Fin 7 → ZMod 15) (hinj : Function.Injective f)
    (hD : D = Finset.univ.image f) (δ : ZMod 15) : setDifferenceCount D δ = cntAll f δ := by
  have hP : D.product D = (Finset.univ : Finset (Fin 7 × Fin 7)).image (Prod.map f f) := by
    subst hD
    ext ⟨x, y⟩
    simp [Finset.mem_product]
  unfold setDifferenceCount cntAll
  rw [hP, Finset.filter_image, Finset.card_image_of_injective _ (hinj.prodMap hinj)]
  rfl

lemma noLabel (D : Finset (ZMod 15)) (f : Fin 7 → ZMod 15) (hD : D.card = 7)
    (hdiff : ∀ δ : ZMod 15, δ ≠ 0 → setDifferenceCount D δ = 3)
    (hinj : Function.Injective f) (hmem : ∀ u, f u ∈ D)
    (hedge : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjC f δ = 1) : False := by
  have hDim : D = Finset.univ.image f := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hx
      exact hmem u
    · rw [hD, Finset.card_image_of_injective _ hinj]; simp
  have hallf : ∀ δ : ZMod 15, δ ≠ 0 → cntAll f δ = 3 := fun δ hδ => by
    rw [← cnt_image D f hinj hDim δ]; exact hdiff δ hδ
  have hx : f 1 - f 0 ≠ 0 := sub_ne_zero.mpr (hinj.ne (by decide))
  obtain ⟨w, w', hww, hA'⟩ := units_cover _ hx
  let g : Fin 7 → ZMod 15 := fun u => w * (f u - f 0)
  have hinjg : Function.Injective g := by
    intro a b hab
    apply hinj
    have : w' * (w * (f a - f 0)) = w' * (w * (f b - f 0)) := by simp only [g] at hab; rw [hab]
    linear_combination (-(f a - f b)) * hww + this
  have key : ∀ (p : Fin 7 × Fin 7) (δ : ZMod 15), (g p.1 - g p.2 = δ ↔ f p.1 - f p.2 = w' * δ) := by
    intro p δ
    simp only [g]
    constructor
    · intro hh; rw [← hh]; linear_combination (-(f p.1 - f p.2)) * hww
    · intro hh; linear_combination w * hh + δ * hww
  have hne : ∀ δ : ZMod 15, δ ≠ 0 → w' * δ ≠ 0 := by
    intro δ hδ h0; apply hδ; linear_combination w * h0 - δ * hww
  have hallg : ∀ δ : ZMod 15, δ ≠ 0 → cntAll g δ = 3 := by
    intro δ hδ
    rw [← hallf _ (hne δ hδ)]
    unfold cntAll
    congr 1
    exact Finset.filter_congr fun p _ => key p δ
  have hedgeg : ∀ δ : ZMod 15, δ ≠ 0 → edgeDifferenceCount adjC g δ = 1 := by
    intro δ hδ
    rw [← hedge _ (hne δ hδ)]
    unfold edgeDifferenceCount
    congr 1
    exact Finset.filter_congr fun p _ => and_congr_right fun _ => key p δ
  have hd : ∀ p q : Fin 7 × Fin 7, adjC p.1 p.2 = true → adjC q.1 q.2 = true → p ≠ q →
      g p.1 - g p.2 ≠ g q.1 - g q.2 := by
    intro p q hp hq hpq heq
    have hp12 : p.1 ≠ p.2 := by
      intro h12; rw [h12] at hp; revert hp; generalize p.2 = t; revert t; decide
    have hδ : g p.1 - g p.2 ≠ 0 := sub_ne_zero.mpr (hinjg.ne hp12)
    have h1 := hedgeg _ hδ
    have h2 : 1 < ((Finset.univ.product Finset.univ).filter
        fun r : Fin 7 × Fin 7 => adjC r.1 r.2 = true ∧ g r.1 - g r.2 = g p.1 - g p.2).card :=
      Finset.one_lt_card.mpr ⟨p, by simp [hp], q, by simp [hq, heq], hpq⟩
    unfold edgeDifferenceCount at h1
    omega
  have hg0 : g 0 = 0 := by simp [g]
  have hvec : ![g 0, g 1, g 2, g 3, g 4, g 5, g 6] = g := by
    funext i; fin_cases i <;> rfl
  have hg1 : g 1 = w * (f 1 - f 0) := rfl
  rcases hA' with hA | hA | hA <;> rw [← hg1] at hA
  · exact chunk1 (g 0) hg0 (g 1) hA (hinjg.ne (by decide : (0 : Fin 7) ≠ 1)) (g 2) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 2), hinjg.ne (by decide : (1 : Fin 7) ≠ 2), hd (0, 1) (1, 2) (by decide) (by decide) (by decide), hd (0, 1) (2, 1) (by decide) (by decide) (by decide), hd (0, 1) (2, 0) (by decide) (by decide) (by decide), hd (0, 1) (0, 2) (by decide) (by decide) (by decide), hd (1, 2) (2, 0) (by decide) (by decide) (by decide), hd (1, 2) (0, 2) (by decide) (by decide) (by decide)⟩ (g 3) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 3), hinjg.ne (by decide : (1 : Fin 7) ≠ 3), hinjg.ne (by decide : (2 : Fin 7) ≠ 3)⟩ (g 4) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 4), hinjg.ne (by decide : (1 : Fin 7) ≠ 4), hinjg.ne (by decide : (2 : Fin 7) ≠ 4), hinjg.ne (by decide : (3 : Fin 7) ≠ 4), hd (0, 1) (3, 4) (by decide) (by decide) (by decide), hd (0, 1) (4, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 3) (by decide) (by decide) (by decide)⟩ (g 5) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 5), hinjg.ne (by decide : (1 : Fin 7) ≠ 5), hinjg.ne (by decide : (2 : Fin 7) ≠ 5), hinjg.ne (by decide : (3 : Fin 7) ≠ 5), hinjg.ne (by decide : (4 : Fin 7) ≠ 5), hd (0, 1) (4, 5) (by decide) (by decide) (by decide), hd (0, 1) (5, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 5) (by decide) (by decide) (by decide), hd (1, 2) (5, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 5) (by decide) (by decide) (by decide), hd (2, 0) (5, 4) (by decide) (by decide) (by decide), hd (3, 4) (4, 5) (by decide) (by decide) (by decide), hd (3, 4) (5, 4) (by decide) (by decide) (by decide)⟩ (g 6) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 6), hinjg.ne (by decide : (1 : Fin 7) ≠ 6), hinjg.ne (by decide : (2 : Fin 7) ≠ 6), hinjg.ne (by decide : (3 : Fin 7) ≠ 6), hinjg.ne (by decide : (4 : Fin 7) ≠ 6), hinjg.ne (by decide : (5 : Fin 7) ≠ 6), hd (0, 1) (5, 6) (by decide) (by decide) (by decide), hd (0, 1) (6, 5) (by decide) (by decide) (by decide), hd (0, 1) (6, 3) (by decide) (by decide) (by decide), hd (0, 1) (3, 6) (by decide) (by decide) (by decide), hd (1, 2) (5, 6) (by decide) (by decide) (by decide), hd (1, 2) (6, 5) (by decide) (by decide) (by decide), hd (1, 2) (6, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 6) (by decide) (by decide) (by decide), hd (2, 0) (5, 6) (by decide) (by decide) (by decide), hd (2, 0) (6, 5) (by decide) (by decide) (by decide), hd (2, 0) (6, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 6) (by decide) (by decide) (by decide), hd (3, 4) (5, 6) (by decide) (by decide) (by decide), hd (3, 4) (6, 5) (by decide) (by decide) (by decide), hd (3, 4) (6, 3) (by decide) (by decide) (by decide), hd (3, 4) (3, 6) (by decide) (by decide) (by decide), hd (4, 5) (5, 6) (by decide) (by decide) (by decide), hd (4, 5) (6, 5) (by decide) (by decide) (by decide), hd (4, 5) (6, 3) (by decide) (by decide) (by decide), hd (4, 5) (3, 6) (by decide) (by decide) (by decide), hd (5, 6) (6, 3) (by decide) (by decide) (by decide), hd (5, 6) (3, 6) (by decide) (by decide) (by decide)⟩ (by rw [hvec]; exact hallg)
  · exact chunk3 (g 0) hg0 (g 1) hA (hinjg.ne (by decide : (0 : Fin 7) ≠ 1)) (g 2) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 2), hinjg.ne (by decide : (1 : Fin 7) ≠ 2), hd (0, 1) (1, 2) (by decide) (by decide) (by decide), hd (0, 1) (2, 1) (by decide) (by decide) (by decide), hd (0, 1) (2, 0) (by decide) (by decide) (by decide), hd (0, 1) (0, 2) (by decide) (by decide) (by decide), hd (1, 2) (2, 0) (by decide) (by decide) (by decide), hd (1, 2) (0, 2) (by decide) (by decide) (by decide)⟩ (g 3) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 3), hinjg.ne (by decide : (1 : Fin 7) ≠ 3), hinjg.ne (by decide : (2 : Fin 7) ≠ 3)⟩ (g 4) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 4), hinjg.ne (by decide : (1 : Fin 7) ≠ 4), hinjg.ne (by decide : (2 : Fin 7) ≠ 4), hinjg.ne (by decide : (3 : Fin 7) ≠ 4), hd (0, 1) (3, 4) (by decide) (by decide) (by decide), hd (0, 1) (4, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 3) (by decide) (by decide) (by decide)⟩ (g 5) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 5), hinjg.ne (by decide : (1 : Fin 7) ≠ 5), hinjg.ne (by decide : (2 : Fin 7) ≠ 5), hinjg.ne (by decide : (3 : Fin 7) ≠ 5), hinjg.ne (by decide : (4 : Fin 7) ≠ 5), hd (0, 1) (4, 5) (by decide) (by decide) (by decide), hd (0, 1) (5, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 5) (by decide) (by decide) (by decide), hd (1, 2) (5, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 5) (by decide) (by decide) (by decide), hd (2, 0) (5, 4) (by decide) (by decide) (by decide), hd (3, 4) (4, 5) (by decide) (by decide) (by decide), hd (3, 4) (5, 4) (by decide) (by decide) (by decide)⟩ (g 6) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 6), hinjg.ne (by decide : (1 : Fin 7) ≠ 6), hinjg.ne (by decide : (2 : Fin 7) ≠ 6), hinjg.ne (by decide : (3 : Fin 7) ≠ 6), hinjg.ne (by decide : (4 : Fin 7) ≠ 6), hinjg.ne (by decide : (5 : Fin 7) ≠ 6), hd (0, 1) (5, 6) (by decide) (by decide) (by decide), hd (0, 1) (6, 5) (by decide) (by decide) (by decide), hd (0, 1) (6, 3) (by decide) (by decide) (by decide), hd (0, 1) (3, 6) (by decide) (by decide) (by decide), hd (1, 2) (5, 6) (by decide) (by decide) (by decide), hd (1, 2) (6, 5) (by decide) (by decide) (by decide), hd (1, 2) (6, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 6) (by decide) (by decide) (by decide), hd (2, 0) (5, 6) (by decide) (by decide) (by decide), hd (2, 0) (6, 5) (by decide) (by decide) (by decide), hd (2, 0) (6, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 6) (by decide) (by decide) (by decide), hd (3, 4) (5, 6) (by decide) (by decide) (by decide), hd (3, 4) (6, 5) (by decide) (by decide) (by decide), hd (3, 4) (6, 3) (by decide) (by decide) (by decide), hd (3, 4) (3, 6) (by decide) (by decide) (by decide), hd (4, 5) (5, 6) (by decide) (by decide) (by decide), hd (4, 5) (6, 5) (by decide) (by decide) (by decide), hd (4, 5) (6, 3) (by decide) (by decide) (by decide), hd (4, 5) (3, 6) (by decide) (by decide) (by decide), hd (5, 6) (6, 3) (by decide) (by decide) (by decide), hd (5, 6) (3, 6) (by decide) (by decide) (by decide)⟩ (by rw [hvec]; exact hallg)
  · exact chunk5 (g 0) hg0 (g 1) hA (hinjg.ne (by decide : (0 : Fin 7) ≠ 1)) (g 2) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 2), hinjg.ne (by decide : (1 : Fin 7) ≠ 2), hd (0, 1) (1, 2) (by decide) (by decide) (by decide), hd (0, 1) (2, 1) (by decide) (by decide) (by decide), hd (0, 1) (2, 0) (by decide) (by decide) (by decide), hd (0, 1) (0, 2) (by decide) (by decide) (by decide), hd (1, 2) (2, 0) (by decide) (by decide) (by decide), hd (1, 2) (0, 2) (by decide) (by decide) (by decide)⟩ (g 3) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 3), hinjg.ne (by decide : (1 : Fin 7) ≠ 3), hinjg.ne (by decide : (2 : Fin 7) ≠ 3)⟩ (g 4) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 4), hinjg.ne (by decide : (1 : Fin 7) ≠ 4), hinjg.ne (by decide : (2 : Fin 7) ≠ 4), hinjg.ne (by decide : (3 : Fin 7) ≠ 4), hd (0, 1) (3, 4) (by decide) (by decide) (by decide), hd (0, 1) (4, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 3) (by decide) (by decide) (by decide)⟩ (g 5) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 5), hinjg.ne (by decide : (1 : Fin 7) ≠ 5), hinjg.ne (by decide : (2 : Fin 7) ≠ 5), hinjg.ne (by decide : (3 : Fin 7) ≠ 5), hinjg.ne (by decide : (4 : Fin 7) ≠ 5), hd (0, 1) (4, 5) (by decide) (by decide) (by decide), hd (0, 1) (5, 4) (by decide) (by decide) (by decide), hd (1, 2) (4, 5) (by decide) (by decide) (by decide), hd (1, 2) (5, 4) (by decide) (by decide) (by decide), hd (2, 0) (4, 5) (by decide) (by decide) (by decide), hd (2, 0) (5, 4) (by decide) (by decide) (by decide), hd (3, 4) (4, 5) (by decide) (by decide) (by decide), hd (3, 4) (5, 4) (by decide) (by decide) (by decide)⟩ (g 6) ⟨hinjg.ne (by decide : (0 : Fin 7) ≠ 6), hinjg.ne (by decide : (1 : Fin 7) ≠ 6), hinjg.ne (by decide : (2 : Fin 7) ≠ 6), hinjg.ne (by decide : (3 : Fin 7) ≠ 6), hinjg.ne (by decide : (4 : Fin 7) ≠ 6), hinjg.ne (by decide : (5 : Fin 7) ≠ 6), hd (0, 1) (5, 6) (by decide) (by decide) (by decide), hd (0, 1) (6, 5) (by decide) (by decide) (by decide), hd (0, 1) (6, 3) (by decide) (by decide) (by decide), hd (0, 1) (3, 6) (by decide) (by decide) (by decide), hd (1, 2) (5, 6) (by decide) (by decide) (by decide), hd (1, 2) (6, 5) (by decide) (by decide) (by decide), hd (1, 2) (6, 3) (by decide) (by decide) (by decide), hd (1, 2) (3, 6) (by decide) (by decide) (by decide), hd (2, 0) (5, 6) (by decide) (by decide) (by decide), hd (2, 0) (6, 5) (by decide) (by decide) (by decide), hd (2, 0) (6, 3) (by decide) (by decide) (by decide), hd (2, 0) (3, 6) (by decide) (by decide) (by decide), hd (3, 4) (5, 6) (by decide) (by decide) (by decide), hd (3, 4) (6, 5) (by decide) (by decide) (by decide), hd (3, 4) (6, 3) (by decide) (by decide) (by decide), hd (3, 4) (3, 6) (by decide) (by decide) (by decide), hd (4, 5) (5, 6) (by decide) (by decide) (by decide), hd (4, 5) (6, 5) (by decide) (by decide) (by decide), hd (4, 5) (6, 3) (by decide) (by decide) (by decide), hd (4, 5) (3, 6) (by decide) (by decide) (by decide), hd (5, 6) (6, 3) (by decide) (by decide) (by decide), hd (5, 6) (3, 6) (by decide) (by decide) (by decide)⟩ (by rw [hvec]; exact hallg)

end OMA.X135w5K

open OMA.X135w5K in
theorem OMA.disproof : ¬ (type_of% @OMA.S_arxiv_1907_03194.main) := by
  intro h
  obtain ⟨D, f, hS, hinj, hmem, hedge⟩ := h (ZMod 2) 2 4 1 (ZMod.card 2) le_rfl (by decide) adjC
    adjC_irr adjC_symm adjC_deg
  exact noLabel D f hS.1 hS.2.1 hinj hmem hedge

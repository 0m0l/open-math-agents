import OMAStatements.S_mo_121308
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Lattice.Fold
-- Credit: @NotAnonymous33

namespace Tracks
open OMA.S_mo_121308 Finset
noncomputable section
variable {n f : ℕ} {T X : Type} [TopologicalSpace T] [CompactSpace T] [MetricSpace X]

def slope (P : Fin n → C(T, X)) (w : Fin n → ℝ) (B : Finset (Fin n)) : ℝ :=
  let A := univ \ B
  if h : (A ×ˢ A).Nonempty then
    (A ×ˢ A).sup' h (fun z => dist (P z.1) (P z.2) / (w z.1 + w z.2))
  else 0

lemma leftOver {B : Finset (Fin n)} (hn : 2 * f < n) (hB : B.card ≤ f) :
    (univ \ B).Nonempty := by
  obtain ⟨i,hi,h⟩ := exists_mem_notMem_of_card_lt_card
    (show B.card < (univ : Finset (Fin n)).card by simp; omega)
  exact ⟨i,mem_sdiff.mpr ⟨hi,h⟩⟩

lemma slope_le (P : Fin n → C(T, X)) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    {B : Finset (Fin n)} (hn : 2 * f < n) (hB : B.card ≤ f) (l : ℝ) :
    slope P w B ≤ l ↔ compatible P w B l := by
  have h := leftOver hn hB
  unfold slope
  dsimp only
  rw [dif_pos (h.product h), Finset.sup'_le_iff]
  constructor
  · intro he i hi j hj
    exact (div_le_iff₀ (add_pos (hw i) (hw j))).mp
      (he (i,j) (by simp [hi,hj]))
  · rintro he ⟨i,j⟩ hij
    simp at hij
    exact (div_le_iff₀ (add_pos (hw i) (hw j))).mpr (he i hij.1 j hij.2)

lemma chooseTrack (P : Fin n → C(T, X)) {w : Fin n → ℝ} (hw : ∀ i, 0 < w i)
    (hn : 2 * f < n) : ∃ B j c, OMA.S_mo_121308.select P w f B j c := by
  let Bs := univ.filter (fun D : Finset (Fin n) => D.card ≤ f)
  obtain ⟨B,hB,hmin⟩ := exists_min_image Bs (slope P w) ⟨∅,by simp [Bs]⟩
  have hb := (mem_filter.mp hB).2
  obtain ⟨j,hj,hjmin⟩ := exists_min_image _ w (leftOver hn hb)
  refine ⟨B,j,slope P w B,hb,(mem_sdiff.mp hj).2,?_,
    (slope_le P hw hn hb _).mp le_rfl,?_⟩
  · intro i hi
    exact hjmin i (by simp [hi])
  · intro D hD l hl
    exact (hmin D (by simp [Bs,hD])).trans ((slope_le P hw hn hD _).mpr hl)

lemma classifyTracks (p : C(T, X)) (ε : ℝ) : classify p ε := by
  intro k hk Q
  obtain ⟨a,_,ha⟩ := exists_min_image (univ : Finset (Fin k))
    (fun i => dist p (Q i)) ⟨⟨0,hk⟩,mem_univ _⟩
  refine ⟨a,fun b => ha b (mem_univ _),?_⟩
  intro hm y hy b hb
  have ht := dist_triangle y p (Q a)
  rw [dist_comm y p] at ht
  linarith [hm b hb,dist_triangle p y (Q b)]

end
end Tracks

open Tracks OMA.S_mo_121308 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_121308.main := by
  intro n f hn T X _ _ _ a x hx b hb P w
  have hw : ∀ i, 0 < w i := fun i =>
    add_pos_of_pos_of_nonneg (dist_pos.mpr (hx i)) hb
  obtain ⟨m,_,hm⟩ := exists_min_image (univ : Finset (Fin n))
    (fun i => energy P (P i)) ⟨⟨0,by omega⟩,mem_univ _⟩
  obtain ⟨B,j,c,h⟩ := chooseTrack P hw hn
  refine ⟨⟨m,fun i => hm i (mem_univ _)⟩, B,j,c,h,fun _ h₀ => h₀ j,
    classifyTracks _,?_⟩
  obtain ⟨hbcard,hj,hmin,hcomp,hopt⟩ := h
  have hc : 0 ≤ c := by
    by_contra! hneg
    exact (not_lt.mpr (dist_nonneg.trans (hcomp j hj j hj)))
      (mul_neg_of_neg_of_pos hneg (add_pos (hw j) (hw j)))
  intro y L hL D hD hgood
  have hcl : c ≤ L := by
    apply hopt D hD
    intro i hi k hk
    have ht := dist_triangle (P i) y (P k)
    rw [dist_comm y (P k)] at ht
    rw [mul_add]
    exact ht.trans (add_le_add (hgood i hi) (hgood k hk))
  refine ⟨hcl,?_⟩
  intro R hR
  obtain ⟨i,hi,hi'⟩ := exists_mem_notMem_of_card_lt_card
    (lt_of_le_of_lt ((card_union_le B D).trans (show B.card + D.card ≤ 2*f by omega)) hR)
  have hiB : i ∉ B := fun hh => hi' (mem_union_left D hh)
  have hiD : i ∉ D := fun hh => hi' (mem_union_right B hh)
  have hir : w i ≤ R := (mem_filter.mp hi).2
  have hjr := (hmin i hiB).trans hir
  have h1 : dist (P j) y ≤ c * (w j + R) + L * R :=
    (dist_triangle (P j) (P i) y).trans (add_le_add
      ((hcomp j hj i hiB).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hir) hc))
      ((hgood i hiD).trans (mul_le_mul_of_nonneg_left hir hL)))
  have h2 : dist (P j) y ≤ 3 * L * R := by
    apply h1.trans
    have hpos := (hw i).le.trans hir
    have hcR := mul_le_mul_of_nonneg_right hcl hpos
    have hjR := mul_le_mul_of_nonneg_left hjr hc
    linarith
  exact ⟨h1,h2,fun t => (ContinuousMap.dist_apply_le_dist t).trans h2⟩

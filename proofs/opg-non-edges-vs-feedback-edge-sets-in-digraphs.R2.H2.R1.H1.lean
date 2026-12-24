import OMAReductions.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1

/-!
# Feedback arc sets in the union of two cliques

Credit: Chudnovsky, Seymour and Sullivan, *Cycles in dense digraphs*,
Theorem 3.1 (arXiv:math/0702147), @LAPRAI for the statement, @dogaozden
for R2 and @Wineondili for the parent reduction #190547 and its helpers.

Use the authors' bipartite graph of crosses. A vertex cover removes arcs
whose deletion leaves the digraph acyclic. A matching of size t gives unit
weights on directed squares ijkl with distinct first arcs ij and distinct
last arcs kl. We need at least 2t distinct unordered nonedges.

Here a conditional entropy argument gives the sum bound directly. The
possible opposite pairs ik and jl are nonedges and disjoint up to reversal.
Resampling the two endpoints of one diagonal independently given the
other preserves both arc marginals and the support on squares. If the
opposite pairs were too few, one resampling would always increase full
entropy by a fixed amount, contradicting its bound on this finite space.
-/


namespace TwoClique

open Finset
open scoped Classical
noncomputable section

/-- Shifted entropy. Each occupied cell contributes at most one. -/
private def h (x : ℝ) : ℝ := x - x * Real.log x

@[simp] private lemma h_zero : h 0 = 0 := by simp [h]
@[simp] private lemma h_one : h 1 = 1 := by simp [h]

private lemma h_le {x : ℝ} (hx : 0 ≤ x) : h x ≤ 1 := by
  unfold h
  linarith [Real.self_sub_one_le_mul_log hx]

variable {V : Type} [Fintype V]

private def rows (p : V → V → ℝ) (x : V) := ∑ y, p x y
private def cols (p : V → V → ℝ) (y : V) := ∑ x, p x y
private def total (p : V → V → ℝ) := ∑ x, rows p x

/-- Make the two coordinates independent without changing either marginal. -/
private def resample (p : V → V → ℝ) (x y : V) :=
  rows p x * cols p y / total p

section
variable {p : V → V → ℝ} (hp : ∀ x y, 0 ≤ p x y)

private lemma sum_cols (p : V → V → ℝ) : ∑ y, cols p y = total p :=
  Finset.sum_comm

include hp

private lemma cell_rows (x y : V) : p x y ≤ rows p x :=
  single_le_sum (fun z _ => hp x z) (mem_univ y)

private lemma cell_cols (x y : V) : p x y ≤ cols p y :=
  single_le_sum (fun z _ => hp z y) (mem_univ x)

private lemma rows_total (x : V) : rows p x ≤ total p :=
  single_le_sum (fun i _ => sum_nonneg (fun j _ => hp i j)) (mem_univ x)

private lemma cols_total (y : V) : cols p y ≤ total p := by
  rw [← sum_cols]
  exact single_le_sum (fun i _ => sum_nonneg (fun j _ => hp j i)) (mem_univ y)

private lemma rows_resample (x : V) : rows (resample p) x = rows p x := by
  change (∑ y, rows p x * cols p y / total p) = _
  rw [← sum_div, ← mul_sum, sum_cols]
  by_cases ht : total p = 0
  · have h₀ : 0 ≤ rows p x := sum_nonneg (fun j _ => hp x j)
    have hx := rows_total hp x
    rw [show rows p x = 0 by linarith]
    simp
  · exact mul_div_cancel_right₀ _ ht

private lemma cols_resample (y : V) : cols (resample p) y = cols p y := by
  change (∑ x, rows p x * cols p y / total p) = _
  rw [← sum_div, ← sum_mul]
  change total p * cols p y / total p = _
  by_cases ht : total p = 0
  · have h₀ : 0 ≤ cols p y := sum_nonneg (fun i _ => hp i y)
    have hy := cols_total hp y
    rw [show cols p y = 0 by linarith]
    simp
  · exact mul_div_cancel_left₀ _ ht

private lemma resample_nonneg (x y : V) : 0 ≤ resample p x y :=
  div_nonneg (mul_nonneg ((hp x y).trans (cell_rows hp x y))
    ((hp x y).trans (cell_cols hp x y)))
    (((hp x y).trans (cell_rows hp x y)).trans (rows_total hp x))

private lemma resample_support (x y : V) (e : 0 < resample p x y) :
    (∃ z, 0 < p x z) ∧ (∃ z, 0 < p z y) := by
  have h₁ : rows p x ≠ 0 := fun a => by simp [resample, a] at e
  have h₂ : cols p y ≠ 0 := fun a => by simp [resample, a] at e
  constructor
  · by_contra! hn
    exact h₁ (sum_eq_zero (fun z _ => le_antisymm (hn z) (hp x z)))
  · by_contra! hn
    exact h₂ (sum_eq_zero (fun z _ => le_antisymm (hn z) (hp z y)))

private lemma log_resample (x y : V) (e : 0 < resample p x y) :
    Real.log (resample p x y) = Real.log (rows p x) + Real.log (cols p y) -
      Real.log (total p) := by
  obtain ⟨⟨z, hz⟩, ⟨w, hw⟩⟩ := resample_support hp x y e
  have hr := hz.trans_le (cell_rows hp x z)
  have hc := hw.trans_le (cell_cols hp w y)
  have ht := hr.trans_le (rows_total hp x)
  rw [resample, Real.log_div (mul_pos hr hc).ne' ht.ne', Real.log_mul hr.ne' hc.ne']

omit hp in
private lemma cross_sum {q : V → V → ℝ}
    (hr : ∀ x, rows q x = rows p x) (hc : ∀ y, cols q y = cols p y) :
    (∑ x, ∑ y, (resample p x y -
      q x y * (Real.log (rows p x) + Real.log (cols p y) - Real.log (total p)))) =
      (∑ x, ∑ y, resample p x y) - (∑ x, rows p x * Real.log (rows p x)) -
      (∑ y, cols p y * Real.log (cols p y)) + total p * Real.log (total p) := by
  have h₁ : (∑ x, ∑ y, q x y * Real.log (rows p x)) =
      ∑ x, rows p x * Real.log (rows p x) := by
    refine sum_congr rfl fun x _ => ?_
    rw [← sum_mul]
    exact congrArg (· * Real.log (rows p x)) (hr x)
  have h₂ : (∑ x, ∑ y, q x y * Real.log (cols p y)) =
      ∑ y, cols p y * Real.log (cols p y) := by
    rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [← sum_mul]
    exact congrArg (· * Real.log (cols p y)) (hc y)
  have h₃ : (∑ x, ∑ y, q x y * Real.log (total p)) = total p * Real.log (total p) := by
    simp only [← sum_mul]
    exact congrArg (· * Real.log (total p)) (sum_congr rfl fun x _ => hr x)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib]
  rw [h₁,h₂,h₃]
  ring

private lemma resample_entropy :
    (∑ x, ∑ y, h (resample p x y)) =
      (∑ x, h (rows p x)) + (∑ y, h (cols p y)) - h (total p) := by
  have he (x y : V) : h (resample p x y) =
      resample p x y - resample p x y *
        (Real.log (rows p x) + Real.log (cols p y) - Real.log (total p)) := by
    rcases (resample_nonneg hp x y).eq_or_lt with hz|hz
    · simp [←hz]
    · rw [h, log_resample hp x y hz]
  simp_rw [he]
  rw [cross_sum (rows_resample hp) (cols_resample hp)]
  have hm : (∑ x, ∑ y, resample p x y) = total p :=
    sum_congr rfl fun x _ => rows_resample hp x
  rw [hm]
  simp only [h, sum_sub_distrib, sum_cols, show (∑ x, rows p x) = total p from rfl]
  ring

private lemma entropy_bound :
    (∑ x, ∑ y, h (p x y)) ≤ (∑ x, ∑ y, h (resample p x y)) := by
  have he (x y : V) : h (p x y) ≤ resample p x y - p x y *
      (Real.log (rows p x) + Real.log (cols p y) - Real.log (total p)) := by
    rcases (hp x y).eq_or_lt with hz|hz
    · simpa [←hz] using resample_nonneg hp x y
    have hr := hz.trans_le (cell_rows hp x y)
    have hc := hz.trans_le (cell_cols hp x y)
    have ht := hr.trans_le (rows_total hp x)
    have hq : 0 < resample p x y := div_pos (mul_pos hr hc) ht
    have hl := mul_le_mul_of_nonneg_right
      (Real.log_le_sub_one_of_pos (div_pos hq hz)) hz.le
    rw [Real.log_div hq.ne' hz.ne', log_resample hp x y hq, sub_mul (resample p x y / p x y),
      div_mul_cancel₀ _ hz.ne'] at hl
    unfold h
    linarith
  refine (sum_le_sum fun x _ => sum_le_sum fun y _ => he x y).trans_eq ?_
  rw [cross_sum (p:=p) (q:=p) (fun _ => rfl) (fun _ => rfl), resample_entropy hp]
  have hm : (∑ x, ∑ y, resample p x y) = total p :=
    sum_congr rfl fun x _ => rows_resample hp x
  rw [hm]
  simp only [h, sum_sub_distrib, sum_cols, show (∑ x, rows p x) = total p from rfl]
  ring
end

/- Four coordinates are the consecutive vertices i,j,k,l of a directed square.
The first and last pairs are the two crossing arcs. -/
private abbrev Quad (X : Type) := X → X → X → X → ℝ

private def pairFlip (p : Quad V) : Quad V := fun i j k l => p k l i j
private def reorder (p : Quad V) : Quad V := fun i k j l => p i j k l
private def reverseBoth (p : Quad V) : Quad V := fun j i l k => p i j k l
private def positive (p : Quad V) : Prop := ∀ i j k l, 0 ≤ p i j k l

private def H₄ (p : Quad V) := ∑ i, ∑ j, ∑ k, ∑ l, h (p i j k l)
private def H₂ (p : Quad V) := ∑ i, ∑ j, h (total (p i j))
private def A₃ (p : Quad V) := ∑ i, ∑ j, ∑ k, h (rows (p i j) k)
private def B₃ (p : Quad V) := ∑ i, ∑ j, ∑ l, h (cols (p i j) l)

private lemma H₄_reorder (p : Quad V) : H₄ (reorder p) = H₄ p := by
  unfold H₄ reorder
  exact sum_congr rfl fun _ _ => Finset.sum_comm

private lemma H₄_reverse (p : Quad V) : H₄ (reverseBoth p) = H₄ p := by
  unfold H₄ reverseBoth
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => Finset.sum_comm

private lemma H₄_flip (p : Quad V) : H₄ (pairFlip p) = H₄ p := by
  unfold H₄ pairFlip
  have hswap (f : V → V → V → V → ℝ) :
      (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ a, ∑ c, ∑ b, ∑ d, f a b c d :=
    sum_congr rfl fun _ _ => Finset.sum_comm
  rw [hswap, sum_comm]
  conv => rhs; rw [hswap]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => ?_
  exact Finset.sum_comm

private lemma H₂_reverse (p : Quad V) : H₂ (reverseBoth p) = H₂ p := by
  unfold H₂ reverseBoth
  rw [sum_comm]
  refine sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => congrArg h ?_
  exact Finset.sum_comm

private lemma triples (p : Quad V) :
    A₃ (reorder p) + B₃ (reorder p) +
      A₃ (pairFlip (reorder p)) + B₃ (pairFlip (reorder p)) =
      A₃ p + B₃ p + A₃ (pairFlip p) + B₃ (pairFlip p) := by
  have h₁ : A₃ (reorder p) = A₃ p := by
    unfold A₃ reorder
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have h₂ : B₃ (reorder p) = A₃ (pairFlip p) := by
    unfold B₃ A₃ reorder pairFlip
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have h₃ : A₃ (pairFlip (reorder p)) = B₃ p := by
    unfold A₃ B₃ reorder pairFlip
    symm
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  have h₄ : B₃ (pairFlip (reorder p)) = B₃ (pairFlip p) := by
    unfold B₃ reorder pairFlip
    rw [sum_comm]
    conv => rhs; rw [sum_comm]
    exact sum_congr rfl fun _ _ => Finset.sum_comm
  rw [h₁, h₂, h₃, h₄]
  ring

private def mix (p : Quad V) : Quad V := fun i j => resample (p i j)
private def mixIK (p : Quad V) : Quad V := reorder (mix (reorder p))
private def mixJL (p : Quad V) : Quad V := reverseBoth (mixIK (reverseBoth p))

section
variable {p : Quad V} (hp : positive p)
include hp

private lemma mix_entropy : H₄ (mix p) = A₃ p + B₃ p - H₂ p := by
  unfold H₄ mix A₃ B₃ H₂
  rw [← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_add_distrib, ← sum_sub_distrib]
  exact sum_congr rfl fun j _ => resample_entropy (hp i j)

private lemma mix_gain : H₄ p ≤ A₃ p + B₃ p - H₂ p := by
  rw [← mix_entropy hp]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => entropy_bound (hp i j)

private lemma mixIK_nonneg : positive (mixIK p) := fun i j k l =>
  resample_nonneg (p:=reorder p i k) (fun u v => hp i u k v) j l

private lemma mixJL_nonneg : positive (mixJL p) := fun i j k l =>
  mixIK_nonneg (p:=reverseBoth p) (fun a b c d => hp b a d c) j i l k

private lemma mixIK_support (i j k l : V) (h₀ : 0 < mixIK p i j k l) :
    (∃ z, 0 < p i j k z) ∧ ∃ z, 0 < p i z k l :=
  resample_support (p:=reorder p i k) (fun u v => hp i u k v) j l h₀

private lemma mixJL_support (i j k l : V) (h₀ : 0 < mixJL p i j k l) :
    (∃ z, 0 < p i j z l) ∧ ∃ z, 0 < p z j k l :=
  mixIK_support (p:=reverseBoth p) (fun a b c d => hp b a d c) j i l k h₀

private lemma mixIK_first : H₂ (mixIK p) = H₂ p := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => congrArg h ?_
  refine sum_congr rfl fun k _ => ?_
  exact rows_resample (p:=reorder p i k) (fun u v => hp i u k v) j

private lemma mixIK_last : H₂ (pairFlip (mixIK p)) = H₂ (pairFlip p) := by
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => congrArg h ?_
  refine sum_congr rfl fun i _ => ?_
  exact cols_resample (p:=reorder p i k) (fun u v => hp i u k v) l

private lemma mixJL_first : H₂ (mixJL p) = H₂ p := by
  have hr : positive (reverseBoth p) := fun a b c d => hp b a d c
  rw [mixJL, H₂_reverse, mixIK_first hr, H₂_reverse]

private lemma mixJL_last : H₂ (pairFlip (mixJL p)) = H₂ (pairFlip p) := by
  have hr : positive (reverseBoth p) := fun a b c d => hp b a d c
  change H₂ (reverseBoth (pairFlip (mixIK (reverseBoth p)))) = _
  rw [H₂_reverse, mixIK_last hr]
  exact H₂_reverse (pairFlip p)

/-- The opposite pair resamplings cannot both have small entropy gain when
the sum of the arc entropies exceeds the sum of the corner entropies. -/
private lemma gain_sum :
    H₂ p + H₂ (pairFlip p) - H₂ (reorder p) - H₂ (pairFlip (reorder p)) ≤
      H₄ (mixIK p) + H₄ (mixJL p) - 2 * H₄ p := by
  have hf : positive (pairFlip p) := fun a b c d => hp c d a b
  have hr : positive (reorder p) := fun a b c d => hp a c b d
  have hs : positive (pairFlip (reorder p)) := fun a b c d => hp c a d b
  have he := mix_gain hf
  rw [H₄_flip] at he
  have hk : H₄ (mixIK p) = H₄ (mix (reorder p)) := H₄_reorder _
  have hl : H₄ (mixJL p) = H₄ (mix (pairFlip (reorder p))) :=
    (H₄_reverse _).trans (H₄_reorder _)
  rw [hk, hl, mix_entropy hr, mix_entropy hs]
  linarith only [triples p, he, mix_gain hp]

private lemma entropy_limit : H₄ p ≤ (Fintype.card V : ℝ) ^ 4 := by
  calc
    H₄ p ≤ ∑ _i : V, ∑ _j : V, ∑ _k : V, ∑ _l : V, (1:ℝ) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ => sum_le_sum fun k _ =>
        sum_le_sum fun l _ => h_le (hp i j k l)
    _ = _ := by simp; ring
end

/-- A bipartite vertex cover with a matching at least as large. Hall's
theorem supplies the matching after adding the maximum deficiency in
dummy right vertices. Both sides are indexed by the same finite type. -/
private lemma cover_match {X : Type} [Fintype X] [DecidableEq X] (r : X → X → Prop) :
    ∃ (F : Finset X) (d : ℕ) (f : X → X ⊕ Fin d),
      (∀ x y, r x y → x ∈ F ∨ y ∈ F) ∧
      Function.Injective f ∧ (∀ x y, f x = .inl y → r x y) ∧
      F.card ≤ (univ.image f).toLeft.card := by
  let N := fun s : Finset X => univ.filter (fun y => ∃ x ∈ s, r x y)
  obtain ⟨s, _, hs⟩ := exists_max_image (univ : Finset (Finset X))
    (fun a => a.card + (N a)ᶜ.card) univ_nonempty
  have hns : (N s).card ≤ s.card := by
    have hh := hs ∅ (mem_univ _)
    have hn : N ∅ = ∅ := by simp [N]
    rw [hn, card_compl, card_compl, card_empty] at hh
    have := card_le_univ (N s)
    omega
  let d := s.card - (N s).card
  let R : X → X ⊕ Fin d → Prop := fun x b => Sum.elim (r x) (fun _ => True) b
  have hall : ∀ a : Finset X, a.card ≤ (univ.filter (fun b => ∃ x ∈ a, R x b)).card := by
    intro a
    rcases a.eq_empty_or_nonempty with h0 | ⟨x, hx⟩
    · simp [h0]
    have inc : (N a).disjSum (univ : Finset (Fin d)) ⊆
        univ.filter (fun b => ∃ v ∈ a, R v b) := by
      rintro (y|z) hy
      · exact mem_filter.mpr ⟨mem_univ _, (mem_filter.mp (inl_mem_disjSum.mp hy)).2⟩
      · exact mem_filter.mpr ⟨mem_univ _, x, hx, trivial⟩
    refine le_trans ?_ (card_le_card inc)
    rw [card_disjSum, card_univ, Fintype.card_fin]
    have hmax := hs a (mem_univ _)
    rw [card_compl, card_compl] at hmax
    have hn := card_le_univ (N a)
    have hk := card_le_univ (N s)
    dsimp [d]
    omega
  obtain ⟨f, hf, hfR⟩ :=
    (Fintype.all_card_le_filter_rel_iff_exists_injective R).mp hall
  refine ⟨sᶜ ∪ N s, d, f, ?_, hf, ?_, ?_⟩
  · intro x y h
    by_cases hx : x ∈ s
    · exact Or.inr (mem_union_right _ (mem_filter.mpr ⟨mem_univ _, x, hx, h⟩))
    · exact Or.inl (mem_union_left _ (mem_compl.mpr hx))
  · intro x y h
    have := hfR x
    rw [h] at this
    exact this
  · have he : (univ.image f).toLeft.card + (univ.image f).toRight.card = Fintype.card X := by
      rw [card_toLeft_add_card_toRight, card_image_of_injective _ hf, card_univ]
    have hr := card_le_univ (univ.image f).toRight
    rw [Fintype.card_fin] at hr
    have hf' := card_union_le sᶜ (N s)
    rw [card_compl] at hf'
    have hu := card_le_univ s
    dsimp [d] at hr
    omega

private def units [DecidableEq V] {d : ℕ} (f : V × V → (V × V) ⊕ Fin d) : Quad V :=
  fun i j k l => if f (i, j) = .inl (k, l) then 1 else 0

omit [Fintype V] in
private lemma unit_nonneg [DecidableEq V] {d : ℕ} (f : V × V → (V × V) ⊕ Fin d) :
    positive (units f) := by
  intro i j k l
  unfold units
  split <;> norm_num

private lemma unit_entropy [DecidableEq V] {d : ℕ} {f : V × V → (V × V) ⊕ Fin d}
    (hf : Function.Injective f) :
    H₂ (units f) = ((univ.image f).toLeft.card : ℝ) ∧
    H₂ (pairFlip (units f)) = ((univ.image f).toLeft.card : ℝ) := by
  have hh (i j k l : V) : h (units f i j k l) = units f i j k l := by
    unfold units
    split <;> simp
  have fc (k l : V) :
      total (pairFlip (units f) k l) = if (k,l) ∈ (univ.image f).toLeft then 1 else 0 := by
    change (∑ i, ∑ j, if f (i,j) = Sum.inl (k,l) then (1:ℝ) else 0) = _
    rw [← Fintype.sum_prod_type' (fun i j => if f (i,j) = .inl (k,l) then (1:ℝ) else 0)]
    by_cases h₀ : (k,l) ∈ (univ.image f).toLeft
    · obtain ⟨a,_,ha⟩ := mem_image.mp (mem_toLeft.mp h₀)
      simp [h₀, ← ha, hf.eq_iff]
    · rw [if_neg h₀]
      refine sum_eq_zero (fun a _ => if_neg ?_)
      exact fun ha => h₀ (mem_toLeft.mpr (mem_image.mpr ⟨a,mem_univ _,ha⟩))
  have gc : H₄ (pairFlip (units f)) = ((univ.image f).toLeft.card : ℝ) := by
    calc
      _ = ∑ k, ∑ l, total (pairFlip (units f) k l) := by
        simp only [H₄, total, rows, pairFlip, hh]
      _ = _ := by
        simp_rw [fc]
        rw [← Fintype.sum_prod_type' (fun k l => if (k,l) ∈ (univ.image f).toLeft then (1:ℝ) else 0)]
        simp
        congr 1
        ext b
        simp
  constructor
  · rw [← gc, H₄_flip]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    simp only [hh]
    change h (total (units f i j)) = total (units f i j)
    unfold total rows units
    cases e : f (i,j) with
    | inl p =>
      rcases p with ⟨k,l⟩
      simp [Prod.mk.injEq, ite_and]
    | inr => simp
  · rw [← gc]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    change h (total (pairFlip (units f) k l)) = ∑ i, ∑ j, h (units f i j k l)
    simp only [hh]
    change h (total (pairFlip (units f) k l)) = total (pairFlip (units f) k l)
    rw [fc]
    split <;> simp

open OMA.S_opg_non_edges_vs_feedback_edge_sets_in_digraphs
open OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1

private structure Cross (G : Digraph V) (c : V → Fin 2) (i j k l : V) : Prop where
  ci : c i = 0
  cj : c j = 1
  ck : c k = 1
  cl : c l = 0
  ij : G.Adj i j
  jk : G.Adj j k
  kl : G.Adj k l
  li : G.Adj l i

private def short (G : Digraph V) : Prop :=
  ∀ (m : ℕ) (c : Fin m → V), m ≤ 3 → ¬ IsDirectedCycle G c

private def splitInto (G : Digraph V) (c : V → Fin 2) : Prop :=
  ∀ x y, c x = c y → x = y ∨ G.Adj x y ∨ G.Adj y x

private def supported (G : Digraph V) (c : V → Fin 2) (p : Quad V) : Prop :=
  ∀ i j k l, 0 < p i j k l → Cross G c i j k l

variable {G : Digraph V} {c : V → Fin 2} {p : Quad V}

private lemma support_ik (hp : positive p) (hs : supported G c p) :
    supported G c (mixIK p) := by
  intro i j k l h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := mixIK_support hp i j k l h
  have a := hs i j k u hu
  have b := hs i v k l hv
  exact ⟨a.ci, a.cj, a.ck, b.cl, a.ij, a.jk, b.kl, b.li⟩

private lemma support_jl (hp : positive p) (hs : supported G c p) :
    supported G c (mixJL p) := by
  intro i j k l h
  obtain ⟨⟨u,hu⟩,⟨v,hv⟩⟩ := mixJL_support hp i j k l h
  have a := hs i j u l hu
  have b := hs v j k l hv
  exact ⟨a.ci, a.cj, b.ck, a.cl, a.ij, b.jk, b.kl, a.li⟩

omit [Fintype V] in
private lemma shortcut (hg : short G) (hc : splitInto G c) {x y z : V}
    (hs : c x = c z) (hxy : G.Adj x y) (hyz : G.Adj y z) : G.Adj x z := by
  obtain ⟨_,ht,hr⟩ := (short_free_iff G).mp hg
  rcases hc x z hs with rfl|h|h
  · exact False.elim (ht _ _ hxy hyz)
  · exact h
  · exact False.elim (hr _ _ _ hxy hyz h)

private lemma nonzero_total {q : V → V → ℝ} (hq : ∀ x y, 0 ≤ q x y)
    (ht : total q ≠ 0) : ∃ x y, 0 < q x y := by
  by_contra! hn
  exact ht (sum_eq_zero fun i _ => sum_eq_zero fun j _ => le_antisymm (hn i j) (hq i j))

private def price (p : Quad V) (i k : V) :=
  h (total (reorder p i k)) + h (total (pairFlip (reorder p) k i))

private lemma price_pos (hg : short G) (hc : splitInto G c) (hp : positive p)
    (hs : supported G c p) (i k : V) (ht : 0 < price p i k) :
    c i = 0 ∧ c k = 1 ∧ ¬G.Adj i k ∧ ¬G.Adj k i ∧ price p i k ≤ 1 := by
  have hr := ((short_free_iff G).mp hg).2.2
  have ha : ∀ x y, 0 ≤ reorder p i k x y := fun x y => hp i x k y
  have hb : ∀ x y, 0 ≤ pairFlip (reorder p) k i x y := fun x y => hp x k y i
  by_cases h₀ : total (reorder p i k) = 0
  · have h₁ : total (pairFlip (reorder p) k i) ≠ 0 := by
      intro h₁
      simp [price, h₀, h₁] at ht
    obtain ⟨a,b,e⟩ := nonzero_total hb h₁
    have t := hs a k b i e
    refine ⟨t.cl, t.cj, hr _ _ _ t.jk t.kl, hr _ _ _ t.li t.ij, ?_⟩
    rw [price,h₀,h_zero,zero_add]
    exact h_le (sum_nonneg fun x _ => sum_nonneg fun y _ => hb x y)
  · obtain ⟨j,l,e⟩ := nonzero_total ha h₀
    have t := hs i j k l e
    have h₁ : total (pairFlip (reorder p) k i) = 0 := by
      by_contra h₁
      obtain ⟨a,b,e'⟩ := nonzero_total hb h₁
      have u := hs a k b i e'
      have hjb := shortcut hg hc (t.cj.trans u.ck.symm) t.jk u.jk
      exact hr _ _ _ t.ij hjb u.kl
    refine ⟨t.ci, t.ck, hr _ _ _ t.kl t.li, hr _ _ _ t.ij t.jk, ?_⟩
    rw [price,h₁,h_zero,add_zero]
    exact h_le (sum_nonneg fun x _ => sum_nonneg fun y _ => ha x y)

private lemma price_sum (p : Quad V) :
    (∑ i, ∑ k, price p i k) = H₂ (reorder p) + H₂ (pairFlip (reorder p)) := by
  simp only [price, sum_add_distrib]
  exact congrArg (_ + ·) Finset.sum_comm

private lemma corner_bound [DecidableEq V] [DecidableRel G.Adj]
    (hg : short G) (hc : splitInto G c) (hp : positive p) (hs : supported G c p) :
    2 * (H₂ (reorder p) + H₂ (pairFlip (reorder p))) ≤ (orderedNonEdges G : ℝ) := by
  have hcost (i k : V) : price p i k + price p k i ≤
      if i ≠ k ∧ ¬G.Adj i k ∧ ¬G.Adj k i then (1:ℝ) else 0 := by
    by_cases hx : 0 < price p i k
    · obtain ⟨hi,hk,he,hf,hb⟩ := price_pos hg hc hp hs i k hx
      have hn : i ≠ k := by rintro rfl; simp [hi] at hk
      have hneg : price p k i ≤ 0 := by
        by_contra! hy
        have := (price_pos hg hc hp hs k i hy).1
        simp [hk] at this
      rw [if_pos ⟨hn,he,hf⟩]
      linarith
    · by_cases hy : 0 < price p k i
      · obtain ⟨hk,hi,hf,he,hb⟩ := price_pos hg hc hp hs k i hy
        have hn : i ≠ k := by rintro rfl; simp [hi] at hk
        rw [if_pos ⟨hn,he,hf⟩]
        linarith
      · split <;> linarith
  calc
    _ = ∑ i, ∑ k, (price p i k + price p k i) := by
      rw [← price_sum, two_mul]
      simp only [sum_add_distrib]
      exact congrArg (_ + ·) Finset.sum_comm
    _ ≤ ∑ i, ∑ k, if i ≠ k ∧ ¬G.Adj i k ∧ ¬G.Adj k i then (1:ℝ) else 0 :=
      sum_le_sum fun i _ => sum_le_sum fun k _ => hcost i k
    _ = _ := by rw [orderedNonEdges, card_filter, Fintype.sum_prod_type]; simp

/-- If there were too few nonedges, one of the two resamplings could
always raise full entropy by at least 1/4. Its uniform bound rules this out. -/
private lemma matching_bound [DecidableEq V] [DecidableRel G.Adj]
    (hg : short G) (hc : splitInto G c) (hp : positive p) (hs : supported G c p)
    (t : ℕ) (he : H₂ p = (t:ℝ)) (hf : H₂ (pairFlip p) = (t:ℝ)) :
    4 * t ≤ orderedNonEdges G := by
  by_contra! hbad
  have hn : (orderedNonEdges G : ℝ) + 1 ≤ 4 * (t : ℝ) := by
    exact_mod_cast (Nat.succ_le_of_lt hbad)
  have step (n : ℕ) : ∃ q : Quad V, positive q ∧ supported G c q ∧
      H₂ q = (t:ℝ) ∧ H₂ (pairFlip q) = (t:ℝ) ∧ (n:ℝ) ≤ 4 * (H₄ q - H₄ p) := by
    induction n with
    | zero => exact ⟨p,hp,hs,he,hf,by simp⟩
    | succ n ih =>
      obtain ⟨q,hq,hsq,heq,hfq,hl⟩ := ih
      have hb := corner_bound hg hc hq hsq
      have hm := gain_sum hq
      rw [heq,hfq] at hm
      by_cases hle : H₄ (mixIK q) ≤ H₄ (mixJL q)
      · refine ⟨mixJL q, mixJL_nonneg hq, support_jl hq hsq,
          (mixJL_first hq).trans heq, (mixJL_last hq).trans hfq, ?_⟩
        rw [Nat.cast_succ]
        linarith only [hn,hl,hb,hm,hle]
      · refine ⟨mixIK q, mixIK_nonneg hq, support_ik hq hsq,
          (mixIK_first hq).trans heq, (mixIK_last hq).trans hfq, ?_⟩
        rw [Nat.cast_succ]
        linarith only [hn,hl,hb,hm,hle]
  obtain ⟨n,hn'⟩ := exists_nat_gt (4 * ((Fintype.card V : ℝ)^4 - H₄ p))
  obtain ⟨q,hq,_,_,_,hl⟩ := step n
  linarith only [hl,hn',entropy_limit hq]

/- The two transitive orders can be merged after deleting a cover.
For each vertex count its predecessors reachable with at most one
crossing. A second crossing either yields a forbidden cross or collapses
to a forward step in the original tournament. -/

private def before (G : Digraph V) (c : V → Fin 2) (F : Finset (V × V)) (x y : V) : Prop :=
  (c x = c y ∧ G.Adj x y) ∨
  ∃ a b, c x = c a ∧ (x = a ∨ G.Adj x a) ∧ c a ≠ c b ∧
    (deleteArcs G F).Adj a b ∧ c b = c y ∧ (b = y ∨ G.Adj b y)

private def covered (G : Digraph V) (c : V → Fin 2) (F : Finset (V × V)) : Prop :=
  ∀ i j k l, Cross G c i j k l → (i,j) ∈ F ∨ (k,l) ∈ F

variable {F : Finset (V × V)}

omit [Fintype V] in
private lemma return_arc (hg : short G) (hc : splitInto G c) (hf : covered G c F)
    {a b y z : V} (hab : (deleteArcs G F).Adj a b) (hay : c a ≠ c b)
    (hby : c b = c y) (e : b = y ∨ G.Adj b y)
    (hyz : (deleteArcs G F).Adj y z) (hcol : c y ≠ c z) : G.Adj a z := by
  have haz : c a = c z := by omega
  rcases e with rfl|e
  · exact shortcut hg hc haz hab.1 hyz.1
  rcases hc a z haz with rfl|h|h
  · exact False.elim (((short_free_iff G).mp hg).2.2 a b y hab.1 e hyz.1)
  · exact h
  · by_cases ha : c a = 0
    · have sq : Cross G c a b y z :=
        ⟨ha, by omega, by omega, by omega, hab.1, e, hyz.1, h⟩
      exact False.elim ((hf _ _ _ _ sq).elim hab.2 hyz.2)
    · have sq : Cross G c y z a b :=
        ⟨by omega, by omega, by omega, by omega, hyz.1, h, hab.1, e⟩
      exact False.elim ((hf _ _ _ _ sq).elim hyz.2 hab.2)

omit [Fintype V] in
private lemma before_extend (hg : short G) (hc : splitInto G c) (hf : covered G c F)
    {x y z : V} (hxy : before G c F x y) (hyz : (deleteArcs G F).Adj y z) :
    before G c F x z := by
  rcases hxy with ⟨he,ha⟩ | ⟨a,b,hxa,hx,hab,e,hby,hb⟩
  · by_cases h : c y = c z
    · exact Or.inl ⟨he.trans h, shortcut hg hc (he.trans h) ha hyz.1⟩
    · exact Or.inr ⟨y,z,he,Or.inr ha,h,hyz,rfl,Or.inl rfl⟩
  · by_cases h : c y = c z
    · refine Or.inr ⟨a,b,hxa,hx,hab,e,hby.trans h,Or.inr ?_⟩
      rcases hb with rfl|hb
      · exact hyz.1
      · exact shortcut hg hc (hby.trans h) hb hyz.1
    · have haz := return_arc hg hc hf e hab hby hb hyz h
      have he : c x = c z := by omega
      refine Or.inl ⟨he,?_⟩
      rcases hx with rfl|hx
      · exact haz
      · exact shortcut hg hc he hx haz

private lemma feedback (hg : short G) (hc : splitInto G c) (hf : covered G c F) :
    ∀ (m : ℕ) (v : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) v := by
  let P (y : V) := univ.filter fun x => before G c F x y
  apply acyclic_of_rank (G := deleteArcs G F) (fun y => (P y).card)
  intro y z e
  apply card_lt_card
  constructor
  · intro x hx
    exact mem_filter.mpr ⟨mem_univ _,before_extend hg hc hf (mem_filter.mp hx).2 e⟩
  · intro sub
    have h : y ∈ P z := by
      refine mem_filter.mpr ⟨mem_univ _,?_⟩
      by_cases h : c y = c z
      · exact Or.inl ⟨h,e.1⟩
      · exact Or.inr ⟨y,z,rfl,Or.inl rfl,h,e,rfl,Or.inl rfl⟩
    rcases (mem_filter.mp (sub h)).2 with ⟨_,loop⟩ | ⟨a,b,h₁,_,h₂,_,h₃,_⟩
    · exact ((short_free_iff G).mp hg).1 _ loop
    · exact h₂ (h₁.symm.trans h₃.symm)

/-- The two-clique conclusion uses only the short-cycle exclusion. -/
private lemma two_cliques [DecidableEq V] [DecidableRel G.Adj]
    (hg : short G) (hc : splitInto G c) :
    ∃ F : Finset (V × V), (∀ p ∈ F, G.Adj p.1 p.2 ∧ c p.1 ≠ c p.2) ∧
      (∀ (m : ℕ) (v : Fin m → V), ¬ IsDirectedCycle (deleteArcs G F) v) ∧
      4 * F.card ≤ orderedNonEdges G := by
  let r := fun a b : V × V => Cross G c a.1 a.2 b.1 b.2
  obtain ⟨S,d,f,hs,hf,hr,hb⟩ := cover_match r
  let F := S.filter (fun e => G.Adj e.1 e.2 ∧ c e.1 ≠ c e.2)
  have hcov : covered G c F := by
    intro i j k l q
    rcases hs (i,j) (k,l) q with h|h
    · exact Or.inl (mem_filter.mpr ⟨h,q.ij,by simp [q.ci,q.cj]⟩)
    · exact Or.inr (mem_filter.mpr ⟨h,q.kl,by simp [q.ck,q.cl]⟩)
  refine ⟨F,fun _ hx => (mem_filter.mp hx).2,feedback hg hc hcov,?_⟩
  have hup : supported G c (units f) := by
    intro i j k l h
    exact hr (i,j) (k,l) (by by_contra e; simp [units,e] at h)
  obtain ⟨he,hl⟩ := unit_entropy hf
  exact (Nat.mul_le_mul_left 4 ((card_filter_le S _).trans hb)).trans
    (matching_bound hg hc (unit_nonneg f) hup _ he hl)

end
end TwoClique

theorem OMA.solution : OMA.R_opg_non_edges_vs_feedback_edge_sets_in_digraphs_R2_H2_R1.H1 := by
  intro V _ _ G _ hg _ _ _ color
  apply TwoClique.two_cliques (G:=G) (c:=color) hg
  intro x y hx
  by_contra! hn
  apply color.valid _ hx
  exact ⟨hn.1,fun h => h.2.elim hn.2.1 hn.2.2⟩

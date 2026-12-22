import OMAReductions.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1
import Mathlib

-- Credit: @longvvy

/-!
# Monochromatic paths to a bounded set in a semicomplete digraph

Following the density argument of Bousquet, Lochet and Thomassé
(arXiv:1703.08123), we keep a probability distribution for each color
already encountered on a branch. Sion's theorem supplies distributions
on the current vertex sets. When a color recurs, a greedy weighted cover
replaces random sampling. We work with paths in the original digraph
throughout, even when the set of starting vertices has shrunk.
-/

namespace MonoCover

open Finset
open scoped Classical

noncomputable section

private def bit (P : Prop) : ℝ := if P then 1 else 0

private lemma bit_nonneg (P : Prop) : 0 ≤ bit P := by
  unfold bit
  split <;> norm_num

variable {X Y : Type} [Fintype X] [Fintype Y]

private def mass (p : X → ℝ) (P : X → Prop) : ℝ :=
  ∑ x, p x * bit (P x)

private def game (A : X → X → ℝ) (p q : X → ℝ) : ℝ :=
  ∑ x, p x * ∑ y, q y * A x y

/-- Sampling the two endpoints independently in either order counts
at least one direction of each pair, including the diagonal. -/
private lemma self_game (A : X → X → ℝ) (hA : ∀ x y, 1 ≤ A x y + A y x)
    {p : X → ℝ} (hp : p ∈ stdSimplex ℝ X) : 1 / 2 ≤ game A p p := by
  have swap : game A p p = ∑ x, ∑ y, p x * p y * A y x := by
    unfold game
    rw [sum_comm (s := univ) (t := univ) (f := fun x y => p x * p y * A y x)]
    simp only [mul_sum]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  have h : 1 ≤ game A p p + game A p p := by
    calc
      1 = ∑ x, ∑ y, p x * p y := by simp_rw [← mul_sum, hp.2, mul_one, hp.2]
      _ ≤ ∑ x, ∑ y, (p x * (p y * A x y) + p x * p y * A y x) := by
        refine sum_le_sum fun x _ => sum_le_sum fun y _ => ?_
        nlinarith [mul_le_mul_of_nonneg_left (hA x y) (mul_nonneg (hp.1 x) (hp.1 y))]
      _ = game A p p + game A p p := by
        conv_rhs => rhs; rw [swap]
        simp only [sum_add_distrib, game, mul_sum]
  linarith

private lemma mixed_strategy [Nonempty X] (A : X → X → ℝ)
    (hA : ∀ x y, 1 ≤ A x y + A y x) :
    ∃ q ∈ stdSimplex ℝ X, ∀ x, 1 / 2 ≤ ∑ y, q y * A x y := by
  have ne : (stdSimplex ℝ X).Nonempty :=
    ⟨_, ite_eq_mem_stdSimplex ℝ (Classical.arbitrary X)⟩
  have cv := convex_stdSimplex ℝ X
  have cp := isCompact_stdSimplex ℝ X
  have left (q : X → ℝ) : ConvexOn ℝ (stdSimplex ℝ X) (fun p => game A p q) := by
    refine ⟨cv, fun p _ r _ a b _ _ _ => le_of_eq ?_⟩
    simp only [game, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_assoc,
      sum_add_distrib, mul_sum]
  have right (p : X → ℝ) : ConcaveOn ℝ (stdSimplex ℝ X) (game A p) := by
    refine ⟨cv, fun q _ r _ a b _ _ _ => le_of_eq ?_⟩
    simp only [game, Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, mul_add,
      sum_add_distrib, mul_sum]
    congr 1 <;> exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by ring
  obtain ⟨a, ha, q, hq, h⟩ := Sion.exists_isSaddlePointOn (f := game A) ne cv cp
    (fun q _ => ContinuousOn.lowerSemicontinuousOn (by unfold game; fun_prop))
    (fun q _ => (left q).quasiconvexOn) cv ne cp
    (fun p _ => ContinuousOn.upperSemicontinuousOn (by unfold game; fun_prop))
    (fun p _ => (right p).quasiconcaveOn)
  refine ⟨q, hq, fun x => ?_⟩
  have hx := (self_game A hA ha).trans (h _ (ite_eq_mem_stdSimplex ℝ x) a ha)
  simpa [game, ite_mul] using hx

variable {k : ℕ} {d : ℝ}

/-- Each row can choose a color in which it reaches mass at least d. -/
private lemma dense_colors [Nonempty X] (R : Fin k → X → X → Prop)
    (hR : ∀ x y, (∃ c, R c x y) ∨ ∃ c, R c y x)
    (hk : 0 < k) (hd : (k : ℝ) * d = 1 / 2) :
    ∃ p ∈ stdSimplex ℝ X, ∀ x, ∃ c, d ≤ mass p (R c x) := by
  let A := fun x y => ∑ c, bit (R c x y)
  have pos (x y) : 0 ≤ A x y := sum_nonneg fun _ _ => bit_nonneg _
  have one (x y) (h : ∃ c, R c x y) : 1 ≤ A x y := by
    obtain ⟨c, hc⟩ := h
    calc
      1 = bit (R c x y) := by simp [bit, hc]
      _ ≤ A x y := single_le_sum (f := fun i => bit (R i x y))
        (fun _ _ => bit_nonneg _) (mem_univ c)
  have hA (x y) : 1 ≤ A x y + A y x := by
    rcases hR x y with h | h
    · exact (one x y h).trans (le_add_of_nonneg_right (pos y x))
    · exact (one y x h).trans (le_add_of_nonneg_left (pos x y))
  obtain ⟨p, hp, h⟩ := mixed_strategy A hA
  refine ⟨p, hp, fun x => ?_⟩
  have hl : ∑ _ : Fin k, d ≤ ∑ c, mass p (R c x) := by
    calc
      ∑ _ : Fin k, d = 1 / 2 := by simpa using hd
      _ ≤ ∑ y, p y * A x y := h x
      _ = ∑ c, mass p (R c x) := by simp only [A, mass, mul_sum]; rw [sum_comm]
  have : NeZero k := ⟨hk.ne'⟩
  obtain ⟨c, _, hc⟩ := exists_le_of_sum_le univ_nonempty hl
  exact ⟨c, hc⟩

/-- If the as yet uncovered rows have mass at least d, some column
covers at least d² of their mass. Average over columns with weights q. -/
private lemma gain (R : X → Y → Prop) {p : X → ℝ} {q : Y → ℝ}
    (hp : p ∈ stdSimplex ℝ X) (hq : q ∈ stdSimplex ℝ Y)
    (hd : 0 < d) (hR : ∀ x, d ≤ mass q (R x))
    (P : X → Prop) (hP : d ≤ mass p P) :
    ∃ y, d ^ 2 ≤ mass p (fun x => P x ∧ R x y) := by
  let g := fun y => mass p (fun x => P x ∧ R x y)
  have avg : d ^ 2 ≤ ∑ y, q y * g y := by
    calc
      d ^ 2 ≤ mass p P * d := by rw [sq]; exact mul_le_mul_of_nonneg_right hP hd.le
      _ ≤ ∑ x, (p x * bit (P x)) * mass q (R x) := by
        rw [mass, sum_mul]
        exact sum_le_sum fun x _ =>
          mul_le_mul_of_nonneg_left (hR x) (mul_nonneg (hp.1 x) (bit_nonneg _))
      _ = ∑ y, q y * g y := by
        simp only [mass, g, mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun y _ => sum_congr rfl fun x _ => ?_
        by_cases h : P x <;> simp [bit, h, mul_comm]
  have ne : (univ : Finset Y).Nonempty := by
    by_contra! h
    have e := hq.2
    rw [h, sum_empty] at e
    exact zero_ne_one e
  obtain ⟨y, _, hy⟩ := exists_max_image univ g ne
  refine ⟨y, avg.trans ?_⟩
  calc
    ∑ z, q z * g z ≤ ∑ z, q z * g y :=
      sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hy z hz) (hq.1 z)
    _ = g y := by rw [← sum_mul, hq.2, one_mul]

private def missed (R : X → Y → Prop) (S : Finset Y) (x : X) : Prop :=
  ∀ y ∈ S, ¬ R x y

omit [Fintype Y] in
private lemma split_mass (R : X → Y → Prop) (p : X → ℝ) (S : Finset Y) (y : Y) :
    mass p (missed R (insert y S)) + mass p (fun x => missed R S x ∧ R x y) =
      mass p (missed R S) := by
  unfold mass
  rw [← sum_add_distrib]
  refine sum_congr rfl fun x _ => ?_
  have he : missed R (insert y S) x ↔ ¬ R x y ∧ missed R S x := by
    simp [missed]
  by_cases h : R x y <;> simp [bit, he, h]

/-- Greedily choose columns. After n steps either we have finished,
or at least n d² of the original mass has already been covered. -/
private lemma greedy (R : X → Y → Prop) {p : X → ℝ} {q : Y → ℝ}
    (hp : p ∈ stdSimplex ℝ X) (hq : q ∈ stdSimplex ℝ Y)
    (hd : 0 < d) (hR : ∀ x, d ≤ mass q (R x))
    {b : ℕ} (hb : 1 < (b : ℝ) * d ^ 2) :
    ∃ S : Finset Y, S.card ≤ b ∧ mass p (missed R S) < d := by
  have step (n : ℕ) : ∃ S : Finset Y, S.card ≤ n ∧
      (mass p (missed R S) < d ∨ mass p (missed R S) + n * d ^ 2 ≤ 1) := by
    induction n with
    | zero =>
      refine ⟨∅, le_rfl, Or.inr ?_⟩
      simp [mass, bit, missed, hp.2]
    | succ n ih =>
      obtain ⟨S, hs, hh⟩ := ih
      by_cases h : mass p (missed R S) < d
      · exact ⟨S, hs.trans n.le_succ, Or.inl h⟩
      obtain ⟨y, hy⟩ := gain R hp hq hd hR _ (le_of_not_gt h)
      refine ⟨insert y S, (card_insert_le _ _).trans (Nat.succ_le_succ hs), Or.inr ?_⟩
      rw [Nat.cast_succ]
      linarith [hh.resolve_left h, split_mass R p S y]
  obtain ⟨S, hs, hh⟩ := step b
  refine ⟨S, hs, hh.resolve_right ?_⟩
  have hm : 0 ≤ mass p (missed R S) :=
    sum_nonneg fun x _ => mul_nonneg (hp.1 x) (bit_nonneg _)
  linarith

variable {V : Type} {b : ℕ}

/-- A distribution saved at the first occurrence of a color can be
used on any later subset of the corresponding rows. -/
private def dense (R : V → V → Prop) (d : ℝ) (W : Finset V) : Prop :=
  ∃ U : Finset V, ∃ q ∈ stdSimplex ℝ U, ∀ x ∈ W, d ≤ mass q (fun y => R x y)

private lemma repeat_color (R : V → V → Prop)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hd : 0 < d) (hb : 1 < (b : ℝ) * d ^ 2)
    {W : Finset V} (old : dense R d W)
    {p : W → ℝ} (hp : p ∈ stdSimplex ℝ W) :
    ∃ S : Finset V, S.card ≤ b ∧ ∀ x : V,
      d ≤ mass p (fun y => R x y) → ∃ z ∈ S, R x z := by
  obtain ⟨U, q, hq, hu⟩ := old
  let T : W → U → Prop := fun x y => R x y
  obtain ⟨S, hs, hm⟩ := greedy T hp hq hd (fun x => hu x x.property) hb
  refine ⟨S.image Subtype.val, card_image_le.trans hs, fun x hx => ?_⟩
  by_contra! h
  apply hm.not_ge
  refine hx.trans (sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (hp.1 y))
  by_cases hy : R x y
  · have hy' : missed T S y := fun z hz hyz =>
      h z (mem_image_of_mem Subtype.val hz) (htrans x y z hy hyz)
    simp [bit, hy, hy']
  · simpa [bit, hy] using bit_nonneg (missed T S y)

private def budget (k b : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => k * (b + budget k b n)

private def reaches (R : Fin k → V → V → Prop) (S : Finset V) (x : V) : Prop :=
  ∃ z ∈ S, ∃ c, R c x z

/-- F consists of colors not yet used. There are fewer than n of them.
Every other color comes with a distribution from an earlier level. -/
private lemma cover (R : Fin k → V → V → Prop)
    (htrans : ∀ c x y z, R c x y → R c y z → R c x z)
    (hR : ∀ x y, (∃ c, R c x y) ∨ ∃ c, R c y x)
    (hk : 0 < k) (hd : 0 < d) (he : (k : ℝ) * d = 1 / 2)
    (hb : 1 < (b : ℝ) * d ^ 2)
    (n : ℕ) (F : Finset (Fin k)) (W : Finset V) (hf : F.card < n)
    (old : ∀ c ∉ F, dense (R c) d W) :
    ∃ S : Finset V, S.card ≤ budget k b n ∧ ∀ x ∈ W, reaches R S x := by
  induction n generalizing F W with
  | zero => omega
  | succ n ih =>
    by_cases hw : W.Nonempty
    · have : Nonempty W := hw.to_subtype
      obtain ⟨p, hp, hrow⟩ := dense_colors (fun c (x y : W) => R c x y)
        (fun x y => hR x y) hk he
      let part := fun c => W.filter fun x => d ≤ mass p (fun y => R c x y)
      have branch (c : Fin k) :
          ∃ S : Finset V, S.card ≤ b + budget k b n ∧ ∀ x ∈ part c, reaches R S x := by
        by_cases hc : c ∈ F
        · -- Descend, saving p as the distribution for c.
          have hf' : (F.erase c).card < n := by
            rw [card_erase_of_mem hc]
            have := card_pos.mpr ⟨c, hc⟩
            omega
          have old' : ∀ i ∉ F.erase c, dense (R i) d (part c) := by
            intro i hi
            by_cases e : i = c
            · subst i
              exact ⟨W, p, hp, fun _ hx => (mem_filter.mp hx).2⟩
            obtain ⟨U, q, hq, hu⟩ := old i (fun hi' => hi (mem_erase.mpr ⟨e, hi'⟩))
            exact ⟨U, q, hq, fun x hx => hu x (mem_filter.mp hx).1⟩
          obtain ⟨S, hs, hS⟩ := ih (F.erase c) (part c) hf' old'
          exact ⟨S, hs.trans (Nat.le_add_left _ _), hS⟩
        · -- The old and new distributions can be joined in color c.
          obtain ⟨S, hs, hS⟩ := repeat_color (R c) (htrans c) hd hb (old c hc) hp
          refine ⟨S, hs.trans (Nat.le_add_right _ _), fun x hx => ?_⟩
          obtain ⟨z, hz, hxz⟩ := hS x (mem_filter.mp hx).2
          exact ⟨z, hz, c, hxz⟩
      choose S hs hS using branch
      refine ⟨univ.biUnion S, card_biUnion_le.trans ?_, fun x hx => ?_⟩
      · calc
          ∑ c, (S c).card ≤ ∑ _ : Fin k, (b + budget k b n) :=
            sum_le_sum fun c _ => hs c
          _ = budget k b (n + 1) := by simp [budget]
      · obtain ⟨c, hc⟩ := hrow ⟨x, hx⟩
        obtain ⟨z, hz, h⟩ := hS c x (mem_filter.mpr ⟨hx, hc⟩)
        exact ⟨z, mem_biUnion.mpr ⟨c, mem_univ c, hz⟩, h⟩
    · exact ⟨∅, Nat.zero_le _, fun x hx => (hw ⟨x, hx⟩).elim⟩

end
end MonoCover

open MonoCover Finset

theorem OMA.solution :
    OMA.R_opg_monochromatoc_reachability_in_arc_colored_digraphs_R3_H2_R1.H1 := by
  classical
  intro k hk
  have hk' : 0 < k := by omega
  let d : ℝ := 1 / (2 * (k : ℝ))
  let b := (2 * k) ^ 2 + 1
  have hd : 0 < d := by unfold d; positivity
  have he : (k : ℝ) * d = 1 / 2 := by
    unfold d
    field_simp
  have hb : 1 < (b : ℝ) * d ^ 2 := by
    have h : (2 * (k : ℝ)) ^ 2 * d ^ 2 = 1 := by
      rw [← mul_pow, mul_assoc, show 2 * ((k : ℝ) * d) = 1 by rw [he]; norm_num]
      norm_num
    unfold b
    push_cast
    linarith [sq_pos_of_pos hd]
  refine ⟨budget k b (k + 1), ?_⟩
  intro V _ G col hsemi _
  let R := fun c : Fin k => Relation.ReflTransGen (fun x y => G.Adj x y ∧ col x y = c)
  have total (x y : V) : (∃ c, R c x y) ∨ ∃ c, R c y x := by
    by_cases h : x = y
    · subst y
      exact Or.inl ⟨col x x, .refl⟩
    rcases hsemi x y h with hxy | hyx
    · exact Or.inl ⟨col x y, .single ⟨hxy, rfl⟩⟩
    · exact Or.inr ⟨col y x, .single ⟨hyx, rfl⟩⟩
  obtain ⟨S, hs, hS⟩ := cover R (fun _ _ _ _ h g => h.trans g) total hk' hd he hb
    (k + 1) univ univ (by simp) (by simp)
  -- Give each selected vertex its own index. Unused indices have empty fibers.
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (α := ↥S) (β := Fin (budget k b (k + 1))) (by simpa using hs)
  let I := fun i => {v : V | ∃ z : S, e z = i ∧ z.val = v}
  have mem (z : V) (hz : z ∈ S) : z ∈ ⋃ i, I i :=
    Set.mem_iUnion.mpr ⟨e ⟨z, hz⟩, ⟨z, hz⟩, rfl, rfl⟩
  refine ⟨I, fun i u hu v hv hne => ?_, fun v => ?_⟩
  · obtain ⟨x, hx, rfl⟩ := hu
    obtain ⟨y, hy, rfl⟩ := hv
    exact (hne (congrArg Subtype.val (e.injective (hx.trans hy.symm)))).elim
  · obtain ⟨z, hz, c, path⟩ := hS v (mem_univ v)
    rcases Relation.reflTransGen_iff_eq_or_transGen.mp path with rfl | walk
    · exact Or.inl (mem _ hz)
    · exact Or.inr ⟨z, mem z hz, c, walk⟩

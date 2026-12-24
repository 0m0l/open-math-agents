import OMAReductions.R_mo_513417_R1_H2_R1_H2_R1_H2_R1
import Mathlib

/-!
Exactly two nonzero slices, say `u = f p` and `v = f r`, and `q = p ^^^ r`.

* The matrix splits into two 2x2 blocks, so in characteristic two
  `det M = Delta * Delta'` with `Delta = D_0 u * D_q u + D_0 v * D_q v` and
  `Delta' = D_e u * D_e' u + D_e v * D_e' v`, where `{e, e'}` is the complement of `{0, q}`
  (lemmas `detc01`, ..., `detc23`, one for each pair).
* Let `s` be the coordinate fixed by `D_q`; `D_e` and `D_e'` negate it.  By the parity table,
  `x s` is even on the support of one slice and odd on the support of the other.
* `TopAt l g a` says that `a` is the largest value of the additive function `l` on the support
  of `g`.  It is multiplicative (`topAt_mul`, by unique sums in `Fin 3 → ℤ`), and a sum of two
  elements with different top values has the larger one as top value (`topAt_add`).
* Hence the largest and the smallest `s`-level of `Delta` are `2 * max` and `2 * min` of the
  levels of the slices, they differ by the parity condition, and `Delta * Delta'` has two
  terms with opposite nonzero `s`-coordinates (`core`).

The hypotheses on the total support size (odd, between 11 and 20) are not used.
-/

namespace LTSTwoSlice

/-- The Laurent polynomial ring over the field with two elements. -/
abbrev LR : Type := AddMonoidAlgebra (ZMod 2) (Fin 3 → ℤ)

/-- The sign twist of the reduction. -/
def Dtw (i : Fin 4) (x : Fin 3 → ℤ) : Fin 3 → ℤ :=
  fun k => if i = 0 ∨ i.val = k.val + 1 then x k else -x k

lemma Dtw_invol (i : Fin 4) (x : Fin 3 → ℤ) : Dtw i (Dtw i x) = x := by
  funext k
  by_cases h : i = 0 ∨ i.val = k.val + 1 <;> simp [Dtw, h]

lemma Dtw_inj (i : Fin 4) : Function.Injective (Dtw i) := by
  intro a b hab
  have h := congrArg (Dtw i) hab
  rwa [Dtw_invol, Dtw_invol] at h

lemma Dtw_fix (i : Fin 4) (s : Fin 3) (h : i = 0 ∨ i.val = s.val + 1) (x : Fin 3 → ℤ) :
    Dtw i x s = x s := if_pos h

lemma Dtw_neg (i : Fin 4) (s : Fin 3) (h : ¬ (i = 0 ∨ i.val = s.val + 1)) (x : Fin 3 → ℤ) :
    Dtw i x s = -x s := if_neg h

/-- The level function: coordinate `s`. -/
def lp (s : Fin 3) (x : Fin 3 → ℤ) : ℤ := x s

/-- The opposite level function. -/
def lm (s : Fin 3) (x : Fin 3 → ℤ) : ℤ := -x s

lemma lp_add (s : Fin 3) (x y : Fin 3 → ℤ) : lp s (x + y) = lp s x + lp s y := rfl

lemma lm_add (s : Fin 3) (x y : Fin 3 → ℤ) : lm s (x + y) = lm s x + lm s y :=
  neg_add (x s) (y s)

/-- `a` is the largest value of `l` on the support of `g`. -/
def TopAt (l : (Fin 3 → ℤ) → ℤ) (g : LR) (a : ℤ) : Prop :=
  (∀ x ∈ g.coeff.support, l x ≤ a) ∧ ∃ x ∈ g.coeff.support, l x = a

lemma topAt_exists (l : (Fin 3 → ℤ) → ℤ) {g : LR} (hg : g ≠ 0) : ∃ a, TopAt l g a := by
  have hne : g.coeff.support.Nonempty :=
    Finsupp.support_nonempty_iff.mpr fun h => hg (AddMonoidAlgebra.coeff_injective h)
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image g.coeff.support l hne
  exact ⟨l x, hmax, x, hx, rfl⟩

lemma topAt_mul {l : (Fin 3 → ℤ) → ℤ} (hl : ∀ x y, l (x + y) = l x + l y) {g h : LR} {a b : ℤ}
    (hg : TopAt l g a) (hh : TopAt l h b) : TopAt l (g * h) (a + b) := by
  obtain ⟨hga, xg, hxg, hxga⟩ := hg
  obtain ⟨hhb, xh, hxh, hxhb⟩ := hh
  refine ⟨?_, ?_⟩
  · intro z hz
    obtain ⟨x, hx, y, hy, rfl⟩ :=
      Finset.mem_add.mp (AddMonoidAlgebra.support_coeff_mul_subset g h hz)
    rw [hl]
    exact add_le_add (hga x hx) (hhb y hy)
  · have hS : (g.coeff.support.filter fun x => l x = a).Nonempty :=
      ⟨xg, Finset.mem_filter.mpr ⟨hxg, hxga⟩⟩
    have hT : (h.coeff.support.filter fun x => l x = b).Nonempty :=
      ⟨xh, Finset.mem_filter.mpr ⟨hxh, hxhb⟩⟩
    obtain ⟨x0, hx0, y0, hy0, hu⟩ := UniqueSums.uniqueAdd_of_nonempty hS hT
    rw [Finset.mem_filter] at hx0 hy0
    have hu' : UniqueAdd g.coeff.support h.coeff.support x0 y0 := by
      intro x y hx hy hxy
      have h1 : l x + l y = a + b := by rw [← hl, hxy, hl, hx0.2, hy0.2]
      have h2 := hga x hx
      have h3 := hhb y hy
      exact hu (Finset.mem_filter.mpr ⟨hx, by omega⟩) (Finset.mem_filter.mpr ⟨hy, by omega⟩) hxy
    refine ⟨x0 + y0, ?_, by rw [hl, hx0.2, hy0.2]⟩
    rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_mul_add_of_uniqueAdd hu']
    exact mul_ne_zero (Finsupp.mem_support_iff.mp hx0.1) (Finsupp.mem_support_iff.mp hy0.1)

lemma topAt_add {l : (Fin 3 → ℤ) → ℤ} {g h : LR} {a b : ℤ}
    (hg : TopAt l g a) (hh : TopAt l h b) (hab : a ≠ b) : TopAt l (g + h) (max a b) := by
  obtain ⟨hga, xg, hxg, hxga⟩ := hg
  obtain ⟨hhb, xh, hxh, hxhb⟩ := hh
  refine ⟨?_, ?_⟩
  · intro z hz
    rw [AddMonoidAlgebra.coeff_add] at hz
    rcases Finset.mem_union.mp (Finsupp.support_add hz) with h1 | h1
    · exact le_max_of_le_left (hga z h1)
    · exact le_max_of_le_right (hhb z h1)
  · rcases lt_or_gt_of_ne hab with hlt | hlt
    · refine ⟨xh, ?_, by rw [hxhb, max_eq_right hlt.le]⟩
      have hnot : g.coeff xh = 0 := by
        by_contra hne
        have := hga xh (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hnot, zero_add]
      exact Finsupp.mem_support_iff.mp hxh
    · refine ⟨xg, ?_, by rw [hxga, max_eq_left hlt.le]⟩
      have hnot : h.coeff xg = 0 := by
        by_contra hne
        have := hhb xg (Finsupp.mem_support_iff.mpr hne)
        omega
      rw [Finsupp.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hnot, add_zero]
      exact Finsupp.mem_support_iff.mp hxg

lemma coeff_mapDomain_eq (φ : (Fin 3 → ℤ) → (Fin 3 → ℤ)) (g : LR) :
    (AddMonoidAlgebra.mapDomain φ g).coeff = Finsupp.mapDomain φ g.coeff := rfl

lemma topAt_map {l l' : (Fin 3 → ℤ) → ℤ} {φ : (Fin 3 → ℤ) → (Fin 3 → ℤ)}
    (hφ : Function.Injective φ) (hl : ∀ x, l (φ x) = l' x) {g : LR} {a : ℤ}
    (hg : TopAt l' g a) : TopAt l (AddMonoidAlgebra.mapDomain φ g) a := by
  obtain ⟨hga, x, hx, hxa⟩ := hg
  refine ⟨?_, φ x, ?_, by rw [hl, hxa]⟩
  · intro z hz
    rw [coeff_mapDomain_eq] at hz
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp (Finsupp.mapDomain_support hz)
    rw [hl]
    exact hga y hy
  · rw [coeff_mapDomain_eq, Finsupp.mem_support_iff, Finsupp.mapDomain_apply hφ]
    exact Finsupp.mem_support_iff.mp hx

/-- The coefficient ring has characteristic two. -/
lemma neg_eq_self_LR (x : LR) : -x = x := by
  rw [neg_eq_iff_add_eq_zero]
  ext e
  simp [CharTwo.add_self_eq_zero]

/-- The two factors of the determinant: no cancellation at the extreme levels. -/
lemma core (u v : LR) (i1 i2 i3 i4 : Fin 4) (s : Fin 3)
    (hu : u ≠ 0) (hv : v ≠ 0)
    (h1 : i1 = 0 ∨ i1.val = s.val + 1) (h2 : i2 = 0 ∨ i2.val = s.val + 1)
    (h3 : ¬ (i3 = 0 ∨ i3.val = s.val + 1)) (h4 : ¬ (i4 = 0 ∨ i4.val = s.val + 1))
    (hpu : ∀ x ∈ u.coeff.support, x s % 2 = 0)
    (hpv : ∀ x ∈ v.coeff.support, x s % 2 = 1) :
    ((AddMonoidAlgebra.mapDomain (Dtw i1) u * AddMonoidAlgebra.mapDomain (Dtw i2) u
        + AddMonoidAlgebra.mapDomain (Dtw i1) v * AddMonoidAlgebra.mapDomain (Dtw i2) v)
      * (AddMonoidAlgebra.mapDomain (Dtw i3) u * AddMonoidAlgebra.mapDomain (Dtw i4) u
        + AddMonoidAlgebra.mapDomain (Dtw i3) v * AddMonoidAlgebra.mapDomain (Dtw i4) v)
      ).coeff.support.card ≠ 1 := by
  obtain ⟨au, hau⟩ := topAt_exists (lp s) hu
  obtain ⟨bu, hbu⟩ := topAt_exists (lm s) hu
  obtain ⟨av, hav⟩ := topAt_exists (lp s) hv
  obtain ⟨bv, hbv⟩ := topAt_exists (lm s) hv
  have pau : au % 2 = 0 := by
    obtain ⟨x, hx, hxa⟩ := hau.2
    have hxa' : x s = au := hxa
    have := hpu x hx
    omega
  have pbu : bu % 2 = 0 := by
    obtain ⟨x, hx, hxa⟩ := hbu.2
    have hxa' : -x s = bu := hxa
    have := hpu x hx
    omega
  have pav : av % 2 = 1 := by
    obtain ⟨x, hx, hxa⟩ := hav.2
    have hxa' : x s = av := hxa
    have := hpv x hx
    omega
  have pbv : bv % 2 = 1 := by
    obtain ⟨x, hx, hxa⟩ := hbv.2
    have hxa' : -x s = bv := hxa
    have := hpv x hx
    omega
  have hsu : 0 ≤ au + bu := by
    obtain ⟨x, hx, hxa⟩ := hbu.2
    have hxa' : -x s = bu := hxa
    have h' : x s ≤ au := hau.1 x hx
    omega
  have hsv : 0 ≤ av + bv := by
    obtain ⟨x, hx, hxa⟩ := hbv.2
    have hxa' : -x s = bv := hxa
    have h' : x s ≤ av := hav.1 x hx
    omega
  -- the four twists, on both level functions
  have f1 : ∀ x, lp s (Dtw i1 x) = lp s x := fun x => Dtw_fix i1 s h1 x
  have f2 : ∀ x, lp s (Dtw i2 x) = lp s x := fun x => Dtw_fix i2 s h2 x
  have f3 : ∀ x, lp s (Dtw i3 x) = lm s x := fun x => Dtw_neg i3 s h3 x
  have f4 : ∀ x, lp s (Dtw i4 x) = lm s x := fun x => Dtw_neg i4 s h4 x
  have n1 : ∀ x, lm s (Dtw i1 x) = lm s x := fun x => congrArg Neg.neg (Dtw_fix i1 s h1 x)
  have n2 : ∀ x, lm s (Dtw i2 x) = lm s x := fun x => congrArg Neg.neg (Dtw_fix i2 s h2 x)
  have n3 : ∀ x, lm s (Dtw i3 x) = lp s x :=
    fun x => (congrArg Neg.neg (Dtw_neg i3 s h3 x)).trans (neg_neg (x s))
  have n4 : ∀ x, lm s (Dtw i4 x) = lp s x :=
    fun x => (congrArg Neg.neg (Dtw_neg i4 s h4 x)).trans (neg_neg (x s))
  -- first factor: top level under `lp s`, top level under `lm s`
  have A1 := topAt_add
    (topAt_mul (lp_add s) (topAt_map (l := lp s) (l' := lp s) (Dtw_inj i1) f1 hau)
      (topAt_map (l := lp s) (l' := lp s) (Dtw_inj i2) f2 hau))
    (topAt_mul (lp_add s) (topAt_map (l := lp s) (l' := lp s) (Dtw_inj i1) f1 hav)
      (topAt_map (l := lp s) (l' := lp s) (Dtw_inj i2) f2 hav))
    (by omega)
  have B1 := topAt_add
    (topAt_mul (lm_add s) (topAt_map (l := lm s) (l' := lm s) (Dtw_inj i1) n1 hbu)
      (topAt_map (l := lm s) (l' := lm s) (Dtw_inj i2) n2 hbu))
    (topAt_mul (lm_add s) (topAt_map (l := lm s) (l' := lm s) (Dtw_inj i1) n1 hbv)
      (topAt_map (l := lm s) (l' := lm s) (Dtw_inj i2) n2 hbv))
    (by omega)
  -- second factor
  have A2 := topAt_add
    (topAt_mul (lp_add s) (topAt_map (l := lp s) (l' := lm s) (Dtw_inj i3) f3 hbu)
      (topAt_map (l := lp s) (l' := lm s) (Dtw_inj i4) f4 hbu))
    (topAt_mul (lp_add s) (topAt_map (l := lp s) (l' := lm s) (Dtw_inj i3) f3 hbv)
      (topAt_map (l := lp s) (l' := lm s) (Dtw_inj i4) f4 hbv))
    (by omega)
  have B2 := topAt_add
    (topAt_mul (lm_add s) (topAt_map (l := lm s) (l' := lp s) (Dtw_inj i3) n3 hau)
      (topAt_map (l := lm s) (l' := lp s) (Dtw_inj i4) n4 hau))
    (topAt_mul (lm_add s) (topAt_map (l := lm s) (l' := lp s) (Dtw_inj i3) n3 hav)
      (topAt_map (l := lm s) (l' := lp s) (Dtw_inj i4) n4 hav))
    (by omega)
  obtain ⟨-, z1, hz1, e1⟩ := topAt_mul (lp_add s) A1 A2
  obtain ⟨-, z2, hz2, e2⟩ := topAt_mul (lm_add s) B1 B2
  have e1' : z1 s = max (au + au) (av + av) + max (bu + bu) (bv + bv) := e1
  have e2' : -z2 s = max (bu + bu) (bv + bv) + max (au + au) (av + av) := e2
  have hne : z1 ≠ z2 := by
    intro h
    rw [h] at e1'
    omega
  have hcard := Finset.one_lt_card.mpr ⟨z1, hz1, z2, hz2, hne⟩
  omega

/-- Laplace expansion of a 4x4 determinant. -/
lemma det4 {S : Type*} [CommRing S] (a b c d e f g h i j k l m n o p : S) :
    Matrix.det !![a, b, c, d; e, f, g, h; i, j, k, l; m, n, o, p] =
      a * (f * (k * p - l * o) - g * (j * p - l * n) + h * (j * o - k * n))
      - b * (e * (k * p - l * o) - g * (i * p - l * m) + h * (i * o - k * m))
      + c * (e * (j * p - l * n) - f * (i * p - l * m) + h * (i * n - j * m))
      - d * (e * (j * o - k * n) - f * (i * o - k * m) + g * (i * n - j * m)) := by
  have s1 : Fin.succAbove (1 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s2 : Fin.succAbove (2 : Fin 4) (2 : Fin 3) = 3 := by decide
  have s3 : Fin.succAbove (3 : Fin 4) (2 : Fin 3) = 2 := by decide
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, s1, s2, s3]
  ring

lemma M_explicit (g : Fin 4 → Fin 4 → LR) :
    (Matrix.of fun i j => g i (i ^^^ j)) =
      !![g 0 0, g 0 1, g 0 2, g 0 3; g 1 1, g 1 0, g 1 3, g 1 2;
         g 2 2, g 2 3, g 2 0, g 2 1; g 3 3, g 3 2, g 3 1, g 3 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

lemma detc01 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 2 = 0) (hd : ∀ i, g i 3 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 0 * g 1 0 + g 0 1 * g 1 1) * (g 2 0 * g 3 0 + g 2 1 * g 3 1) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

lemma detc02 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 1 = 0) (hd : ∀ i, g i 3 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 0 * g 2 0 + g 0 2 * g 2 2) * (g 1 0 * g 3 0 + g 1 2 * g 3 2) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

lemma detc03 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 1 = 0) (hd : ∀ i, g i 2 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 0 * g 3 0 + g 0 3 * g 3 3) * (g 1 0 * g 2 0 + g 1 3 * g 2 3) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

lemma detc12 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 0 = 0) (hd : ∀ i, g i 3 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 1 * g 3 1 + g 0 2 * g 3 2) * (g 1 1 * g 2 1 + g 1 2 * g 2 2) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

lemma detc13 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 0 = 0) (hd : ∀ i, g i 2 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 1 * g 2 1 + g 0 3 * g 2 3) * (g 1 1 * g 3 1 + g 1 3 * g 3 3) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

lemma detc23 (g : Fin 4 → Fin 4 → LR) (hc : ∀ i, g i 0 = 0) (hd : ∀ i, g i 1 = 0) :
    (Matrix.of fun i j => g i (i ^^^ j)).det =
      (g 0 2 * g 1 2 + g 0 3 * g 1 3) * (g 2 2 * g 3 2 + g 2 3 * g 3 3) := by
  rw [M_explicit, det4]
  simp only [hc, hd, sub_eq_add_neg, neg_eq_self_LR]
  ring

/-- One case: slices `p` and `r` are the nonzero ones and the determinant has been factored. -/
lemma caseG (f : Fin 4 → LR) (p r i2 i3 i4 : Fin 4) (s : Fin 3)
    (hp : f p ≠ 0) (hr : f r ≠ 0)
    (h2 : i2.val = s.val + 1)
    (h3 : ¬ (i3 = 0 ∨ i3.val = s.val + 1)) (h4 : ¬ (i4 = 0 ∨ i4.val = s.val + 1))
    (hpp : ∀ x ∈ (f p).coeff.support, x s % 2 = 0)
    (hpr : ∀ x ∈ (f r).coeff.support, x s % 2 = 1)
    (hdet : (Matrix.of fun i j => AddMonoidAlgebra.mapDomain (Dtw i) (f (i ^^^ j))).det =
      (AddMonoidAlgebra.mapDomain (Dtw 0) (f p) * AddMonoidAlgebra.mapDomain (Dtw i2) (f p)
        + AddMonoidAlgebra.mapDomain (Dtw 0) (f r) * AddMonoidAlgebra.mapDomain (Dtw i2) (f r))
      * (AddMonoidAlgebra.mapDomain (Dtw i3) (f p) * AddMonoidAlgebra.mapDomain (Dtw i4) (f p)
        + AddMonoidAlgebra.mapDomain (Dtw i3) (f r) * AddMonoidAlgebra.mapDomain (Dtw i4) (f r))) :
    (Matrix.of fun i j =>
      AddMonoidAlgebra.mapDomain (Dtw i) (f (i ^^^ j))).det.coeff.support.card ≠ 1 := by
  rw [hdet]
  exact core (f p) (f r) 0 i2 i3 i4 s hp hr (Or.inl rfl) (Or.inr h2) h3 h4 hpp hpr

lemma slice_zero_or (g : LR) : (g = 0 ∧ min 1 g.coeff.support.card = 0) ∨
    (g ≠ 0 ∧ min 1 g.coeff.support.card = 1) := by
  by_cases h : g = 0
  · left
    refine ⟨h, ?_⟩
    subst h
    simp
  · right
    refine ⟨h, ?_⟩
    have hpos : 0 < g.coeff.support.card :=
      Finset.card_pos.mpr (Finsupp.support_nonempty_iff.mpr
        fun h' => h (AddMonoidAlgebra.coeff_injective h'))
    omega

/-- Exactly two nonzero slices: the six possibilities. -/
lemma two_slices (f : Fin 4 → LR) (hnz : (∑ i, min 1 (f i).coeff.support.card) = 2) :
    (f 0 ≠ 0 ∧ f 1 ≠ 0 ∧ f 2 = 0 ∧ f 3 = 0) ∨ (f 0 ≠ 0 ∧ f 2 ≠ 0 ∧ f 1 = 0 ∧ f 3 = 0) ∨
    (f 0 ≠ 0 ∧ f 3 ≠ 0 ∧ f 1 = 0 ∧ f 2 = 0) ∨ (f 1 ≠ 0 ∧ f 2 ≠ 0 ∧ f 0 = 0 ∧ f 3 = 0) ∨
    (f 1 ≠ 0 ∧ f 3 ≠ 0 ∧ f 0 = 0 ∧ f 2 = 0) ∨ (f 2 ≠ 0 ∧ f 3 ≠ 0 ∧ f 0 = 0 ∧ f 1 = 0) := by
  rw [Fin.sum_univ_four] at hnz
  rcases slice_zero_or (f 0) with ⟨h0, m0⟩ | ⟨h0, m0⟩ <;>
    rcases slice_zero_or (f 1) with ⟨h1, m1⟩ | ⟨h1, m1⟩ <;>
    rcases slice_zero_or (f 2) with ⟨h2, m2⟩ | ⟨h2, m2⟩ <;>
    rcases slice_zero_or (f 3) with ⟨h3, m3⟩ | ⟨h3, m3⟩ <;>
    first
      | omega
      | exact Or.inl ⟨h0, h1, h2, h3⟩
      | exact Or.inr (Or.inl ⟨h0, h2, h1, h3⟩)
      | exact Or.inr (Or.inr (Or.inl ⟨h0, h3, h1, h2⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h2, h0, h3⟩)))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h1, h3, h0, h2⟩))))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h3, h0, h1⟩))))

theorem two_slice_card_ne_one (f : Fin 4 → LR)
    (hpar : ∀ i x, x ∈ (f i).coeff.support → ∀ k,
      x k % 2 = (![![0, 0, 0], ![1, 0, 0], ![0, 1, 1], ![1, 1, 1]] : Fin 4 → Fin 3 → ℤ) i k)
    (hnz : (∑ i, min 1 (f i).coeff.support.card) = 2) :
    (Matrix.of fun i j =>
      AddMonoidAlgebra.mapDomain (Dtw i) (f (i ^^^ j))).det.coeff.support.card ≠ 1 := by
  rcases two_slices f hnz with ⟨h0, h1, h2, h3⟩ | ⟨h0, h2, h1, h3⟩ | ⟨h0, h3, h1, h2⟩ |
    ⟨h1, h2, h0, h3⟩ | ⟨h1, h3, h0, h2⟩ | ⟨h2, h3, h0, h1⟩
  · exact caseG f 0 1 1 2 3 0 h0 h1 (by decide) (by decide) (by decide)
      (fun x hx => hpar 0 x hx 0) (fun x hx => hpar 1 x hx 0)
      (detc01 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h2]) (fun i => by simp [h3]))
  · exact caseG f 0 2 2 1 3 1 h0 h2 (by decide) (by decide) (by decide)
      (fun x hx => hpar 0 x hx 1) (fun x hx => hpar 2 x hx 1)
      (detc02 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h1]) (fun i => by simp [h3]))
  · exact caseG f 0 3 3 1 2 2 h0 h3 (by decide) (by decide) (by decide)
      (fun x hx => hpar 0 x hx 2) (fun x hx => hpar 3 x hx 2)
      (detc03 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h1]) (fun i => by simp [h2]))
  · exact caseG f 1 2 3 1 2 2 h1 h2 (by decide) (by decide) (by decide)
      (fun x hx => hpar 1 x hx 2) (fun x hx => hpar 2 x hx 2)
      (detc12 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h0]) (fun i => by simp [h3]))
  · exact caseG f 1 3 2 1 3 1 h1 h3 (by decide) (by decide) (by decide)
      (fun x hx => hpar 1 x hx 1) (fun x hx => hpar 3 x hx 1)
      (detc13 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h0]) (fun i => by simp [h2]))
  · exact caseG f 2 3 1 2 3 0 h2 h3 (by decide) (by decide) (by decide)
      (fun x hx => hpar 2 x hx 0) (fun x hx => hpar 3 x hx 0)
      (detc23 (fun i c => AddMonoidAlgebra.mapDomain (Dtw i) (f c))
        (fun i => by simp [h0]) (fun i => by simp [h1]))

end LTSTwoSlice

theorem OMA.solution : OMA.R_mo_513417_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro f hpar _ _ _ hnz
  exact LTSTwoSlice.two_slice_card_ne_one f hpar hnz

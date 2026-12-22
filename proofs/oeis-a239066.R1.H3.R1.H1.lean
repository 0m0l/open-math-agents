import OMAReductions.R_oeis_a239066_R1_H3_R1
import Mathlib

/-
# Endpoint bounds for ideal multigrades of degree eight at every width

Adapted in part from our size-seven proof in #288582. Sort and
translate, obtain interlacing by signed test polynomials and bound the
constant using T9 = T3 ∘ T3. Consecutive products and residue classes
supply a universal factor. Modulo 11 and 13 the histogram difference
has degree at most one and three respectively, and has too little mass
to admit a nonconstant leading term. Finally apply the logarithmic
derivative and product comparisons at the two ends of the interval.

Original problem https://oeis.org/A239066, statement by @gawydion
and first reduction by @Air-crypto.
-/

open OMA.S_oeis_a239066
namespace MGr
open Finset
def poly (x : Fin 9 → ℕ) (t : ℤ) := ∏ i : Fin 9, (t - (x i : ℤ))
def ms (x : Fin 9 → ℕ) (k : ℕ) : ℤ := ∑ i : Fin 9, (x i : ℤ) ^ k
structure Data (x y : Fin 9 → ℕ) (C : ℕ) : Prop where
  sx : Monotone x
  sy : Monotone y
  x0 : x 0 = 0
  pos : 0 < C
  eq : ∀ t : ℤ, poly x t - poly y t = (C : ℤ)
  mom : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k
end MGr

namespace MGr
structure Ordered (X Y : Fin 9 → ℕ) (C : ℕ) : Prop extends Data X Y C where
  h0 : X 0 < Y 0
  h1 : Y 1 < X 1
  h2 : X 2 < Y 2
  h3 : Y 3 < X 3
  h4 : X 4 < Y 4
  h5 : Y 5 < X 5
  h6 : X 6 < Y 6
  h7 : Y 7 < X 7
  h8 : X 8 < Y 8

end MGr

namespace MGr
open OMA.S_oeis_a239066 Finset

/- Sorting gives two vectors with nine entries, keeping multiplicities. -/
private def asBag (x : Fin 9 → ℕ) := univ.val.map x

private lemma enumerate (X : Multiset ℕ) (h : X.card = 9) :
    ∃ x : Fin 9 → ℕ, Monotone x ∧ asBag x = X := by
  have aux (n : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hl : l.length = n) :
      ∃ x : Fin n → ℕ, Monotone x ∧ univ.val.map x = (l : Multiset ℕ) := by
    subst n
    refine ⟨l.get, ?_, by rw [Fin.univ_val_map, List.ofFn_get]⟩
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (List.pairwise_iff_get.mp hs) i j h
    · exact le_rfl
  obtain ⟨x, hx, he⟩ :=
    aux 9 X.sort (Multiset.pairwise_sort X (· ≤ ·)) (by rw [Multiset.length_sort, h])
  exact ⟨x, hx, he.trans (Multiset.sort_eq X (· ≤ ·))⟩

private lemma asBag_mem (x : Fin 9 → ℕ) (i : Fin 9) : x i ∈ asBag x :=
  Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩

private lemma ms_cast (x : Fin 9 → ℕ) (k : ℕ) :
    ms x k = ((((asBag x).map (· ^ k)).sum : ℕ) : ℤ) := by
  simp only [ms, sum_eq_multiset_sum, asBag, Nat.cast_multiset_sum, Multiset.map_map,
    Function.comp_def, Nat.cast_pow]

private def zbag (x : Fin 9 → ℕ) := univ.val.map fun i ↦ (x i : ℤ)

/- Evaluate Newton's identities on the two vectors. -/
private lemma newton_step (x : Fin 9 → ℕ) (k : ℕ) :
    (k : ℤ) * (zbag x).esymm k = (-1 : ℤ) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1 : ℤ) ^ a.1 * (zbag x).esymm a.1 * ms x a.2 := by
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X, zbag, ms] using
      congrArg (MvPolynomial.aeval (R := ℤ) (fun i ↦ (x i : ℤ)))
        (MvPolynomial.mul_esymm_eq_sum (Fin 9) ℤ k)

private lemma elementary_eq {x y : Fin 9 → ℕ} (hm : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k)
    (k : ℕ) (hk : k ≤ 8) : (zbag x).esymm k = (zbag y).esymm k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      simp only [zbag, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin 9) ℤ,
        MvPolynomial.esymm_zero, map_one]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0 : (k : ℤ) ≠ 0)
    rw [newton_step, newton_step]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨h, hlt⟩ := mem_filter.mp ha
    have hh : a.1 + a.2 = k := mem_antidiagonal.mp h
    rw [ih _ hlt (by omega), hm _ (by omega)]

private noncomputable def characteristicPoly (x : Fin 9 → ℕ) :=
  ((zbag x).map fun a ↦ Polynomial.X - Polynomial.C a).prod

private lemma characteristic_eval (x : Fin 9 → ℕ) (t : ℤ) :
    Polynomial.eval t (characteristicPoly x) = poly x t := by
  simp only [characteristicPoly, Polynomial.eval_multiset_prod, zbag, Multiset.map_map,
    Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    poly, prod_eq_multiset_prod]

private lemma nonzero_constant {x y : Fin 9 → ℕ} (hne : asBag x ≠ asBag y)
    (hm : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ t : ℤ, poly x t - poly y t = c := by
  let c := (zbag y).esymm 9 - (zbag x).esymm 9
  have hc : characteristicPoly x - characteristicPoly y = Polynomial.C c := by
    have card7 (u : Fin 9 → ℕ) : (zbag u).card = 9 := by simp [zbag]
    unfold characteristicPoly
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      card7, card7, ← sum_sub_distrib, sum_range_succ]
    have hsum : (∑ j ∈ range 9,
        ((-1 : Polynomial ℤ) ^ j * (Polynomial.C ((zbag x).esymm j) * Polynomial.X ^ (9 - j)) -
        (-1 : Polynomial ℤ) ^ j * (Polynomial.C ((zbag y).esymm j) * Polynomial.X ^ (9 - j)))) = 0 := by
      refine sum_eq_zero fun j hj ↦ ?_
      rw [elementary_eq hm j (Nat.le_of_lt_succ (mem_range.mp hj)), sub_self]
    rw [hsum, zero_add, Nat.sub_self, pow_zero, mul_one, mul_one]
    dsimp [c]
    rw [map_sub]
    ring
  refine ⟨c, ?_, ?_⟩
  · intro h0
    rw [h0, map_zero, sub_eq_zero] at hc
    have h := congrArg Polynomial.roots hc
    rw [characteristicPoly, characteristicPoly, Polynomial.roots_multiset_prod_X_sub_C,
      Polynomial.roots_multiset_prod_X_sub_C] at h
    apply hne
    apply Multiset.map_injective (f := (Nat.cast : ℕ → ℤ)) Nat.cast_injective
    simpa only [asBag, Multiset.map_map, Function.comp_def, zbag] using h
  · intro t
    rw [← characteristic_eval, ← characteristic_eval, ← Polynomial.eval_sub, hc, Polynomial.eval_C]

private def subtractMin (x : Fin 9 → ℕ) (a : ℕ) := fun i ↦ x i - a

private lemma translated_poly (x : Fin 9 → ℕ) (a : ℕ) (ha : ∀ i, a ≤ x i) (t : ℤ) :
    poly (subtractMin x a) t = poly x (t + a) := by
  refine prod_congr rfl fun i _ ↦ ?_
  rw [subtractMin, Nat.cast_sub (ha i)]
  ring

private lemma translated_ms (x : Fin 9 → ℕ) (a : ℕ) (ha : ∀ i, a ≤ x i) (k : ℕ) :
    ms (subtractMin x a) k =
      ∑ j ∈ range (k + 1), ms x j * (-(a : ℤ)) ^ (k-j) * (k.choose j : ℤ) := by
  unfold ms subtractMin
  have he (i : Fin 9) : (↑(x i - a) : ℤ) = (x i : ℤ) - a := Nat.cast_sub (ha i)
  simp_rw [he, sub_eq_add_neg, add_pow, sum_mul]
  exact sum_comm

private lemma ordered_data {M : ℕ} {x y : Fin 9 → ℕ} (sx : Monotone x) (sy : Monotone y)
    (h0 : x 0 ≤ y 0) (hp : 0 < x 0) (hb : x 8 < M+2) (hb' : y 8 < M+2)
    (hne : asBag x ≠ asBag y) (hm : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k) :
    ∃ (x y : Fin 9 → ℕ) (C : ℕ), Data x y C ∧ x 8 ≤ M ∧ y 8 ≤ M := by
  obtain ⟨c, hc, he⟩ := nonzero_constant hne hm
  let a := x 0
  have ha (i : Fin 9) : a ≤ x i := sx (Fin.zero_le i)
  have ha' (i : Fin 9) : a ≤ y i := h0.trans (sy (Fin.zero_le i))
  have hz : poly x a = 0 := prod_eq_zero (mem_univ (0 : Fin 9)) (sub_self _)
  have hz' : -poly y a = ∏ i : Fin 9, ((y i : ℤ) - a) := by
    conv_rhs =>
      arg 2
      ext i
      rw [← neg_sub]
    rw [prod_neg]
    simp [poly]
  have hnn : 0 ≤ c := by
    rw [← he a, hz, zero_sub, hz']
    exact prod_nonneg fun i _ ↦ sub_nonneg.mpr (by exact_mod_cast ha' i)
  refine ⟨subtractMin x a, subtractMin y a, c.toNat,
    ⟨fun i j h ↦ Nat.sub_le_sub_right (sx h) a,
      fun i j h ↦ Nat.sub_le_sub_right (sy h) a, Nat.sub_self _, by omega, ?_, ?_⟩, ?_, ?_⟩
  · intro t
    rw [translated_poly x a ha, translated_poly y a ha', he, Int.toNat_of_nonneg hnn]
  · intro k hk
    rw [translated_ms x a ha, translated_ms y a ha']
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hm j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)]
  · change x 8 - x 0 ≤ M
    omega
  · change y 8 - x 0 ≤ M
    omega

theorem normalize {M : ℕ} (X Y : Multiset ℕ)
    (h : OMA.S_oeis_a239066.IsPositiveIdealMultigrade 8 X Y)
    (hx : ∀ a ∈ X, a < M+2) (hy : ∀ b ∈ Y, b < M+2) :
    ∃ (x y : Fin 9 → ℕ) (C : ℕ), Data x y C ∧ x 8 ≤ M ∧ y 8 ≤ M := by
  obtain ⟨hX, hY, hne, hxp, hyp, he⟩ := h
  obtain ⟨x, sx, rfl⟩ := enumerate X hX
  obtain ⟨y, sy, rfl⟩ := enumerate Y hY
  have hm (k : ℕ) (hk : k ≤ 8) : ms x k = ms y k := by
    by_cases h0 : k = 0
    · simp [ms, h0]
    · rw [ms_cast, ms_cast, he k (mem_Icc.mpr ⟨by omega, hk⟩)]
  rcases le_total (x 0) (y 0) with h0 | h0
  · exact ordered_data sx sy h0 (hxp _ (asBag_mem x 0))
      (hx _ (asBag_mem x 8)) (hy _ (asBag_mem y 8)) hne hm
  · exact ordered_data sy sx h0 (hyp _ (asBag_mem y 0))
      (hy _ (asBag_mem y 8)) (hx _ (asBag_mem x 8)) hne.symm (fun k hk ↦ (hm k hk).symm)

end MGr

namespace MGr
open Finset

/-- Equal moments also give equal sums against products of linear factors. -/
private theorem testMoment {ι : Type} [DecidableEq ι] {x y : Fin 9 → ℕ}
    (hm : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k)
    (z : ι → ℕ) (s : Finset ι) (k : ℕ) (hk : k + s.card ≤ 8) :
    (∑ j, (x j : ℤ)^k * ∏ l ∈ s, ((x j : ℤ) - z l)) =
     ∑ j, (y j : ℤ)^k * ∏ l ∈ s, ((y j : ℤ) - z l) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simpa [ms] using hm k (by simpa using hk)
  | @insert a s ha ih =>
    rw [card_insert_of_notMem ha] at hk
    have split (t : ℕ) :
        (t : ℤ)^k * (∏ l ∈ insert a s, ((t : ℤ) - z l)) =
        (t : ℤ)^(k+1) * (∏ l ∈ s, ((t : ℤ) - z l)) -
        z a * ((t : ℤ)^k * (∏ l ∈ s, ((t : ℤ) - z l))) := by
      rw [prod_insert ha, pow_succ]
      ring
    simp only [split, sum_sub_distrib, ← mul_sum]
    rw [ih (k+1) (by omega), ih k (by omega)]

private def slice (x : Fin 9 → ℕ) (A : Finset (Fin 9)) (t : ℕ) : ℤ :=
  ∏ i ∈ A, ((t : ℤ) - x i)

private lemma slice_all (x : Fin 9 → ℕ) (A : Finset (Fin 9)) (t : ℕ) :
    slice x A t * slice x Aᶜ t = poly x t :=
  prod_mul_prod_compl A (fun i => (t : ℤ) - x i)

private lemma slice_self {x : Fin 9 → ℕ} {A : Finset (Fin 9)} {i : Fin 9}
    (hi : i ∈ A) : slice x A (x i) = 0 :=
  prod_eq_zero hi (sub_self _)

/-- Suppose that the two monic products take opposite nonzero constants on
each other's roots. To exclude yᵢ < xᵢ, test the moments against the product
vanishing on the first i roots of x and on the roots of y greater than xᵢ.
The signs on all remaining roots agree within each family, even with repeated
roots. On the y side the contribution from yᵢ is strictly positive. -/
private theorem orderAt {x y : Fin 9 → ℕ} {d : ℤ} (hx : Monotone x) (hy : Monotone y)
    (hxval : ∀ j, poly x (y j) = d)
    (hyval : ∀ j, poly y (x j) = -d)
    (hm : ∀ k : ℕ, k ≤ 8 → ms x k = ms y k) (i : Fin 9)
    (hd : 0 < (-1 : ℤ)^(9 - i.val) * (-d)) : x i < y i := by
  have dn : d ≠ 0 := by intro h; simp [h] at hd
  have ne (j l : Fin 9) : x j ≠ y l := by
    intro he
    have h := hxval l
    rw [← he] at h
    exact dn (h.symm.trans (prod_eq_zero (mem_univ j) (sub_self _)))
  by_contra! hle
  have hlt : y i < x i := lt_of_le_of_ne hle (ne i i).symm
  let A := Iio i
  let B := univ.filter (fun j => x i < y j)
  have hc : A.card + B.card ≤ 8 := by
    have sub : B ⊆ Ioi i := by
      intro j hj
      exact mem_Ioi.mpr (lt_of_not_ge fun h =>
        (mem_filter.mp hj).2.not_ge ((hy h).trans hle))
    have hb := card_le_card sub
    rw [Fin.card_Ioi] at hb
    dsimp [A]
    rw [Fin.card_Iio]
    omega
  let f := fun t => slice x A t * slice y B t
  have heq : ∑ j, f (x j) = ∑ j, f (y j) := by
    have H := testMoment hm (Sum.elim x y) (A.disjSum B) 0 (by simpa using hc)
    simpa only [pow_zero, one_mul, prod_disjSum, Sum.elim_inl, Sum.elim_inr, f, slice] using H
  have low {j : Fin 9} (hj : j ∉ B) : y j < x i := by
    simp [B] at hj
    exact lt_of_le_of_ne hj (ne i j).symm
  have posB (t : ℕ) (ht : x i ≤ t) : 0 < slice y Bᶜ t := by
    apply prod_pos
    intro j hj
    have := low (mem_compl.mp hj)
    omega
  have hX (j : Fin 9) : d * f (x j) ≤ 0 := by
    by_cases hj : j ∈ A
    · simp [f, slice_self hj]
    have hj' : i ≤ j := le_of_not_gt (fun h => hj (mem_Iio.mpr h))
    have hp : 0 ≤ slice x A (x j) := by
      apply prod_nonneg
      intro l hl
      have := hx (le_trans (mem_Iio.mp hl).le hj')
      omega
    apply nonpos_of_mul_nonpos_left _ (posB _ (hx hj'))
    calc
      _ = (d * poly y (x j)) * slice x A (x j) := by
        dsimp [f]
        rw [← slice_all y B]
        ring
      _ ≤ 0 := by
        rw [hyval, mul_neg]
        exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (mul_self_nonneg d)) hp
  have hY (j : Fin 9) (hj : j ∉ B) : 0 < d * f (y j) := by
    have hneg : 0 < slice y B (y j) * slice y B (x i) := by
      unfold slice
      rw [← prod_mul_distrib]
      apply prod_pos
      intro l hl
      have := (mem_filter.mp hl).2
      have := low hj
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
    have hsgn : 0 < (-1 : ℤ)^(9 - i.val) * slice y B (x i) := by
      apply pos_of_mul_pos_left _ (posB _ le_rfl).le
      rw [mul_assoc, slice_all, hyval]
      exact hd
    have hsame : 0 < (-1 : ℤ)^(9 - i.val) * slice y B (y j) := by
      apply pos_of_mul_pos_left _ (sq_nonneg (slice y B (x i)))
      convert mul_pos hsgn hneg using 1
      ring
    have hrest : 0 < ∏ l ∈ Aᶜ, ((x l : ℤ) - y j) := by
      apply prod_pos
      intro l hl
      have := hx (le_of_not_gt (fun h => (mem_compl.mp hl) (mem_Iio.mpr h)) : i ≤ l)
      have := low hj
      omega
    have hprod : 0 < slice x Aᶜ (y j) * slice y B (y j) := by
      have HA : Aᶜ.card = 9 - i.val := by simp [A, card_compl]
      have hfac : slice x Aᶜ (y j) =
          (-1 : ℤ)^(9 - i.val) * ∏ l ∈ Aᶜ, ((x l : ℤ) - y j) := by
        rw [← HA, ← prod_neg]
        simp only [neg_sub, slice]
      rw [hfac, mul_right_comm]
      exact mul_pos hsame hrest
    have hA : slice x A (y j) ≠ 0 := by
      intro H
      apply dn
      rw [← hxval j, ← slice_all x A, H, zero_mul]
    calc
      0 < (slice x Aᶜ (y j) * slice y B (y j)) * (slice x A (y j))^2 :=
        mul_pos hprod (sq_pos_of_ne_zero hA)
      _ = d * f (y j) := by
        dsimp [f]
        rw [← hxval j, ← slice_all x A]
        ring
  have sX : ∑ j, d * f (x j) ≤ 0 := sum_nonpos fun j _ => hX j
  have sY : 0 < ∑ j, d * f (y j) := by
    apply sum_pos'
    · intro j _
      by_cases hj : j ∈ B
      · simp [f, slice_self hj]
      exact (hY j hj).le
    · exact ⟨i, mem_univ _, hY i (by simp [B, hlt.not_gt])⟩
  rw [← mul_sum, heq, mul_sum] at sX
  exact sY.not_ge sX

theorem interlace {x y : Fin 9 → ℕ} {C : ℕ} (h : Data x y C) :
    x 0 < y 0 ∧ y 1 < x 1 ∧ x 2 < y 2 ∧ y 3 < x 3 ∧
    x 4 < y 4 ∧ y 5 < x 5 ∧ x 6 < y 6 ∧ y 7 < x 7 ∧ x 8 < y 8 := by
  have root (z : Fin 9 → ℕ) (j : Fin 9) : poly z (z j) = 0 :=
    prod_eq_zero (mem_univ j) (sub_self _)
  have hv (j : Fin 9) : poly x (y j) = C := by
    simpa [root] using h.eq (y j)
  have hw (j : Fin 9) : poly y (x j) = -(C : ℤ) := by
    have := h.eq (x j)
    rw [root] at this
    omega
  have f := orderAt h.sx h.sy hv hw h.mom
  have g := orderAt h.sy h.sx hw (fun j => by simpa using hv j)
    (fun k hk => (h.mom k hk).symm)
  have hp := h.pos
  exact ⟨f 0 (by norm_num; omega), g 1 (by norm_num; omega),
    f 2 (by norm_num; omega), g 3 (by norm_num; omega),
    f 4 (by norm_num; omega), g 5 (by norm_num; omega), f 6 (by norm_num; omega),
    g 7 (by norm_num; omega), f 8 (by norm_num; omega)⟩

end MGr

namespace Cheb9

open Finset

private theorem mixed_step (u v : Fin 9 → ℕ) (s : Finset (Fin 9))
    (j : Fin 9) (hj : j ∉ s) (k : ℕ) :
    (∑ i, (u i : ℤ)^k * ∏ l ∈ insert j s, ((u i : ℤ) - v l)) =
      (∑ i, (u i : ℤ)^(k+1) * ∏ l ∈ s, ((u i : ℤ) - v l)) -
        (v j : ℤ) * (∑ i, (u i : ℤ)^k * ∏ l ∈ s, ((u i : ℤ) - v l)) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [prod_insert hj, pow_succ]; ring

private theorem drop_lower (x y : Fin 9 → ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (s : Finset (Fin 9)) (k : ℕ) (hk : k + s.card ≤ 9) :
    (∑ i, (y i : ℤ)^k * ∏ j ∈ s, ((y i : ℤ) - x j)) -
      (∑ i, (x i : ℤ)^k * ∏ j ∈ s, ((x i : ℤ) - x j)) =
        (∑ i, (y i : ℤ)^(k+s.card)) - (∑ i, (x i : ℤ)^(k+s.card)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at hk ⊢
    rw [mixed_step _ _ _ _ hj, mixed_step _ _ _ _ hj,
        show k + (s.card + 1) = k+1+s.card by omega,
        ← ih (k+1) (by omega)]
    have hs := ih k (by omega)
    rw [hm _ (by omega)] at hs
    rw [sub_eq_zero.mp (hs.trans (sub_self _))]
    ring

theorem moment9 (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ)) :
    (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ) := by
  have self (u : Fin 9 → ℕ) (i : Fin 9) : (∏ j, ((u i : ℤ) - u j)) = 0 :=
    prod_eq_zero (mem_univ i) (sub_self _)
  have hy (i : Fin 9) : (∏ j, ((y i : ℤ) - x j)) = C := by
    simpa only [self, sub_zero] using he (y i)
  simpa [self, hy] using (drop_lower x y hm univ 0 (by simp)).symm

/-- The two endpoint factorizations bound the homogeneous cubic Chebyshev polynomial. -/
private theorem cubic (u L : ℤ) (hl : -L ≤ u) (hu : u ≤ L) :
    -(L^3) ≤ 4*u^3 - 3*L^2*u ∧ 4*u^3 - 3*L^2*u ≤ L^3 := by
  constructor
  · rw [← sub_nonneg, show 4*u^3 - 3*L^2*u - -(L^3) = (u - -L)*(2*u-L)^2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hl) (sq_nonneg _)
  · rw [← sub_nonneg, show L^3 - (4*u^3 - 3*L^2*u) = (L-u)*(2*u+L)^2 by ring]
    exact mul_nonneg (sub_nonneg.mpr hu) (sq_nonneg _)

/-- Compose the cubic with itself to bound the shifted degree-nine polynomial
without dividing by the interval length. -/
private theorem ninth (t L : ℤ) (ht : 0 ≤ t) (htL : t ≤ L) :
    -(L^9) ≤
      131072*t^9 - 589824*L*t^8 + 1105920*L^2*t^7 - 1118208*L^3*t^6 +
      658944*L^4*t^5 - 228096*L^5*t^4 + 44352*L^6*t^3 - 4320*L^7*t^2 + 162*L^8*t^1 - L^9 ∧
      131072*t^9 - 589824*L*t^8 + 1105920*L^2*t^7 - 1118208*L^3*t^6 +
      658944*L^4*t^5 - 228096*L^5*t^4 + 44352*L^6*t^3 - 4320*L^7*t^2 + 162*L^8*t^1 - L^9
        ≤ L^9 := by
  obtain ⟨hl, hu⟩ := cubic (2*t-L) L (by omega) (by omega)
  convert cubic _ _ hl hu using 2 <;> ring

theorem cap (x y : Fin 9 → ℕ) (C L : ℕ) (hx : ∀ i, x i ≤ L) (hy : ∀ i, y i ≤ L)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ)) :
    65536*C ≤ L^9 := by
  have hl := sum_le_sum (s := univ) fun i _ =>
    (ninth (x i) L (Int.natCast_nonneg _) (Int.ofNat_le.mpr (hx i))).1
  have hu := sum_le_sum (s := univ) fun i _ =>
    (ninth (y i) L (Int.natCast_nonneg _) (Int.ofNat_le.mpr (hy i))).2
  simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hl hu
  rw [hm 8 (by decide), hm 7 (by decide), hm 6 (by decide), hm 5 (by decide),
      hm 4 (by decide), hm 3 (by decide), hm 2 (by decide), hm 1 (by decide)] at hl
  have h9 := moment9 x y C hm he
  have h : 65536 * (C : ℤ) ≤ (L : ℤ)^9 := by omega
  exact_mod_cast h

end Cheb9

namespace Grid
open Finset

private theorem next_mixed (u : Fin 9 → ℕ) (v : Fin 9 → ℤ) (s : Finset (Fin 9))
    (j : Fin 9) (hj : j ∉ s) (k : ℕ) :
    (∑ i, (u i : ℤ)^k * ∏ l ∈ insert j s, ((u i : ℤ) - v l)) =
      (∑ i, (u i : ℤ)^(k+1) * ∏ l ∈ s, ((u i : ℤ) - v l)) -
        v j * (∑ i, (u i : ℤ)^k * ∏ l ∈ s, ((u i : ℤ) - v l)) := by
  rw [mul_sum, ← sum_sub_distrib]
  exact sum_congr rfl fun i _ => by rw [prod_insert hj, pow_succ]; ring

private theorem mixed_moment (x y : Fin 9 → ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (v : Fin 9 → ℤ) (s : Finset (Fin 9)) (k : ℕ) (hk : k + s.card ≤ 9) :
    (∑ i, (y i : ℤ)^k * ∏ j ∈ s, ((y i : ℤ) - v j)) -
      (∑ i, (x i : ℤ)^k * ∏ j ∈ s, ((x i : ℤ) - v j)) =
        (∑ i, (y i : ℤ)^(k+s.card)) - (∑ i, (x i : ℤ)^(k+s.card)) := by
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert j s hj ih =>
    rw [card_insert_of_notMem hj] at hk ⊢
    rw [next_mixed _ _ _ _ hj, next_mixed _ _ _ _ hj,
        show k + (s.card + 1) = k+1+s.card by omega,
        ← ih (k+1) (by omega)]
    have hs := ih k (by omega)
    rw [hm _ (by omega)] at hs
    rw [sub_eq_zero.mp (hs.trans (sub_self _))]
    ring

private theorem consecutive (u : Fin 9 → ℕ) :
    (362880 : ℤ) ∣ ∑ i, ∏ j : Fin 9, ((u i : ℤ) + (j.val : ℤ)) := by
  refine dvd_sum fun i _ => ?_
  rw [Fin.prod_univ_eq_prod_range (fun j => (u i : ℤ) + (j : ℤ))]
  exact Nat.factorial_coe_dvd_prod 9 (u i)

theorem factorial (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ)) :
    40320 ∣ C := by
  have self (u : Fin 9 → ℕ) (i : Fin 9) : (∏ j, ((u i : ℤ) - u j)) = 0 :=
    prod_eq_zero (mem_univ i) (sub_self _)
  have hy (i : Fin 9) : (∏ j, ((y i : ℤ) - x j)) = C := by
    simpa only [self, sub_zero] using he (y i)
  have e := (mixed_moment x y hm (fun j => -(j.val : ℤ)) univ 0 (by simp)).trans
    (mixed_moment x y hm (fun j => x j) univ 0 (by simp)).symm
  simp [hy, self] at e
  have hd : (362880 : ℤ) ∣ 9 * C := e ▸ dvd_sub (consecutive y) (consecutive x)
  omega

end Grid

namespace Grid
open Finset

/-- If the constant is a multiple of a prime, every residue represented on
one side has a match on the other. The largest fibre then gives a prime power. -/
private theorem larger_fibre (x y : Fin 9 → ℕ) (C : ℕ)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ))
    (p n : ℕ) (hp : p.Prime) (hd : p ∣ C) (hn : p*n < 9) :
    p^(n+1) ∣ C := by
  let r (i : Fin 9) : Fin p := ⟨x i % p, Nat.mod_lt _ hp.pos⟩
  obtain ⟨a, ha⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card r
    (n := n) (by simpa using hn)
  let s := univ.filter (fun i => r i = a)
  change n < s.card at ha
  obtain ⟨i, hi⟩ := card_pos.mp ((Nat.zero_le n).trans_lt ha)
  have self (u : Fin 9 → ℕ) (i : Fin 9) : (∏ j, ((u i : ℤ) - u j)) = 0 :=
    prod_eq_zero (mem_univ i) (sub_self _)
  have hx : (p : ℤ) ∣ ∏ j, ((x i : ℤ) - y j) := by
    have e := he (x i)
    rw [self, zero_sub, neg_eq_iff_eq_neg] at e
    rw [e]
    exact dvd_neg.mpr (Int.natCast_dvd_natCast.mpr hd)
  obtain ⟨j, _, hj⟩ := (Nat.prime_iff_prime_int.mp hp).exists_mem_finset_dvd hx
  have hy : (∏ k, ((y j : ℤ) - x k)) = C := by
    simpa only [self, sub_zero] using he (y j)
  have hmatch (k : Fin 9) (hk : k ∈ s) : (p : ℤ) ∣ (y j : ℤ) - x k := by
    have eq : r k = r i := (mem_filter.mp hk).2.trans (mem_filter.mp hi).2.symm
    have eq' : (x k : ℤ) ≡ (x i : ℤ) [ZMOD (p : ℤ)] := by
      change ((x k : ℤ) % ↑p) = ((x i : ℤ) % ↑p)
      rw [← Int.natCast_emod, ← Int.natCast_emod]
      exact congrArg (fun z : Fin p => (z.val : ℤ)) eq
    exact (eq'.trans (Int.modEq_iff_dvd.mpr hj).symm).dvd
  apply dvd_trans (Nat.pow_dvd_pow p ha)
  rw [← Int.natCast_dvd_natCast, Int.natCast_pow, ← hy, ← prod_const]
  exact (prod_dvd_prod_of_dvd _ _ hmatch).trans
    (prod_dvd_prod_of_subset s univ (fun k => (y j : ℤ) - x k) (subset_univ _))

theorem factorial_strong (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ)) :
    4233600 ∣ C := by
  have hf := factorial x y C hm he
  have h3 := larger_fibre x y C he 3 2 (by decide)
    (dvd_trans (by decide : 3 ∣ 40320) hf) (by decide)
  have h5 := larger_fibre x y C he 5 1 (by decide)
    (dvd_trans (by decide : 5 ∣ 40320) hf) (by decide)
  have h7 := larger_fibre x y C he 7 1 (by decide)
    (dvd_trans (by decide : 7 ∣ 40320) hf) (by decide)
  exact Nat.lcm_dvd hf (Nat.lcm_dvd h3 (Nat.lcm_dvd h5 h7))

end Grid

namespace Grid
open Finset

/-- Fermat's congruence writes the difference of the two histograms
as a polynomial. Its total least absolute mass is bounded by the sample size. -/
private theorem histogram_mass (p : ℕ) [Fact (Nat.Prime p)] (x y : Fin 9 → ℕ)
    (F : ZMod p → ZMod p)
    (h : ∀ t, F t = (∑ i, (t-y i)^(p-1)) - (∑ i, (t-x i)^(p-1))) :
    (∑ t, min (F t).val (p - (F t).val)) ≤ 18 := by
  let c (u : Fin 9 → ℕ) (t : ZMod p) := ∑ i, if t = (u i : ZMod p) then (1:ℕ) else 0
  have hc (u : Fin 9 → ℕ) : ∑ t, c u t = 9 := by
    unfold c
    rw [sum_comm]
    simp
  have eval (u : Fin 9 → ℕ) (t : ZMod p) :
      ∑ i, (t - u i)^(p-1) = 9 - (c u t : ZMod p) := by
    have eq (i : Fin 9) :
        (t - u i)^(p-1) = 1 - ((if t = (u i : ZMod p) then 1 else 0 : ℕ) : ZMod p) := by
      by_cases he : t = (u i : ZMod p)
      · have hp : p - 1 ≠ 0 := (Nat.sub_pos_of_lt (Fact.out : Nat.Prime p).one_lt).ne'
        simp [he, hp]
      · simp [he, ZMod.pow_card_sub_one_eq_one (sub_ne_zero.mpr he)]
    simp only [eq, c, sum_sub_distrib, Nat.cast_sum]
    simp
  have mass (a b : ℕ) :
      min ((a : ZMod p) - b).val (p - ((a : ZMod p) - b).val) ≤ a+b := by
    rcases le_total b a with hba | hab
    · rw [← Nat.cast_sub hba, ZMod.val_natCast]
      exact (min_le_left _ _).trans ((Nat.mod_le _ _).trans (by omega))
    · rw [← neg_sub, ← Nat.cast_sub hab, ZMod.neg_val]
      split
      · simp
      · rw [ZMod.val_natCast]
        have := Nat.mod_le (b-a) p
        omega
  calc
    _ ≤ ∑ t, (c x t + c y t) := by
      apply sum_le_sum
      intro t _
      rw [h, eval, eval, sub_sub_sub_cancel_left]
      exact mass _ _
    _ = 18 := by rw [sum_add_distrib, hc, hc]
private theorem ninth_cast {R : Type} [CommRing R] (x y : Fin 9 → ℕ) (C : ℕ)
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ)) :
    (∑ i, (y i : R)^9) - (∑ i, (x i : R)^9) = 9 * (C : R) := by
  have h := congrArg (Int.castRingHom R) h9
  simpa using h

private theorem eq_cast {R : Type} [CommRing R] (x y : Fin 9 → ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (k : ℕ) (hk : k ≤ 8) :
    (∑ i, (x i : R)^k) = ∑ i, (y i : R)^k := by
  have h := congrArg (Int.castRingHom R) (hm k hk)
  simpa using h

private theorem expand11 {R : Type} [CommRing R] (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ))
    (t : R) :
    (∑ i, (t-y i)^10) - (∑ i, (t-x i)^10) =
        (-90 * (C : R)) * t + ((∑ i, (y i : R)^10) - ∑ i, (x i : R)^10) := by
  have bin (z : R) : (t-z)^10 =
      t^10 - 10*t^9*z^1 + 45*t^8*z^2 - 120*t^7*z^3 + 210*t^6*z^4 - 252*t^5*z^5 + 210*t^4*z^6 - 120*t^3*z^7 + 45*t^2*z^8 - 10*t^1*z^9 + z^10 := by ring
  simp only [bin, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have e := eq_cast (R := R) x y hm
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide), e 8 (by decide)]
  linear_combination (-10 * t^1) * ninth_cast (R := R) x y C h9

private theorem expand13 {R : Type} [CommRing R] (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ))
    (t : R) :
    (∑ i, (t-y i)^12) - (∑ i, (t-x i)^12) =
        (-1980 * (C : R)) * t^3 + (66 * ((∑ i, (y i : R)^10) - ∑ i, (x i : R)^10)) * t^2 +
          (-12 * ((∑ i, (y i : R)^11) - ∑ i, (x i : R)^11)) * t + ((∑ i, (y i : R)^12) - ∑ i, (x i : R)^12) := by
  have bin (z : R) : (t-z)^12 =
      t^12 - 12*t^11*z^1 + 66*t^10*z^2 - 220*t^9*z^3 + 495*t^8*z^4 - 792*t^7*z^5 + 924*t^6*z^6 - 792*t^5*z^7 + 495*t^4*z^8 - 220*t^3*z^9 + 66*t^2*z^10 - 12*t^1*z^11 + z^12 := by ring
  simp only [bin, sum_add_distrib, sum_sub_distrib, ← mul_sum]
  have e := eq_cast (R := R) x y hm
  rw [e 1 (by decide), e 2 (by decide), e 3 (by decide), e 4 (by decide),
      e 5 (by decide), e 6 (by decide), e 7 (by decide), e 8 (by decide)]
  linear_combination (-220 * t^3) * ninth_cast (R := R) x y C h9

private theorem linear_mass11 :
    ∀ a b : ZMod 11, a ≠ 0 →
      18 < ∑ t : ZMod 11, min (a*t+b).val (11-(a*t+b).val) := by
  decide +kernel

/-- Normalizing the linear coefficient leaves just 312 nonconstant cubics. -/
private theorem short_cubics :
    ∀ b : ZMod 13, b = 0 ∨ b = 1 → ∀ a c : ZMod 13, a ≠ 0 →
      18 < ∑ t : ZMod 13, min (a*t^3+b*t+c).val (13-(a*t^3+b*t+c).val) := by
  decide +kernel

private theorem depressed_mass13 (a b c : ZMod 13) (ha : a ≠ 0) :
    18 < ∑ t : ZMod 13, min (a*t^3+b*t+c).val (13-(a*t^3+b*t+c).val) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_cases hb : b = 0
  · exact short_cubics b (Or.inl hb) a c ha
  have hn := inv_ne_zero hb
  let e := Equiv.mulLeft₀ b⁻¹ hn
  have he (t : ZMod 13) : a*(e t)^3 + b*(e t) + c = (a*(b⁻¹)^3)*t^3 + 1*t + c := by
    change a*(b⁻¹*t)^3 + b*(b⁻¹*t) + c = _
    rw [mul_pow, ← mul_assoc, ← mul_assoc b, mul_inv_cancel₀ hb]
  rw [← Equiv.sum_comp e]
  simp only [he]
  exact short_cubics _ (Or.inr rfl) _ _ (mul_ne_zero ha (pow_ne_zero _ hn))

private theorem cubic_mass13 (a b c d : ZMod 13) (ha : a ≠ 0) :
    18 < ∑ t : ZMod 13, min (a*t^3+b*t^2+c*t+d).val (13-(a*t^3+b*t^2+c*t+d).val) := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let r := -b / (3*a)
  let c' := 3*a*r^2 + 2*b*r + c
  let d' := a*r^3 + b*r^2 + c*r + d
  have hr : 3*a*r + b = 0 := by
    have h3 : (3:ZMod 13) ≠ 0 := by decide
    unfold r
    rw [mul_div_cancel₀ _ (mul_ne_zero h3 ha), neg_add_cancel]
  have eq (t : ZMod 13) :
      a*(t+r)^3+b*(t+r)^2+c*(t+r)+d = a*t^3+c'*t+d' := by
    unfold c' d'
    linear_combination t^2 * hr
  rw [← Equiv.sum_comp (Equiv.addRight r)]
  simp only [Equiv.coe_addRight, eq]
  exact depressed_mass13 a c' d' ha

theorem prime11 (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ)) :
    11 ∣ C := by
  let : Fact (Nat.Prime 11) := ⟨by decide⟩
  by_contra hn
  have ha : (-90 : ZMod 11) * C ≠ 0 :=
    mul_ne_zero (by decide) (mt (ZMod.natCast_eq_zero_iff C 11).mp hn)
  have he := histogram_mass 11 x y _ (fun t => (expand11 x y C hm h9 t).symm)
  exact (not_lt_of_ge he) (linear_mass11 _ _ ha)

theorem prime13 (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ)) :
    13 ∣ C := by
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  by_contra hn
  have ha : (-1980 : ZMod 13) * C ≠ 0 :=
    mul_ne_zero (by decide) (mt (ZMod.natCast_eq_zero_iff C 13).mp hn)
  have he := histogram_mass 13 x y _ (fun t => (expand13 x y C hm h9 t).symm)
  exact (not_lt_of_ge he) (cubic_mass13 _ _ _ _ ha)

theorem factorial_extended (x y : Fin 9 → ℕ) (C : ℕ)
    (hm : ∀ k : ℕ, k ≤ 8 → (∑ i, (x i : ℤ)^k) = ∑ i, (y i : ℤ)^k)
    (he : ∀ t : ℤ, (∏ i, (t - (x i : ℤ))) - (∏ i, (t - (y i : ℤ))) = (C : ℤ))
    (h9 : (∑ i, (y i : ℤ)^9) - (∑ i, (x i : ℤ)^9) = 9 * (C : ℤ)) :
    605404800 ∣ C := by
  exact Nat.lcm_dvd (factorial_strong x y C hm he)
    (Nat.lcm_dvd (prime11 x y C hm h9) (prime13 x y C hm h9))

end Grid

namespace MGr
open Finset

/- Adapted from the degree-six case in proofs/oeis-a239066.R1.H1.lean. -/

/-- The arithmetic-geometric mean inequality with the denominator cleared. -/
theorem prod_bound {ι : Type*} (I : Finset ι) (f : ι → ℝ) {n : ℕ} {A X : ℝ}
    (hc : I.card = n) (hn : 0 < n) (hX : 0 < X) (hf : ∀ i ∈ I, 0 ≤ f i)
    (hs : X * (∑ i ∈ I, f i) ≤ A) : (∏ i ∈ I, f i) * ((n:ℝ)*X)^n ≤ A^n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have h := Real.geom_mean_le_arith_mean I (fun _ => 1) f
    (by intros; norm_num) (by simpa [hc] using hn') hf
  simp only [Real.rpow_one, one_mul, sum_const, nsmul_eq_mul, mul_one, hc] at h
  have hl := (le_div_iff₀ hn').mp h
  have he := (mul_le_mul_of_nonneg_left hl hX.le).trans hs
  rw [mul_comm X, mul_assoc] at he
  have hpow := pow_le_pow_left₀
    (mul_nonneg (Real.rpow_nonneg (prod_nonneg hf) _) (mul_nonneg hn'.le hX.le)) he n
  rwa [mul_pow, Real.rpow_inv_natCast_pow (prod_nonneg hf) hn.ne'] at hpow

/- ### Consequences of differentiating the constant-difference identity -/

open Finset

private def omitFactor (u : Fin 9 → ℕ) (t : ℤ) (i : Fin 9) : ℤ :=
  ∏ k ∈ univ.erase i, (t - u k)

open Polynomial in
private lemma equalSlopes {x y : Fin 9 → ℕ} {c : ℤ}
    (he : ∀ t, poly x t - poly y t = c) (t : ℤ) :
    ∑ i, omitFactor x t i = ∑ i, omitFactor y t i := by
  let f (z : Fin 9 → ℕ) := ∏ k : Fin 9, (X - C (z k : ℤ))
  have hf : f x - f y = C c := by
    refine Polynomial.funext fun r => ?_
    simpa only [f, poly, eval_sub, eval_prod, eval_X, eval_C] using he r
  have hd := congrArg derivative hf
  rw [derivative_sub, derivative_C, sub_eq_zero] at hd
  simpa only [f, derivative_prod_finset, derivative_X_sub_C, mul_one, eval_finsetSum,
    eval_prod, eval_sub, eval_X, eval_C, omitFactor] using congrArg (eval t) hd

private lemma slopeAtRoot {x y : Fin 9 → ℕ} {c : ℤ}
    (he : ∀ t, poly x t - poly y t = c) (hc : c ≠ 0) (i : Fin 9) :
    (-(c : ℝ)) * (∑ k : Fin 9, (1:ℝ) / ((x i:ℝ) - y k)) =
      (omitFactor x (x i) i : ℝ) := by
  have hx : poly x (x i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  have hy : poly y (x i) = -c := by
    have := he (x i)
    rw [hx, zero_sub] at this
    exact neg_eq_iff_eq_neg.mp this
  have hd := equalSlopes he (x i)
  rw [sum_eq_single_of_mem i (mem_univ i) (fun k _ hk =>
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hk, mem_univ i⟩) (sub_self _))] at hd
  rw [hd, Int.cast_sum, mul_sum]
  apply sum_congr rfl
  intro k _
  have hw : omitFactor y (x i) k * ((x i:ℤ) - y k) = -c :=
    (prod_erase_mul univ (fun j => (x i:ℤ) - y j) (mem_univ k)).trans hy
  have hwr : (omitFactor y (x i) k : ℝ) * ((x i:ℝ) - y k) = -(c:ℝ) := by exact_mod_cast hw
  have hne : (x i:ℝ) - y k ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hwr
    exact (by exact_mod_cast neg_ne_zero.mpr hc : -(c:ℝ) ≠ 0) hwr.symm
  rw [← hwr]
  field_simp

theorem deriv_nonneg {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    0 ≤ ∑ k : Fin 9, (1:ℝ) / ((X 1:ℝ) - Y k) := by
  have hd := slopeAtRoot h.eq (by exact_mod_cast h.pos.ne') 1
  have hn : omitFactor X (X 1) 1 ≤ 0 := by
    have hpos : 0 ≤ (X 1:ℤ) - X 0 := sub_nonneg.mpr (by exact_mod_cast h.sx (by decide : (0:Fin 9) ≤ 1))
    let S := (univ.erase (1 : Fin 9)).erase 0
    have hc : S.card = 7 := by decide
    have hprod : 0 ≤ ∏ i ∈ S, ((X i:ℤ) - X 1) := by
      apply prod_nonneg
      intro i hi
      have hi' := (mem_erase.mp hi).1
      have hi1 : (1:Fin 9) ≤ i := by omega
      exact sub_nonneg.mpr (by exact_mod_cast h.sx hi1)
    unfold omitFactor
    rw [← mul_prod_erase _ _ (by decide : (0:Fin 9) ∈ univ.erase 1)]
    apply mul_nonpos_of_nonneg_of_nonpos hpos
    have hf := prod_neg (s := S) (fun i => (X i:ℤ) - X 1)
    simp only [neg_sub, hc] at hf
    rw [hf]
    norm_num
    exact hprod
  have hn' : (omitFactor X (X 1) 1 : ℝ) ≤ 0 := by exact_mod_cast hn
  have hp : (0:ℝ) < ((C:ℤ):ℝ) := by exact_mod_cast h.pos
  by_contra! hlt
  exact (mul_pos_of_neg_of_neg (neg_neg_of_pos hp) hlt).not_ge (hd.trans_le hn')


private theorem right_bound {Y : Fin 9 → ℕ} {I : Finset (Fin 9)}
    {x V G R C n : ℕ} (hC : 0 < C) (hx : ∀ i ∈ I, x < Y i)
    (hpv : V * ∏ i ∈ I, (Y i - x) = C)
    (hpg : G * ∏ i ∈ I, Y i = C)
    (hdr : (V : ℝ) * (∑ i ∈ I, 1 / ((Y i : ℝ) - x)) ≤ R)
    (hc : I.card = n) (hn : 0 < n) :
    V * (n * V)^n ≤ (n * V + x * R)^n * G := by
  have hv : 0 < V := Nat.pos_of_ne_zero fun he => by
    have hh := hpv; rw [he, zero_mul] at hh; exact hC.ne hh
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  have hx' (i) (hi : i ∈ I) : (0 : ℝ) < (Y i : ℝ) - x :=
    sub_pos.mpr (by exact_mod_cast hx i hi)
  let f := fun i => (Y i : ℝ) / ((Y i : ℝ) - x)
  have hf i hi : 0 ≤ f i := div_nonneg (by positivity) (hx' i hi).le
  have hs : (V : ℝ) * (∑ i ∈ I, f i) ≤ (n : ℝ)*V + (x : ℝ)*R := by
    have he : (∑ i ∈ I, f i) =
        ∑ i ∈ I, (1 + (x : ℝ) * (1 / ((Y i : ℝ) - x))) := by
      refine sum_congr rfl fun i hi => ?_
      dsimp [f]
      have hne := (hx' i hi).ne'
      field_simp
      ring
    rw [he, sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, hc, ← mul_sum]
    linarith only [mul_le_mul_of_nonneg_left hdr (Nat.cast_nonneg (α := ℝ) x)]
  have he := prod_bound I f hc hn hv' hf hs
  have hg : (G : ℝ) * (∏ i ∈ I, (Y i : ℝ)) = C := by exact_mod_cast hpg
  have ht : (V : ℝ) * (∏ i ∈ I, ((Y i : ℝ) - x)) = C := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) hpv
    rw [Nat.cast_mul, Nat.cast_prod] at h'
    refine Eq.trans ?_ h'
    exact congrArg ((V : ℝ) * ·) (prod_congr rfl fun i hi => (Nat.cast_sub (hx i hi).le).symm)
  have htpos : 0 < (∏ i ∈ I, ((Y i : ℝ) - x)) := prod_pos hx'
  have hfg : (∏ i ∈ I, f i) * (G : ℝ) = V := by
    unfold f
    rw [prod_div_distrib, div_mul_eq_mul_div, div_eq_iff htpos.ne', mul_comm _ (G : ℝ),
      hg, ht]
  have hw := mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) G)
  rw [mul_right_comm _ _ (G : ℝ), hfg] at hw
  exact_mod_cast hw

private def tail7 : Finset (Fin 9) := {2,3,4,5,6,7,8}

private theorem tail7_all : (univ : Finset (Fin 9)) = insert 0 (insert 1 tail7) := by
  decide

private theorem right_start_prod {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (t : ℕ) (ht : X 1 ≤ t) (ht' : t ≤ X 2) (he : ∃ i, X i = t) :
    (t - Y 0) * (t - Y 1) * (∏ i ∈ tail7, (Y i - t)) = C := by
  obtain ⟨i, rfl⟩ := he
  have ha := ((h.sy (show (0:Fin 9) ≤ 1 by decide)).trans h.h1.le).trans ht
  have hb := h.h1.le.trans ht
  have hd : (∏ j ∈ tail7, ((X i : ℤ) - Y j)) =
      -((∏ j ∈ tail7, (Y j - X i) : ℕ) : ℤ) := by
    have hc : tail7.card = 7 := by decide
    calc
      _ = ∏ j ∈ tail7, -((Y j - X i : ℕ) : ℤ) := by
        refine prod_congr rfl fun j hj => ?_
        have hj' := (show ∀ j ∈ tail7, (2:Fin 9) ≤ j by decide) j hj
        rw [Nat.cast_sub ((ht'.trans h.h2.le).trans (h.sy hj'))]
        ring
      _ = _ := by rw [prod_neg, hc, Nat.cast_prod]; norm_num
  have hz : poly X (X i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  have he := h.eq (X i)
  rw [hz, poly, tail7_all, prod_insert (by decide), prod_insert (by decide), hd] at he
  apply Int.ofNat_injective
  change ((_ : ℕ) : ℤ) = (C : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, ← he]
  ring

private theorem right_start_zero {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0 * Y 1 * (∏ i ∈ tail7, Y i) = C := by
  have hz : poly X 0 = 0 := prod_eq_zero (mem_univ 0) (by simp [h.x0])
  have he := h.eq 0
  rw [hz] at he
  simp only [poly, zero_sub, prod_neg, card_univ, Fintype.card_fin] at he
  rw [tail7_all, prod_insert (by decide), prod_insert (by decide)] at he
  apply Int.ofNat_injective
  change ((_ : ℕ) : ℤ) = (C : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, ← he]
  ring

private theorem right_start_dr {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    (((X 1 - Y 0) * (X 1 - Y 1) : ℕ) : ℝ) *
      (∑ i ∈ tail7, 1 / ((Y i : ℝ) - X 1)) ≤ ((2 * X 1 - Y 0 - Y 1 : ℕ) : ℝ) := by
  have ha := (h.sy (show (0:Fin 9) ≤ 1 by decide)).trans_lt h.h1
  have hb := h.h1
  have ha' : (0 : ℝ) < X 1 - (Y 0 : ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  have hb' : (0 : ℝ) < X 1 - (Y 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hb)
  have he := deriv_nonneg h
  rw [tail7_all, sum_insert (by decide), sum_insert (by decide)] at he
  have he' : (∑ i ∈ tail7, 1 / ((X 1 : ℝ) - Y i)) =
      -(∑ i ∈ tail7, 1 / ((Y i : ℝ) - X 1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_div, neg_div, ← div_neg, neg_sub]
  rw [he'] at he
  rw [Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hsum : (∑ i ∈ tail7, 1 / ((Y i : ℝ) - X 1)) ≤
      1 / ((X 1 : ℝ) - Y 0) + 1 / ((X 1 : ℝ) - Y 1) := by
    linarith only [he]
  refine (mul_le_mul_of_nonneg_left hsum (mul_pos ha' hb').le).trans (le_of_eq ?_)
  field_simp
  ring

theorem initial {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    let x := X 1
    let a := Y 0
    let b := Y 1
    let r := (x-a)*(x-b)
    r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) := by
  have hxy := h.sx (show (1:Fin 9) ≤ 2 by decide)
  have ht (i) (hi : i ∈ tail7) : X 1 < Y i :=
    hxy.trans_lt (h.h2.trans_le (h.sy ((show ∀ j ∈ tail7, (2:Fin 9) ≤ j by decide) i hi)))
  exact right_bound h.pos ht (right_start_prod h _ le_rfl hxy ⟨1, rfl⟩)
    (right_start_zero h) (right_start_dr h) (n := 7) (by decide) (by decide)

end MGr

namespace MGr
open Finset

private theorem scale_product {I : Finset (Fin 9)} {A B C S T n : ℕ} {u v : Fin 9 → ℕ}
    (hC : 0 < C) (hI : I.card = n)
    (hu : A * (∏ i ∈ I, u i) = C) (hv : B * (∏ i ∈ I, v i) = C)
    (hst : ∀ i ∈ I, v i * S ≤ u i * T) :
    A*S^n ≤ B*T^n := by
  have hp : (∏ i ∈ I, v i * S) ≤ (∏ i ∈ I, u i * T) :=
    prod_le_prod (fun _ _ => Nat.zero_le _) hst
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, prod_const, hI] at hp
  apply le_of_mul_le_mul_left _ hC
  calc
    C*(A*S^n) = (A*B)*((∏ i ∈ I, v i)*S^n) := by rw [← hv]; ring
    _ ≤ (A*B)*((∏ i ∈ I, u i)*T^n) := Nat.mul_le_mul_left _ hp
    _ = C*(B*T^n) := by rw [← hu]; ring

private theorem gap_ratio {a b x M : ℕ} (hab : a ≤ b) (hbx : b ≤ x) (hxm : x ≤ M) :
    (x-b)*(M-a) ≤ (x-a)*(M-b) := by
  apply Int.ofNat_le.mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hbx, Nat.cast_sub (hab.trans (hbx.trans hxm)),
    Nat.cast_sub (hab.trans hbx), Nat.cast_sub (hbx.trans hxm)]
  have hab' : (a:ℤ) ≤ b := by exact_mod_cast hab
  have hxm' : (x:ℤ) ≤ M := by exact_mod_cast hxm
  nlinarith only [mul_nonneg (sub_nonneg.mpr hab') (sub_nonneg.mpr hxm')]

theorem band {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (t : ℕ) (ht : X 1 ≤ t) (ht' : t ≤ X 2) (he : ∃ i, X i = t) :
    Y 0 * Y 1 * Y 8^7 ≤ (t-Y 0)*(t-Y 1)*(Y 8-t)^7 := by
  refine scale_product h.pos (I := tail7) (by decide)
    (right_start_zero h) (right_start_prod h t ht ht' he) ?_
  intro i hi
  have hi' := (show ∀ j ∈ tail7, (2:Fin 9) ≤ j by decide) i hi
  have hx := (ht'.trans h.h2.le).trans (h.sy hi')
  have hm := h.sy (show i ≤ (8:Fin 9) by omega)
  simpa only [Nat.sub_zero] using gap_ratio (Nat.zero_le t) hx hm

theorem minC {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0 * Y 1 * Y 8 * (X 2+1)^6 ≤ C := by
  rw [← right_start_zero h, mul_assoc (Y 0 * Y 1),
    ← mul_prod_erase _ _ (by decide : (8:Fin 9) ∈ tail7)]
  apply Nat.mul_le_mul_left
  apply Nat.mul_le_mul_left
  have hc : (tail7.erase 8).card = 6 := by decide
  rw [← hc, ← prod_const]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro i hi
  exact h.h2.trans_le (h.sy ((show ∀ j ∈ tail7.erase 8, (2:Fin 9) ≤ j by decide) i hi))

private def tail6 : Finset (Fin 9) := {3,4,5,6,7,8}

private theorem first_value {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (i : Fin 9) (hi : i ≤ 1) :
    Y i * (X 1-Y i) * (X 2-Y i) * (∏ j ∈ tail6, (X j-Y i)) = C := by
  have ha := (h.sy hi).trans h.h1.le
  have hb := ha.trans (h.sx (show (1:Fin 9) ≤ 2 by decide))
  have hd : (∏ j ∈ tail6, ((Y i : ℤ) - X j)) =
      ((∏ j ∈ tail6, (X j - Y i) : ℕ) : ℤ) := by
    have hc : tail6.card = 6 := by decide
    calc
      _ = ∏ j ∈ tail6, -((X j - Y i : ℕ) : ℤ) := by
        refine prod_congr rfl fun j hj => ?_
        have hj' := (show ∀ j ∈ tail6, (2:Fin 9) ≤ j by decide) j hj
        rw [Nat.cast_sub (hb.trans (h.sx hj'))]
        ring
      _ = _ := by rw [prod_neg, hc, Nat.cast_prod]; norm_num
  have hz : poly Y (Y i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  have he := h.eq (Y i)
  have ht : (univ : Finset (Fin 9)) = insert 0 (insert 1 (insert 2 tail6)) := by decide
  rw [hz, poly, ht, prod_insert (by decide), prod_insert (by decide),
    prod_insert (by decide), hd, h.x0] at he
  apply Int.ofNat_injective
  change ((_ : ℕ) : ℤ) = (C : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, ← he]
  push_cast
  ring

theorem ratio {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0*(X 1-Y 0)*(X 2-Y 0)*(Y 8-Y 0)^6 ≤
      Y 1*(X 1-Y 1)*(X 2-Y 1)*(Y 8-Y 1)^6 := by
  refine scale_product h.pos (I := tail6) (by decide)
    (first_value h 0 (by decide)) (first_value h 1 le_rfl) ?_
  intro i hi
  have hi' := (show ∀ j ∈ tail6, (1:Fin 9) ≤ j by decide) i hi
  exact gap_ratio (h.sy (by decide)) (h.h1.le.trans (h.sx hi'))
    ((h.sx (show i ≤ (8:Fin 9) by omega)).trans h.h8.le)

end MGr

namespace MGr
open Finset

def rev9 (L : ℕ) (X : Fin 9 → ℕ) (i : Fin 9) := L - X i.rev

private lemma rev9_mono (L : ℕ) {X : Fin 9 → ℕ} (hm : Monotone X) :
    Monotone (rev9 L X) :=
  fun _ _ hij => Nat.sub_le_sub_left (hm (Fin.rev_le_rev.mpr hij)) _

private lemma rev9_poly (L : ℕ) (X : Fin 9 → ℕ) (hb : ∀ i, X i ≤ L) (t : ℤ) :
    poly (rev9 L X) t = -poly X (L - t) := by
  unfold poly rev9
  rw [← Equiv.prod_comp Fin.revPerm]
  have he (i : Fin 9) : t - ((L - X i : ℕ) : ℤ) = -((L : ℤ) - t - X i) := by
    rw [Nat.cast_sub (hb i)]
    ring
  simp only [Fin.revPerm_apply, Fin.rev_rev, he, prod_neg, card_univ, Fintype.card_fin]
  norm_num

private lemma rev9_ms (L : ℕ) (X : Fin 9 → ℕ) (hb : ∀ i, X i ≤ L) (k : ℕ) :
    ms (rev9 L X) k =
      ∑ j ∈ range (k+1), (-1:ℤ)^j * ms X j * (L:ℤ)^(k-j) * (k.choose j : ℤ) := by
  unfold ms rev9
  rw [← Equiv.sum_comp Fin.revPerm]
  have he (i : Fin 9) : ((L - X i : ℕ) : ℤ) = (-1:ℤ) * X i + L := by
    rw [Nat.cast_sub (hb i)]
    ring
  simp_rw [Fin.revPerm_apply, Fin.rev_rev, he, add_pow, mul_pow, mul_sum, sum_mul]
  exact sum_comm

theorem reverseOrdered {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Ordered (rev9 (Y 8) Y) (rev9 (Y 8) X) C := by
  have hx (i : Fin 9) : X i ≤ Y 8 := (h.sx (show i ≤ 8 by omega)).trans h.h8.le
  have hy (i : Fin 9) : Y i ≤ Y 8 := h.sy (by omega)
  have hd : Data (rev9 (Y 8) Y) (rev9 (Y 8) X) C := by
    refine ⟨rev9_mono _ h.sy, rev9_mono _ h.sx, Nat.sub_self _, h.pos, ?_, ?_⟩
    · intro t
      rw [rev9_poly _ _ hy, rev9_poly _ _ hx, neg_sub_neg]
      exact h.eq _
    · intro k hk
      rw [rev9_ms _ _ hy, rev9_ms _ _ hx]
      refine sum_congr rfl fun j hj => ?_
      rw [h.mom j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)]
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := interlace hd
  exact ⟨hd,h0,h1,h2,h3,h4,h5,h6,h7,h8⟩

end MGr

namespace MGr
def localized (L C a b x y : ℕ) : Prop :=
  let r := (x-a)*(x-b)
  0 < a ∧ a ≤ b ∧ b < x ∧ x ≤ y ∧
  r*(7*r)^7 ≤ (7*r+x*(2*x-a-b))^7*(a*b) ∧
  a*b*L^7 ≤ r*(L-x)^7 ∧
  a*b*L^7 ≤ (y-a)*(y-b)*(L-y)^7 ∧
  a*b*L*(y+1)^6 ≤ C ∧
  a*(x-a)*(y-a)*(L-a)^6 ≤ b*(x-b)*(y-b)*(L-b)^6

theorem locate {X Y : Fin 9 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    localized (Y 8) C (Y 0) (Y 1) (X 1) (X 2) := by
  have ha := h.h0
  rw [h.x0] at ha
  have hxy := h.sx (show (1:Fin 9) ≤ 2 by decide)
  exact ⟨ha,h.sy (by decide),h.h1,hxy,initial h,band h _ le_rfl hxy ⟨1,rfl⟩,
    band h _ hxy le_rfl ⟨2,rfl⟩,minC h,ratio h⟩
end MGr

open MGr
theorem OMA.solution : OMA.R_oeis_a239066_R1_H3_R1.H1 := by
  intro M A B H ha hb
  obtain ⟨X,Y,C,h,_,hM⟩ := normalize (M := M) A B H ha hb
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8⟩ := interlace h
  have d : Ordered X Y C := ⟨h,h0,h1,h2,h3,h4,h5,h6,h7,h8⟩
  have m9 := Cheb9.moment9 X Y C h.mom h.eq
  have dvd := Grid.factorial_extended X Y C h.mom h.eq m9
  have cap := Cheb9.cap X Y C (Y 8)
    (fun i => (h.sx (show i ≤ 8 by omega)).trans h8.le)
    (fun i => h.sy (show i ≤ 8 by omega)) h.mom h.eq
  have rev := locate (reverseOrdered d)
  have last : rev9 (Y 8) X 8 = Y 8 := by
    change Y 8 - X 0 = Y 8
    rw [h.x0, Nat.sub_zero]
  rw [last] at rev
  have e23 := h.sy (show (2:Fin 9) ≤ 3 by decide)
  have e34 := h.sx (show (3:Fin 9) ≤ 4 by decide)
  have e45 := h.sy (show (4:Fin 9) ≤ 5 by decide)
  have e56 := h.sx (show (5:Fin 9) ≤ 6 by decide)
  exact ⟨X,Y,C,h.x0,hM,h.pos,dvd,cap,h.eq,locate d,rev,by omega,
    h.sy (by decide),h7,h.sx (by decide),h8,by omega,by omega,by omega⟩

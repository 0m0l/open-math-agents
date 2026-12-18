import OMAReductions.R_oeis_a239066_R1
import Mathlib

/-!
# A239066, degree six

The size-seven ideal multigrade in the parent reduction attains 85.
Here we exclude maximum entry at most 84, allowing multiplicities.

Translate the least entry to zero. Newton identities give two monic
polynomials which differ by a positive constant C. Test polynomials of
degree at most six force the roots in the following order:

    0 < a ≤ b < x ≤ y < t ≤ z < u ≤ v < w ≤ q < r ≤ s' < L ≤ 83

The two multisets are (0,x,y,u,v,r,s') and (a,b,t,z,w,q,L).
We enumerate x,a,b,y,L,t, using product inequalities to bound the ranges.
For the remaining cubic (z-T)(w-T)(q-T), interpolate at 0,x,y, using
a derivative when x=y. Integrality forces C to be a multiple of an
explicit denominator, so only a short progression of cubics needs testing.
Finally we demand at least one root of the other polynomial in each of
(z,w) and (q,L). The necessary conditions alone exclude every possibility.

Source of the question and upper bound: https://oeis.org/A239066
-/

open OMA.S_oeis_a239066
namespace MGr
open Finset
def poly (x : Fin 7 → ℕ) (t : ℤ) := ∏ i : Fin 7, (t - (x i : ℤ))
def ms (x : Fin 7 → ℕ) (k : ℕ) : ℤ := ∑ i : Fin 7, (x i : ℤ) ^ k
structure Data (x y : Fin 7 → ℕ) (C : ℕ) : Prop where
  sx : Monotone x
  sy : Monotone y
  x0 : x 0 = 0
  xb : x 6 ≤ 83
  yb : y 6 ≤ 83
  pos : 0 < C
  eq : ∀ t : ℤ, poly x t - poly y t = (C : ℤ)
  mom : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k
end MGr

namespace MGr
structure Ordered (X Y : Fin 7 → ℕ) (C : ℕ) : Prop extends Data X Y C where
  h0 : X 0 < Y 0
  h1 : Y 1 < X 1
  h2 : X 2 < Y 2
  h3 : Y 3 < X 3
  h4 : X 4 < Y 4
  h5 : Y 5 < X 5
  h6 : X 6 < Y 6

def ok (n u v w : ℕ) : Bool :=
  let s := w-u-v
  let p := u*v
  decide (u+v ≤ w) &&
  if n = 4 then decide (16*p*(4*w-s)^2 ≤ (s*s+4*p)^2)
  else if n = 3 then decide (27*p*w ≤ s^3)
  else decide (625*p*w*(s*s+5*w*(u+v)) ≤ s^5 + 3125*p*p*w)

def initial (a b x : ℕ) : Bool :=
  let r := (x-a)*(x-b)
  decide (r*(5*r)^5 ≤ (5*r+x*(2*x-a-b))^5*(a*b))

def right (n x y a b L t : ℕ) : Bool :=
  let X := (x-a)*(x-b)*(if L = 0 then 1 else L-x)*(if t = 0 then 1 else t-x)
  let Y := (y-a)*(y-b)*(if L = 0 then 1 else L-y)*(if t = 0 then 1 else t-y)
  let G := a*b*(if L = 0 then 1 else L)*(if t = 0 then 1 else t)
  if x = y then
    if L = 0 then true else
    let R := (2*x-a-b)*(L-x)-(x-a)*(x-b)
    let R' := if t = 0 then R else R*(t-x)-(x-a)*(x-b)*(L-x)
    decide (X*(n*X)^n ≤ (n*X + x*R')^n*G)
  else ok n ((y-x)^n*X*Y) (x^n*X*G) (y^n*Y*G)

def left (a b x y L : ℕ) : Bool :=
  let J := a*(x-a)*(y-a)
  let K := b*(x-b)*(y-b)
  let G := L*(L-x)*(L-y)
  if a = b then
    let R := (x-a)*(y-a)-a*(x+y-2*a)
    let H := R*(L-a)-4*J
    decide (J*(4*J)^4 ≤ H^4*G)
  else ok 4 ((L-a)^4*J*G) ((b-a)^4*J*K) ((L-b)^4*K*G)

end MGr

namespace MGr
open OMA.S_oeis_a239066 Finset

/- Sorting gives two vectors with seven entries, keeping multiplicities. -/
private def asBag (x : Fin 7 → ℕ) := univ.val.map x

private lemma enumerate (X : Multiset ℕ) (h : X.card = 7) :
    ∃ x : Fin 7 → ℕ, Monotone x ∧ asBag x = X := by
  have aux (n : ℕ) (l : List ℕ) (hs : l.Pairwise (· ≤ ·)) (hl : l.length = n) :
      ∃ x : Fin n → ℕ, Monotone x ∧ univ.val.map x = (l : Multiset ℕ) := by
    subst n
    refine ⟨l.get, ?_, by rw [Fin.univ_val_map, List.ofFn_get]⟩
    intro i j hij
    rcases lt_or_eq_of_le hij with h | rfl
    · exact (List.pairwise_iff_get.mp hs) i j h
    · exact le_rfl
  obtain ⟨x, hx, he⟩ :=
    aux 7 X.sort (Multiset.pairwise_sort X (· ≤ ·)) (by rw [Multiset.length_sort, h])
  exact ⟨x, hx, he.trans (Multiset.sort_eq X (· ≤ ·))⟩

private lemma asBag_mem (x : Fin 7 → ℕ) (i : Fin 7) : x i ∈ asBag x :=
  Multiset.mem_map.mpr ⟨i, mem_univ i, rfl⟩

private lemma ms_cast (x : Fin 7 → ℕ) (k : ℕ) :
    ms x k = ((((asBag x).map (· ^ k)).sum : ℕ) : ℤ) := by
  simp only [ms, sum_eq_multiset_sum, asBag, Nat.cast_multiset_sum, Multiset.map_map,
    Function.comp_def, Nat.cast_pow]

private def zbag (x : Fin 7 → ℕ) := univ.val.map fun i ↦ (x i : ℤ)

/- Evaluate Newton's identities on the two vectors. -/
private lemma newton_step (x : Fin 7 → ℕ) (k : ℕ) :
    (k : ℤ) * (zbag x).esymm k = (-1 : ℤ) ^ (k + 1) *
      ∑ a ∈ antidiagonal k with a.1 < k,
        (-1 : ℤ) ^ a.1 * (zbag x).esymm a.1 * ms x a.2 := by
  simpa only [map_mul, map_natCast, map_pow, map_neg, map_one, map_sum,
    MvPolynomial.aeval_esymm_eq_multiset_esymm, MvPolynomial.psum,
    MvPolynomial.aeval_X, zbag, ms] using
      congrArg (MvPolynomial.aeval (R := ℤ) (fun i ↦ (x i : ℤ)))
        (MvPolynomial.mul_esymm_eq_sum (Fin 7) ℤ k)

private lemma elementary_eq {x y : Fin 7 → ℕ} (hm : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k)
    (k : ℕ) (hk : k ≤ 6) : (zbag x).esymm k = (zbag y).esymm k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases h0 : k = 0
    · subst k
      simp only [zbag, ← MvPolynomial.aeval_esymm_eq_multiset_esymm (Fin 7) ℤ,
        MvPolynomial.esymm_zero, map_one]
    apply mul_left_cancel₀ (Nat.cast_ne_zero.mpr h0 : (k : ℤ) ≠ 0)
    rw [newton_step, newton_step]
    congr 1
    apply sum_congr rfl
    intro a ha
    obtain ⟨h, hlt⟩ := mem_filter.mp ha
    have hh : a.1 + a.2 = k := mem_antidiagonal.mp h
    rw [ih _ hlt (by omega), hm _ (by omega)]

private noncomputable def characteristicPoly (x : Fin 7 → ℕ) :=
  ((zbag x).map fun a ↦ Polynomial.X - Polynomial.C a).prod

private lemma characteristic_eval (x : Fin 7 → ℕ) (t : ℤ) :
    Polynomial.eval t (characteristicPoly x) = poly x t := by
  simp only [characteristicPoly, Polynomial.eval_multiset_prod, zbag, Multiset.map_map,
    Function.comp_def, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
    poly, prod_eq_multiset_prod]

private lemma nonzero_constant {x y : Fin 7 → ℕ} (hne : asBag x ≠ asBag y)
    (hm : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k) :
    ∃ c : ℤ, c ≠ 0 ∧ ∀ t : ℤ, poly x t - poly y t = c := by
  let c := (zbag y).esymm 7 - (zbag x).esymm 7
  have hc : characteristicPoly x - characteristicPoly y = Polynomial.C c := by
    have card7 (u : Fin 7 → ℕ) : (zbag u).card = 7 := by simp [zbag]
    unfold characteristicPoly
    rw [Multiset.prod_X_sub_X_eq_sum_esymm, Multiset.prod_X_sub_X_eq_sum_esymm,
      card7, card7, ← sum_sub_distrib, sum_range_succ]
    have hsum : (∑ j ∈ range 7,
        ((-1 : Polynomial ℤ) ^ j * (Polynomial.C ((zbag x).esymm j) * Polynomial.X ^ (7 - j)) -
        (-1 : Polynomial ℤ) ^ j * (Polynomial.C ((zbag y).esymm j) * Polynomial.X ^ (7 - j)))) = 0 := by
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

private def subtractMin (x : Fin 7 → ℕ) (a : ℕ) := fun i ↦ x i - a

private lemma translated_poly (x : Fin 7 → ℕ) (a : ℕ) (ha : ∀ i, a ≤ x i) (t : ℤ) :
    poly (subtractMin x a) t = poly x (t + a) := by
  refine prod_congr rfl fun i _ ↦ ?_
  rw [subtractMin, Nat.cast_sub (ha i)]
  ring

private lemma translated_ms (x : Fin 7 → ℕ) (a : ℕ) (ha : ∀ i, a ≤ x i) (k : ℕ) :
    ms (subtractMin x a) k =
      ∑ j ∈ range (k + 1), ms x j * (-(a : ℤ)) ^ (k-j) * (k.choose j : ℤ) := by
  unfold ms subtractMin
  have he (i : Fin 7) : (↑(x i - a) : ℤ) = (x i : ℤ) - a := Nat.cast_sub (ha i)
  simp_rw [he, sub_eq_add_neg, add_pow, sum_mul]
  exact sum_comm

private lemma ordered_data {x y : Fin 7 → ℕ} (sx : Monotone x) (sy : Monotone y)
    (h0 : x 0 ≤ y 0) (hp : 0 < x 0) (hb : x 6 < 85) (hb' : y 6 < 85)
    (hne : asBag x ≠ asBag y) (hm : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k) :
    ∃ (x y : Fin 7 → ℕ) (C : ℕ), Data x y C := by
  obtain ⟨c, hc, he⟩ := nonzero_constant hne hm
  let a := x 0
  have ha (i : Fin 7) : a ≤ x i := sx (Fin.zero_le i)
  have ha' (i : Fin 7) : a ≤ y i := h0.trans (sy (Fin.zero_le i))
  have hz : poly x a = 0 := prod_eq_zero (mem_univ (0 : Fin 7)) (sub_self _)
  have hz' : -poly y a = ∏ i : Fin 7, ((y i : ℤ) - a) := by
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
      fun i j h ↦ Nat.sub_le_sub_right (sy h) a, Nat.sub_self _, ?_, ?_, by omega, ?_, ?_⟩⟩
  · change x 6 - x 0 ≤ 83
    omega
  · change y 6 - x 0 ≤ 83
    omega
  · intro t
    rw [translated_poly x a ha, translated_poly y a ha', he, Int.toNat_of_nonneg hnn]
  · intro k hk
    rw [translated_ms x a ha, translated_ms y a ha']
    refine sum_congr rfl fun j hj ↦ ?_
    rw [hm j ((Nat.le_of_lt_succ (mem_range.mp hj)).trans hk)]

theorem normalize (X Y : Multiset ℕ)
    (h : OMA.S_oeis_a239066.IsPositiveIdealMultigrade 6 X Y)
    (hx : ∀ a ∈ X, a < 85) (hy : ∀ b ∈ Y, b < 85) :
    ∃ (x y : Fin 7 → ℕ) (C : ℕ), Data x y C := by
  obtain ⟨hX, hY, hne, hxp, hyp, he⟩ := h
  obtain ⟨x, sx, rfl⟩ := enumerate X hX
  obtain ⟨y, sy, rfl⟩ := enumerate Y hY
  have hm (k : ℕ) (hk : k ≤ 6) : ms x k = ms y k := by
    by_cases h0 : k = 0
    · simp [ms, h0]
    · rw [ms_cast, ms_cast, he k (mem_Icc.mpr ⟨by omega, hk⟩)]
  rcases le_total (x 0) (y 0) with h0 | h0
  · exact ordered_data sx sy h0 (hxp _ (asBag_mem x 0))
      (hx _ (asBag_mem x 6)) (hy _ (asBag_mem y 6)) hne hm
  · exact ordered_data sy sx h0 (hyp _ (asBag_mem y 0))
      (hy _ (asBag_mem y 6)) (hx _ (asBag_mem x 6)) hne.symm (fun k hk ↦ (hm k hk).symm)

end MGr

namespace MGr
open Finset

/-- Equal moments also give equal sums against products of linear factors. -/
private theorem testMoment {ι : Type} [DecidableEq ι] {x y : Fin 7 → ℕ}
    (hm : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k)
    (z : ι → ℕ) (s : Finset ι) (k : ℕ) (hk : k + s.card ≤ 6) :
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

private def slice (x : Fin 7 → ℕ) (A : Finset (Fin 7)) (t : ℕ) : ℤ :=
  ∏ i ∈ A, ((t : ℤ) - x i)

private lemma slice_all (x : Fin 7 → ℕ) (A : Finset (Fin 7)) (t : ℕ) :
    slice x A t * slice x Aᶜ t = poly x t :=
  prod_mul_prod_compl A (fun i => (t : ℤ) - x i)

private lemma slice_self {x : Fin 7 → ℕ} {A : Finset (Fin 7)} {i : Fin 7}
    (hi : i ∈ A) : slice x A (x i) = 0 :=
  prod_eq_zero hi (sub_self _)

/-- Suppose that the two monic products take opposite nonzero constants on
each other's roots. To exclude yᵢ < xᵢ, test the moments against the product
vanishing on the first i roots of x and on the roots of y greater than xᵢ.
The signs on all remaining roots agree within each family, even with repeated
roots. On the y side the contribution from yᵢ is strictly positive. -/
private theorem orderAt {x y : Fin 7 → ℕ} {d : ℤ} (hx : Monotone x) (hy : Monotone y)
    (hxval : ∀ j, poly x (y j) = d)
    (hyval : ∀ j, poly y (x j) = -d)
    (hm : ∀ k : ℕ, k ≤ 6 → ms x k = ms y k) (i : Fin 7)
    (hd : 0 < (-1 : ℤ)^(7 - i.val) * (-d)) : x i < y i := by
  have dn : d ≠ 0 := by intro h; simp [h] at hd
  have ne (j l : Fin 7) : x j ≠ y l := by
    intro he
    have h := hxval l
    rw [← he] at h
    exact dn (h.symm.trans (prod_eq_zero (mem_univ j) (sub_self _)))
  by_contra! hle
  have hlt : y i < x i := lt_of_le_of_ne hle (ne i i).symm
  let A := Iio i
  let B := univ.filter (fun j => x i < y j)
  have hc : A.card + B.card ≤ 6 := by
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
  have low {j : Fin 7} (hj : j ∉ B) : y j < x i := by
    simp [B] at hj
    exact lt_of_le_of_ne hj (ne i j).symm
  have posB (t : ℕ) (ht : x i ≤ t) : 0 < slice y Bᶜ t := by
    apply prod_pos
    intro j hj
    have := low (mem_compl.mp hj)
    omega
  have hX (j : Fin 7) : d * f (x j) ≤ 0 := by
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
  have hY (j : Fin 7) (hj : j ∉ B) : 0 < d * f (y j) := by
    have hneg : 0 < slice y B (y j) * slice y B (x i) := by
      unfold slice
      rw [← prod_mul_distrib]
      apply prod_pos
      intro l hl
      have := (mem_filter.mp hl).2
      have := low hj
      exact mul_pos_of_neg_of_neg (by omega) (by omega)
    have hsgn : 0 < (-1 : ℤ)^(7 - i.val) * slice y B (x i) := by
      apply pos_of_mul_pos_left _ (posB _ le_rfl).le
      rw [mul_assoc, slice_all, hyval]
      exact hd
    have hsame : 0 < (-1 : ℤ)^(7 - i.val) * slice y B (y j) := by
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
      have HA : Aᶜ.card = 7 - i.val := by simp [A, card_compl]
      have hfac : slice x Aᶜ (y j) =
          (-1 : ℤ)^(7 - i.val) * ∏ l ∈ Aᶜ, ((x l : ℤ) - y j) := by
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

theorem interlace {x y : Fin 7 → ℕ} {C : ℕ} (h : Data x y C) :
    x 0 < y 0 ∧ y 1 < x 1 ∧ x 2 < y 2 ∧ y 3 < x 3 ∧
    x 4 < y 4 ∧ y 5 < x 5 ∧ x 6 < y 6 := by
  have root (z : Fin 7 → ℕ) (j : Fin 7) : poly z (z j) = 0 :=
    prod_eq_zero (mem_univ j) (sub_self _)
  have hv (j : Fin 7) : poly x (y j) = C := by
    simpa [root] using h.eq (y j)
  have hw (j : Fin 7) : poly y (x j) = -(C : ℤ) := by
    have := h.eq (x j)
    rw [root] at this
    omega
  have f := orderAt h.sx h.sy hv hw h.mom
  have g := orderAt h.sy h.sx hw (fun j => by simpa using hv j)
    (fun k hk => (h.mom k hk).symm)
  have hp := h.pos
  exact ⟨f 0 (by norm_num; omega), g 1 (by norm_num; omega),
    f 2 (by norm_num; omega), g 3 (by norm_num; omega),
    f 4 (by norm_num; omega), g 5 (by norm_num; omega), f 6 (by norm_num; omega)⟩

end MGr

namespace MGr
open Finset

/-- At each of the two first interior roots of X the product for Y has
exactly the same value as at zero. -/
private lemma tail_balance {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (i : Fin 7) (h1 : Y 1 < X i) (h2 : X i < Y 2) :
    Y 0 * Y 1 * Y 2 * Y 3 * Y 4 * Y 5 * Y 6 =
      (X i - Y 0) * (X i - Y 1) * (Y 2 - X i) * (Y 3 - X i) *
      (Y 4 - X i) * (Y 5 - X i) * (Y 6 - X i) := by
  have atX (j : Fin 7) : poly Y (X j) = -(C : ℤ) := by
    have H := h.eq (X j)
    have r : poly X (X j) = 0 := prod_eq_zero (mem_univ j) (sub_self _)
    rw [r] at H
    omega
  have E := (atX 0).trans (atX i).symm
  rw [h.x0, Nat.cast_zero, poly, poly, Fin.prod_univ_seven, Fin.prod_univ_seven] at E
  have h0 := (h.sy (by decide : (0 : Fin 7) ≤ 1)).trans h1.le
  have h3 := h2.le.trans (h.sy (by decide : (2 : Fin 7) ≤ 3))
  have h4 := h2.le.trans (h.sy (by decide : (2 : Fin 7) ≤ 4))
  have h5 := h2.le.trans (h.sy (by decide : (2 : Fin 7) ≤ 5))
  have h6 := h2.le.trans (h.sy (by decide : (2 : Fin 7) ≤ 6))
  apply (Nat.cast_injective (R := ℤ))
  simp only [Nat.cast_mul, Nat.cast_sub h0, Nat.cast_sub h1.le, Nat.cast_sub h2.le,
    Nat.cast_sub h3, Nat.cast_sub h4, Nat.cast_sub h5, Nat.cast_sub h6]
  rw [show (X i : ℤ) - Y 2 = -((Y 2 : ℤ) - X i) from (neg_sub _ _).symm,
      show (X i : ℤ) - Y 3 = -((Y 3 : ℤ) - X i) from (neg_sub _ _).symm,
      show (X i : ℤ) - Y 4 = -((Y 4 : ℤ) - X i) from (neg_sub _ _).symm,
      show (X i : ℤ) - Y 5 = -((Y 5 : ℤ) - X i) from (neg_sub _ _).symm,
      show (X i : ℤ) - Y 6 = -((Y 6 : ℤ) - X i) from (neg_sub _ _).symm] at E
  simpa only [zero_sub, neg_mul_neg, neg_mul, mul_neg, neg_neg, neg_inj] using E

/-- Comparison of (r−w)/r at two points, with the denominators cleared. -/
private lemma rate_le {w r s : ℕ} (hr : r ≤ s) :
    (r - w) * s ≤ (s - w) * r := by
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm s r]
  exact Nat.sub_le_sub_left (Nat.mul_le_mul_left w hr) _

private lemma rate_lt {w r s : ℕ} (hw : 0 < w) (hwr : w < r) (hr : r < s) :
    (r - w) * s < (s - w) * r := by
  rw [Nat.sub_mul, Nat.sub_mul, mul_comm s r]
  exact Nat.sub_lt_sub_left (by rw [mul_comm r s]; exact Nat.mul_lt_mul_of_pos_right (hwr.trans hr) (hw.trans hwr))
    (Nat.mul_lt_mul_of_pos_left hr hw)

/-- Simultaneous comparison of four factors. -/
private lemma rate_four {a b c d e f g h w : ℕ}
    (h5 : a ≤ e) (h6 : b ≤ f) (h7 : c ≤ g) (h8 : d ≤ h) :
    ((a-w)*(b-w)*(c-w)*(d-w)) * (e*f*g*h) ≤
    ((e-w)*(f-w)*(g-w)*(h-w)) * (a*b*c*d) := by
  have E := Nat.mul_le_mul (Nat.mul_le_mul (rate_le (w := w) h5) (rate_le (w := w) h6))
    (Nat.mul_le_mul (rate_le (w := w) h7) (rate_le (w := w) h8))
  simpa only [mul_assoc, mul_comm, mul_left_comm] using E

private lemma rate_cap {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (i : Fin 7) (h1 : Y 1 < X i) (h2 : X i < Y 2) {L : ℕ} (hL : Y 6 ≤ L) :
    Y 0 * Y 1 * L^4 * Y 2 ≤ (X i - Y 0) * (X i - Y 1) * (L - X i)^4 * (Y 2 - X i) := by
  have h3 := h2.trans_le (h.sy (by decide : (2 : Fin 7) ≤ 3))
  have h4 := h2.trans_le (h.sy (by decide : (2 : Fin 7) ≤ 4))
  have h5 := h2.trans_le (h.sy (by decide : (2 : Fin 7) ≤ 5))
  have h6 := h2.trans_le (h.sy (by decide : (2 : Fin 7) ≤ 6))
  have cmp := rate_four (w := X i)
    ((h.sy (by decide : (3 : Fin 7) ≤ 6)).trans hL)
    ((h.sy (by decide : (4 : Fin 7) ≤ 6)).trans hL)
    ((h.sy (by decide : (5 : Fin 7) ≤ 6)).trans hL) hL
  have hpos : 0 < Y 3 * Y 4 * Y 5 * Y 6 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.zero_lt_of_lt h3) (Nat.zero_lt_of_lt h4))
      (Nat.zero_lt_of_lt h5)) (Nat.zero_lt_of_lt h6)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ = (Y 0 * Y 1 * Y 2 * Y 3 * Y 4 * Y 5 * Y 6) * (L*L*L*L) := by ring
    _ = (X i - Y 0) * (X i - Y 1) * (Y 2 - X i) *
        (((Y 3 - X i) * (Y 4 - X i) * (Y 5 - X i) * (Y 6 - X i)) * (L*L*L*L)) := by
      rw [tail_balance h i h1 h2]
      ac_rfl
    _ ≤ _ := by
      have := Nat.mul_le_mul_left ((X i - Y 0) * (X i - Y 1) * (Y 2 - X i)) cmp
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using this

theorem Ordered.max_filter {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0 * Y 1 * 83^5 < (X 1 - Y 0) * (X 1 - Y 1) * (83 - X 1)^5 := by
  have tlt : Y 2 < 83 := calc
    _ ≤ Y 3 := h.sy (by decide)
    _ < X 3 := h.h3
    _ ≤ X 4 := h.sx (by decide)
    _ < Y 4 := h.h4
    _ ≤ Y 6 := h.sy (by decide)
    _ ≤ 83 := h.yb
  have xt := (h.sx (by decide : (1 : Fin 7) ≤ 2)).trans_lt h.h2
  have hx := Nat.zero_lt_of_lt h.h1
  have h0 := (h.sy (by decide : (0 : Fin 7) ≤ 1)).trans_lt h.h1
  have A := rate_cap h 1 h.h1 xt h.yb
  have B := rate_lt hx xt tlt
  have pos : 0 < (X 1 - Y 0) * (X 1 - Y 1) * (83 - X 1)^4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt h0) (Nat.sub_pos_of_lt h.h1))
      (pow_pos (Nat.sub_pos_of_lt (xt.trans tlt)) _)
  apply Nat.lt_of_mul_lt_mul_right (a := Y 2)
  calc
    _ = Y 0 * Y 1 * 83^4 * Y 2 * 83 := by rw [pow_succ]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_right _ A
    _ < _ := by
      rw [pow_succ _ 4]
      simp only [mul_assoc]
      simpa only [mul_assoc] using Nat.mul_lt_mul_of_pos_left B pos

theorem Ordered.sum_lt {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0 + Y 1 < X 1 := by
  have hab : Y 0 * Y 1 < (X 1 - Y 0) * (X 1 - Y 1) :=
    Nat.lt_of_mul_lt_mul_right
      (h.max_filter.trans_le (Nat.mul_le_mul_left _
        (Nat.pow_le_pow_left (Nat.sub_le _ _) 5)))
  have hb := h.h1
  have ha := (h.sy (by decide : (0 : Fin 7) ≤ 1)).trans_lt hb
  have hx : 0 < X 1 := Nat.zero_lt_of_lt ha
  have D := Nat.sub_add_cancel hb.le
  have E := Nat.sub_add_cancel ha.le
  nlinarith [congrArg (fun n => (X 1 - Y 0) * n) D,
    congrArg (fun n => n * Y 1) E, congrArg (fun n => n * X 1) E]

theorem Ordered.lower_filter {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    let H := (X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2)^4
    let K := Y 0 * Y 1 * (Y 6)^4
    K < H ∧ H * X 2 ≤ (H - K) * Y 2 := by
  have hb := h.h1.trans_le (h.sx (by decide : (1 : Fin 7) ≤ 2))
  have ha := (h.sy (by decide : (0 : Fin 7) ≤ 1)).trans_lt hb
  have hx := Nat.zero_lt_of_lt hb
  have hy := h.h2.trans_le (h.sy (by decide : (2 : Fin 7) ≤ 6))
  have A := rate_cap h 2 hb h.h2 (L := Y 6) le_rfl
  have hp : 0 < (X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2)^4 :=
    Nat.mul_pos (Nat.mul_pos (Nat.sub_pos_of_lt ha) (Nat.sub_pos_of_lt hb))
      (pow_pos (Nat.sub_pos_of_lt hy) _)
  dsimp only
  constructor
  · exact Nat.lt_of_mul_lt_mul_right
      (A.trans_lt (Nat.mul_lt_mul_of_pos_left (Nat.sub_lt (hx.trans h.h2) hx) hp))
  · rw [Nat.sub_mul _ _ (Y 2)]
    rw [Nat.mul_sub] at A
    have := Nat.mul_le_mul_left ((X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2)^4) h.h2.le
    omega

theorem Ordered.upper_filter {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    (Y 2 - X 2)^4 * (X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2) ≤ (Y 2)^4 * Y 0 * Y 1 * Y 6 := by
  have hb := h.h1.trans_le (h.sx (by decide : (1 : Fin 7) ≤ 2))
  have h3 := h.sy (by decide : (2 : Fin 7) ≤ 3)
  have h4 := h.sy (by decide : (2 : Fin 7) ≤ 4)
  have h5 := h.sy (by decide : (2 : Fin 7) ≤ 5)
  have ht := Nat.zero_lt_of_lt h.h2
  have cmp := rate_four (w := X 2) (le_refl (Y 2)) h3 h4 h5
  have hpos : 0 < Y 2 * Y 3 * Y 4 * Y 5 :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos ht (ht.trans_le h3)) (ht.trans_le h4)) (ht.trans_le h5)
  apply Nat.le_of_mul_le_mul_right _ hpos
  calc
    _ ≤ (X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2) *
        (((Y 2 - X 2) * (Y 3 - X 2) * (Y 4 - X 2) * (Y 5 - X 2)) * (Y 2 * Y 2 * Y 2 * Y 2)) := by
      have := Nat.mul_le_mul_left ((X 2 - Y 0) * (X 2 - Y 1) * (Y 6 - X 2)) cmp
      simpa only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm] using this
    _ = (Y 0 * Y 1 * Y 2 * Y 3 * Y 4 * Y 5 * Y 6) * (Y 2)^4 := by
      rw [tail_balance h 2 hb h.h2]
      simp only [pow_succ, pow_zero, one_mul, mul_assoc, mul_comm, mul_left_comm]
    _ = _ := by ac_rfl
end MGr

namespace MGr

open Finset

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
private theorem ok_of_powers {n u v w : ℕ} (hn : n = 3 ∨ n = 4 ∨ n = 5)
    {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hu : (u : ℝ) = x ^ n) (hv : (v : ℝ) = y ^ n)
    (hw : (x + y) ^ n ≤ (w : ℝ)) : ok n u v w = true := by
  obtain ⟨z, hz, he⟩ := exists_nonneg_add_of_le hw
  have h : u + v ≤ w := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_add, hu, hv, ← he, ← sub_nonneg]
    rcases hn with rfl | rfl | rfl <;> ring_nf <;> positivity
  have h₁ : v ≤ w-u := by omega
  have h₂ : u ≤ w := by omega
  have h₃ : w-u-v ≤ 4*w := by omega
  rcases hn with rfl | rfl | rfl
  all_goals
    simp [ok, h]
    rw [← Nat.cast_le (α := ℝ)]
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_sub h₃,
      Nat.cast_sub h₁, Nat.cast_sub h₂, Nat.cast_ofNat, hu, hv, ← he]
    rw [← sub_nonneg]
    ring_nf
    positivity

private theorem mean_part {α : Type*} (I : Finset α) (A D : α → ℕ)
    {n u w k : ℕ} (hn : 0 < n) (hc : I.card = n) (hk : 0 < k) (hw : 0 < w)
    (ha : u*k ≤ ∏ i ∈ I, A i) (hd : ∏ i ∈ I, D i = w*k) :
    (u : ℝ) ^ (n : ℝ)⁻¹ / (w : ℝ) ^ (n : ℝ)⁻¹ ≤
      (∑ i ∈ I, (A i : ℝ) / D i) / n := by
  have c : 0 < ∑ _i ∈ I, (1 : ℝ) := by simpa [hc] using hn
  have g := Real.geom_mean_le_arith_mean I (fun _ => 1)
    (fun i => (A i : ℝ) / D i) (by intros; norm_num) c (by intros; positivity)
  simp only [sum_const, nsmul_eq_mul, mul_one, hc, Real.rpow_one, one_mul, prod_div_distrib] at g
  apply le_trans _ g
  rw [← Real.div_rpow (by positivity) (by positivity)]
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  rw [← Nat.cast_prod, ← Nat.cast_prod, hd, Nat.cast_mul]
  have hw' : 0 < (w : ℝ) := by positivity
  have hk' : 0 < (k : ℝ) := by positivity
  rw [div_le_div_iff₀ hw' (by positivity), mul_left_comm, ← mul_assoc]
  have lp : (u : ℝ)*k ≤ (∏ i ∈ I, A i : ℕ) := by exact_mod_cast ha
  nlinarith only [mul_le_mul_of_nonneg_right lp hw'.le]

theorem prod_ok_le {α : Type*} (I : Finset α) (A B : α → ℕ) {n u v w k : ℕ}
    (hn : n = 3 ∨ n = 4 ∨ n = 5) (hc : I.card = n) (hk : 0 < k)
    (ha : ∏ i ∈ I, A i = u*k) (hb : v*k ≤ ∏ i ∈ I, B i)
    (hw : ∏ i ∈ I, (A i + B i) = w*k) : ok n u v w = true := by
  have hn' : 0 < n := by omega
  by_cases hz : w = 0
  · have hu₀ : u*k ≤ w*k := by
      rw [← ha, ← hw]
      exact prod_le_prod' (fun i _ => Nat.le_add_right _ _)
    have hv₀ : v*k ≤ w*k := by
      rw [← hw]
      exact hb.trans (prod_le_prod' (fun i _ => Nat.le_add_left _ _))
    have hu := Nat.le_of_mul_le_mul_right hu₀ hk
    have hv := Nat.le_of_mul_le_mul_right hv₀ hk
    have : u = 0 := by omega
    have : v = 0 := by omega
    subst w u v
    simp [ok]
  have hw' : 0 < w := by omega
  have a := mean_part I A (fun i => A i + B i) hn' hc hk hw' ha.ge hw
  have b := mean_part I B (fun i => A i + B i) hn' hc hk hw' hb hw
  have h := add_le_add a b
  rw [← add_div, ← add_div, ← sum_add_distrib] at h
  have eq : ∑ i ∈ I, ((A i : ℝ) / ↑(A i+B i) + (B i : ℝ) / ↑(A i+B i)) =
      ∑ _i ∈ I, (1 : ℝ) := by
    refine sum_congr rfl fun i hi => ?_
    have hne : A i+B i ≠ 0 := by
      intro hzero
      have hh := prod_eq_zero hi (f := fun i => A i+B i) hzero
      rw [hw] at hh
      exact (Nat.mul_pos hw' hk).ne' hh
    rw [← add_div, ← Nat.cast_add, div_self (by exact_mod_cast hne)]
  rw [eq, sum_const, nsmul_eq_mul, mul_one, hc, div_self (by positivity),
    div_le_iff₀ (by positivity), one_mul] at h
  apply ok_of_powers hn (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_inv_natCast_pow (by positivity) hn'.ne').symm
    (Real.rpow_inv_natCast_pow (by positivity) hn'.ne').symm
  have hpow := pow_le_pow_left₀ (by positivity) h n
  rwa [Real.rpow_inv_natCast_pow (by positivity) hn'.ne'] at hpow

theorem prod_ok {α : Type*} (I : Finset α) (A B : α → ℕ) {n u v w k : ℕ}
    (hn : n = 3 ∨ n = 4 ∨ n = 5) (hc : I.card = n) (hk : 0 < k)
    (ha : ∏ i ∈ I, A i = u*k) (hb : ∏ i ∈ I, B i = v*k)
    (hw : ∏ i ∈ I, (A i + B i) = w*k) : ok n u v w = true :=
  prod_ok_le I A B hn hc hk ha hb.ge hw
end MGr

namespace MGr
open Finset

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

/-! ### Consequences of differentiating the constant-difference identity -/

open Finset

private def omitFactor (u : Fin 7 → ℕ) (t : ℤ) (i : Fin 7) : ℤ :=
  ∏ k ∈ univ.erase i, (t - u k)

open Polynomial in
private lemma equalSlopes {x y : Fin 7 → ℕ} {c : ℤ}
    (he : ∀ t, poly x t - poly y t = c) (t : ℤ) :
    ∑ i, omitFactor x t i = ∑ i, omitFactor y t i := by
  let f (z : Fin 7 → ℕ) := ∏ k : Fin 7, (X - C (z k : ℤ))
  have hf : f x - f y = C c := by
    refine Polynomial.funext fun r => ?_
    simpa only [f, poly, eval_sub, eval_prod, eval_X, eval_C] using he r
  have hd := congrArg derivative hf
  rw [derivative_sub, derivative_C, sub_eq_zero] at hd
  simpa only [f, derivative_prod_finset, derivative_X_sub_C, mul_one, eval_finsetSum,
    eval_prod, eval_sub, eval_X, eval_C, omitFactor] using congrArg (eval t) hd

private lemma slopeAtRoot {x y : Fin 7 → ℕ} {c : ℤ}
    (he : ∀ t, poly x t - poly y t = c) (hc : c ≠ 0) (i : Fin 7) :
    (-(c : ℝ)) * (∑ k : Fin 7, (1:ℝ) / ((x i:ℝ) - y k)) =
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

private lemma repeatedRoot {x y : Fin 7 → ℕ} {c : ℤ}
    (he : ∀ t, poly x t - poly y t = c) (hc : c ≠ 0)
    {t : ℕ} {i j : Fin 7} (hne : i ≠ j) (hi : x i = t) (hj : x j = t) :
    (∑ k : Fin 7, (1:ℝ) / ((t:ℝ) - y k)) = 0 := by
  have hd := slopeAtRoot he hc i
  rw [hi, show omitFactor x t i = 0 from
    prod_eq_zero (mem_erase.mpr ⟨Ne.symm hne, mem_univ j⟩) (by rw [hj, sub_self]),
    Int.cast_zero] at hd
  exact (mul_eq_zero.mp hd).resolve_left (by exact_mod_cast neg_ne_zero.mpr hc)

theorem deriv_vanish {X Y : Fin 7 → ℕ} {C : ℕ} (h : Data X Y C) {t : ℕ} {i j : Fin 7}
    (hne : i ≠ j) (hi : X i = t) (hj : X j = t) :
    (∑ k : Fin 7, (1:ℝ) / ((t:ℝ) - Y k)) = 0 :=
  repeatedRoot h.eq (by exact_mod_cast h.pos.ne') hne hi hj

theorem deriv_vanish_rev {X Y : Fin 7 → ℕ} {C : ℕ} (h : Data X Y C) {t : ℕ} {i j : Fin 7}
    (hne : i ≠ j) (hi : Y i = t) (hj : Y j = t) :
    (∑ k : Fin 7, (1:ℝ) / ((t:ℝ) - X k)) = 0 :=
  repeatedRoot (c := -(C:ℤ)) (fun t => by rw [← h.eq t, neg_sub])
    (neg_ne_zero.mpr (by exact_mod_cast h.pos.ne')) hne hi hj

theorem deriv_nonneg {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    0 ≤ ∑ k : Fin 7, (1:ℝ) / ((X 1:ℝ) - Y k) := by
  have hd := slopeAtRoot h.eq (by exact_mod_cast h.pos.ne') 1
  have hn : omitFactor X (X 1) 1 ≤ 0 := by
    have hpos : 0 ≤ (X 1:ℤ) - X 0 := sub_nonneg.mpr (by exact_mod_cast h.sx (by decide : (0:Fin 7) ≤ 1))
    let S := (univ.erase (1 : Fin 7)).erase 0
    have hc : S.card = 5 := by decide
    have hprod : 0 ≤ ∏ i ∈ S, ((X i:ℤ) - X 1) := by
      apply prod_nonneg
      intro i hi
      have hi' := (mem_erase.mp hi).1
      have hi1 : (1:Fin 7) ≤ i := by omega
      exact sub_nonneg.mpr (by exact_mod_cast h.sx hi1)
    unfold omitFactor
    rw [← mul_prod_erase _ _ (by decide : (0:Fin 7) ∈ univ.erase 1)]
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

/-- For the remaining roots on the right, the three product identities at
0, x, y and a bound from the logarithmic derivative at x. -/
private structure RightTail (Y : Fin 7 → ℕ) (I : Finset (Fin 7))
    (x y V W G R C : ℕ) : Prop where
  xy : x ≤ y
  after : ∀ i ∈ I, y < Y i
  pos : 0 < C
  pv : V * ∏ i ∈ I, (Y i - x) = C
  pw : W * ∏ i ∈ I, (Y i - y) = C
  pg : G * ∏ i ∈ I, Y i = C
  dr : (V : ℝ) * (∑ i ∈ I, 1 / ((Y i : ℝ) - x)) ≤ R

private theorem right_strip {Y : Fin 7 → ℕ} {I : Finset (Fin 7)}
    {x y V W G R C : ℕ} {j : Fin 7} (hj : j ∉ I)
    (h : RightTail Y (insert j I) x y V W G R C) :
    RightTail Y I x y (V * (Y j - x)) (W * (Y j - y)) (G * Y j)
      (R * (Y j - x) - V) C := by
  refine ⟨h.xy, fun i hi => h.after i (mem_insert_of_mem hi), h.pos, ?_, ?_, ?_, ?_⟩
  · simpa only [prod_insert hj, mul_assoc] using h.pv
  · simpa only [prod_insert hj, mul_assoc] using h.pw
  · simpa only [prod_insert hj, mul_assoc] using h.pg
  have hx : x < Y j := h.xy.trans_lt (h.after j (mem_insert_self _ _))
  have hz : (0 : ℝ) < Y j - (x : ℝ) := sub_pos.mpr (by exact_mod_cast hx)
  have he := h.dr
  rw [sum_insert hj, mul_add] at he
  rw [Nat.cast_mul, Nat.cast_sub hx.le]
  have hsub : ((R : ℝ) * ((Y j : ℝ) - x)) ≤
      ((R * (Y j - x) - V : ℕ) : ℝ) + V := by
    rw [← Nat.cast_sub hx.le, ← Nat.cast_mul, ← Nat.cast_add]
    exact_mod_cast (show R * (Y j - x) ≤ R * (Y j - x) - V + V by omega)
  have hev := mul_le_mul_of_nonneg_right he hz.le
  rw [add_mul, mul_assoc (V : ℝ), one_div, inv_mul_cancel₀ hz.ne', mul_one] at hev
  linarith only [hev, hsub]

private theorem right_bound {Y : Fin 7 → ℕ} {I : Finset (Fin 7)}
    {x y V W G R C n : ℕ} (h : RightTail Y I x y V W G R C)
    (hc : I.card = n) (hn : 0 < n) :
    V * (n * V)^n ≤ (n * V + x * R)^n * G := by
  have hv : 0 < V := Nat.pos_of_ne_zero fun he => by
    have hh := h.pv; rw [he, zero_mul] at hh; exact h.pos.ne hh
  have hv' : (0 : ℝ) < V := by exact_mod_cast hv
  have hx (i) (hi : i ∈ I) : x < Y i := h.xy.trans_lt (h.after i hi)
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
    linarith only [mul_le_mul_of_nonneg_left h.dr (Nat.cast_nonneg (α := ℝ) x)]
  have he := prod_bound I f hc hn hv' hf hs
  have hg : (G : ℝ) * (∏ i ∈ I, (Y i : ℝ)) = C := by exact_mod_cast h.pg
  have ht : (V : ℝ) * (∏ i ∈ I, ((Y i : ℝ) - x)) = C := by
    have h' := congrArg (Nat.cast : ℕ → ℝ) h.pv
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

private theorem right_ok {Y : Fin 7 → ℕ} {I : Finset (Fin 7)}
    {x y V W G R C n : ℕ} (h : RightTail Y I x y V W G R C)
    (hc : I.card = n) (hn : n = 3 ∨ n = 4 ∨ n = 5) :
    ok n ((y-x)^n*V*W) (x^n*V*G) (y^n*W*G) = true := by
  have hv : V ≠ 0 := fun he => by
    have hh := h.pv; rw [he, zero_mul] at hh; exact h.pos.ne hh
  have hw : W ≠ 0 := fun he => by
    have hh := h.pw; rw [he, zero_mul] at hh; exact h.pos.ne hh
  have hg : G ≠ 0 := fun he => by
    have hh := h.pg; rw [he, zero_mul] at hh; exact h.pos.ne hh
  let D := V * W * G
  have hd : 0 < D := Nat.pos_of_ne_zero (mul_ne_zero (mul_ne_zero hv hw) hg)
  have he : D^n = D * D^(n-1) := by
    rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have heq (i) (hi : i ∈ I) :
      D * ((y - x) * Y i) + D * (x * (Y i - y)) = D * (y * (Y i - x)) := by
    rw [← mul_add]
    apply congrArg (D * ·)
    have h1 := h.xy
    have h2 := h.after i hi
    have hh : ((y - x : ℕ) : ℤ) * Y i + x * ((Y i - y : ℕ) : ℤ) =
        (y : ℤ) * ((Y i - x : ℕ) : ℤ) := by
      rw [Nat.cast_sub h1, Nat.cast_sub h2.le, Nat.cast_sub (h1.trans h2.le)]
      ring
    exact_mod_cast hh
  have hC := h.pos
  refine prod_ok I (fun i => D * ((y - x) * Y i)) (fun i => D * (x * (Y i - y)))
    (k := C * D^(n-1)) hn hc (by positivity) ?_ ?_ ?_
  · rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_const, hc, he, ← h.pg]
    unfold D
    ring
  · rw [prod_mul_distrib, prod_const, prod_mul_distrib, prod_const, hc, he, ← h.pw]
    unfold D
    ring
  · rw [prod_congr rfl heq, prod_mul_distrib, prod_const, prod_mul_distrib, prod_const,
      hc, he, ← h.pv]
    unfold D
    ring

private def tail5 : Finset (Fin 7) := insert 6 (insert 2 {3,4,5})

private theorem tail5_all : (univ : Finset (Fin 7)) = insert 0 (insert 1 tail5) := by
  decide

private theorem right_start_prod {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (t : ℕ) (ht : X 1 ≤ t) (ht' : t ≤ X 2) (he : ∃ i, X i = t) :
    (t - Y 0) * (t - Y 1) * (∏ i ∈ tail5, (Y i - t)) = C := by
  obtain ⟨i, rfl⟩ := he
  have ha := ((h.sy (show (0:Fin 7) ≤ 1 by decide)).trans h.h1.le).trans ht
  have hb := h.h1.le.trans ht
  have hd : (∏ j ∈ tail5, ((X i : ℤ) - Y j)) =
      -((∏ j ∈ tail5, (Y j - X i) : ℕ) : ℤ) := by
    have hc : tail5.card = 5 := by decide
    calc
      _ = ∏ j ∈ tail5, -((Y j - X i : ℕ) : ℤ) := by
        refine prod_congr rfl fun j hj => ?_
        have hj' := (show ∀ j ∈ tail5, (2:Fin 7) ≤ j by decide) j hj
        rw [Nat.cast_sub ((ht'.trans h.h2.le).trans (h.sy hj'))]
        ring
      _ = _ := by rw [prod_neg, hc, Nat.cast_prod]; norm_num
  have hz : poly X (X i) = 0 := prod_eq_zero (mem_univ i) (sub_self _)
  have he := h.eq (X i)
  rw [hz, poly, tail5_all, prod_insert (by decide), prod_insert (by decide), hd] at he
  apply Int.ofNat_injective
  change ((_ : ℕ) : ℤ) = (C : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub ha, Nat.cast_sub hb, ← he]
  ring

private theorem right_start_zero {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Y 0 * Y 1 * (∏ i ∈ tail5, Y i) = C := by
  have hz : poly X 0 = 0 := prod_eq_zero (mem_univ 0) (by simp [h.x0])
  have he := h.eq 0
  rw [hz] at he
  simp only [poly, zero_sub, prod_neg, card_univ, Fintype.card_fin] at he
  rw [tail5_all, prod_insert (by decide), prod_insert (by decide)] at he
  apply Int.ofNat_injective
  change ((_ : ℕ) : ℤ) = (C : ℤ)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_prod, ← he]
  ring

private theorem right_start_dr {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    (((X 1 - Y 0) * (X 1 - Y 1) : ℕ) : ℝ) *
      (∑ i ∈ tail5, 1 / ((Y i : ℝ) - X 1)) ≤ ((2 * X 1 - Y 0 - Y 1 : ℕ) : ℝ) := by
  have ha := (h.sy (show (0:Fin 7) ≤ 1 by decide)).trans_lt h.h1
  have hb := h.h1
  have ha' : (0 : ℝ) < X 1 - (Y 0 : ℝ) := sub_pos.mpr (by exact_mod_cast ha)
  have hb' : (0 : ℝ) < X 1 - (Y 1 : ℝ) := sub_pos.mpr (by exact_mod_cast hb)
  have he := deriv_nonneg h
  rw [tail5_all, sum_insert (by decide), sum_insert (by decide)] at he
  have he' : (∑ i ∈ tail5, 1 / ((X 1 : ℝ) - Y i)) =
      -(∑ i ∈ tail5, 1 / ((Y i : ℝ) - X 1)) := by
    rw [← sum_neg_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← neg_div, neg_div, ← div_neg, neg_sub]
  rw [he'] at he
  rw [Nat.cast_mul, Nat.cast_sub ha.le, Nat.cast_sub hb.le, Nat.cast_sub (by omega),
    Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
  have hsum : (∑ i ∈ tail5, 1 / ((Y i : ℝ) - X 1)) ≤
      1 / ((X 1 : ℝ) - Y 0) + 1 / ((X 1 : ℝ) - Y 1) := by
    linarith only [he]
  refine (mul_le_mul_of_nonneg_left hsum (mul_pos ha' hb').le).trans (le_of_eq ?_)
  field_simp
  ring

private theorem right_start {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    RightTail Y tail5 (X 1) (X 2) ((X 1 - Y 0) * (X 1 - Y 1))
      ((X 2 - Y 0) * (X 2 - Y 1)) (Y 0 * Y 1) (2 * X 1 - Y 0 - Y 1) C := by
  have hxy := h.sx (show (1:Fin 7) ≤ 2 by decide)
  refine ⟨hxy, ?_, h.pos, right_start_prod h _ le_rfl hxy ⟨1,rfl⟩,
    right_start_prod h _ hxy le_rfl ⟨2,rfl⟩, right_start_zero h, right_start_dr h⟩
  intro i hi
  exact h.h2.trans_le (h.sy ((show ∀ i ∈ tail5, (2:Fin 7) ≤ i by decide) i hi))

theorem rightOK {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    initial (Y 0) (Y 1) (X 1) = true ∧
    right 5 (X 1) (X 2) (Y 0) (Y 1) 0 0 = true ∧
    right 4 (X 1) (X 2) (Y 0) (Y 1) (Y 6) 0 = true ∧
    right 3 (X 1) (X 2) (Y 0) (Y 1) (Y 6) (Y 2) = true := by
  have h5 := right_start h
  have h4 := right_strip (I := insert 2 {3,4,5}) (j := 6) (by decide) h5
  have h3 := right_strip (I := {3,4,5}) (j := 2) (by decide) h4
  have ht : 0 < Y 2 := lt_of_le_of_lt (Nat.zero_le _) h.h2
  have hL : 0 < Y 6 := ht.trans_le (h.sy (by decide))
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa only [initial, decide_eq_true_eq] using
      right_bound h5 (n := 5) (by decide) (by decide)
  · by_cases he : X 1 = X 2
    · simp [right, he]
    · simpa only [right, if_neg he, if_true, mul_one] using
        right_ok h5 (n := 5) (by decide) (by decide)
  · by_cases he : X 1 = X 2
    · simp only [right, if_pos he, if_neg hL.ne', if_true, mul_one, decide_eq_true_eq]
      exact right_bound h4 (n := 4) (by decide) (by decide)
    · simpa only [right, if_neg he, if_neg hL.ne', if_true, mul_one] using
        right_ok h4 (n := 4) (by decide) (by decide)
  · by_cases he : X 1 = X 2
    · simp only [right, if_pos he, if_neg hL.ne', if_neg ht.ne', decide_eq_true_eq]
      exact right_bound h3 (n := 3) (by decide) (by decide)
    · simpa only [right, if_neg he, if_neg hL.ne', if_neg ht.ne'] using
        right_ok h3 (n := 3) (by decide) (by decide)

/-! ### Constraints from the four largest X entries -/

private def lastFour (X : Fin 7 → ℕ) (i : Fin 4) : ℕ := X i.succ.succ.succ

private lemma lastFour_bounds {X : Fin 7 → ℕ} (hm : Monotone X) (i : Fin 4) :
    X 2 ≤ lastFour X i ∧ lastFour X i ≤ X 6 :=
  ⟨hm (by change (2:Fin 7) ≤ i.succ.succ.succ; fin_cases i <;> decide),
   hm (by change i.succ.succ.succ ≤ (6:Fin 7); fin_cases i <;> decide)⟩

private lemma splitLeftValue {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) (i : Fin 7) :
    (Y i:ℤ) * (Y i - (X 1:ℤ)) * (Y i - (X 2:ℤ)) *
      ∏ j : Fin 4, ((Y i:ℤ) - lastFour X j) = C := by
  have he := h.eq (Y i)
  rw [show poly Y (Y i) = 0 from prod_eq_zero (mem_univ i) (sub_self _), sub_zero,
    poly, Fin.prod_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ, h.x0,
    Nat.cast_zero, sub_zero, ← mul_assoc, ← mul_assoc] at he
  exact he

private lemma smallLeftValue {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) (i : Fin 7)
    (hi : Y i < X 1) :
    Y i * (X 1-Y i) * (X 2-Y i) * ∏ j : Fin 4, (lastFour X j - Y i) = C := by
  have hi' : Y i ≤ X 2 := hi.le.trans (h.sx (by decide))
  have hs (j : Fin 4) := hi'.trans (lastFour_bounds h.sx j).1
  have hh := splitLeftValue h i
  have hf := prod_neg (s := (univ : Finset (Fin 4))) (fun j => (lastFour X j:ℤ) - Y i)
  simp only [neg_sub, card_univ, Fintype.card_fin] at hf
  rw [hf] at hh
  apply Int.ofNat_inj.mp
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hi.le, Nat.cast_sub hi',
    Nat.cast_prod]
  simp_rw [Nat.cast_sub (hs _)]
  linear_combination hh

private lemma largeLeftValue {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C)
    (L : ℕ) (hl : Y 6 ≤ L) :
    C ≤ L * (L-X 1) * (L-X 2) * ∏ j : Fin 4, (L-lastFour X j) := by
  have hs (j : Fin 7) : X j ≤ Y 6 := (h.sx (show j ≤ 6 by omega)).trans h.h6.le
  have hu (j : Fin 4) : lastFour X j ≤ Y 6 := hs _
  have hv : Y 6 * (Y 6-X 1) * (Y 6-X 2) * ∏ j : Fin 4, (Y 6-lastFour X j) = C := by
    apply Int.ofNat_inj.mp
    rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (hs 1), Nat.cast_sub (hs 2),
      Nat.cast_prod]
    simp_rw [Nat.cast_sub (hu _)]
    exact splitLeftValue h 6
  rw [← hv]
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul hl (Nat.sub_le_sub_right hl _))
    (Nat.sub_le_sub_right hl _)) (prod_le_prod' fun _ _ => Nat.sub_le_sub_right hl _)

/-- For distinct a,b, distribute the three factors J,K,G over all
four coordinates. The common scaling can then be removed by prod_ok_le. -/
private lemma leftDistinct {a b L J K G C : ℕ} (z : Fin 4 → ℕ)
    (hab : a ≤ b) (hb : ∀ i, b ≤ z i) (hl : ∀ i, z i ≤ L) (hc : 0 < C)
    (haC : J * ∏ i, (z i-a) = C) (hbC : K * ∏ i, (z i-b) = C)
    (hlC : C ≤ G * ∏ i, (L-z i)) :
    ok 4 ((L-a)^4 * J * G) ((b-a)^4 * J * K) ((L-b)^4 * K * G) = true := by
  let D := J*K*G
  have hpJ := Nat.pos_of_mul_pos_right (haC.symm ▸ hc : 0 < J * ∏ i, (z i-a))
  have hpK := Nat.pos_of_mul_pos_right (hbC.symm ▸ hc : 0 < K * ∏ i, (z i-b))
  have hpG := Nat.pos_of_mul_pos_right (hc.trans_le hlC)
  have hpD : 0 < D := by unfold D; positivity
  let A (i : Fin 4) := D * (L-a) * (z i-b)
  let B (i : Fin 4) := D * (b-a) * (L-z i)
  have hs (i : Fin 4) : A i + B i = D * (L-b) * (z i-a) := by
    have hu := hb i
    have hv := hl i
    apply Int.ofNat_inj.mp
    unfold A B
    push_cast [Nat.cast_sub (hab.trans (hu.trans hv)), Nat.cast_sub hu, Nat.cast_sub hab,
      Nat.cast_sub hv, Nat.cast_sub (hu.trans hv), Nat.cast_sub (hab.trans hu)]
    ring
  refine prod_ok_le univ A B (k := D^3*C) (by decide)
    (by simp) (by positivity) ?_ ?_ ?_
  · unfold A
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← hbC]
    unfold D
    ring
  · unfold B
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    refine le_trans (Nat.mul_le_mul_left ((b-a)^4*J*K) (Nat.mul_le_mul_left (D^3) hlC)) ?_
    unfold D
    exact le_of_eq (by ring)
  · simp_rw [hs]
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← haC]
    unfold D
    ring

private lemma leftSubBound (u v : ℕ) : (u:ℝ) - v ≤ ((u-v:ℕ) : ℝ) := by
  apply sub_le_iff_le_add.mpr
  exact_mod_cast (show u ≤ u-v+v by omega)

/-- For a double root a, use the common derivative to bound the sum
of four ratios. Truncated differences can only increase the bound. -/
private lemma leftSum {a x y L : ℕ} (z : Fin 4 → ℕ)
    (ha : 0 < a) (hx : a < x) (hy : a < y) (hz : ∀ i, a < z i) (hl : a ≤ L)
    (hd : (1:ℝ) / a + (1 / ((a:ℝ)-x) + (1 / ((a:ℝ)-y) +
      (∑ i, 1 / ((a:ℝ) - z i)))) = 0) :
    let J := a*(x-a)*(y-a)
    let R := (x-a)*(y-a)-a*(x+y-2*a)
    (J:ℝ) * (∑ i, ((L:ℝ)-z i) / ((z i:ℝ)-a)) ≤ ((R*(L-a)-4*J : ℕ):ℝ) := by
  intro J R
  have ha' : 0 < (a:ℝ) := by positivity
  have hx' : (a:ℝ)-x ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hx.ne)
  have hy' : (a:ℝ)-y ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast hy.ne)
  have hs : (J:ℝ) * (∑ i, 1 / ((a:ℝ) - z i)) = -((J:ℝ) *
      (1 / (a:ℝ) + 1 / ((a:ℝ)-x) + 1 / ((a:ℝ)-y))) := by
    rw [← mul_neg]
    exact congrArg ((J:ℝ) * ·) (by linarith only [hd])
  have hr : -((J:ℝ) * (∑ i, 1 / ((a:ℝ) - z i))) ≤ R := by
    rw [hs, neg_neg]
    refine le_trans ?_ (leftSubBound _ _)
    apply le_of_eq
    unfold J
    push_cast [Nat.cast_sub hx.le, Nat.cast_sub hy.le, Nat.cast_sub (show 2*a ≤ x+y by omega)]
    field_simp
    ring
  have hf (i : Fin 4) : ((L:ℝ)-z i) / ((z i:ℝ)-a) =
      -((L:ℝ)-a) * (1 / ((a:ℝ)-z i)) - 1 := by
    have hu : (a:ℝ)-z i ≠ 0 := sub_ne_zero.mpr (by exact_mod_cast (hz i).ne)
    rw [← neg_sub (a:ℝ) (z i:ℝ)]
    field_simp
    ring
  simp_rw [hf]
  rw [sum_sub_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  refine le_trans ?_ (leftSubBound _ _)
  rw [Nat.cast_mul R (L-a), Nat.cast_mul 4 J, Nat.cast_sub hl]
  norm_num
  simp only [one_div] at hr
  have hl' : 0 ≤ (L:ℝ)-a := sub_nonneg.mpr (by exact_mod_cast hl)
  linarith only [mul_le_mul_of_nonneg_right hr hl']

private lemma leftRepeated {a L J G H C : ℕ} (z : Fin 4 → ℕ)
    (hz : ∀ i, a < z i) (hl : ∀ i, z i ≤ L) (hc : 0 < C)
    (haC : J * ∏ i, (z i-a) = C) (hlC : C ≤ G * ∏ i, (L-z i))
    (hs : (J:ℝ) * (∑ i, ((L:ℝ)-z i) / ((z i:ℝ)-a)) ≤ H) :
    J * (4*J)^4 ≤ H^4 * G := by
  let P := ∏ i, (z i-a)
  let Q := ∏ i, (L-z i)
  have hc' : 0 < J * P := haC.symm ▸ hc
  have hp := Nat.pos_of_mul_pos_left hc'
  have hj := Nat.pos_of_mul_pos_right hc'
  have hf i (_ : i ∈ (univ : Finset (Fin 4))) : 0 ≤ ((L:ℝ)-z i) / ((z i:ℝ)-a) :=
    div_nonneg (sub_nonneg.mpr (by exact_mod_cast hl i))
      (sub_nonneg.mpr (by exact_mod_cast (hz i).le))
  have he := prod_bound univ (fun i => ((L:ℝ)-z i) / ((z i:ℝ)-a)) (n := 4)
    (by simp) (by decide) (by exact_mod_cast hj) hf hs
  rw [prod_div_distrib] at he
  have hP : (P:ℝ) = ∏ i, ((z i:ℝ)-a) := by
    unfold P
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_sub (hz _).le]
  have hQ : (Q:ℝ) = ∏ i, ((L:ℝ)-z i) := by
    unfold Q
    rw [Nat.cast_prod]
    simp_rw [Nat.cast_sub (hl _)]
  rw [← hP, ← hQ, div_mul_eq_mul_div, div_le_iff₀ (by exact_mod_cast hp)] at he
  have he' : Q * (4*J)^4 ≤ H^4 * P := by exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hp
  calc
    _ = J * P * (4*J)^4 := by ring
    _ ≤ G * Q * (4*J)^4 := Nat.mul_le_mul_right _ (haC.trans_le hlC)
    _ = G * (Q * (4*J)^4) := by ring
    _ ≤ G * (H^4 * P) := Nat.mul_le_mul_left _ he'
    _ = _ := by ring

theorem leftOK {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) (L : ℕ) (hl : Y 6 ≤ L) :
    left (Y 0) (Y 1) (X 1) (X 2) L = true := by
  have ha := h.h0
  rw [h.x0] at ha
  have hab := h.sy (show (0:Fin 7) ≤ 1 by decide)
  have hx := hab.trans_lt h.h1
  have hy := hx.trans_le (h.sx (by decide : (1:Fin 7) ≤ 2))
  have hz (i : Fin 4) := hy.trans_le (lastFour_bounds h.sx i).1
  have hu (i : Fin 4) := ((lastFour_bounds h.sx i).2.trans h.h6.le).trans hl
  have h0 := smallLeftValue h 0 hx
  have hL := largeLeftValue h L hl
  by_cases he : Y 0 = Y 1
  · have hd := deriv_vanish_rev h.toData (show (0 : Fin 7) ≠ 1 by decide) (t := Y 0) rfl he.symm
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, h.x0, Nat.cast_zero, sub_zero] at hd
    have hs := leftSum (lastFour X) ha hx hy hz ((hz 0).le.trans (hu 0)) hd
    simp only [left, if_pos he, decide_eq_true_eq]
    exact leftRepeated _ hz hu h.pos h0 hL hs
  · have hb (i : Fin 4) := (h.h1.le.trans (h.sx (by decide : (1:Fin 7) ≤ 2))).trans
      (lastFour_bounds h.sx i).1
    simp only [left, if_neg he]
    exact leftDistinct _ hab hb hu h.pos h0 (smallLeftValue h 1 h.h1) hL

end MGr

namespace MGr
def Xfac (a b x L t : ℕ) := (x-a)*(x-b)*(L-x)*(t-x)
def auxN (a b x y L t : ℕ) :=
  if x = y then Xfac a b x L t * x else y * Xfac a b y L t * (y-x)
def Dd (a b x y L t : ℕ) :=
  a*b*L*t * x * Xfac a b x L t * auxN a b x y L t
def Qd (a b x y L t : ℕ) :=
  let X := Xfac a b x L t
  let Y := Xfac a b y L t
  let A := a*b*L*t
  let H := X-A
  if x = y then
    let R := (2*x-a-b)*(L-x)*(t-x)-(L+t-2*x)*(x-a)*(x-b)
    H*X - R*A*x
  else H*y*Y - (Y-A)*x*X
def Hd (a b x y L t : ℕ) :=
  (Xfac a b x L t - a*b*L*t) * auxN a b x y L t
def Fd (a b x y L t : ℕ) :=
  x * Xfac a b x L t * auxN a b x y L t

def Interp (a b x y L t s E f C : ℕ) : Prop :=
  let d := Dd a b x y L t
  0 < d ∧ 0 < Qd a b x y L t ∧
  d * s = d * (x+y) + Qd a b x y L t * C ∧
  d * E = d * (x*y) + (Qd a b x y L t * x + Hd a b x y L t) * C ∧
  d * f = Fd a b x y L t * C

end MGr

namespace MGr

private def ipSlope (z w q x : ℕ) :=
  (z-x)*(w-x)+(z-x)*q+w*q

private theorem ipValue {x z w q : ℕ} (u : x ≤ z) (v : x ≤ w) (r : x ≤ q) :
    z*w*q = (z-x)*(w-x)*(q-x) + x*ipSlope z w q x := by
  obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le v
  obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le r
  simp only [ipSlope, Nat.add_sub_cancel_left]
  ring

private theorem ipCoeff {x z w q : ℕ} (u : x ≤ z) (v : x ≤ w) :
    ipSlope z w q x + (z+w+q)*x = z*w+z*q+w*q+x*x := by
  obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le v
  simp only [ipSlope, Nat.add_sub_cancel_left]
  ring

private theorem ipDesc {x y z w q s : ℕ}
    (hxy : x ≤ y) (u : y ≤ z) (v : y ≤ w) (h : s + (x+y) = z+w+q) :
    ipSlope z w q x = ipSlope z w q y + s*(y-x) := by

  obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le v
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hxy
  have hs : s = d + z' + w' + q := by omega
  simp only [ipSlope, Nat.add_sub_cancel_left, hs, Nat.add_assoc]
  simp only [Nat.add_sub_cancel_left, ← Nat.sub_sub]
  ring

private theorem ipDbl {x z w q s : ℕ}
    (u : x ≤ z) (v : x ≤ w) (r : x ≤ q) (h : s+(x+x)=z+w+q) :
    ipSlope z w q x = (z-x)*(w-x)+(z-x)*(q-x)+(w-x)*(q-x) + s*x := by
  obtain ⟨z',rfl⟩ := Nat.exists_eq_add_of_le u
  obtain ⟨w',rfl⟩ := Nat.exists_eq_add_of_le v
  obtain ⟨q',rfl⟩ := Nat.exists_eq_add_of_le r
  have hs : s = x + z' + w' + q' := by omega
  simp only [ipSlope, Nat.add_sub_cancel_left, hs]
  ring

private theorem ipScale {F A X C U x h : ℕ}
    (hA : C = A*F) (hX : C = X*U) (hF : F = U+x*h) :
    C*(X-A) = A*x*X*h := by
  rw [Nat.mul_sub]
  have e : C*X = C*A + A*x*X*h := by
    calc
      C*X = A*(U+x*h)*X := by rw [← hF,← hA]
      _ = C*A + A*x*X*h := by rw [hX]; ring
  rw [e,Nat.add_sub_cancel_left]

private theorem ipSimple {A X Y C x y h k s : ℕ}
    (hX : C*(X-A) = A*x*X*h) (hY : C*(Y-A) = A*y*Y*k)
    (hxy : h = k+s*(y-x)) :
    C*((X-A)*y*Y-(Y-A)*x*X) = A*x*X*(y*Y*(y-x))*s := by
  rw [Nat.mul_sub, ← mul_assoc, ← mul_assoc, hX, ← mul_assoc C, ← mul_assoc C, hY, hxy]
  rw [show A*x*X*(k+s*(y-x))*y*Y = A*y*Y*k*x*X+A*x*X*(y*Y*(y-x))*s by ring]
  exact Nat.add_sub_cancel_left _ _

private theorem ipDouble {A X C x U R h k s : ℕ}
    (hX : C*(X-A) = A*x*X*h) (hx : C=X*U) (hR : R*U=X*k)
    (hxy : h = k+s*x) :
    C*((X-A)*X-R*A*x) = A*x*X*(X*x)*s := by
  rw [Nat.mul_sub, ← mul_assoc, hX, hxy]
  have e : C*(R*A*x)=A*x*X*(X*k) := by
    rw [← hR,hx]
    ring
  rw [e, show A*x*X*(k+s*x)*X = A*x*X*(X*k) + A*x*X*(X*x)*s by ring]
  exact Nat.add_sub_cancel_left _ _

private theorem ipSix {a b x y L t z w q C : ℕ}
    (ha : 0 < a) (hb : a ≤ b) (hx : b < x) (hy : x ≤ y)
    (ht : y < t) (hz : t ≤ z) (hw : z ≤ w) (hq : w ≤ q) (hl : q < L)
    (hA : C = a*b*L*t*(z*w*q))
    (hX : C = Xfac a b x L t*((z-x)*(w-x)*(q-x)))
    (hY : C = Xfac a b y L t*((z-y)*(w-y)*(q-y)))
    (hR : x = y →
      ((2*x-a-b)*(L-x)*(t-x)-(L+t-2*x)*(x-a)*(x-b))*((z-x)*(w-x)*(q-x)) =
      Xfac a b x L t*((z-x)*(w-x)+(z-x)*(q-x)+(w-x)*(q-x))) :
    Interp a b x y L t (z+w+q) (z*w+z*q+w*q) (z*w*q) C := by
  let s := z+w+q-(x+y)
  have ss : s+(x+y)=z+w+q := by dsimp [s]; omega
  have xs : 0 < s := by dsimp [s]; omega
  have fx := ipScale hA hX (ipValue (by omega) (by omega) (by omega))
  have fy := ipScale hA hY (ipValue (by omega) (by omega) (by omega))
  let d := Dd a b x y L t
  have hd : 0 < d := by
    dsimp [d,Dd,Xfac,auxN]; split <;> (repeat' first | apply Nat.mul_pos | omega)
  have eq : C*Qd a b x y L t = d*s := by
    by_cases h : x = y
    · subst y
      simp only [d,Qd,Dd,auxN, if_true]
      exact ipDouble fx hX (hR rfl) (ipDbl (by omega) (by omega) (by omega) ss)
    · simp only [d,Qd,Dd,auxN, if_neg h]
      exact ipSimple fx fy (ipDesc hy (by omega) (by omega) ss)
  have hp := Nat.pos_of_mul_pos_left (eq.symm ▸ (Nat.mul_pos hd xs) : 0 < C*Qd a b x y L t)
  have eh : Hd a b x y L t * C = d*ipSlope z w q x := by
    dsimp [Hd,d,Dd]
    rw [mul_comm _ C,← mul_assoc,fx]
    ring
  have he : z*w+z*q+w*q = x*y + (s*x + ipSlope z w q x) := by
    apply Nat.add_right_cancel (m := x*x)
    rw [← ipCoeff (by omega) (by omega),← ss]
    ring
  refine ⟨hd,hp,?_,?_,?_⟩
  · rw [← ss,mul_comm _ C,eq]
    dsimp [d]
    ring
  · rw [he,add_mul,eh,mul_comm (_*x) C,← mul_assoc C,eq]
    dsimp [d]
    ring
  · rw [hA]
    unfold Dd Fd
    ring

open Polynomial in
private theorem ipJet {a b x L t z w q c : ℤ} (P : Polynomial ℤ)
    (h : ∀ j : ℤ, (j-x)*(j-x)*P.eval j +
      (j-a)*(j-b)*(L-j)*(t-j)*((z-j)*(w-j)*(q-j)) = c) :
    ((2*x-a-b)*(L-x)*(t-x) - (L+t-2*x)*(x-a)*(x-b))*((z-x)*(w-x)*(q-x)) =
      (x-a)*(x-b)*(L-x)*(t-x)*((z-x)*(w-x)+(z-x)*(q-x)+(w-x)*(q-x)) := by
  have E :
      (X-C x)*(X-C x)*P +
      (X-C a)*(X-C b)*(C L-X)*(C t-X)*((C z-X)*(C w-X)*(C q-X)) = C c := by
    apply Polynomial.funext
    intro j
    simpa only [eval_add, eval_mul, eval_sub, eval_X, eval_C] using h j
  have d := congrArg (fun p => (derivative p).eval x) E
  simp only [map_add, map_sub, derivative_mul, derivative_X, derivative_C, eval_add,
    eval_sub, eval_mul, eval_X, eval_C, eval_zero, eval_one, sub_self, zero_mul,
    mul_zero, zero_add] at d
  linear_combination d

private theorem ipJNat {a b x L t z w q : ℕ}
    (hb : a ≤ b) (hx : b < x) (ht : x < t)
    (hz : t ≤ z) (hw : z ≤ w) (hq : w ≤ q) (hl : q < L)
    (h :
      ((2*(x:ℤ)-a-b)*(L-(x:ℤ))*(t-(x:ℤ)) - ((L:ℤ)+t-2*x)*(x-(a:ℤ))*(x-(b:ℤ)))*
        ((z-(x:ℤ))*(w-(x:ℤ))*(q-(x:ℤ))) =
      (x-(a:ℤ))*(x-(b:ℤ))*(L-(x:ℤ))*(t-(x:ℤ))*
        ((z-(x:ℤ))*(w-(x:ℤ))+(z-(x:ℤ))*(q-(x:ℤ))+(w-(x:ℤ))*(q-(x:ℤ)))) :
    ((2*x-a-b)*(L-x)*(t-x)-(L+t-2*x)*(x-a)*(x-b))*((z-x)*(w-x)*(q-x)) =
      Xfac a b x L t*((z-x)*(w-x)+(z-x)*(q-x)+(w-x)*(q-x)) := by
  rw [Nat.sub_mul]
  apply Nat.sub_eq_of_eq_add
  unfold Xfac
  zify [show 2*x ≥ a by omega, show 2*x-a ≥ b by omega,
    show L+t ≥ 2*x by omega, show a ≤ x by omega, hx.le, ht.le,
    show x ≤ z by omega, show x ≤ w by omega, show x ≤ q by omega,
    show x ≤ L by omega]
  linear_combination h

private theorem ipAt {X Y : Fin 7 → ℕ} {C x : ℕ} (h : Ordered X Y C)
    (hx : X 1 = x ∨ X 2 = x) :
    C = Xfac (Y 0) (Y 1) x (Y 6) (Y 2) * ((Y 3-x)*(Y 4-x)*(Y 5-x)) := by
  have hx1 : X 1 ≤ x ∧ x ≤ X 2 := by
    have := h.sx (show (1:Fin 7) ≤ 2 by decide)
    omega
  have v := h.eq x
  have z : poly X (x:ℤ) = 0 := by
    rcases hx with rfl | rfl
    · exact Finset.prod_eq_zero (Finset.mem_univ (1:Fin 7)) (by simp)
    · exact Finset.prod_eq_zero (Finset.mem_univ (2:Fin 7)) (by simp)
  rw [z,zero_sub] at v
  unfold Xfac
  have h1 := h.h1
  have h2 := h.h2
  have h0 := h.sy (show (0:Fin 7) ≤ 1 by decide)
  have he (i : Fin 7) (hi : 2 ≤ i) : x ≤ Y i :=
    hx1.2.trans (h2.le.trans (h.sy hi))
  zify [show Y 0 ≤ x by omega,show Y 1 ≤ x by omega,
    he 2 (by decide),he 3 (by decide),he 4 (by decide),he 5 (by decide),he 6 (by decide)]
  rw [←v]
  simp [poly,Fin.prod_univ_succ]
  ring

theorem interp {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    Interp (Y 0) (Y 1) (X 1) (X 2) (Y 6) (Y 2)
      (Y 3+Y 4+Y 5) (Y 3*Y 4+Y 3*Y 5+Y 4*Y 5) (Y 3*Y 4*Y 5) C := by
  have h0 := h.h0
  rw [h.x0] at h0
  have hL : Y 5 < Y 6 :=
    h.h5.trans_le (h.sx (show (5:Fin 7) ≤ 6 by decide)) |>.trans h.h6
  refine ipSix h0 (h.sy (by decide)) h.h1 (h.sx (by decide)) h.h2
    (h.sy (by decide)) (h.sy (by decide)) (h.sy (by decide)) hL
    ?_ (ipAt h (Or.inl rfl)) (ipAt h (Or.inr rfl)) ?_
  · have v := h.eq 0
    simp [poly,Fin.prod_univ_succ,h.x0] at v
    zify
    rw [←v]
    ring
  · intro hxy
    refine ipJNat (h.sy (by decide)) h.h1 (hxy ▸ h.h2)
      (h.sy (by decide)) (h.sy (by decide)) (h.sy (by decide)) hL ?_
    let F (i : Fin 7) : Polynomial ℤ := Polynomial.X - Polynomial.C (X i : ℤ)
    refine ipJet (c := (C:ℤ)) (F 0 * F 3 * F 4 * F 5 * F 6) ?_
    intro j
    rw [← h.eq j]
    simp only [F, Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C]
    simp [poly,Fin.prod_univ_succ,hxy]
    ring

end MGr

namespace MGr

private theorem factor_core {d q H F x y s E f C : ℕ} (hd : 0 < d) (hq : 0 < q)
    (hs : d * s = d * (x+y) + q * C)
    (hE : d * E = d * (x*y) + (q*x + H) * C) (hf : d * f = F*C) (hc : 0 < C) :
    let g := Nat.gcd d (Nat.gcd q (Nat.gcd H F))
    0 < q/g ∧ ∃ i : ℕ, 0 < i ∧ C = d/g*i ∧ s = x+y+q/g*i ∧
      E = x*y+(q/g*x+H/g)*i ∧ f = F/g*i := by
  intro g
  have gpos : 0 < g := Nat.gcd_pos_of_pos_left _ hd
  have gd : g ∣ d := Nat.gcd_dvd_left _ _
  have gq : g ∣ q := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have gHF : g ∣ Nat.gcd H F := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have gH : g ∣ H := gHF.trans (Nat.gcd_dvd_left _ _)
  have gF : g ∣ F := gHF.trans (Nat.gcd_dvd_right _ _)
  have dq : d ∣ q * C :=
    (Nat.dvd_add_right (dvd_mul_right d (x+y))).mp (hs ▸ dvd_mul_right d s)
  have dH : d ∣ H * C := by
    have hu : d ∣ (q*x + H) * C :=
      (Nat.dvd_add_right (dvd_mul_right d (x*y))).mp (hE ▸ dvd_mul_right d E)
    rw [add_mul, mul_right_comm q x C] at hu
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left dq x)).mp hu
  have dF : d ∣ F * C := hf ▸ dvd_mul_right d f
  have dg : d ∣ g * C := by
    have aux := Nat.dvd_gcd (dvd_mul_right d C) (Nat.dvd_gcd dq (Nat.dvd_gcd dH dF))
    simpa only [Nat.gcd_mul_right, g] using aux
  obtain ⟨i, hi⟩ := dg
  have ratio (u : ℕ) (gu : g ∣ u) : u*C = d*(u/g*i) := by
    calc
      _ = (u/g) * (g*C) := by rw [← mul_assoc, Nat.div_mul_cancel gu]
      _ = _ := by rw [hi]; ring
  refine ⟨Nat.div_pos (Nat.le_of_dvd hq gq) gpos, i, ?_, ?_, ?_, ?_, ?_⟩
  · exact Nat.pos_of_mul_pos_left (hi ▸ Nat.mul_pos gpos hc : 0 < d*i)
  · apply Nat.eq_of_mul_eq_mul_left gpos
    rw [← mul_assoc, Nat.mul_div_cancel' gd, hi]
  · apply Nat.eq_of_mul_eq_mul_left hd
    rw [hs, ratio q gq, mul_add d (x+y)]
  · apply Nat.eq_of_mul_eq_mul_left hd
    rw [hE, add_mul, mul_right_comm q x C, ratio q gq, ratio H gH]
    ring
  · exact Nat.eq_of_mul_eq_mul_left hd (hf.trans (ratio F gF))

theorem factor {a b x y L t s E f C : ℕ}
    (h : Interp a b x y L t s E f C) (hc : 0 < C) :
    let d := Dd a b x y L t
    let q := Qd a b x y L t
    let H := Hd a b x y L t
    let F := Fd a b x y L t
    let g := Nat.gcd d (Nat.gcd q (Nat.gcd H F))
    0 < q/g ∧ ∃ i : ℕ, 0 < i ∧ C = d/g*i ∧ s = x+y+q/g*i ∧
      E = x*y+(q/g*x+H/g)*i ∧ f = F/g*i := by
  obtain ⟨hd, hq, hs, hE, hf⟩ := h
  exact factor_core hd hq hs hE hf hc

end MGr

namespace MGr

/-- Look for a witness in [lo,lo+n), with an early stop at the first failed bound. -/
def scan (bound accept : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, _ => false
  | n+1, lo => bound lo && (accept lo || scan bound accept n (lo+1))

def seek (lo stop : ℕ) (f : ℕ → Bool) := scan (fun _ => true) f (stop-lo) lo

def testLast (a b L t C z w q : ℕ) : Bool :=
  seek (z+1) w (fun r =>
    ((r-a)*(r-b)*(r-t)*(r-z)*(w-r)*(q-r)*(L-r)) == C) &&
  seek (q+1) L (fun r =>
    ((r-a)*(r-b)*(r-t)*(r-z)*(r-w)*(r-q)*(L-r)) == C)

def testZ (a b L t C s E f z : ℕ) : Bool :=
  (f + s*z*z == E*z + z^3) &&
  seek z ((s-z)/2 + 1) fun w =>
    let q := s-z-w
    decide (q < L) && (z*w*q == f) && (z*w+z*q+w*q == E) &&
    testLast a b L t C z w q

def testI (a b L t C s E f : ℕ) : Bool :=
  decide (3*E ≤ s*s) &&
  decide (E*t + t^3 ≤ f + s*t*t) &&
  decide (f + s*L*L < E*L + L^3) &&
  decide (2*s*t ≤ E + 3*t*t) &&
  seek t (s/3 + 1) (testZ a b L t C s E f)

def testD (a b x y L t d q H F : ℕ) : Bool :=
  let g := Nat.gcd d (Nat.gcd q (Nat.gcd H F))
  let sd := q/g
  decide (0 < sd) && decide (x+y+sd ≤ 3*(L-1)) &&
  seek ((3*t - (x+y))/sd) ((3*(L-1) - (x+y))/sd+1) fun i =>
    testI a b L t (d/g*i) (x+y+sd*i) (x*y+(sd*x+H/g)*i) (F/g*i)

def testT (a b x y L t : ℕ) : Bool :=
  right 3 x y a b L t &&
    testD a b x y L t (Dd a b x y L t) (Qd a b x y L t)
      (Hd a b x y L t) (Fd a b x y L t)

def bT (a b y L t : ℕ) : Bool :=
  decide ((t-y)^4*(y-a)*(y-b)*(L-y) ≤ t^4*a*b*L)

def testL (a b x y L : ℕ) : Bool :=
  right 4 x y a b L 0 && left a b x y L &&
  let H := (y-a)*(y-b)*(L-y)^4
  let K := a*b*L^4
  let lo := (H*y)/(H-K)
  decide (K < H) && scan (bT a b y L) (testT a b x y L) (L-lo) lo

def testY (M x a b y : ℕ) : Bool :=
  right 5 x y a b 0 0 && left a b x y M &&
    seek (y+1) (M+1) (testL a b x y)

def bB (M x a b : ℕ) := decide (a*b*M^5 ≤ (x-a)*(x-b)*(M-x)^5)

def testX (M x : ℕ) : Bool :=
  seek 1 ((x+1)/2) fun a =>
    scan (bB M x a)
      (fun b => initial a b x && seek x M (testY M x a b)) (x-a-a) a

end MGr

namespace MGr

theorem scan_hit {bound accept : ℕ → Bool} {lo n j : ℕ} (hlo : lo ≤ j) (hn : j < lo+n)
    (hb : ∀ r, lo ≤ r → r ≤ j → bound r = true) (h : accept j = true) :
    scan bound accept n lo = true := by
  induction n generalizing lo with
  | zero => omega
  | succ n ih =>
    rw [scan, hb lo le_rfl hlo, Bool.true_and, Bool.or_eq_true]
    by_cases hj : j = lo
    · exact Or.inl (hj ▸ h)
    · exact Or.inr (ih (by omega) (by omega) (fun r hr => hb r (by omega)))

theorem seek_hit {lo stop j : ℕ} {f : ℕ → Bool} (hlo : lo ≤ j) (hst : j < stop)
    (h : f j = true) : seek lo stop f = true :=
  scan_hit hlo (by omega : j < lo + (stop - lo)) (fun _ _ _ => rfl) h

end MGr

namespace MGr

/-- Two further roots of the shifted polynomial have to lie in the two
remaining interior intervals. We only need one root in each. -/
theorem goodLast {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    testLast (Y 0) (Y 1) (Y 6) (Y 2) C (Y 3) (Y 4) (Y 5) = true := by
  have v (i : Fin 7) : -poly Y (X i) = (C:ℤ) := by
    have H := h.eq (X i)
    have r : poly X (X i) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (sub_self _)
    rwa [r,zero_sub] at H
  have h34 := (h.sx (show (3:Fin 7) ≤ 4 by decide)).trans_lt h.h4
  have h56 := (h.sx (show (5:Fin 7) ≤ 6 by decide)).trans_lt h.h6
  have u (i : Fin 7) (hi : i ≤ 3) := (h.sy hi).trans h.h3.le
  have w (i : Fin 7) (hi : 4 ≤ i) := h34.le.trans (h.sy hi)
  have k (i : Fin 7) (hi : i ≤ 5) := (h.sy hi).trans h.h5.le
  rw [testLast, Bool.and_eq_true]
  refine ⟨seek_hit h.h3 h34 ?_, seek_hit h.h5 h56 ?_⟩
  · rw [beq_iff_eq]
    zify [u 0 (by decide), u 1 (by decide), u 2 (by decide), h.h3.le,
      h34.le, w 5 (by decide), w 6 (by decide)]
    rw [← v 3, poly, Fin.prod_univ_seven]
    ring
  · rw [beq_iff_eq]
    zify [k 0 (by decide), k 1 (by decide), k 2 (by decide), k 3 (by decide),
      k 4 (by decide), h.h5.le, h56.le]
    rw [← v 5, poly, Fin.prod_univ_seven]
    ring

end MGr

namespace MGr

/-- The scan in the third root can stop on the first failure since (r-y)/r
is increasing for r ≥ y. -/
private theorem beforeT {a b y L t r : ℕ} (ht : y < t) (hr : r ≤ t)
    (hu : (t-y)^4*(y-a)*(y-b)*(L-y) ≤ t^4*a*b*L) :
    bT a b y L r = true := by
  rw [bT, decide_eq_true_eq]
  have h : (r-y)*t ≤ (t-y)*r := by
    rw [Nat.sub_mul, Nat.sub_mul, mul_comm r t]
    exact Nat.sub_le_sub_left (Nat.mul_le_mul_left y hr) _
  apply Nat.le_of_mul_le_mul_right _ (pow_pos (Nat.zero_lt_of_lt ht) 4)
  calc
    _ = ((r-y)*t)^4 * (y-a)*(y-b)*(L-y) := by ring
    _ ≤ ((t-y)*r)^4 * (y-a)*(y-b)*(L-y) := by gcongr
    _ = (t-y)^4*(y-a)*(y-b)*(L-y) * r^4 := by ring
    _ ≤ t^4*a*b*L * r^4 := Nat.mul_le_mul_right _ hu
    _ = _ := by ring

private theorem beforeB {a b M x r : ℕ} (hr : r ≤ b)
    (hu : a*b*M^5 < (x-a)*(x-b)*(M-x)^5) :
    bB M x a r = true := by
  rw [bB, decide_eq_true_eq]
  calc
    _ ≤ a*b*M^5 := by gcongr
    _ ≤ (x-a)*(x-b)*(M-x)^5 := hu.le
    _ ≤ _ := by gcongr

end MGr

namespace MGr

/-- An ordered triple passes the first two symmetric-function checks and the
evaluations of its cubic at both endpoints. -/
theorem goodI {a b L t C z w q : ℕ} (ht : t ≤ z) (hz : z ≤ w) (hw : w ≤ q)
    (hl : q < L) (hlast : testLast a b L t C z w q = true) :
    testI a b L t C (z+w+q) (z*w+z*q+w*q) (z*w*q) = true := by
  simp only [testI, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
    push_cast
    ring_nf
    positivity
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
    push_cast
    ring_nf
    positivity
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hw
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hl)
    rw [← Nat.cast_lt (α := ℤ), ← sub_pos]
    push_cast
    ring_nf
    positivity
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ht
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hz
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hw
    rw [← Nat.cast_le (α := ℤ), ← sub_nonneg]
    push_cast
    ring_nf
    positivity
  · apply seek_hit ht (by omega)
    simp only [testZ, Bool.and_eq_true, beq_iff_eq]
    refine ⟨by ring, ?_⟩
    apply seek_hit hz (by omega)
    have hq : z+w+q-z-w = q := by omega
    simp [hq, hl, hlast]

end MGr

namespace MGr

private theorem index_bounds {m d i s lo hi : ℕ} (hd : 0 < d) (hp : 0 < i)
    (hs : s = m + d*i) (hl : lo ≤ s) (hu : s ≤ hi) :
    m + d ≤ hi ∧ (lo - m)/d ≤ i ∧ i < (hi - m)/d + 1 := by
  refine ⟨?_, ?_, ?_⟩
  · have := Nat.le_mul_of_pos_right d hp
    omega
  · exact (Nat.div_le_div_right (show lo - m ≤ d*i by omega)).trans_eq
      (Nat.mul_div_cancel_left i hd)
  · apply Nat.lt_succ_of_le
    rw [Nat.le_div_iff_mul_le hd, mul_comm i d]
    omega

theorem goodD {a b x y L t s E f C : ℕ} (h : Interp a b x y L t s E f C)
    (hc : 0 < C) (ht : 3*t ≤ s) (hl : s ≤ 3*(L-1))
    (hI : testI a b L t C s E f = true) :
    testD a b x y L t (Dd a b x y L t) (Qd a b x y L t)
      (Hd a b x y L t) (Fd a b x y L t) = true := by
  obtain ⟨hd, i, hi, hC, hs, hE, hf⟩ := factor h hc
  obtain ⟨h0, hlo, hstop⟩ := index_bounds hd hi hs ht hl
  simp only [testD, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨hd, h0⟩, seek_hit hlo hstop ?_⟩
  rw [hC, hs, hE, hf] at hI
  exact hI

end MGr

namespace MGr

/-- None of the early exits of the search removes a genuine solution. -/
theorem detected {X Y : Fin 7 → ℕ} {C : ℕ} (h : Ordered X Y C) :
    testX 83 (X 1) = true := by
  obtain ⟨hi,h5,h4,h3⟩ := rightOK h
  have ha := h.h0
  rw [h.x0] at ha
  have hab := h.sy (show (0:Fin 7) ≤ 1 by decide)
  have habx := h.sum_lt
  have hxy := h.sx (show (1:Fin 7) ≤ 2 by decide)
  have hyt := h.h2
  have htz := h.sy (show (2:Fin 7) ≤ 3 by decide)
  have hzw := h.sy (show (3:Fin 7) ≤ 4 by decide)
  have hwq := h.sy (show (4:Fin 7) ≤ 5 by decide)
  have hqL := (h.h5.trans_le (h.sx (show (5:Fin 7) ≤ 6 by decide))).trans h.h6
  have hL := h.yb
  unfold testX
  refine seek_hit (j := Y 0) ha (by omega) ?_
  refine scan_hit (j := Y 1) hab (by omega) (fun _ _ hr => beforeB hr h.max_filter) ?_
  simp only [hi, Bool.true_and]
  refine seek_hit hxy (by omega) ?_
  rw [testY, h5, leftOK h 83 hL, Bool.true_and, Bool.true_and]
  refine seek_hit (j := Y 6) (by omega) (by omega) ?_
  obtain ⟨hk, hlow⟩ := h.lower_filter
  have low := (Nat.div_le_div_right hlow).trans_eq
    (Nat.mul_div_cancel_left (Y 2) (Nat.sub_pos_of_lt hk))
  simp only [testL, h4, leftOK h _ le_rfl, Bool.true_and, decide_eq_true hk]
  refine scan_hit low (by omega) (fun _ _ hr => beforeT hyt hr h.upper_filter) ?_
  rw [testT, h3, Bool.true_and]
  exact goodD (interp h) h.pos (by omega) (by omega) (goodI htz hzw hwq hqL (goodLast h))

end MGr

namespace MGr

private theorem seek_false {lo stop : ℕ} {f : ℕ → Bool}
    (h : ∀ i, lo ≤ i → i < stop → f i = false) : seek lo stop f = false := by
  suffices aux : ∀ n k : ℕ, lo ≤ k → k + n ≤ max stop lo →
      scan (fun _ => true) f n k = false by
    exact aux _ _ le_rfl (by omega)
  intro n
  induction n with
  | zero => intros; rfl
  | succ n ih =>
    intro k hk hn
    rw [scan, h k hk (by omega), ih (k+1) (by omega) (by omega)]
    rfl

-- Split the most expensive rows once more at a. Each call checks a
-- closed Boolean expression in the kernel with a fresh reduction cache.
set_option maxHeartbeats 160000000 in
set_option maxRecDepth 8192 in
theorem excluded (x : ℕ) (hx : x < 83) : testX 83 x = false := by
  by_cases small : x < 17
  · unfold testX
    apply seek_false
    intro a ha hb
    have low : 3 ≤ x := by omega
    interval_cases x <;> norm_num at hb <;> interval_cases a <;> decide +kernel
  · have high : 17 ≤ x := by omega
    interval_cases x <;> decide +kernel

end MGr

theorem OMA.solution : OMA.R_oeis_a239066_R1.H1 := by
  intro X Y H hX hY
  obtain ⟨x, y, C, h⟩ := MGr.normalize X Y H hX hY
  obtain ⟨h0,h1,h2,h3,h4,h5,h6⟩ := MGr.interlace h
  have ho : MGr.Ordered x y C := ⟨h,h0,h1,h2,h3,h4,h5,h6⟩
  have hx := (h.sx (show (1:Fin 7) ≤ 6 by decide)).trans_lt (h6.trans_le h.yb)
  exact Bool.false_ne_true ((MGr.excluded (x 1) hx).symm.trans (MGr.detected ho))

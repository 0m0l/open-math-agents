import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H1_R1

/-!
# Singular Prime Line Impossibility for Equation 677 -> Equation 255 (H1)

We prove `OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H1_R1.H1`
vacuously by deriving `False` from the hypotheses on a singular affine prime line
`f y x = a y * x + b y` over `ZMod p` with `a 0 = 1`, `b 0 = 1`, `a y ≠ 0`,
`4 ≤ (Finset.univ.image a).card`, `∑ a = 0`, and `∑ a⁻¹ = 0`.

## Proof Overview

From the row law we rewrite `a y * (a z * y + b z) = (a x)⁻¹ * (x - b y - a y * b x)` where
`z = a y * x + b y` is a bijection in `x`. Multiplying by `z ^ m` and summing over `x` yields
the moment hierarchy relating `S m = ∑ (a x)⁻¹ * x ^ m`, `T m = ∑ (a x)⁻¹ * x ^ m * b x`,
`U m = ∑ z ^ m * a z`, and `V m = ∑ z ^ m * b z`.

1. Base moments `m = 0, 1` force `S 1 = T 0 = V 0 = T 1 = U 1 = 0` and `V 1 = S 2`.
2. Since `S (p - 1) = -1 ≠ 0`, there is a least `n ∈ [2, p - 1]` with `S n ≠ 0 ∨ T n ≠ 0`.
3. **Case A (`n = 2, S 2 ≠ 0`):** Moment `m = 2` expresses `(2 - a y) * b y` explicitly in terms
   of `y`, `a y`, and a single parameter `τ = T 2 / S 2`. Evaluating the law and this identity at
   `y ∈ {0, 1, -1, -2, 2}` yields three univariate polynomials `P, Q, Q3` in `i = a 1` whose
   integer Bezout combination forces `(3136 : ZMod p) = 0`, leaving only `p = 7`, which is ruled
   out directly since `i ≠ 1`.
4. **Case B (`3 ≤ n, S n ≠ 0`):** Moment `m = n - 1` forces `(a y) ^ (n - 2) = 1`, bounding
   `|im a| ≤ (p - 1) / 2` and `3 ≤ n ≤ p - 3`. Moments `m = n, n + 1, n + 2` bound every fiber
   of `a` by at most `1` (at `n`), `3` (at `n / 2`), and `2` (elsewhere), forcing equality with
   `im a` a nontrivial subgroup of `(ZMod p)ˣ` and contradicting `∑ a = 0`.
5. **Case C (`S n = 0, T n ≠ 0`):** Moment `m = n` forces `U n = 0` and the trinomial relation
   `T n * (a y) ^ n - S (n + 1) * (a y) ^ (n - 1) + V n = 0`. If `S (n + 1) = 0`, then
   `(a y) ^ n = 1` and moments `n + 1, n + 2` give every fiber size `≤ 2`, contradiction. If
   `S (n + 1) ≠ 0`, the dual trinomial bounds `|im a| ≤ min n (p - n) ≤ (p - 1) / 2` with Vieta
   vanishing of `∑ im a` or `∑ (im a)⁻¹` at equality, and moments `n + 1, n + 2, n + 3` yield a
   fiber-count contradiction with `∑ a = 0` or `∑ a⁻¹ = 0`.
-/

namespace Eq677H1

open scoped BigOperators
open Polynomial

section Helpers

variable {p : ℕ} [Fact p.Prime]

private lemma card_zmod_ge_five {a : ZMod p → ZMod p} (nz : ∀ y, a y ≠ 0)
    (dense : 4 ≤ (Finset.univ.image a).card) : 5 ≤ p := by
  classical
  have hsub : Finset.univ.image a ⊆ Finset.univ.erase (0 : ZMod p) := by
    intro y hy
    obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hy
    exact Finset.mem_erase.mpr ⟨nz x, Finset.mem_univ _⟩
  have hle := Finset.card_le_card hsub
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at hle
  omega

private lemma prime_cast_ne_zero (hp5 : 5 ≤ p) (q : ℕ) (hq : q.Prime) (hlt : q < 5) :
    (q : ZMod p) ≠ 0 := by
  intro hz
  have hpr : p.Prime := Fact.out
  have hdvd : p ∣ q := (ZMod.natCast_eq_zero_iff q p).mp hz
  have hle : p ≤ q := Nat.le_of_dvd hq.pos hdvd
  omega

private lemma two_ne_zero_zmod (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 :=
  prime_cast_ne_zero hp5 2 (by decide) (by omega)

private lemma three_ne_zero_zmod (hp5 : 5 ≤ p) : (3 : ZMod p) ≠ 0 :=
  prime_cast_ne_zero hp5 3 (by decide) (by omega)

private lemma natCast_ne_zero_of_pos_lt {k : ℕ} (hpos : 0 < k) (hlt : k < p) :
    (k : ZMod p) ≠ 0 := by
  intro hz
  have hdvd : p ∣ k := (ZMod.natCast_eq_zero_iff k p).mp hz
  have hle : p ≤ k := Nat.le_of_dvd hpos hdvd
  omega

private lemma sum_pow_eq_zero {k : ℕ} (hk : k < p - 1) :
    (∑ x : ZMod p, x ^ k) = 0 := by
  classical
  by_cases hk0 : k = 0
  · subst hk0
    simp
  have hpos : 0 < k := Nat.pos_of_ne_zero hk0
  let P : (ZMod p)[X] := X ^ k - 1
  have hPne : P ≠ 0 := by
    intro h0
    have hc : P.coeff k = 0 := by rw [h0, coeff_zero]
    have hc1 : P.coeff k = 1 := by
      dsimp only [P]
      rw [coeff_sub, coeff_X_pow_self, coeff_one, if_neg hk0, sub_zero]
    exact one_ne_zero (hc1.symm.trans hc)
  have hdeg : P.natDegree ≤ k := by
    dsimp only [P]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le k) (by simp))
  have hrcard : P.roots.toFinset.card < (Finset.univ.erase (0 : ZMod p)).card := by
    have h1 : P.roots.toFinset.card ≤ P.roots.card := Multiset.toFinset_card_le _
    have h2 : P.roots.card ≤ P.natDegree := Polynomial.card_roots' P
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card]
    omega
  have hnot : ¬ (Finset.univ.erase (0 : ZMod p) ⊆ P.roots.toFinset) := fun hsub =>
    not_le_of_gt hrcard (Finset.card_le_card hsub)
  obtain ⟨c, hcU, hcnot⟩ := Finset.not_subset.mp hnot
  have hc0 : c ≠ 0 := (Finset.mem_erase.mp hcU).1
  have hck : c ^ k ≠ 1 := by
    intro heq
    apply hcnot
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hPne]
    simp [P, heq]
  have hbij : Function.Bijective (fun x : ZMod p => c * x) := by
    constructor
    · intro x y hxy; exact mul_left_cancel₀ hc0 hxy
    · intro y; exact ⟨c⁻¹ * y, by simp [hc0]⟩
  have hshift := Fintype.sum_bijective (fun x : ZMod p => c * x) hbij
    (fun x => (c * x) ^ k) (fun x => x ^ k) (fun _ => rfl)
  have hmul : c ^ k * ∑ x : ZMod p, x ^ k = ∑ x : ZMod p, x ^ k := by
    rw [Finset.mul_sum]
    calc ∑ x : ZMod p, c ^ k * x ^ k = ∑ x : ZMod p, (c * x) ^ k :=
          Finset.sum_congr rfl fun x _ => (mul_pow c x k).symm
      _ = ∑ x : ZMod p, x ^ k := hshift
  have hfac : (c ^ k - 1) * ∑ x : ZMod p, x ^ k = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hck)

private lemma card_le_of_poly_eval {s : Finset (ZMod p)} {P : (ZMod p)[X]}
    (hP : P ≠ 0) (hdeg : P.natDegree ≤ d) (heval : ∀ x ∈ s, P.eval x = 0) :
    s.card ≤ d := by
  classical
  have hsub : s ⊆ P.roots.toFinset := by
    intro x hx
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP]
    exact heval x hx
  exact (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans
    ((Polynomial.card_roots' P).trans hdeg))

private lemma card_le_one_of_linear {s : Finset (ZMod p)} {c1 c0 : ZMod p}
    (hc1 : c1 ≠ 0) (heval : ∀ x ∈ s, c1 * x + c0 = 0) : s.card ≤ 1 := by
  let P : (ZMod p)[X] := C c1 * X + C c0
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun Q : (ZMod p)[X] => Q.coeff 1) h0
    simp [P] at this
    exact hc1 this
  have hdeg : P.natDegree ≤ 1 := by dsimp only [P]; compute_degree!
  exact card_le_of_poly_eval hP hdeg (fun x hx => by simpa [P] using heval x hx)

private lemma card_le_two_of_quad {s : Finset (ZMod p)} {c2 c1 c0 : ZMod p}
    (hc2 : c2 ≠ 0) (heval : ∀ x ∈ s, c2 * x ^ 2 + c1 * x + c0 = 0) : s.card ≤ 2 := by
  let P : (ZMod p)[X] := C c2 * X ^ 2 + C c1 * X + C c0
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun Q : (ZMod p)[X] => Q.coeff 2) h0
    simp [P, coeff_X_pow] at this
    exact hc2 this
  have hdeg : P.natDegree ≤ 2 := by dsimp only [P]; compute_degree!
  exact card_le_of_poly_eval hP hdeg (fun x hx => by simpa [P] using heval x hx)

private lemma card_le_three_of_cubic {s : Finset (ZMod p)} {c3 c2 c1 c0 : ZMod p}
    (hc3 : c3 ≠ 0) (heval : ∀ x ∈ s, c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : s.card ≤ 3 := by
  let P : (ZMod p)[X] := C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun Q : (ZMod p)[X] => Q.coeff 3) h0
    simp [P, coeff_X_pow] at this
    exact hc3 this
  have hdeg : P.natDegree ≤ 3 := by dsimp only [P]; compute_degree!
  exact card_le_of_poly_eval hP hdeg (fun x hx => by simpa [P] using heval x hx)

private lemma card_le_four_of_quartic {s : Finset (ZMod p)} {c4 c3 c2 c1 c0 : ZMod p}
    (hc4 : c4 ≠ 0)
    (heval : ∀ x ∈ s, c4 * x ^ 4 + c3 * x ^ 3 + c2 * x ^ 2 + c1 * x + c0 = 0) : s.card ≤ 4 := by
  let P : (ZMod p)[X] := C c4 * X ^ 4 + C c3 * X ^ 3 + C c2 * X ^ 2 + C c1 * X + C c0
  have hP : P ≠ 0 := by
    intro h0
    have := congrArg (fun Q : (ZMod p)[X] => Q.coeff 4) h0
    simp [P, coeff_X_pow] at this
    exact hc4 this
  have hdeg : P.natDegree ≤ 4 := by dsimp only [P]; compute_degree!
  exact card_le_of_poly_eval hP hdeg (fun x hx => by simpa [P] using heval x hx)

private lemma prod_X_sub_C_monic (s : Finset (ZMod p)) :
    (∏ j ∈ s, (X - C j : (ZMod p)[X])).Monic :=
  Polynomial.monic_prod_of_monic s _ (fun j _ => Polynomial.monic_X_sub_C j)

private lemma prod_X_sub_C_natDegree (s : Finset (ZMod p)) :
    (∏ j ∈ s, (X - C j : (ZMod p)[X])).natDegree = s.card := by
  rw [Polynomial.natDegree_prod_of_monic _ _ (fun j _ => Polynomial.monic_X_sub_C j)]
  simp

private lemma prod_X_sub_C_coeff_sub_one (s : Finset (ZMod p)) (hs : s.Nonempty) :
    (∏ j ∈ s, (X - C j : (ZMod p)[X])).coeff (s.card - 1) = -(∑ j ∈ s, j) := by
  classical
  induction s using Finset.induction with
  | empty => exact (Finset.not_nonempty_empty hs).elim
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.card_insert_of_notMem hat, Finset.sum_insert hat]
    simp only [Nat.add_sub_cancel]
    by_cases ht : t.Nonempty
    · have hmon := prod_X_sub_C_monic t
      have hdeg := prod_X_sub_C_natDegree t
      have hlead : (∏ j ∈ t, (X - C j : (ZMod p)[X])).coeff t.card = 1 := by
        rw [← hdeg]; exact hmon.coeff_natDegree
      have hstep : ((X - C a) * ∏ j ∈ t, (X - C j : (ZMod p)[X])).coeff t.card =
          (∏ j ∈ t, (X - C j : (ZMod p)[X])).coeff (t.card - 1) -
            a * (∏ j ∈ t, (X - C j : (ZMod p)[X])).coeff t.card := by
        rw [sub_mul, coeff_sub, coeff_C_mul]
        have hpos : 0 < t.card := Finset.card_pos.mpr ht
        cases hc : t.card with
        | zero => omega
        | succ m =>
          simp only [Nat.add_sub_cancel]
          rw [coeff_X_mul]
      rw [hstep, ih ht, hlead]
      ring
    · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
      subst ht0
      simp

private lemma prod_X_sub_C_coeff_zero_and_one (s : Finset (ZMod p)) (hnz : ∀ j ∈ s, j ≠ 0) :
    (∏ j ∈ s, (X - C j : (ZMod p)[X])).coeff 0 = (-1) ^ s.card * ∏ j ∈ s, j ∧
    (s.Nonempty → (∏ j ∈ s, (X - C j : (ZMod p)[X])).coeff 1 =
      (-1) ^ (s.card - 1) * (∏ j ∈ s, j) * ∑ j ∈ s, j⁻¹) := by
  classical
  induction s using Finset.induction with
  | empty =>
    exact ⟨by simp, fun h => (Finset.not_nonempty_empty h).elim⟩
  | @insert a t hat ih =>
    have ha0 : a ≠ 0 := hnz a (Finset.mem_insert_self a t)
    have htnz : ∀ j ∈ t, j ≠ 0 := fun j hj => hnz j (Finset.mem_insert_of_mem hj)
    obtain ⟨ih0, ih1⟩ := ih htnz
    rw [Finset.prod_insert hat, Finset.prod_insert hat, Finset.card_insert_of_notMem hat]
    constructor
    · rw [sub_mul, coeff_sub, coeff_X_mul_zero, coeff_C_mul, ih0]
      ring
    · intro _
      rw [Finset.sum_insert hat]
      simp only [Nat.add_sub_cancel]
      rw [sub_mul, coeff_sub, coeff_X_mul, coeff_C_mul, ih0]
      by_cases ht : t.Nonempty
      · rw [ih1 ht]
        have hpos : 1 ≤ t.card := Finset.card_pos.mpr ht
        have hpow : (-1 : ZMod p) ^ t.card = -((-1 : ZMod p) ^ (t.card - 1)) := by
          cases hc : t.card with
          | zero => omega
          | succ m => simp [pow_succ]
        rw [hpow]
        field_simp [ha0]
        ring
      · have ht0 : t = ∅ := Finset.not_nonempty_iff_eq_empty.mp ht
        subst ht0
        simp [ha0, Polynomial.coeff_one]

private lemma poly_eq_C_mul_prod_of_roots {s : Finset (ZMod p)} {P : (ZMod p)[X]}
    (hdeg : P.natDegree ≤ s.card) (heval : ∀ j ∈ s, P.eval j = 0) :
    P = C (P.coeff s.card) * ∏ j ∈ s, (X - C j) := by
  classical
  let R : (ZMod p)[X] := ∏ j ∈ s, (X - C j)
  let Q : (ZMod p)[X] := P - C (P.coeff s.card) * R
  suffices hQ : Q = 0 from sub_eq_zero.mp hQ
  by_contra hne
  have hRmon : R.Monic := prod_X_sub_C_monic s
  have hRdeg : R.natDegree = s.card := prod_X_sub_C_natDegree s
  have hQdeg_le : Q.natDegree ≤ s.card := by
    dsimp only [Q]
    refine (natDegree_sub_le _ _).trans (max_le hdeg ?_)
    exact natDegree_mul_le.trans (by rw [natDegree_C, zero_add, hRdeg])
  have hQcoeff : Q.coeff s.card = 0 := by
    dsimp only [Q]
    rw [coeff_sub, coeff_C_mul, ← hRdeg, hRmon.coeff_natDegree, mul_one, sub_self]
  have hQdeg_lt : Q.natDegree < s.card := by
    apply lt_of_le_of_ne hQdeg_le
    intro heq
    have hlc := leadingCoeff_ne_zero.mpr hne
    rw [← coeff_natDegree, heq] at hlc
    exact hlc hQcoeff
  have hQeval : ∀ j ∈ s, Q.eval j = 0 := by
    intro j hj
    have hRj : R.eval j = 0 := by
      dsimp only [R]
      rw [eval_prod]
      exact Finset.prod_eq_zero hj (by simp)
    simp [Q, heval j hj, hRj]
  have hcard := card_le_of_poly_eval hne le_rfl hQeval
  omega

private lemma sum_roots_of_unity_eq_zero {d : ℕ} (hd : 1 ≤ d)
    {s : Finset (ZMod p)} (hs : s = Finset.univ.filter (fun t : ZMod p => t ^ d = 1))
    (hcard : 2 ≤ s.card) : (∑ t ∈ s, t) = 0 := by
  classical
  have h1mem : (1 : ZMod p) ∈ s := by rw [hs]; simp
  obtain ⟨g, hgs, hg1⟩ := Finset.exists_mem_ne (by omega : 1 < s.card) (1 : ZMod p)
  have hgs' : g ∈ Finset.univ.filter (fun t : ZMod p => t ^ d = 1) := hs ▸ hgs
  have hgd : g ^ d = 1 := (Finset.mem_filter.mp hgs').2
  have hg0 : g ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by omega : d ≠ 0)] at hgd
    exact zero_ne_one hgd
  have hmul : g * ∑ t ∈ s, t = ∑ t ∈ s, t := by
    rw [Finset.mul_sum]
    apply Finset.sum_bij (fun t _ => g * t)
    · intro t ht
      rw [hs] at ht ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [mul_pow, hgd, ht, one_mul]
    · intro u _ v _ huv; exact mul_left_cancel₀ hg0 huv
    · intro t ht
      refine ⟨g⁻¹ * t, ?_, by simp [hg0]⟩
      rw [hs] at ht ⊢
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [mul_pow, inv_pow, hgd, inv_one, ht, one_mul]
    · intro _ _; rfl
  have hfac : (g - 1) * ∑ t ∈ s, t = 0 := by linear_combination hmul
  exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hg1)

private lemma sum_a_eq_sum_fibers (a : ZMod p → ZMod p) (f : ZMod p → ZMod p) :
    ∑ y : ZMod p, f (a y) =
      ∑ j ∈ Finset.univ.image a, ((Finset.univ.filter (fun y => a y = j)).card : ZMod p) * f j := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := a) (t := Finset.univ.image a)
    (fun y _ => Finset.mem_image_of_mem a (Finset.mem_univ y))]
  apply Finset.sum_congr rfl
  intro j _
  have hcongr : ∑ y ∈ Finset.univ.filter (fun y => a y = j), f (a y) =
      ∑ _y ∈ Finset.univ.filter (fun y => a y = j), f j :=
    Finset.sum_congr rfl fun y hy => congrArg f (Finset.mem_filter.mp hy).2
  rw [hcongr, Finset.sum_const, nsmul_eq_mul]

private lemma quad_resultant {F : Type*} [Field F] {a2 a1 a0 b2 b1 b0 j : F}
    (hj : j ≠ 0) (ha : a2 * j ^ 2 + a1 * j + a0 = 0) (hb : b2 * j ^ 2 + b1 * j + b0 = 0) :
    (a2 * b0 - a0 * b2) ^ 2 - (a2 * b1 - a1 * b2) * (a1 * b0 - a0 * b1) = 0 := by
  have h1 : (a1 * b2 - a2 * b1) * j + (a0 * b2 - a2 * b0) = 0 := by
    linear_combination b2 * ha - a2 * hb
  have h2' : j * ((a2 * b0 - a0 * b2) * j + (a1 * b0 - a0 * b1)) = 0 := by
    linear_combination b0 * ha - a0 * hb
  have h2 : (a2 * b0 - a0 * b2) * j + (a1 * b0 - a0 * b1) = 0 :=
    (mul_eq_zero.mp h2').resolve_left hj
  linear_combination -((a2 * b0 - a0 * b2) * h1 - (a1 * b2 - a2 * b1) * h2)

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (P : α → Prop) [DecidablePred P] :
    s.card = (s.filter P).card + (s.filter (fun x => ¬ P x)).card := by
  have hunion : s.filter P ∪ s.filter (fun x => ¬ P x) = s := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      by_cases h : P x
      · exact Or.inl ⟨hx, h⟩
      · exact Or.inr ⟨hx, h⟩
  have hdisj : Disjoint (s.filter P) (s.filter (fun x => ¬ P x)) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_filter.mp hx2).2 (Finset.mem_filter.mp hx1).2
  exact (congrArg Finset.card hunion.symm).trans (Finset.card_union_of_disjoint hdisj)

private lemma card_stay_le_four {p : ℕ} [Fact p.Prime] {b : ZMod p → ZMod p}
    {s : Finset (ZMod p)} {qa qb qc j0 : ZMod p}
    (hqa : qa ≠ 0)
    (hQ : ∀ y ∈ s, y = qa * b y ^ 2 + qb * b y + qc)
    (hrec : ∀ x ∈ s, j0 * b (x + 1) + b x = x - 1)
    (hinj : Set.InjOn b (s : Set (ZMod p))) :
    (s.filter (fun x => x + 1 ∈ s)).card ≤ 4 := by
  classical
  let stay := s.filter (fun x => x + 1 ∈ s)
  have hlead4 : qa ^ 3 ≠ 0 := pow_ne_zero 3 hqa
  have him_b : (stay.image b).card ≤ 4 := by
    apply card_le_four_of_quartic hlead4
      (c3 := 2 * qa ^ 2 * (qb - 1))
      (c2 := qa * ((qb - 1) ^ 2 + 2 * qa * (qc - 1)) + qb * j0 * qa - j0 ^ 2 * qa)
      (c1 := 2 * qa * (qb - 1) * (qc - 1) + qb * j0 * (qb - 1) - j0 ^ 2 * qb)
      (c0 := qa * (qc - 1) ^ 2 + qb * j0 * (qc - 1) + j0 ^ 2 * qc - j0 ^ 2 * (qc + 1))
    intro u hu
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    have hx0 : x ∈ s := (Finset.mem_filter.mp hx).1
    have hx1 : x + 1 ∈ s := (Finset.mem_filter.mp hx).2
    have hQx := hQ x hx0
    have hQx1 := hQ (x + 1) hx1
    have hbx1 : j0 * b (x + 1) = qa * b x ^ 2 + (qb - 1) * b x + (qc - 1) := by
      linear_combination hrec x hx0 + hQx
    have hmul : j0 ^ 2 * (qa * b x ^ 2 + qb * b x + qc + 1) =
        qa * (j0 * b (x + 1)) ^ 2 + qb * j0 * (j0 * b (x + 1)) + j0 ^ 2 * qc := by
      linear_combination j0 ^ 2 * hQx1 - j0 ^ 2 * hQx
    rw [hbx1] at hmul
    linear_combination -hmul
  have hinj_stay : Set.InjOn b (stay : Set (ZMod p)) :=
    hinj.mono (fun x hx => (Finset.mem_filter.mp hx).1)
  rw [← Finset.card_image_of_injOn hinj_stay]
  exact him_b

private lemma exclude7 :
    ∀ i : ZMod 7, i ≠ 1 →
      (((((((3 : ZMod 7) * i + 5) * i - 28) * i - 56) * i + 12) * i + 148) * i + 160) * i + 64 = 0 →
      ((((((-236 : ZMod 7) * i + 1930) * i - 3815) * i - 1934) * i + 8879) * i - 2856) * i + 10240 = 0 →
      False := by
  decide

end Helpers

section MainProof

variable {p : ℕ} [Fact p.Prime]

private def S (a : ZMod p → ZMod p) (m : ℕ) : ZMod p := ∑ x : ZMod p, (a x)⁻¹ * x ^ m
private def T (a b : ZMod p → ZMod p) (m : ℕ) : ZMod p := ∑ x : ZMod p, (a x)⁻¹ * x ^ m * b x
private def U (a : ZMod p → ZMod p) (m : ℕ) : ZMod p := ∑ z : ZMod p, z ^ m * a z
private def V (b : ZMod p → ZMod p) (m : ℕ) : ZMod p := ∑ z : ZMod p, z ^ m * b z

private lemma translation_rec {a b : ZMod p → ZMod p}
    (one : a 0 = 1) (unit : b 0 = 1)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    (x : ZMod p) : a x * b (x + 1) + b x = x - 1 := by
  have e := law x 0
  simp only [one, unit, one_mul, mul_zero, zero_add] at e
  linear_combination e

private lemma row_uniq {a b : ZMod p → ZMod p} (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    {y1 y2 : ZMod p} (ha : a y1 = a y2) (hb : b y1 = b y2) : y1 = y2 := by
  have h1 := law 0 y1
  have h2 := law 0 y2
  rw [ha, hb, mul_zero, zero_add] at h1
  rw [mul_zero, zero_add] at h2
  have hdiff : a y2 * a 0 * a (b y2) * (y1 - y2) = 0 := by linear_combination h1 - h2
  exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left
    (mul_ne_zero (mul_ne_zero (nz y2) (nz 0)) (nz (b y2))))

private lemma master_id {a b : ZMod p → ZMod p} (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    (x y : ZMod p) :
    a y * (a (a y * x + b y) * y + b (a y * x + b y)) = (a x)⁻¹ * (x - b y - a y * b x) := by
  apply mul_left_cancel₀ (nz x)
  rw [← mul_assoc (a x) (a x)⁻¹, mul_inv_cancel₀ (nz x), one_mul]
  linear_combination law x y

private lemma moment_id {a b : ZMod p → ZMod p} (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    (m : ℕ) (y : ZMod p) :
    a y * (U a m * y + V b m) =
      ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ZMod p) * (a y) ^ j * (b y) ^ (m - j) *
          (S a (j + 1) - b y * S a j - a y * T a b j) := by
  have hbij : Function.Bijective (fun x : ZMod p => a y * x + b y) := by
    constructor
    · intro u v h; exact mul_left_cancel₀ (nz y) (add_right_cancel h)
    · intro v; exact ⟨(a y)⁻¹ * (v - b y), by simp [nz y]⟩
  have hlhs : a y * (U a m * y + V b m) =
      ∑ x : ZMod p, (a y * x + b y) ^ m * (a y * (a (a y * x + b y) * y + b (a y * x + b y))) := by
    have hshift := Fintype.sum_bijective (fun x : ZMod p => a y * x + b y) hbij
      (fun x => (a y * x + b y) ^ m * (a y * (a (a y * x + b y) * y + b (a y * x + b y))))
      (fun z => z ^ m * (a y * (a z * y + b z))) (fun _ => rfl)
    rw [hshift]
    dsimp only [U, V]
    rw [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro z _
    ring
  rw [hlhs]
  have hstep :
      ∑ x : ZMod p, (a y * x + b y) ^ m * (a y * (a (a y * x + b y) * y + b (a y * x + b y))) =
      ∑ x : ZMod p, ∑ j ∈ Finset.range (m + 1),
        (m.choose j : ZMod p) * (a y) ^ j * (b y) ^ (m - j) *
          ((a x)⁻¹ * x ^ (j + 1) - b y * ((a x)⁻¹ * x ^ j) - a y * ((a x)⁻¹ * x ^ j * b x)) := by
    apply Finset.sum_congr rfl
    intro x _
    rw [master_id nz law x y, add_pow, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [mul_pow, pow_succ]
    ring
  rw [hstep, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  dsimp only [S, T]
  rw [← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum]

private lemma S_card_sub_one {a : ZMod p → ZMod p} (hp5 : 5 ≤ p)
    (one : a 0 = 1) (hS0 : S a 0 = 0) : S a (p - 1) = -1 := by
  classical
  dsimp only [S] at hS0 ⊢
  have hsplit : ∑ x : ZMod p, (a x)⁻¹ * x ^ (p - 1) =
      (a 0)⁻¹ * (0 : ZMod p) ^ (p - 1) + ∑ x ∈ Finset.univ.erase (0 : ZMod p), (a x)⁻¹ * x ^ (p - 1) := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
  have hsplit0 : ∑ x : ZMod p, (a x)⁻¹ * x ^ 0 =
      (a 0)⁻¹ + ∑ x ∈ Finset.univ.erase (0 : ZMod p), (a x)⁻¹ := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : ZMod p))]
    simp
  have hsum : ∑ x ∈ Finset.univ.erase (0 : ZMod p), (a x)⁻¹ * x ^ (p - 1) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), (a x)⁻¹ := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [ZMod.pow_card_sub_one_eq_one (Finset.mem_erase.mp hx).1, mul_one]
  rw [hsplit, zero_pow (by omega : p - 1 ≠ 0), mul_zero, zero_add, hsum]
  rw [hsplit0, one, inv_one] at hS0
  linear_combination hS0

private lemma base_moments {a b : ZMod p → ZMod p} (hp5 : 5 ≤ p)
    (nz : ∀ y, a y ≠ 0) (dense : 4 ≤ (Finset.univ.image a).card)
    (sum_a : (∑ y : ZMod p, a y) = 0) (sum_inv : (∑ y : ZMod p, (a y)⁻¹) = 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x) :
    S a 0 = 0 ∧ S a 1 = 0 ∧ T a b 0 = 0 ∧ T a b 1 = 0 ∧
      U a 0 = 0 ∧ U a 1 = 0 ∧ V b 0 = 0 ∧ V b 1 = S a 2 := by
  classical
  have hS0 : S a 0 = 0 := by simpa [S] using sum_inv
  have hU0 : U a 0 = 0 := by simpa [U] using sum_a
  have hm0 : ∀ y, a y * (V b 0 + T a b 0) = S a 1 := by
    intro y
    have h := moment_id nz law 0 y
    simp only [Finset.sum_range_one, Nat.choose_self, Nat.cast_one, pow_zero, Nat.sub_self,
      one_mul, hU0, zero_mul, zero_add, hS0, mul_zero, sub_zero] at h
    linear_combination h
  have h2a : ∃ y1 y2, a y1 ≠ a y2 := by
    obtain ⟨u, hu, v, hv, huv⟩ := Finset.one_lt_card.mp (by omega : 1 < (Finset.univ.image a).card)
    obtain ⟨y1, _, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨y2, _, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨y1, y2, huv⟩
  obtain ⟨y1, y2, hy12⟩ := h2a
  have hVT0 : V b 0 + T a b 0 = 0 := by
    have hdiff : (a y1 - a y2) * (V b 0 + T a b 0) = 0 := by
      linear_combination hm0 y1 - hm0 y2
    exact (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hy12)
  have hS1 : S a 1 = 0 := by
    have h := hm0 y1
    rw [hVT0, mul_zero] at h
    exact h.symm
  have hm1 : ∀ y, U a 1 * y + V b 1 = S a 2 - b y * T a b 0 - a y * T a b 1 := by
    intro y
    have h := moment_id nz law 1 y
    rw [Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.choose_zero_right, Nat.choose_self, Nat.cast_one, pow_zero, pow_one,
      Nat.sub_zero, Nat.sub_self, one_mul, mul_one, hS0, hS1, mul_zero, sub_zero, zero_sub] at h
    apply mul_left_cancel₀ (nz y)
    linear_combination h
  have hT0 : T a b 0 = 0 := by
    have hsum := congrArg (fun f : ZMod p → ZMod p => ∑ y : ZMod p, f y) (funext hm1)
    simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, CharP.cast_eq_zero, zero_mul,
      sum_a, sub_zero] at hsum
    have hsy : (∑ y : ZMod p, U a 1 * y) = 0 := by
      rw [← Finset.mul_sum,
        show (∑ y : ZMod p, y) = 0 from by simpa [pow_one] using sum_pow_eq_zero (p := p) (k := 1) (by omega),
        mul_zero]
    rw [hsy, zero_add] at hsum
    have hVb0 : (∑ y : ZMod p, b y) = V b 0 := by simp [V]
    rw [hVb0] at hsum
    have hsq : T a b 0 * T a b 0 = 0 := by linear_combination T a b 0 * hVT0 - hsum
    exact mul_self_eq_zero.mp hsq
  have hV0 : V b 0 = 0 := by linear_combination hVT0 - hT0
  have hm1' : ∀ y, U a 1 * y + V b 1 = S a 2 - a y * T a b 1 := fun y => by
    have h := hm1 y; rw [hT0, mul_zero, sub_zero] at h; exact h
  have hT1 : T a b 1 = 0 := by
    by_contra hT1ne
    by_cases hU1 : U a 1 = 0
    · have hconst : a y1 = a y2 := by
        have h1 := hm1' y1; have h2 := hm1' y2
        rw [hU1, zero_mul, zero_add] at h1 h2
        have hdiff : (a y1 - a y2) * T a b 1 = 0 := by linear_combination h1 - h2
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right hT1ne)
      exact hy12 hconst
    · let y0 := (U a 1)⁻¹ * (S a 2 - V b 1)
      have h0 := hm1' y0
      have hlin : U a 1 * y0 + V b 1 = S a 2 := by
        dsimp only [y0]; field_simp [hU1]; ring
      rw [hlin] at h0
      have haz : a y0 * T a b 1 = 0 := by linear_combination h0
      exact nz y0 ((mul_eq_zero.mp haz).resolve_right hT1ne)
  have hU1 : U a 1 = 0 := by
    have h0 := hm1' 0; have h1 := hm1' 1
    rw [hT1] at h0 h1
    linear_combination h1 - h0
  have hV1 : V b 1 = S a 2 := by
    have h0 := hm1' 0
    rw [hU1, hT1, zero_mul, zero_add, mul_zero, sub_zero] at h0
    exact h0
  exact ⟨hS0, hS1, hT0, hT1, hU0, hU1, hV0, hV1⟩

private lemma caseA_false {a b : ZMod p → ZMod p} (hp5 : 5 ≤ p)
    (one : a 0 = 1) (unit : b 0 = 1) (nz : ∀ y, a y ≠ 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    (hS0 : S a 0 = 0) (hS1 : S a 1 = 0) (hT0 : T a b 0 = 0) (hT1 : T a b 1 = 0)
    (hU1 : U a 1 = 0) (hV1 : V b 1 = S a 2) (hS2 : S a 2 ≠ 0) : False := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
  have hm2 : ∀ y, U a 2 * y + V b 2 =
      a y * S a 3 + (2 - a y) * b y * S a 2 - (a y) ^ 2 * T a b 2 := by
    intro y
    have h := moment_id nz law 2 y
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one] at h
    simp only [Nat.choose_zero_right, Nat.choose_one_right, Nat.choose_self, Nat.cast_one,
      Nat.cast_ofNat, pow_zero, pow_one, Nat.sub_zero, Nat.sub_self, one_mul, mul_one,
      hS0, hS1, hT0, hT1, mul_zero, sub_zero, zero_add] at h
    apply mul_left_cancel₀ (nz y)
    linear_combination h
  have hU2 : U a 2 = -S a 2 := by
    have hpt : ∀ y, (a y)⁻¹ * y * (U a 2 * y + V b 2) =
        (a y)⁻¹ * y * (a y * S a 3 + (2 - a y) * b y * S a 2 - (a y) ^ 2 * T a b 2) :=
      fun y => congrArg (fun z => (a y)⁻¹ * y * z) (hm2 y)
    have hsum := congrArg (fun f : ZMod p → ZMod p => ∑ y : ZMod p, f y) (funext hpt)
    have hlhs : ∑ y : ZMod p, (a y)⁻¹ * y * (U a 2 * y + V b 2) = U a 2 * S a 2 + V b 2 * S a 1 := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    have hrhs : ∑ y : ZMod p, (a y)⁻¹ * y *
        (a y * S a 3 + (2 - a y) * b y * S a 2 - (a y) ^ 2 * T a b 2) =
        S a 3 * (∑ y : ZMod p, y) + 2 * S a 2 * T a b 1 - S a 2 * V b 1 - T a b 2 * U a 1 := by
      dsimp only [T, V, U]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      have hay : (a y)⁻¹ * a y = 1 := inv_mul_cancel₀ (nz y)
      calc (a y)⁻¹ * y * (a y * S a 3 + (2 - a y) * b y * S a 2 - a y ^ 2 * T a b 2)
          = ((a y)⁻¹ * a y) * (S a 3 * y) + 2 * S a 2 * ((a y)⁻¹ * y ^ 1 * b y) -
              ((a y)⁻¹ * a y) * (S a 2 * (y ^ 1 * b y)) -
              ((a y)⁻¹ * a y) * (T a b 2 * (y ^ 1 * a y)) := by ring
        _ = S a 3 * y + 2 * S a 2 * ((a y)⁻¹ * y ^ 1 * b y) -
              S a 2 * (y ^ 1 * b y) - T a b 2 * (y ^ 1 * a y) := by rw [hay]; ring
    rw [hlhs, hrhs, hS1, hT1, hU1, hV1,
      show (∑ y : ZMod p, y) = 0 from by simpa [pow_one] using sum_pow_eq_zero (p := p) (k := 1) (by omega)] at hsum
    have hfac : S a 2 * (U a 2 + S a 2) = 0 := by linear_combination hsum
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hS2)
  have hV2_rel : 2 * V b 2 = S a 3 + 3 * T a b 2 := by
    have hpt : ∀ y, (a y)⁻¹ * y ^ 2 * (U a 2 * y + V b 2) =
        (a y)⁻¹ * y ^ 2 * (a y * S a 3 + (2 - a y) * b y * S a 2 - (a y) ^ 2 * T a b 2) :=
      fun y => congrArg (fun z => (a y)⁻¹ * y ^ 2 * z) (hm2 y)
    have hsum := congrArg (fun f : ZMod p → ZMod p => ∑ y : ZMod p, f y) (funext hpt)
    have hlhs : ∑ y : ZMod p, (a y)⁻¹ * y ^ 2 * (U a 2 * y + V b 2) = U a 2 * S a 3 + V b 2 * S a 2 := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _; ring
    have hrhs : ∑ y : ZMod p, (a y)⁻¹ * y ^ 2 *
        (a y * S a 3 + (2 - a y) * b y * S a 2 - (a y) ^ 2 * T a b 2) =
        S a 3 * (∑ y : ZMod p, y ^ 2) + 2 * S a 2 * T a b 2 - S a 2 * V b 2 - T a b 2 * U a 2 := by
      dsimp only [T, V, U]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      have hay : (a y)⁻¹ * a y = 1 := inv_mul_cancel₀ (nz y)
      calc (a y)⁻¹ * y ^ 2 * (a y * S a 3 + (2 - a y) * b y * S a 2 - a y ^ 2 * T a b 2)
          = ((a y)⁻¹ * a y) * (S a 3 * y ^ 2) + 2 * S a 2 * ((a y)⁻¹ * y ^ 2 * b y) -
              ((a y)⁻¹ * a y) * (S a 2 * (y ^ 2 * b y)) -
              ((a y)⁻¹ * a y) * (T a b 2 * (y ^ 2 * a y)) := by ring
        _ = S a 3 * y ^ 2 + 2 * S a 2 * ((a y)⁻¹ * y ^ 2 * b y) -
              S a 2 * (y ^ 2 * b y) - T a b 2 * (y ^ 2 * a y) := by rw [hay]; ring
    rw [hlhs, hrhs, hU2, sum_pow_eq_zero (p := p) (k := 2) (by omega)] at hsum
    have hfac : S a 2 * (2 * V b 2 - S a 3 - 3 * T a b 2) = 0 := by linear_combination hsum
    have h0 := (mul_eq_zero.mp hfac).resolve_left hS2
    linear_combination h0
  have h0 := hm2 0
  rw [one, unit, mul_zero, zero_add] at h0
  let τ : ZMod p := T a b 2 / S a 2
  have hτ : T a b 2 = τ * S a 2 := by dsimp only [τ]; field_simp [hS2]
  have hS3 : S a 3 = (5 * τ - 2) * S a 2 := by linear_combination hV2_rel - 2 * h0 + 5 * hτ
  have hV2 : V b 2 = (4 * τ - 1) * S a 2 := by linear_combination h0 + hS3 - hτ
  have hform : ∀ y, (2 - a y) * b y = 2 * a y - y - 1 + τ * (a y - 1) * (a y - 4) := by
    intro y
    have hy := hm2 y
    rw [hU2, hV2, hS3, hτ] at hy
    have hfac : S a 2 * ((2 - a y) * b y - (2 * a y - y - 1 + τ * (a y - 1) * (a y - 4))) = 0 := by
      linear_combination -hy
    have h0' := (mul_eq_zero.mp hfac).resolve_left hS2
    linear_combination h0'
  have hrec := translation_rec one unit law
  have hb1 : b 1 = -2 := by
    have h := hrec 0; rw [zero_add, one, unit] at h; linear_combination h
  let i : ZMod p := a 1
  have hi : i ≠ 0 := nz 1
  have htau_eq : τ * (i - 1) * (i - 4) = -2 := by
    have h := hform 1; rw [hb1] at h; linear_combination -h
  have hi1 : i ≠ 1 := by
    intro heq
    rw [heq, sub_self, mul_zero, zero_mul] at htau_eq
    exact h2ne (by linear_combination htau_eq)
  have hb2 : i * b 2 = 2 := by
    have h := hrec 1; rw [show (1 : ZMod p) + 1 = 2 by ring, hb1] at h; linear_combination h
  have ha2_rel : a 2 * (i ^ 2 + 2 * i + 2) = -2 * i := by
    have hl02 := law 0 2
    have hl21 := law (b 2) 1
    have hfb : i * b 2 + b 1 = 0 := by rw [hb2, hb1]; ring
    change i * (a (b 2) * (a (i * b 2 + b 1) * 1 + b (i * b 2 + b 1)) + b (b 2)) + b 1 = b 2 at hl21
    rw [hfb, one, unit, hb1] at hl21
    rw [one, unit, mul_zero, zero_add] at hl02
    have hlin1 : i * (2 * a (b 2) + b (b 2)) = b 2 + 2 := by linear_combination hl21
    have hlin2 : i ^ 2 * (2 * a (b 2) + b (b 2)) = 2 + 2 * i := by
      linear_combination i * hlin1 + hb2
    linear_combination i ^ 2 * hl02 - a 2 * hlin2 - i * hb2
  have hP : (((((((3 : ZMod p) * i + 5) * i - 28) * i - 56) * i + 12) * i + 148) * i + 160) * i + 64 = 0 := by
    have hf2 := hform 2
    let D := i ^ 2 + 2 * i + 2
    have hD : a 2 * D = -2 * i := ha2_rel
    have hstep1 : (2 * D - a 2 * D) * (i * b 2) * (i - 1) * (i - 4) * D =
        (2 * (a 2 * D) - 3 * D) * i * D * (i - 1) * (i - 4) +
          (τ * (i - 1) * (i - 4)) * i * (a 2 * D - D) * (a 2 * D - 4 * D) := by
      linear_combination i * D ^ 2 * (i - 1) * (i - 4) * hf2
    rw [hD, hb2, htau_eq] at hstep1
    dsimp only [D] at hstep1
    linear_combination hstep1
  let j : ZMod p := a (-1)
  have hj : j ≠ 0 := nz (-1)
  have hbm1 : b (-1) = -2 - j := by
    have h := hrec (-1)
    rw [show (-1 : ZMod p) + 1 = 0 by ring, unit] at h
    linear_combination h
  let k : ZMod p := a (-2)
  have hl01 : i * (k + b (-2) + 1) = 2 := by
    have h := law 0 1
    change i * (a 0 * (a (i * 0 + b 1) * 1 + b (i * 0 + b 1)) + b 0) + b 1 = 0 at h
    rw [one, unit, hb1, mul_zero, zero_add] at h
    linear_combination h
  have hl1m1 : j * (i * (-k + b (-2)) - 2) + b (-1) = 1 := by
    have h := law 1 (-1)
    have hfm1 : j * 1 + b (-1) = -2 := by rw [hbm1]; ring
    change j * (i * (a (j * 1 + b (-1)) * (-1) + b (j * 1 + b (-1))) + b 1) + b (-1) = 1 at h
    rw [hfm1, hb1] at h
    linear_combination h
  have hk_rel : 2 * i * j * k = -j - i * j - 3 := by
    linear_combination j * hl01 - hl1m1 + hbm1
  have hbm2_rel : 2 * i * j * b (-2) = 5 * j - i * j + 3 := by
    linear_combination j * hl01 + hl1m1 - hbm1
  have heq1 : (i + 1) * j ^ 2 + (7 * i + 10) * j + 9 = 0 := by
    have h := hrec (-2)
    rw [show (-2 : ZMod p) + 1 = -1 by ring, hbm1] at h
    have hmul : (2 * i * j * k) * (-2 - j) + 2 * i * j * b (-2) + 3 * (2 * i * j) = 0 := by
      linear_combination 2 * i * j * h
    rw [hk_rel, hbm2_rel] at hmul
    linear_combination hmul
  have heq2 : (i ^ 2 - 5 * i + 6) * j ^ 2 + (-2 * i ^ 2 + 10 * i - 18) * j + (-4 * i ^ 2 + 20 * i - 8) = 0 := by
    have hf := hform (-1)
    rw [hbm1] at hf
    have hmul : (i - 1) * (i - 4) * ((2 - j) * (-2 - j) - (2 * j - (-1) - 1)) =
        (τ * (i - 1) * (i - 4)) * (j - 1) * (j - 4) := by
      linear_combination (i - 1) * (i - 4) * hf
    rw [htau_eq] at hmul
    linear_combination hmul
  have heq3 : (((((-5 : ZMod p) * i + 53) * i - 101) * i + 111) * i + 22) * j ^ 2 +
      ((((24 : ZMod p) * i - 102) * i + 78) * i + 84) * j +
      (((9 : ZMod p) * i - 45) * i + 54) = 0 := by
    have hf := hform (-2)
    let D := 2 * i * j
    have hmul : (i - 1) * (i - 4) *
        ((2 * D - D * k) * (D * b (-2)) - (2 * (D * k) + D) * D) =
        (τ * (i - 1) * (i - 4)) * (D * k - D) * (D * k - 4 * D) := by
      linear_combination D ^ 2 * (i - 1) * (i - 4) * hf
    rw [show D * k = -j - i * j - 3 from hk_rel,
      show D * b (-2) = 5 * j - i * j + 3 from hbm2_rel, htau_eq] at hmul
    dsimp only [D] at hmul
    linear_combination hmul
  have hQ : ((((((-236 : ZMod p) * i + 1930) * i - 3815) * i - 1934) * i + 8879) * i - 2856) * i + 10240 = 0 := by
    have hr := quad_resultant hj heq1 heq2
    linear_combination hr
  have hQ3 : ((((((((205 : ZMod p) * i - 3106) * i + 15157) * i - 32366) * i + 38190) * i -
      18548) * i + 420) * i - 1616) * i - 240 = 0 := by
    have hr := quad_resultant hj heq1 heq3
    have h36 : (36 : ZMod p) *
        (((((((((205 : ZMod p) * i - 3106) * i + 15157) * i - 32366) * i + 38190) * i -
          18548) * i + 420) * i - 1616) * i - 240) = 0 := by
      linear_combination hr
    have h36ne : (36 : ZMod p) ≠ 0 := by
      rw [show (36 : ZMod p) = 2 ^ 2 * 3 ^ 2 by norm_num1]
      exact mul_ne_zero (pow_ne_zero 2 h2ne) (pow_ne_zero 2 h3ne)
    exact (mul_eq_zero.mp h36).resolve_left h36ne
  have hCpq : (65026725535150686380682649066432 : ZMod p) = 0 := by
    linear_combination
      ((((((2567656179946599596683331232 : ZMod p) * i - 14684517955678489726121433980) * i -
        24846861189662255988567476062) * i + 250311278643396364059306303633) * i -
        351330480731783440377807640966) * i - 60287451467094800311277972497) * hP +
      (((((((32639697202711011822245736 : ZMod p) * i + 134658231499702464499943325) * i -
        357998323812715080171270077) * i - 1583499177356280324194250652) * i +
        361910969490944065471691896) * i + 5014026775297370267861596340) * i +
        6727062737211401718809027276) * hQ
  have hCpq3 : (8926379059594335953709216050715968 : ZMod p) = 0 := by
    linear_combination
      ((((((((-1300670839243971182295228458780 : ZMod p) * i + 21164677931162939023475439748661) * i -
        119028828805979409252475092695890) * i + 325479671446291790104749837870109) * i -
        538525137100075490680946263436354) * i + 549237137292312793010716442717774) * i -
        342471005353171852165681717965004) * i + 140320597610931474659186548186652) * hP +
      (((((((19034207403570309984808221348 : ZMod p) * i + 10388139503514251970069066121) * i -
        201910278315646742853278093177) * i - 146569040552614951450781616168) * i +
        344471476193288220079961717864) * i + 702558663654844508511733345932) * i +
        225579947938660101994679305124) * hQ3
  have h3136 : (3136 : ZMod p) = 0 := by
    linear_combination
      (-104498490769990999741846403876 : ZMod p) * hCpq +
      (761248725017341274774238201 : ZMod p) * hCpq3
  rw [show (3136 : ZMod p) = 2 ^ 6 * 7 ^ 2 by norm_num1] at h3136
  have h7sq : (7 : ZMod p) ^ 2 = 0 := (mul_eq_zero.mp h3136).resolve_left (pow_ne_zero 6 h2ne)
  have h7z : (7 : ZMod p) = 0 := mul_self_eq_zero.mp (by simpa [sq] using h7sq)
  have hp7 : p = 7 := by
    have hpr : p.Prime := Fact.out
    exact (Nat.prime_dvd_prime_iff_eq hpr (by decide : Nat.Prime 7)).mp
      ((ZMod.natCast_eq_zero_iff 7 p).mp h7z)
  subst hp7
  exact exclude7 i hi1 hP hQ

private lemma caseB_false {a b : ZMod p → ZMod p} (hp5 : 5 ≤ p)
    (one : a 0 = 1) (nz : ∀ y, a y ≠ 0) (dense : 4 ≤ (Finset.univ.image a).card)
    (sum_a : (∑ y : ZMod p, a y) = 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    {n : ℕ} (hn3 : 3 ≤ n) (hnp : n ≤ p - 1)
    (hmin : ∀ j < n, S a j = 0 ∧ T a b j = 0) (hSn : S a n ≠ 0) : False := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
  -- Moment n - 1 gives U(n-1)*y + V(n-1) = (a y)^(n-2) * S n
  have hmn1 : ∀ y, U a (n - 1) * y + V b (n - 1) = (a y) ^ (n - 2) * S a n := by
    intro y
    have h := moment_id nz law (n - 1) y
    have hsum :
        ∑ j ∈ Finset.range (n - 1 + 1),
          ((n - 1).choose j : ZMod p) * a y ^ j * b y ^ (n - 1 - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        a y ^ (n - 1) * S a n := by
      rw [Finset.sum_eq_single (n - 1)]
      · have hSj := (hmin (n - 1) (by omega)).1
        have hTj := (hmin (n - 1) (by omega)).2
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), Nat.choose_self, Nat.sub_self, pow_zero,
          hSj, hTj]
        simp
      · intro j hj hne
        have hjlt : j < n - 1 := by
          have := Finset.mem_range.mp hj; omega
        rw [(hmin (j + 1) (by omega)).1, (hmin j (by omega)).1, (hmin j (by omega)).2]
        simp
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have hexp : n - 1 = (n - 2) + 1 := by omega
    rw [hexp, pow_succ]
    ring
  have hUn1 : U a (n - 1) = 0 := by
    by_contra hne
    let y0 := -(U a (n - 1))⁻¹ * V b (n - 1)
    have h0 := hmn1 y0
    have hl : U a (n - 1) * y0 + V b (n - 1) = 0 := by
      dsimp only [y0]; field_simp [hne]; ring
    rw [hl] at h0
    exact mul_ne_zero (pow_ne_zero _ (nz y0)) hSn h0.symm
  have hVn1 : V b (n - 1) = S a n := by
    have h0 := hmn1 0
    rw [hUn1, zero_mul, zero_add, one, one_pow, one_mul] at h0
    exact h0
  have hapow : ∀ y, a y ^ (n - 2) = 1 := by
    intro y
    have hy := hmn1 y
    rw [hUn1, zero_mul, zero_add, hVn1] at hy
    have hfac : (a y ^ (n - 2) - 1) * S a n = 0 := by linear_combination -hy
    exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hSn)
  -- gcd bound: M <= d <= (p - 1) / 2 and n <= p - 3
  let d := Nat.gcd (n - 2) (p - 1)
  have hd_dvd1 : d ∣ n - 2 := Nat.gcd_dvd_left _ _
  have hd_dvd2 : d ∣ p - 1 := Nat.gcd_dvd_right _ _
  have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd2 (by omega)
  have hapow_d : ∀ y, a y ^ d = 1 := by
    intro y
    have hord : orderOf (a y) ∣ d := by
      apply Nat.dvd_gcd
      · exact orderOf_dvd_of_pow_eq_one (hapow y)
      · exact orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (nz y))
    obtain ⟨k, hk⟩ := hord
    rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
  let im := Finset.univ.image a
  have hM4 : 4 ≤ im.card := dense
  let R := Finset.univ.filter (fun t : ZMod p => t ^ d = 1)
  have him_sub : im ⊆ R := by
    intro t ht
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hapow_d y⟩
  have hRcard : R.card ≤ d := by
    let P : (ZMod p)[X] := X ^ d - 1
    have hP : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff d) h0
      dsimp only [P] at hc
      rw [coeff_sub, coeff_X_pow_self, coeff_one, if_neg (by omega : d ≠ 0), sub_zero, coeff_zero] at hc
      exact one_ne_zero hc
    have hdeg : P.natDegree ≤ d :=
      (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le d) (by simp))
    exact card_le_of_poly_eval hP hdeg (fun t ht => by
      simp [P, (Finset.mem_filter.mp ht).2])
  have hMd : im.card ≤ d := (Finset.card_le_card him_sub).trans hRcard
  have hd_lt : d < p - 1 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd1) (by omega)
  have hd_half : 2 * d ≤ p - 1 := by
    obtain ⟨k, hk⟩ := hd_dvd2
    have hk2 : 2 ≤ k := by
      rcases k with _ | _ | k'
      · omega
      · omega
      · omega
    nlinarith
  have hn_le : n ≤ p - 3 := by
    by_contra hgt
    push Not at hgt
    have hcases : n = p - 2 ∨ n = p - 1 := by omega
    rcases hcases with rfl | rfl
    · have hgd : d ∣ 3 := by
        have hsum : d ∣ (p - 4) + 3 := by
          have : p - 4 + 3 = p - 1 := by omega
          rw [this]; exact hd_dvd2
        exact (Nat.dvd_add_right hd_dvd1).mp hsum
      have := Nat.le_of_dvd (by decide : 0 < 3) hgd
      omega
    · have hgd : d ∣ 2 := by
        have hsum : d ∣ (p - 3) + 2 := by
          have : p - 3 + 2 = p - 1 := by omega
          rw [this]; exact hd_dvd2
        exact (Nat.dvd_add_right hd_dvd1).mp hsum
      have := Nat.le_of_dvd (by decide : 0 < 2) hgd
      omega
  have hn_ne : (n : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  have hn2_ne : ((n + 2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
  -- Moment n: U n * y + V n = (n - a y) * b y * S n + a y * S (n + 1) - (a y)^2 * T n
  have hmn : ∀ y, U a n * y + V b n =
      ((n : ZMod p) - a y) * b y * S a n + a y * S a (n + 1) - a y ^ 2 * T a b n := by
    intro y
    have h := moment_id nz law n y
    have hsum :
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ZMod p) * a y ^ j * b y ^ (n - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        (n : ZMod p) * a y ^ (n - 1) * b y * S a n +
          a y ^ n * (S a (n + 1) - b y * S a n - a y * T a b n) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_single (n - 1)]
      · have hSj := (hmin (n - 1) (by omega)).1
        have hTj := (hmin (n - 1) (by omega)).2
        have hch : n.choose (n - 1) = n := by
          rw [← Nat.choose_symm (by omega : n - 1 ≤ n), show n - (n - 1) = 1 by omega,
            Nat.choose_one_right]
        rw [hch, Nat.sub_add_cancel (by omega : 1 ≤ n), show n - (n - 1) = 1 by omega,
          Nat.choose_self, Nat.sub_self, pow_zero, pow_one, hSj, hTj]
        simp
      · intro j hj hne
        have hjlt : j < n - 1 := by
          have := Finset.mem_range.mp hj; omega
        rw [(hmin (j + 1) (by omega)).1, (hmin j (by omega)).1, (hmin j (by omega)).2]
        simp
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have h1 : a y ^ (n - 1) = a y := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, hapow y, one_mul]
    have h2 : a y ^ n = a y ^ 2 := by
      rw [show n = (n - 2) + 2 by omega, pow_add, hapow y, one_mul]
    rw [h1, h2]
    ring
  -- Multiply hmn by (a y)⁻¹ * y ^ (n - 1) and sum over y => U n = -S n
  have hUn : U a n = -S a n := by
    have hpt : ∀ y, (a y)⁻¹ * y ^ (n - 1) * (U a n * y + V b n) =
        (a y)⁻¹ * y ^ (n - 1) *
          (((n : ZMod p) - a y) * b y * S a n + a y * S a (n + 1) - a y ^ 2 * T a b n) :=
      fun y => congrArg (fun z => (a y)⁻¹ * y ^ (n - 1) * z) (hmn y)
    have hsum := congrArg (fun f : ZMod p → ZMod p => ∑ y : ZMod p, f y) (funext hpt)
    have hlhs : ∑ y : ZMod p, (a y)⁻¹ * y ^ (n - 1) * (U a n * y + V b n) =
        U a n * S a n + V b n * S a (n - 1) := by
      dsimp only [S]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro y _
      have hexp : y ^ (n - 1) * y = y ^ n := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      linear_combination U a n * (a y)⁻¹ * hexp
    have hrhs : ∑ y : ZMod p, (a y)⁻¹ * y ^ (n - 1) *
        (((n : ZMod p) - a y) * b y * S a n + a y * S a (n + 1) - a y ^ 2 * T a b n) =
        (n : ZMod p) * S a n * T a b (n - 1) - S a n * V b (n - 1) +
          S a (n + 1) * (∑ y : ZMod p, y ^ (n - 1)) - T a b n * U a (n - 1) := by
      dsimp only [T, V, U]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro y _
      have hay : (a y)⁻¹ * a y = 1 := inv_mul_cancel₀ (nz y)
      calc (a y)⁻¹ * y ^ (n - 1) *
              (((n : ZMod p) - a y) * b y * S a n + a y * S a (n + 1) - a y ^ 2 * T a b n)
          = (n : ZMod p) * S a n * ((a y)⁻¹ * y ^ (n - 1) * b y) -
              ((a y)⁻¹ * a y) * (S a n * (y ^ (n - 1) * b y)) +
              ((a y)⁻¹ * a y) * (S a (n + 1) * y ^ (n - 1)) -
              ((a y)⁻¹ * a y) * (T a b n * (y ^ (n - 1) * a y)) := by ring
        _ = (n : ZMod p) * S a n * ((a y)⁻¹ * y ^ (n - 1) * b y) -
              S a n * (y ^ (n - 1) * b y) +
              S a (n + 1) * y ^ (n - 1) - T a b n * (y ^ (n - 1) * a y) := by rw [hay]; ring
    rw [hlhs, hrhs, (hmin (n - 1) (by omega)).1, (hmin (n - 1) (by omega)).2, hUn1, hVn1,
      sum_pow_eq_zero (p := p) (k := n - 1) (by omega)] at hsum
    have hfac : S a n * (U a n + S a n) = 0 := by linear_combination hsum
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp hfac).resolve_left hSn)
  have hUn_ne : U a n ≠ 0 := by rw [hUn]; exact neg_ne_zero.mpr hSn
  -- Moment n + 1
  have hmn1_up : ∀ y, U a (n + 1) * y + V b (n + 1) =
      (((n + 1).choose (n - 1) : ZMod p) - ((n + 1 : ℕ) : ZMod p) * a y) * S a n * b y ^ 2 +
      a y * (((n + 1 : ℕ) : ZMod p) * S a (n + 1) - a y * S a (n + 1) -
        ((n + 1 : ℕ) : ZMod p) * a y * T a b n) * b y +
      a y ^ 2 * S a (n + 2) - a y ^ 3 * T a b (n + 1) := by
    intro y
    have h := moment_id nz law (n + 1) y
    have hsum :
        ∑ j ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose j : ZMod p) * a y ^ j * b y ^ (n + 1 - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        ((n + 1).choose (n - 1) : ZMod p) * a y ^ (n - 1) * b y ^ 2 * S a n +
        ((n + 1 : ℕ) : ZMod p) * a y ^ n * b y * (S a (n + 1) - b y * S a n - a y * T a b n) +
        a y ^ (n + 1) * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_single (n - 1)]
      · have hSj := (hmin (n - 1) (by omega)).1
        have hTj := (hmin (n - 1) (by omega)).2
        have hch1 : (n + 1).choose n = n + 1 := by
          rw [← Nat.choose_symm (by omega : n ≤ n + 1), show n + 1 - n = 1 by omega,
            Nat.choose_one_right]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show n + 1 - (n - 1) = 2 by omega,
          hch1, show n + 1 - n = 1 by omega, Nat.choose_self, Nat.sub_self, pow_zero, pow_one,
          hSj, hTj]
        simp only [Nat.cast_one, mul_zero, sub_zero, one_mul, mul_one]
      · intro j hj hne
        have hjlt : j < n - 1 := by
          have := Finset.mem_range.mp hj; omega
        rw [(hmin (j + 1) (by omega)).1, (hmin j (by omega)).1, (hmin j (by omega)).2]
        simp
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have h1 : a y ^ (n - 1) = a y := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, hapow y, one_mul]
    have h2 : a y ^ n = a y ^ 2 := by
      rw [show n = (n - 2) + 2 by omega, pow_add, hapow y, one_mul]
    have h3 : a y ^ (n + 1) = a y ^ 3 := by
      rw [show n + 1 = (n - 2) + 3 by omega, pow_add, hapow y, one_mul]
    rw [h1, h2, h3]
    ring
  -- Moment n + 2
  have hmn2_up : ∀ y, U a (n + 2) * y + V b (n + 2) =
      (((n + 2).choose (n - 1) : ZMod p) - ((n + 2).choose n : ZMod p) * a y) * S a n * b y ^ 3 +
      a y * (((n + 2).choose n : ZMod p) * (S a (n + 1) - a y * T a b n) -
        ((n + 2 : ℕ) : ZMod p) * a y * S a (n + 1)) * b y ^ 2 +
      a y ^ 2 * (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) -
        a y * S a (n + 2)) * b y +
      a y ^ 3 * (S a (n + 3) - a y * T a b (n + 2)) := by
    intro y
    have h := moment_id nz law (n + 2) y
    have hsum :
        ∑ j ∈ Finset.range (n + 2 + 1),
          ((n + 2).choose j : ZMod p) * a y ^ j * b y ^ (n + 2 - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        ((n + 2).choose (n - 1) : ZMod p) * a y ^ (n - 1) * b y ^ 3 * S a n +
        ((n + 2).choose n : ZMod p) * a y ^ n * b y ^ 2 * (S a (n + 1) - b y * S a n - a y * T a b n) +
        ((n + 2 : ℕ) : ZMod p) * a y ^ (n + 1) * b y * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) +
        a y ^ (n + 2) * (S a (n + 3) - b y * S a (n + 2) - a y * T a b (n + 2)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_eq_single (n - 1)]
      · have hSj := (hmin (n - 1) (by omega)).1
        have hTj := (hmin (n - 1) (by omega)).2
        have hch1 : (n + 2).choose (n + 1) = n + 2 := by
          rw [← Nat.choose_symm (by omega : n + 1 ≤ n + 2), show n + 2 - (n + 1) = 1 by omega,
            Nat.choose_one_right]
        rw [Nat.sub_add_cancel (by omega : 1 ≤ n), show n + 2 - (n - 1) = 3 by omega,
          show n + 2 - n = 2 by omega, hch1, show n + 2 - (n + 1) = 1 by omega,
          Nat.choose_self, Nat.sub_self, pow_zero, pow_one, hSj, hTj]
        simp only [Nat.cast_one, mul_zero, sub_zero, one_mul, mul_one]
      · intro j hj hne
        have hjlt : j < n - 1 := by
          have := Finset.mem_range.mp hj; omega
        rw [(hmin (j + 1) (by omega)).1, (hmin j (by omega)).1, (hmin j (by omega)).2]
        simp
      · intro hnot; exact (hnot (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have h1 : a y ^ (n - 1) = a y := by
      rw [show n - 1 = (n - 2) + 1 by omega, pow_succ, hapow y, one_mul]
    have h2 : a y ^ n = a y ^ 2 := by
      rw [show n = (n - 2) + 2 by omega, pow_add, hapow y, one_mul]
    have h3 : a y ^ (n + 1) = a y ^ 3 := by
      rw [show n + 1 = (n - 2) + 3 by omega, pow_add, hapow y, one_mul]
    have h4 : a y ^ (n + 2) = a y ^ 4 := by
      rw [show n + 2 = (n - 2) + 4 by omega, pow_add, hapow y, one_mul]
    rw [h1, h2, h3, h4]
    ring
  -- Binomial coefficient identities in ZMod p
  have hch_n1 : 2 * ((n + 1).choose (n - 1) : ZMod p) = ((n + 1 : ℕ) : ZMod p) * (n : ZMod p) := by
    have hnat : 2 * (n + 1).choose (n - 1) = (n + 1) * n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n + 1), show n + 1 - (n - 1) = 2 by omega,
        Nat.choose_two_right, Nat.add_sub_cancel]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 1)).two_dvd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
  have hch_n2_2 : 2 * ((n + 2).choose n : ZMod p) = ((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) := by
    have hnat : 2 * (n + 2).choose n = (n + 2) * (n + 1) := by
      rw [← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega,
        Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
  have hch_n2_3 : 6 * ((n + 2).choose (n - 1) : ZMod p) =
      ((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) * (n : ZMod p) := by
    have hnat : 6 * (n + 2).choose (n - 1) = (n + 2) * (n + 1) * n := by
      rw [← Nat.choose_symm (by omega : n - 1 ≤ n + 2), show n + 2 - (n - 1) = 3 by omega]
      have h1 : (n + 2).descFactorial 3 = (n + 2) * (n + 1) * n := by
        simp [Nat.descFactorial_succ, Nat.mul_comm]
      have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 2) 3
      rw [h1] at h2
      simpa [Nat.factorial] using h2.symm
    simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
  -- Fiber cardinality bounds
  let fib (j : ZMod p) := Finset.univ.filter (fun y : ZMod p => a y = j)
  have hfib_n : (fib (n : ZMod p)).card ≤ 1 := by
    apply card_le_one_of_linear hUn_ne (c0 := V b n - (n : ZMod p) * S a (n + 1) + (n : ZMod p) ^ 2 * T a b n)
    intro y hy
    have hay : a y = (n : ZMod p) := (Finset.mem_filter.mp hy).2
    have h := hmn y; rw [hay, sub_self, zero_mul, zero_mul, zero_add] at h
    linear_combination h
  have hfib_lin : ∀ j : ZMod p, j ≠ (n : ZMod p) → ∃ lam mu : ZMod p,
      lam ≠ 0 ∧ ∀ y ∈ fib j, b y = lam * y + mu := by
    intro j hj
    have hden : ((n : ZMod p) - j) * S a n ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hj.symm) hSn
    refine ⟨U a n / (((n : ZMod p) - j) * S a n),
      (V b n - j * S a (n + 1) + j ^ 2 * T a b n) / (((n : ZMod p) - j) * S a n),
      div_ne_zero hUn_ne hden, ?_⟩
    intro y hy
    have hay : a y = j := (Finset.mem_filter.mp hy).2
    have h := hmn y; rw [hay] at h
    field_simp [hden]
    linear_combination -h
  have hfib_gen : ∀ j : ZMod p, j ≠ (n : ZMod p) → j ≠ (n : ZMod p) / 2 → (fib j).card ≤ 2 := by
    intro j hjn hjhalf
    obtain ⟨lam, mu, hlam, hb⟩ := hfib_lin j hjn
    have hlead : (((n + 1).choose (n - 1) : ZMod p) - ((n + 1 : ℕ) : ZMod p) * j) * S a n * lam ^ 2 ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero _ hSn) (pow_ne_zero 2 hlam)
      intro hz
      have h2z : ((n + 1 : ℕ) : ZMod p) * ((n : ZMod p) - 2 * j) = 0 := by
        linear_combination 2 * hz - hch_n1
      have hnj := (mul_eq_zero.mp h2z).resolve_left hn1_ne
      apply hjhalf
      field_simp [h2ne]
      linear_combination -hnj
    let A := (((n + 1).choose (n - 1) : ZMod p) - ((n + 1 : ℕ) : ZMod p) * j) * S a n
    let B := j * (((n + 1 : ℕ) : ZMod p) * S a (n + 1) - j * S a (n + 1) - ((n + 1 : ℕ) : ZMod p) * j * T a b n)
    let C0 := j ^ 2 * S a (n + 2) - j ^ 3 * T a b (n + 1)
    apply card_le_two_of_quad hlead
      (c1 := 2 * A * lam * mu + B * lam - U a (n + 1))
      (c0 := A * mu ^ 2 + B * mu + C0 - V b (n + 1))
    intro y hy
    have hay : a y = j := (Finset.mem_filter.mp hy).2
    have h := hmn1_up y; rw [hay, hb y hy] at h
    dsimp only [A, B, C0]
    linear_combination -h
  have hfib_half : (fib ((n : ZMod p) / 2)).card ≤ 3 := by
    have hne : (n : ZMod p) / 2 ≠ (n : ZMod p) := by
      intro heq
      have : (n : ZMod p) = 0 := by
        have h2 : 2 * ((n : ZMod p) / 2) = 2 * (n : ZMod p) := congrArg (2 * ·) heq
        rw [mul_div_cancel₀ _ h2ne] at h2
        linear_combination -h2
      exact hn_ne this
    obtain ⟨lam, mu, hlam, hb⟩ := hfib_lin ((n : ZMod p) / 2) hne
    have hlead : (((n + 2).choose (n - 1) : ZMod p) - ((n + 2).choose n : ZMod p) * ((n : ZMod p) / 2)) *
        S a n * lam ^ 3 ≠ 0 := by
      apply mul_ne_zero (mul_ne_zero _ hSn) (pow_ne_zero 3 hlam)
      intro hz
      have h6ne : (6 : ZMod p) ≠ 0 := by
        rw [show (6 : ZMod p) = 2 * 3 by norm_num1]; exact mul_ne_zero h2ne h3ne
      have h6z : -(((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) * (n : ZMod p)) = 0 := by
        have hmul : 6 * (((n + 2).choose (n - 1) : ZMod p) -
            ((n + 2).choose n : ZMod p) * ((n : ZMod p) / 2)) = 0 := by rw [hz, mul_zero]
        have hdiv : 2 * ((n : ZMod p) / 2) = (n : ZMod p) := mul_div_cancel₀ _ h2ne
        linear_combination (2 : ZMod p) * hmul - 2 * hch_n2_3 + 3 * (n : ZMod p) * hch_n2_2 +
          6 * ((n + 2).choose n : ZMod p) * hdiv
      exact mul_ne_zero (mul_ne_zero hn2_ne hn1_ne) hn_ne (neg_eq_zero.mp h6z)
    let j := (n : ZMod p) / 2
    let A := (((n + 2).choose (n - 1) : ZMod p) - ((n + 2).choose n : ZMod p) * j) * S a n
    let B := j * (((n + 2).choose n : ZMod p) * (S a (n + 1) - j * T a b n) -
      ((n + 2 : ℕ) : ZMod p) * j * S a (n + 1))
    let C1 := j ^ 2 * (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - j * T a b (n + 1)) - j * S a (n + 2))
    let D0 := j ^ 3 * (S a (n + 3) - j * T a b (n + 2))
    apply card_le_three_of_cubic hlead
      (c2 := 3 * A * lam ^ 2 * mu + B * lam ^ 2)
      (c1 := 3 * A * lam * mu ^ 2 + 2 * B * lam * mu + C1 * lam - U a (n + 2))
      (c0 := A * mu ^ 3 + B * mu ^ 2 + C1 * mu + D0 - V b (n + 2))
    intro y hy
    have hay : a y = j := (Finset.mem_filter.mp hy).2
    have h := hmn2_up y; rw [hay, hb y hy] at h
    dsimp only [A, B, C1, D0, j]
    linear_combination -h
  -- Total fiber count
  have htot : p = ∑ j ∈ im, (fib j).card := by
    have h := Finset.card_eq_sum_card_image a (Finset.univ : Finset (ZMod p))
    simpa only [Finset.card_univ, ZMod.card, im, fib] using h
  let jh : ZMod p := (n : ZMod p) / 2
  have hjh_ne_n : jh ≠ (n : ZMod p) := by
    intro heq
    have h2 : 2 * jh = 2 * (n : ZMod p) := congrArg (2 * ·) heq
    rw [show 2 * jh = (n : ZMod p) from mul_div_cancel₀ _ h2ne] at h2
    exact hn_ne (by linear_combination -h2)
  have hupper : ∀ j ∈ im, (fib j).card ≤ (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) := by
    intro j _
    by_cases h1 : j = (n : ZMod p)
    · simp [h1, hfib_n]
    · by_cases h2 : j = jh
      · rw [if_neg h1, if_pos h2, h2]; exact hfib_half
      · simp [h1, h2, hfib_gen j h1 h2]
  by_cases hn_mem : (n : ZMod p) ∈ im
  · have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
      have hle := Finset.sum_le_sum hupper
      have hbound : ∑ j ∈ im, (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) ≤ 2 * im.card := by
        rw [← Finset.add_sum_erase _ _ hn_mem, if_pos rfl]
        by_cases hjh_mem : jh ∈ im.erase (n : ZMod p)
        · rw [← Finset.add_sum_erase _ _ hjh_mem, if_neg hjh_ne_n, if_pos rfl]
          have hrest : ∑ j ∈ (im.erase (n : ZMod p)).erase jh,
              (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
              2 * ((im.erase (n : ZMod p)).erase jh).card := by
            have hcongr : ∑ j ∈ (im.erase (n : ZMod p)).erase jh,
                (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
                ∑ _j ∈ (im.erase (n : ZMod p)).erase jh, 2 :=
              Finset.sum_congr rfl fun j hj => by
                have h1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                have h2 := (Finset.mem_erase.mp hj).1
                simp [h1, h2]
            rw [hcongr]; simp [mul_comm]
          rw [hrest, Finset.card_erase_of_mem hjh_mem, Finset.card_erase_of_mem hn_mem]
          omega
        · have hrest : ∑ j ∈ im.erase (n : ZMod p),
              (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
              2 * (im.erase (n : ZMod p)).card := by
            have hcongr : ∑ j ∈ im.erase (n : ZMod p),
                (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
                ∑ _j ∈ im.erase (n : ZMod p), 2 :=
              Finset.sum_congr rfl fun j hj => by
                have h1 := (Finset.mem_erase.mp hj).1
                have h2 : j ≠ jh := fun e => hjh_mem (e ▸ hj)
                simp [h1, h2]
            rw [hcongr]; simp [mul_comm]
          rw [hrest, Finset.card_erase_of_mem hn_mem]
          omega
      exact hle.trans hbound
    omega
  · by_cases hjh_mem : jh ∈ im
    · have hbound : ∑ j ∈ im, (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
          2 * im.card + 1 := by
        rw [← Finset.add_sum_erase _ _ hjh_mem, if_neg hjh_ne_n, if_pos rfl]
        have hrest : ∑ j ∈ im.erase jh,
            (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
            2 * (im.erase jh).card := by
          have hcongr : ∑ j ∈ im.erase jh,
              (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
              ∑ _j ∈ im.erase jh, 2 :=
            Finset.sum_congr rfl fun j hj => by
              have h2 := (Finset.mem_erase.mp hj).1
              have h1 : j ≠ (n : ZMod p) := fun e => hn_mem (e ▸ (Finset.mem_erase.mp hj).2)
              simp [h1, h2]
          rw [hcongr]; simp [mul_comm]
        rw [hrest, Finset.card_erase_of_mem hjh_mem]
        omega
      have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card + 1 :=
        (Finset.sum_le_sum hupper).trans (le_of_eq hbound)
      -- Forces im.card = d = (p - 1)/2, im = R, and exact equality on every fiber!
      have hMd_eq : im.card = d := by omega
      have hReq : im = R := Finset.eq_of_subset_of_card_le him_sub (by omega)
      have hsum_im : (∑ j ∈ im, j) = 0 := sum_roots_of_unity_eq_zero hd_pos hReq (by omega)
      have hpeq : ∑ j ∈ im, (fib j).card =
          ∑ j ∈ im, (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) := by omega
      have hexact : ∀ j ∈ im, (fib j).card = (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) :=
        fun j hj => (Finset.sum_eq_sum_iff_of_le hupper).mp hpeq j hj
      have hcalc : (∑ y : ZMod p, a y) = jh := by
        rw [show (∑ y : ZMod p, a y) = ∑ y : ZMod p, id (a y) from rfl, sum_a_eq_sum_fibers a id]
        have h1 : ∑ j ∈ im, ((fib j).card : ZMod p) * j =
            ∑ j ∈ im, (2 * j + (if j = jh then j else 0)) := by
          apply Finset.sum_congr rfl
          intro j hj
          have heq := hexact j hj
          have hjn : j ≠ (n : ZMod p) := fun e => hn_mem (e ▸ hj)
          rw [if_neg hjn] at heq
          by_cases h2 : j = jh
          · rw [if_pos h2] at heq; rw [heq, if_pos h2]; push_cast; ring
          · rw [if_neg h2] at heq; rw [heq, if_neg h2]; push_cast; ring
        change ∑ j ∈ im, ((fib j).card : ZMod p) * j = jh
        rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_im, mul_zero, zero_add,
          Finset.sum_ite_eq' im jh, if_pos hjh_mem]
      rw [sum_a] at hcalc
      exact div_ne_zero hn_ne h2ne hcalc.symm
    · have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
        have hle := Finset.sum_le_sum hupper
        have hbound : ∑ j ∈ im, (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
            2 * im.card := by
          have hcongr : ∑ j ∈ im, (if j = (n : ZMod p) then 1 else if j = jh then 3 else 2) =
              ∑ _j ∈ im, 2 :=
            Finset.sum_congr rfl fun j hj => by
              have h1 : j ≠ (n : ZMod p) := fun e => hn_mem (e ▸ hj)
              have h2 : j ≠ jh := fun e => hjh_mem (e ▸ hj)
              simp [h1, h2]
          rw [hcongr]; simp [mul_comm]
        exact hle.trans (le_of_eq hbound)
      omega

private lemma caseC_false {a b : ZMod p → ZMod p} (hp5 : 5 ≤ p)
    (one : a 0 = 1) (unit : b 0 = 1) (nz : ∀ y, a y ≠ 0) (dense : 4 ≤ (Finset.univ.image a).card)
    (sum_a : (∑ y : ZMod p, a y) = 0) (sum_inv : (∑ y : ZMod p, (a y)⁻¹) = 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x)
    {n : ℕ} (hn2 : 2 ≤ n) (hnp : n ≤ p - 2)
    (hmin : ∀ j < n, S a j = 0 ∧ T a b j = 0) (hSn : S a n = 0) (hTn : T a b n ≠ 0) : False := by
  classical
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h3ne : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp5
  let im := Finset.univ.image a
  have hM4 : 4 ≤ im.card := dense
  let fib (j : ZMod p) := Finset.univ.filter (fun y : ZMod p => a y = j)
  have htot : p = ∑ j ∈ im, (fib j).card := by
    have h := Finset.card_eq_sum_card_image a (Finset.univ : Finset (ZMod p))
    simpa only [Finset.card_univ, ZMod.card, im, fib] using h
  have hrec := translation_rec one unit law
  -- Moment n: U n * y + V n = a y ^ (n - 1) * S (n + 1) - a y ^ n * T n
  have hmn : ∀ y, U a n * y + V b n = a y ^ (n - 1) * S a (n + 1) - a y ^ n * T a b n := by
    intro y
    have h := moment_id nz law n y
    have hsum :
        ∑ j ∈ Finset.range (n + 1),
          (n.choose j : ZMod p) * a y ^ j * b y ^ (n - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        a y ^ n * (S a (n + 1) - a y * T a b n) := by
      rw [Finset.sum_range_succ, Finset.sum_eq_zero]
      · rw [Nat.choose_self, Nat.sub_self, pow_zero, hSn]; simp
      · intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        have hSj1 : S a (j + 1) = 0 := by
          by_cases heq : j + 1 = n
          · rw [heq]; exact hSn
          · exact (hmin (j + 1) (by omega)).1
        rw [hSj1, (hmin j hjlt).1, (hmin j hjlt).2]
        simp
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have hexp : a y * a y ^ (n - 1) = a y ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have hexp2 : a y * a y ^ n = a y ^ n * a y := mul_comm _ _
    linear_combination S a (n + 1) * (-hexp)
  -- U n = 0 (otherwise a is injective, hitting 0)
  have hUn : U a n = 0 := by
    by_contra hne
    have hinj : Function.Injective a := by
      intro x y hxy
      have hx := hmn x; have hy := hmn y
      rw [hxy] at hx
      have hdiff : U a n * (x - y) = 0 := by linear_combination hx - hy
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hne)
    obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 0
    exact nz y hy
  have htrinom : ∀ y, T a b n * a y ^ n - S a (n + 1) * a y ^ (n - 1) + V b n = 0 := by
    intro y
    have h := hmn y; rw [hUn, zero_mul, zero_add] at h
    linear_combination h
  have hVn_eq : V b n = S a (n + 1) - T a b n := by
    have h := htrinom 0; rw [one, one_pow, one_pow] at h
    linear_combination h
  have hVn : V b n ≠ 0 := by
    intro hv0
    have hconst : ∀ y, T a b n * a y = S a (n + 1) := by
      intro y
      have h := htrinom y; rw [hv0, add_zero] at h
      have hfac : a y ^ (n - 1) * (T a b n * a y - S a (n + 1)) = 0 := by
        have hexp : a y ^ (n - 1) * a y = a y ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
        linear_combination h + T a b n * hexp
      have hlin := (mul_eq_zero.mp hfac).resolve_left (pow_ne_zero _ (nz y))
      linear_combination hlin
    have hcard1 : im.card ≤ 1 := by
      have hsub : im ⊆ {S a (n + 1) / T a b n} := by
        intro j hj
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
        rw [Finset.mem_singleton]
        field_simp [hTn]
        linear_combination hconst y
      exact (Finset.card_le_card hsub).trans (by simp)
    omega
  -- Moment n + 1
  have hmn1 : ∀ y, U a (n + 1) * y + V b (n + 1) =
      a y ^ (n - 1) * (((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
        (S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * a y) * b y +
      a y ^ n * S a (n + 2) - a y ^ (n + 1) * T a b (n + 1) := by
    intro y
    have h := moment_id nz law (n + 1) y
    have hsum :
        ∑ j ∈ Finset.range (n + 1 + 1),
          ((n + 1).choose j : ZMod p) * a y ^ j * b y ^ (n + 1 - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        ((n + 1 : ℕ) : ZMod p) * a y ^ n * b y * (S a (n + 1) - a y * T a b n) +
        a y ^ (n + 1) * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
      · have hch1 : (n + 1).choose n = n + 1 := by
          rw [← Nat.choose_symm (by omega : n ≤ n + 1), show n + 1 - n = 1 by omega,
            Nat.choose_one_right]
        rw [hch1, show n + 1 - n = 1 by omega, Nat.choose_self, Nat.sub_self, pow_zero, pow_one,
          hSn]
        simp
      · intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        have hSj1 : S a (j + 1) = 0 := by
          by_cases heq : j + 1 = n
          · rw [heq]; exact hSn
          · exact (hmin (j + 1) (by omega)).1
        rw [hSj1, (hmin j hjlt).1, (hmin j hjlt).2]
        simp
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have h1 : a y * a y ^ (n - 1) = a y ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h2 : a y ^ (n + 1) = a y ^ n * a y := pow_succ (a y) n
    have h3 : a y ^ (n + 2) = a y ^ (n + 1) * a y := pow_succ (a y) (n + 1)
    linear_combination
      -(((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
        (S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * a y) * b y * h1 +
      (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) * h2 -
      T a b (n + 1) * (-a y * h2)
  -- Moment n + 2
  have hmn2 : ∀ y, U a (n + 2) * y + V b (n + 2) =
      a y ^ (n - 1) * (((n + 2).choose n : ZMod p) * S a (n + 1) -
        (((n + 2 : ℕ) : ZMod p) * S a (n + 1) + ((n + 2).choose n : ZMod p) * T a b n) * a y) * b y ^ 2 +
      a y ^ n * (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) - a y * S a (n + 2)) * b y +
      a y ^ (n + 1) * (S a (n + 3) - a y * T a b (n + 2)) := by
    intro y
    have h := moment_id nz law (n + 2) y
    have hsum :
        ∑ j ∈ Finset.range (n + 2 + 1),
          ((n + 2).choose j : ZMod p) * a y ^ j * b y ^ (n + 2 - j) *
            (S a (j + 1) - b y * S a j - a y * T a b j) =
        ((n + 2).choose n : ZMod p) * a y ^ n * b y ^ 2 * (S a (n + 1) - a y * T a b n) +
        ((n + 2 : ℕ) : ZMod p) * a y ^ (n + 1) * b y * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) +
        a y ^ (n + 2) * (S a (n + 3) - b y * S a (n + 2) - a y * T a b (n + 2)) := by
      rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_eq_zero]
      · have hch1 : (n + 2).choose (n + 1) = n + 2 := by
          rw [← Nat.choose_symm (by omega : n + 1 ≤ n + 2), show n + 2 - (n + 1) = 1 by omega,
            Nat.choose_one_right]
        rw [show n + 2 - n = 2 by omega, hch1, show n + 2 - (n + 1) = 1 by omega,
          Nat.choose_self, Nat.sub_self, pow_zero, pow_one, hSn]
        simp
      · intro j hj
        have hjlt : j < n := Finset.mem_range.mp hj
        have hSj1 : S a (j + 1) = 0 := by
          by_cases heq : j + 1 = n
          · rw [heq]; exact hSn
          · exact (hmin (j + 1) (by omega)).1
        rw [hSj1, (hmin j hjlt).1, (hmin j hjlt).2]
        simp
    rw [hsum] at h
    apply mul_left_cancel₀ (nz y)
    rw [h]
    have h1 : a y * a y ^ (n - 1) = a y ^ n := by
      rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
    have h2 : a y ^ (n + 1) = a y ^ n * a y := pow_succ (a y) n
    have h3 : a y ^ (n + 2) = a y ^ (n + 1) * a y := pow_succ (a y) (n + 1)
    linear_combination
      -(((n + 2).choose n : ZMod p) * S a (n + 1) -
        (((n + 2 : ℕ) : ZMod p) * S a (n + 1) + ((n + 2).choose n : ZMod p) * T a b n) * a y) * b y ^ 2 * h1 +
      (((n + 2 : ℕ) : ZMod p) * b y * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) -
        a y * b y * S a (n + 2) + a y * (S a (n + 3) - a y * T a b (n + 2))) * h2 +
      (S a (n + 3) - b y * S a (n + 2) - a y * T a b (n + 2)) * (h3 - a y * h2)
  -- Split on S (n + 1) = 0 vs S (n + 1) ≠ 0
  by_cases hSn1 : S a (n + 1) = 0
  · -- Subcase C1: (a y)^n = 1
    have hapow : ∀ y, a y ^ n = 1 := by
      intro y
      have h := htrinom y
      rw [hSn1, hVn_eq, hSn1, zero_mul, sub_zero, zero_sub] at h
      have hfac : T a b n * (a y ^ n - 1) = 0 := by linear_combination h
      exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_left hTn)
    let d := Nat.gcd n (p - 1)
    have hd_dvd1 : d ∣ n := Nat.gcd_dvd_left _ _
    have hd_dvd2 : d ∣ p - 1 := Nat.gcd_dvd_right _ _
    have hapow_d : ∀ y, a y ^ d = 1 := by
      intro y
      have hord : orderOf (a y) ∣ d :=
        Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one (hapow y))
          (orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one (nz y)))
      obtain ⟨k, hk⟩ := hord
      rw [hk, pow_mul, pow_orderOf_eq_one, one_pow]
    have hMd : im.card ≤ d := by
      let P : (ZMod p)[X] := X ^ d - 1
      have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hd_dvd2 (by omega)
      have hP : P ≠ 0 := by
        intro h0
        have hc := congrArg (fun Q : (ZMod p)[X] => Q.coeff d) h0
        dsimp only [P] at hc
        rw [coeff_sub, coeff_X_pow_self, coeff_one, if_neg (by omega : d ≠ 0), sub_zero, coeff_zero] at hc
        exact one_ne_zero hc
      have hdeg : P.natDegree ≤ d :=
        (natDegree_sub_le _ _).trans (max_le (natDegree_X_pow_le d) (by simp))
      exact card_le_of_poly_eval hP hdeg (fun t ht => by
        obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp ht
        simp [P, hapow_d y])
    have hd_lt : d < p - 1 := lt_of_le_of_lt (Nat.le_of_dvd (by omega) hd_dvd1) (by omega)
    have hd_half : 2 * d ≤ p - 1 := by
      obtain ⟨k, hk⟩ := hd_dvd2
      have hk2 : 2 ≤ k := by rcases k with _ | _ | k' <;> omega
      nlinarith
    have hn_le : n ≤ p - 3 := by
      by_contra hgt
      have hneq : n = p - 2 := by omega
      subst hneq
      have hgd : d ∣ 1 := by
        have hsum : d ∣ (p - 2) + 1 := by
          rw [show p - 2 + 1 = p - 1 by omega]; exact hd_dvd2
        exact (Nat.dvd_add_right hd_dvd1).mp hsum
      have := Nat.le_of_dvd (by decide : 0 < 1) hgd
      omega
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hn2_ne : ((n + 2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hlin_b : ∀ y, U a (n + 1) * y + V b (n + 1) =
        -((n + 1 : ℕ) : ZMod p) * T a b n * b y + S a (n + 2) - a y * T a b (n + 1) := by
      intro y
      have h := hmn1 y
      rw [hSn1, mul_zero, zero_add, zero_sub] at h
      have h1 : a y ^ (n - 1) * a y = 1 := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hapow y]
      have h2 : a y ^ (n + 1) = a y := by rw [pow_succ, hapow y, one_mul]
      rw [hapow y, h2] at h
      linear_combination h - ((n + 1 : ℕ) : ZMod p) * T a b n * b y * h1
    by_cases hUn1 : U a (n + 1) = 0
    · -- b y determined by a y => a is injective => hits 0
      have hinj : Function.Injective a := by
        intro x y hxy
        have hx := hlin_b x; have hy := hlin_b y
        rw [hUn1, zero_mul, zero_add, hxy] at hx
        rw [hUn1, zero_mul, zero_add] at hy
        have hdiff : ((n + 1 : ℕ) : ZMod p) * T a b n * (b x - b y) = 0 := by
          linear_combination hx - hy
        have hbe := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hn1_ne hTn))
        exact row_uniq nz law hxy hbe
      obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.mp hinj 0
      exact nz y hy
    · -- Every fiber has size <= 2 via moment n + 2
      have hch_n2_2 : 2 * ((n + 2).choose n : ZMod p) =
          ((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) := by
        have hnat : 2 * (n + 2).choose n = (n + 2) * (n + 1) := by
          rw [← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega,
            Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd
        simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
      have hch_ne : ((n + 2).choose n : ZMod p) ≠ 0 := by
        intro hz
        rw [hz, mul_zero] at hch_n2_2
        exact mul_ne_zero hn2_ne hn1_ne hch_n2_2.symm
      have hfib2 : ∀ j ∈ im, (fib j).card ≤ 2 := by
        intro j _
        let den : ZMod p := ((n + 1 : ℕ) : ZMod p) * T a b n
        have hden : den ≠ 0 := mul_ne_zero hn1_ne hTn
        let lam : ZMod p := -U a (n + 1) / den
        let mu : ZMod p := (S a (n + 2) - j * T a b (n + 1) - V b (n + 1)) / den
        have hlam : lam ≠ 0 := div_ne_zero (neg_ne_zero.mpr hUn1) hden
        have hby : ∀ y ∈ fib j, b y = lam * y + mu := by
          intro y hy
          have hay : a y = j := (Finset.mem_filter.mp hy).2
          have h := hlin_b y; rw [hay] at h
          dsimp only [lam, mu, den]
          field_simp [hden]
          linear_combination h
        have hlead : -(((n + 2).choose n : ZMod p) * T a b n) * lam ^ 2 ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr (mul_ne_zero hch_ne hTn)) (pow_ne_zero 2 hlam)
        let A := -(((n + 2).choose n : ZMod p) * T a b n)
        let B := ((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - j * T a b (n + 1)) - j * S a (n + 2)
        let C0 := j * (S a (n + 3) - j * T a b (n + 2))
        apply card_le_two_of_quad hlead
          (c1 := 2 * A * lam * mu + B * lam - U a (n + 2))
          (c0 := A * mu ^ 2 + B * mu + C0 - V b (n + 2))
        intro y hy
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have h := hmn2 y
        have h1 : a y ^ (n - 1) * a y = 1 := by
          rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n), hapow y]
        have h2 : a y ^ (n + 1) = a y := by rw [pow_succ, hapow y, one_mul]
        rw [hapow y, h2] at h
        rw [hay, hby y hy, hSn1] at h
        have h1j : j ^ (n - 1) * j = 1 := hay ▸ h1
        dsimp only [A, B, C0]
        linear_combination -h + ((n + 2).choose n : ZMod p) * T a b n * (lam * y + mu) ^ 2 * h1j
      have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
        calc ∑ j ∈ im, (fib j).card ≤ ∑ _j ∈ im, 2 := Finset.sum_le_sum hfib2
          _ = 2 * im.card := by simp [mul_comm]
      omega
  · -- Subcase C2: S (n + 1) ≠ 0
    -- Dual trinomial: V n * j^(p - n) + T n * j - S (n + 1) = 0
    have htrinom_j : ∀ j ∈ im, T a b n * j ^ n - S a (n + 1) * j ^ (n - 1) + V b n = 0 := by
      intro j hj
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      exact htrinom y
    have hdual_j : ∀ j ∈ im, V b n * j ^ (p - n) + T a b n * j - S a (n + 1) = 0 := by
      intro j hj
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      have h := htrinom y
      have hmul := congrArg (fun z => a y ^ (p - n) * z) h
      simp only [mul_zero] at hmul
      have h1 : a y ^ (p - n) * a y ^ n = a y := by
        rw [← pow_add, show p - n + n = (p - 1) + 1 by omega, pow_succ,
          ZMod.pow_card_sub_one_eq_one (nz y), one_mul]
      have h2 : a y ^ (p - n) * a y ^ (n - 1) = 1 := by
        rw [← pow_add, show p - n + (n - 1) = p - 1 by omega,
          ZMod.pow_card_sub_one_eq_one (nz y)]
      linear_combination hmul - T a b n * h1 + S a (n + 1) * h2
    -- Polynomial bounds on im.card: 4 <= im.card <= n and im.card <= p - n
    let P1 : (ZMod p)[X] := C (T a b n) * X ^ n - C (S a (n + 1)) * X ^ (n - 1) + C (V b n)
    have hP1_deg : P1.natDegree ≤ n := by
      dsimp only [P1]
      refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact natDegree_mul_le.trans (by simp)
      · exact natDegree_mul_le.trans (by simp)
      · simp
    have hP1_coeff : P1.coeff n = T a b n := by
      dsimp only [P1]
      rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one,
        coeff_X_pow, if_neg (by omega : n ≠ n - 1), mul_zero, sub_zero,
        coeff_C, if_neg (by omega : n ≠ 0), add_zero]
    have hP1_ne : P1 ≠ 0 := fun h0 => hTn (hP1_coeff.symm.trans (by rw [h0, coeff_zero]))
    have hM_le_n : im.card ≤ n :=
      card_le_of_poly_eval hP1_ne hP1_deg (fun j hj => by simpa [P1] using htrinom_j j hj)
    let P2 : (ZMod p)[X] := C (V b n) * X ^ (p - n) + C (T a b n) * X - C (S a (n + 1))
    have hP2_deg : P2.natDegree ≤ p - n := by
      dsimp only [P2]
      refine (natDegree_sub_le _ _).trans (max_le ((natDegree_add_le _ _).trans (max_le ?_ ?_)) ?_)
      · exact natDegree_mul_le.trans (by simp)
      · exact natDegree_mul_le.trans (by simp; omega)
      · simp
    have hP2_coeff : P2.coeff (p - n) = V b n := by
      dsimp only [P2]
      rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow_self, mul_one,
        coeff_X, if_neg (by omega : 1 ≠ p - n), mul_zero, add_zero,
        coeff_C, if_neg (by omega : p - n ≠ 0), sub_zero]
    have hP2_ne : P2 ≠ 0 := fun h0 => hVn (hP2_coeff.symm.trans (by rw [h0, coeff_zero]))
    have hM_le_pn : im.card ≤ p - n :=
      card_le_of_poly_eval hP2_ne hP2_deg (fun j hj => by simpa [P2] using hdual_j j hj)
    have hn4 : 4 ≤ n := by omega
    have hpn4 : 4 ≤ p - n := by omega
    have hodd : p % 2 = 1 := by
      have hpr : p.Prime := Fact.out
      rcases hpr.eq_two_or_odd with rfl | ho
      · omega
      · exact ho
    have hM_half : 2 * im.card ≤ p - 1 := by omega
    have hn1_ne : ((n + 1 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hn2_ne : ((n + 2 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    have hn3_ne : ((n + 3 : ℕ) : ZMod p) ≠ 0 := natCast_ne_zero_of_pos_lt (by omega) (by omega)
    -- Vieta vanishing when 2 * im.card = p - 1
    have hvieta : 2 * im.card = p - 1 → (∑ j ∈ im, j) = 0 ∨ (∑ j ∈ im, j⁻¹) = 0 := by
      intro hhalf
      have hn_cases : n = im.card ∨ p - n = im.card := by omega
      rcases hn_cases with hneq | hpneq
      · right
        have hP1eq := poly_eq_C_mul_prod_of_roots (s := im) (P := P1) (by omega)
          (fun j hj => by simpa [P1] using htrinom_j j hj)
        rw [← hneq, hP1_coeff] at hP1eq
        have hc1 : P1.coeff 1 = 0 := by
          dsimp only [P1]
          rw [coeff_add, coeff_sub, coeff_C_mul, coeff_C_mul, coeff_X_pow, if_neg (by omega : 1 ≠ n),
            coeff_X_pow, if_neg (by omega : 1 ≠ n - 1), coeff_C, if_neg (by omega : (1 : ℕ) ≠ 0)]
          simp
        rw [hP1eq, coeff_C_mul] at hc1
        have hnz_im : ∀ j ∈ im, j ≠ 0 := fun j hj => by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj; exact nz y
        have hprod1 := (prod_X_sub_C_coeff_zero_and_one im hnz_im).2
          (Finset.card_pos.mp (by omega))
        rw [hprod1] at hc1
        have hprod_ne : (∏ j ∈ im, j) ≠ 0 := Finset.prod_ne_zero_iff.mpr hnz_im
        have hsign : (-1 : ZMod p) ^ (im.card - 1) ≠ 0 := pow_ne_zero _ (by simp)
        exact (mul_eq_zero.mp ((mul_eq_zero.mp hc1).resolve_left hTn)).resolve_left
          (mul_ne_zero hsign hprod_ne)
      · left
        have hP2eq := poly_eq_C_mul_prod_of_roots (s := im) (P := P2) (by omega)
          (fun j hj => by simpa [P2] using hdual_j j hj)
        rw [← hpneq, hP2_coeff] at hP2eq
        have hcm1 : P2.coeff (im.card - 1) = 0 := by
          dsimp only [P2]
          rw [coeff_sub, coeff_add, coeff_C_mul, coeff_C_mul, coeff_X_pow,
            if_neg (by omega : im.card - 1 ≠ p - n), coeff_X,
            if_neg (by omega : 1 ≠ im.card - 1), coeff_C,
            if_neg (by omega : im.card - 1 ≠ 0)]
          simp
        rw [hP2eq, coeff_C_mul, prod_X_sub_C_coeff_sub_one im (Finset.card_pos.mp (by omega))] at hcm1
        exact neg_eq_zero.mp ((mul_eq_zero.mp hcm1).resolve_left hVn)
    -- Eliminate high powers by multiplying by (T n * a y - S (n + 1))
    have hkill : ∀ y, (T a b n * a y - S a (n + 1)) * a y ^ (n - 1) = -V b n := by
      intro y
      have h := htrinom y
      have hexp : a y * a y ^ (n - 1) = a y ^ n := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      linear_combination h + T a b n * hexp
    have hkill_ne : ∀ j ∈ im, T a b n * j - S a (n + 1) ≠ 0 := by
      intro j hj hz
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      have h := hkill y; rw [hz, zero_mul] at h
      exact hVn (neg_eq_zero.mp h.symm)
    let β (j : ZMod p) : ZMod p :=
      ((n + 1 : ℕ) : ZMod p) * S a (n + 1) - (S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * j
    let γ (j : ZMod p) : ZMod p :=
      ((n + 1 : ℕ) : ZMod p) * S a (n + 1) - (2 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * j
    have hmn1_k : ∀ y, (T a b n * a y - S a (n + 1)) * (U a (n + 1) * y + V b (n + 1)) =
        -V b n * β (a y) * b y - V b n * a y * S a (n + 2) + V b n * a y ^ 2 * T a b (n + 1) := by
      intro y
      have h := congrArg (fun z => (T a b n * a y - S a (n + 1)) * z) (hmn1 y)
      have hk := hkill y
      have h1 : a y ^ n = a y ^ (n - 1) * a y := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h2 : a y ^ (n + 1) = a y ^ (n - 1) * a y ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      rw [h1, h2] at h
      dsimp only [β]
      linear_combination h +
        ((((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
          (S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * a y) * b y +
          a y * S a (n + 2) - a y ^ 2 * T a b (n + 1)) * hk
    have hch_n2_2 : 2 * ((n + 2).choose n : ZMod p) =
        ((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) := by
      have hnat : 2 * (n + 2).choose n = (n + 2) * (n + 1) := by
        rw [← Nat.choose_symm (by omega : n ≤ n + 2), show n + 2 - n = 2 by omega,
          Nat.choose_two_right, show n + 2 - 1 = n + 1 by omega]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 2)).two_dvd
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
    have hmn2_k : ∀ y, 2 * (T a b n * a y - S a (n + 1)) * (U a (n + 2) * y + V b (n + 2)) =
        -((n + 2 : ℕ) : ZMod p) * V b n * γ (a y) * b y ^ 2 -
        2 * V b n * a y * (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) - a y * S a (n + 2)) * b y -
        2 * V b n * a y ^ 2 * (S a (n + 3) - a y * T a b (n + 2)) := by
      intro y
      have h := congrArg (fun z => 2 * (T a b n * a y - S a (n + 1)) * z) (hmn2 y)
      have hk := hkill y
      have h1 : a y ^ n = a y ^ (n - 1) * a y := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h2 : a y ^ (n + 1) = a y ^ (n - 1) * a y ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      rw [h1, h2] at h
      dsimp only [γ]
      linear_combination h +
        2 * ((((n + 2).choose n : ZMod p) * S a (n + 1) -
          (((n + 2 : ℕ) : ZMod p) * S a (n + 1) + ((n + 2).choose n : ZMod p) * T a b n) * a y) * b y ^ 2 +
          a y * (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) - a y * S a (n + 2)) * b y +
          a y ^ 2 * (S a (n + 3) - a y * T a b (n + 2))) * hk -
        V b n * (S a (n + 1) - T a b n * a y) * b y ^ 2 * hch_n2_2
    -- Moment n + 3
    have hmn3 : ∀ y, U a (n + 3) * y + V b (n + 3) =
        a y ^ (n - 1) * (((n + 3).choose n : ZMod p) * S a (n + 1) -
          (((n + 3).choose (n + 1) : ZMod p) * S a (n + 1) + ((n + 3).choose n : ZMod p) * T a b n) * a y) * b y ^ 3 +
        a y ^ n * (((n + 3).choose (n + 1) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) -
          ((n + 3 : ℕ) : ZMod p) * a y * S a (n + 2)) * b y ^ 2 +
        a y ^ (n + 1) * (((n + 3 : ℕ) : ZMod p) * (S a (n + 3) - a y * T a b (n + 2)) - a y * S a (n + 3)) * b y +
        a y ^ (n + 2) * (S a (n + 4) - a y * T a b (n + 3)) := by
      intro y
      have h := moment_id nz law (n + 3) y
      have hsum :
          ∑ j ∈ Finset.range (n + 3 + 1),
            ((n + 3).choose j : ZMod p) * a y ^ j * b y ^ (n + 3 - j) *
              (S a (j + 1) - b y * S a j - a y * T a b j) =
          ((n + 3).choose n : ZMod p) * a y ^ n * b y ^ 3 * (S a (n + 1) - a y * T a b n) +
          ((n + 3).choose (n + 1) : ZMod p) * a y ^ (n + 1) * b y ^ 2 * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) +
          ((n + 3 : ℕ) : ZMod p) * a y ^ (n + 2) * b y * (S a (n + 3) - b y * S a (n + 2) - a y * T a b (n + 2)) +
          a y ^ (n + 3) * (S a (n + 4) - b y * S a (n + 3) - a y * T a b (n + 3)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
          Finset.sum_range_succ, Finset.sum_eq_zero]
        · have hch1 : (n + 3).choose (n + 2) = n + 3 := by
            rw [← Nat.choose_symm (by omega : n + 2 ≤ n + 3), show n + 3 - (n + 2) = 1 by omega,
              Nat.choose_one_right]
          rw [show n + 3 - n = 3 by omega, show n + 3 - (n + 1) = 2 by omega, hch1,
            show n + 3 - (n + 2) = 1 by omega, Nat.choose_self, Nat.sub_self, pow_zero, pow_one, hSn]
          simp
        · intro j hj
          have hjlt : j < n := Finset.mem_range.mp hj
          have hSj1 : S a (j + 1) = 0 := by
            by_cases heq : j + 1 = n
            · rw [heq]; exact hSn
            · exact (hmin (j + 1) (by omega)).1
          rw [hSj1, (hmin j hjlt).1, (hmin j hjlt).2]
          simp
      rw [hsum] at h
      apply mul_left_cancel₀ (nz y)
      rw [h]
      have h1 : a y * a y ^ (n - 1) = a y ^ n := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h2 : a y ^ (n + 1) = a y ^ n * a y := pow_succ (a y) n
      have h3 : a y ^ (n + 2) = a y ^ (n + 1) * a y := pow_succ (a y) (n + 1)
      have h4 : a y ^ (n + 3) = a y ^ (n + 2) * a y := pow_succ (a y) (n + 2)
      linear_combination
        -(((n + 3).choose n : ZMod p) * S a (n + 1) -
          (((n + 3).choose (n + 1) : ZMod p) * S a (n + 1) + ((n + 3).choose n : ZMod p) * T a b n) * a y) * b y ^ 3 * h1 +
        (((n + 3).choose (n + 1) : ZMod p) * b y ^ 2 * (S a (n + 2) - b y * S a (n + 1) - a y * T a b (n + 1)) -
          ((n + 3 : ℕ) : ZMod p) * a y * b y ^ 2 * S a (n + 2) +
          ((n + 3 : ℕ) : ZMod p) * a y * b y * (S a (n + 3) - a y * T a b (n + 2)) -
          a y ^ 2 * b y * S a (n + 3) + a y ^ 2 * (S a (n + 4) - a y * T a b (n + 3))) * h2 +
        (((n + 3 : ℕ) : ZMod p) * b y * (S a (n + 3) - b y * S a (n + 2) - a y * T a b (n + 2)) -
          a y * b y * S a (n + 3) + a y * (S a (n + 4) - a y * T a b (n + 3))) * (h3 - a y * h2) +
        (S a (n + 4) - b y * S a (n + 3) - a y * T a b (n + 3)) * (h4 - a y * h3)
    have hch_n3_2 : 2 * ((n + 3).choose (n + 1) : ZMod p) =
        ((n + 3 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) := by
      have hnat : 2 * (n + 3).choose (n + 1) = (n + 3) * (n + 2) := by
        rw [← Nat.choose_symm (by omega : n + 1 ≤ n + 3), show n + 3 - (n + 1) = 2 by omega,
          Nat.choose_two_right, show n + 3 - 1 = n + 2 by omega]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self (n + 3)).two_dvd
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
    have hch_n3_3 : 6 * ((n + 3).choose n : ZMod p) =
        ((n + 3 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) * ((n + 1 : ℕ) : ZMod p) := by
      have hnat : 6 * (n + 3).choose n = (n + 3) * (n + 2) * (n + 1) := by
        rw [← Nat.choose_symm (by omega : n ≤ n + 3), show n + 3 - n = 3 by omega]
        have h1 : (n + 3).descFactorial 3 = (n + 3) * (n + 2) * (n + 1) := by
          simp [Nat.descFactorial_succ, Nat.mul_comm]
        have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
        rw [h1] at h2
        simpa [Nat.factorial] using h2.symm
      simpa only [Nat.cast_mul, Nat.cast_ofNat] using congrArg (Nat.cast (R := ZMod p)) hnat
    have hmn3_k : ∀ y, 6 * (T a b n * a y - S a (n + 1)) * (U a (n + 3) * y + V b (n + 3)) =
        -((n + 3 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) * V b n *
          (((n + 1 : ℕ) : ZMod p) * S a (n + 1) - (3 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * a y) * b y ^ 3 -
        6 * V b n * a y * (((n + 3).choose (n + 1) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) -
          ((n + 3 : ℕ) : ZMod p) * a y * S a (n + 2)) * b y ^ 2 -
        6 * V b n * a y ^ 2 * (((n + 3 : ℕ) : ZMod p) * (S a (n + 3) - a y * T a b (n + 2)) - a y * S a (n + 3)) * b y -
        6 * V b n * a y ^ 3 * (S a (n + 4) - a y * T a b (n + 3)) := by
      intro y
      have h := congrArg (fun z => 6 * (T a b n * a y - S a (n + 1)) * z) (hmn3 y)
      have hk := hkill y
      have h1 : a y ^ n = a y ^ (n - 1) * a y := by
        rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
      have h2 : a y ^ (n + 1) = a y ^ (n - 1) * a y ^ 2 := by
        rw [← pow_add, show n - 1 + 2 = n + 1 by omega]
      have h3 : a y ^ (n + 2) = a y ^ (n - 1) * a y ^ 3 := by
        rw [← pow_add, show n - 1 + 3 = n + 2 by omega]
      rw [h1, h2, h3] at h
      linear_combination h +
        6 * ((((n + 3).choose n : ZMod p) * S a (n + 1) -
          (((n + 3).choose (n + 1) : ZMod p) * S a (n + 1) + ((n + 3).choose n : ZMod p) * T a b n) * a y) * b y ^ 3 +
          a y * (((n + 3).choose (n + 1) : ZMod p) * (S a (n + 2) - a y * T a b (n + 1)) -
            ((n + 3 : ℕ) : ZMod p) * a y * S a (n + 2)) * b y ^ 2 +
          a y ^ 2 * (((n + 3 : ℕ) : ZMod p) * (S a (n + 3) - a y * T a b (n + 2)) - a y * S a (n + 3)) * b y +
          a y ^ 3 * (S a (n + 4) - a y * T a b (n + 3))) * hk -
        V b n * (S a (n + 1) - T a b n * a y) * b y ^ 3 * hch_n3_3 +
        3 * V b n * S a (n + 1) * a y * b y ^ 3 * hch_n3_2
    -- Uniqueness of roots of β and γ
    have hβ_uniq : ∀ {j1 j2 : ZMod p}, β j1 = 0 → β j2 = 0 → j1 = j2 := by
      intro j1 j2 h1 h2
      have hc : S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n ≠ 0 := by
        intro hz
        dsimp only [β] at h1
        rw [hz, zero_mul, sub_zero] at h1
        exact mul_ne_zero hn1_ne hSn1 h1
      have hdiff : (S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * (j1 - j2) = 0 := by
        dsimp only [β] at h1 h2; linear_combination h2 - h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc)
    have hγ_uniq : ∀ {j1 j2 : ZMod p}, γ j1 = 0 → γ j2 = 0 → j1 = j2 := by
      intro j1 j2 h1 h2
      have hc : 2 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n ≠ 0 := by
        intro hz
        dsimp only [γ] at h1
        rw [hz, zero_mul, sub_zero] at h1
        exact mul_ne_zero hn1_ne hSn1 h1
      have hdiff : (2 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * (j1 - j2) = 0 := by
        dsimp only [γ] at h1 h2; linear_combination h2 - h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left hc)
    have hγ_of_β : ∀ j ∈ im, β j = 0 → γ j ≠ 0 := by
      intro j hj hβ0
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj
      have hrel : γ (a y) = -S a (n + 1) * a y := by
        dsimp only [β, γ] at hβ0 ⊢; linear_combination hβ0
      rw [hrel]
      exact mul_ne_zero (neg_ne_zero.mpr hSn1) (nz y)
    -- Split on U (n + 1) = 0 vs U (n + 1) ≠ 0
    by_cases hUn1 : U a (n + 1) = 0
    · -- Every fiber with β j ≠ 0 has size 1
      have hfib1 : ∀ j ∈ im, β j ≠ 0 → (fib j).card ≤ 1 := by
        intro j _ hβne
        apply Finset.card_le_one.mpr
        intro x hx y hy
        have hax : a x = j := (Finset.mem_filter.mp hx).2
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have hmx := hmn1_k x; have hmy := hmn1_k y
        rw [hax, hUn1, zero_mul, zero_add] at hmx
        rw [hay, hUn1, zero_mul, zero_add] at hmy
        have hdiff : V b n * β j * (b x - b y) = 0 := by linear_combination hmx - hmy
        have hbe := sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left (mul_ne_zero hVn hβne))
        exact row_uniq nz law (hax.trans hay.symm) hbe
      by_cases hexβ : ∃ j0 ∈ im, β j0 = 0
      · obtain ⟨j0, hj0, hβ0⟩ := hexβ
        have hj0_nz : j0 ≠ 0 := by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj0; exact nz y
        have hγ0 : γ j0 ≠ 0 := hγ_of_β j0 hj0 hβ0
        have hother1 : ∀ j ∈ im.erase j0, (fib j).card = 1 := by
          intro j hj
          have hjne : j ≠ j0 := (Finset.mem_erase.mp hj).1
          have hjim : j ∈ im := (Finset.mem_erase.mp hj).2
          have hβne : β j ≠ 0 := fun h0 => hjne (hβ_uniq h0 hβ0)
          have hle1 := hfib1 j hjim hβne
          have hpos1 : 1 ≤ (fib j).card := by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hjim
            exact Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
          omega
        have hrm : (fib j0).card + (im.card - 1) = p := by
          have hsum1 : ∑ j ∈ im.erase j0, (fib j).card = (im.erase j0).card := by
            rw [Finset.sum_congr rfl hother1]; simp
          have h1 : (fib j0).card + ∑ j ∈ im.erase j0, (fib j).card = p :=
            (Finset.add_sum_erase im (fun j => (fib j).card) hj0).trans htot.symm
          rw [hsum1, Finset.card_erase_of_mem hj0] at h1
          exact h1
        -- Bound (fib j0).card using moment n + 2
        have hlead2 : -((n + 2 : ℕ) : ZMod p) * V b n * γ j0 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn2_ne) hVn) hγ0
        by_cases hUn2 : U a (n + 2) = 0
        · -- b y takes <= 2 values on fib j0 => (fib j0).card <= 2
          have hfib_j0 : (fib j0).card ≤ 2 := by
            let B0 := -2 * V b n * j0 *
              (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - j0 * T a b (n + 1)) - j0 * S a (n + 2))
            let C0 := -2 * V b n * j0 ^ 2 * (S a (n + 3) - j0 * T a b (n + 2)) -
              2 * (T a b n * j0 - S a (n + 1)) * V b (n + 2)
            have him_b : ((fib j0).image b).card ≤ 2 := by
              apply card_le_two_of_quad hlead2 (c1 := B0) (c0 := C0)
              intro u hu
              obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hu
              have hay : a y = j0 := (Finset.mem_filter.mp hy).2
              have h := hmn2_k y
              rw [hay, hUn2, zero_mul, zero_add] at h
              dsimp only [B0, C0]
              linear_combination -h
            have hinj_b : Set.InjOn b (fib j0 : Set (ZMod p)) := by
              intro x hx y hy hbe
              exact row_uniq nz law
                ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hbe
            rw [← Finset.card_image_of_injOn hinj_b]
            exact him_b
          omega
        · -- U (n + 2) ≠ 0: on fib j0, y = Q(b y) is quadratic, so <= 4 consecutive pairs in fib j0
          let den : ZMod p := 2 * (T a b n * j0 - S a (n + 1)) * U a (n + 2)
          have hden : den ≠ 0 := mul_ne_zero (mul_ne_zero h2ne (hkill_ne j0 hj0)) hUn2
          let qa : ZMod p := (-((n + 2 : ℕ) : ZMod p) * V b n * γ j0) / den
          let qb : ZMod p := (-2 * V b n * j0 *
            (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - j0 * T a b (n + 1)) - j0 * S a (n + 2))) / den
          let qc : ZMod p := (-2 * V b n * j0 ^ 2 * (S a (n + 3) - j0 * T a b (n + 2)) -
            2 * (T a b n * j0 - S a (n + 1)) * V b (n + 2)) / den
          have hqa : qa ≠ 0 := div_ne_zero hlead2 hden
          have hQeq : ∀ y ∈ fib j0, y = qa * b y ^ 2 + qb * b y + qc := by
            intro y hy
            have hay : a y = j0 := (Finset.mem_filter.mp hy).2
            have h := hmn2_k y; rw [hay] at h
            apply mul_left_cancel₀ hden
            dsimp only [qa, qb, qc]
            rw [mul_add, mul_add, ← mul_assoc, ← mul_assoc,
              mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
            dsimp only [den]
            linear_combination h
          let stay := (fib j0).filter (fun x => x + 1 ∈ fib j0)
          have hstay_le : stay.card ≤ 4 := by
            apply card_stay_le_four hqa hQeq
            · intro x hx
              have hax : a x = j0 := (Finset.mem_filter.mp hx).2
              have h := hrec x; rw [hax] at h; exact h
            · intro x hx y hy hbe
              exact row_uniq nz law
                ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm) hbe
          let leave := (fib j0).filter (fun x => x + 1 ∉ fib j0)
          have hleave_le : leave.card ≤ im.card - 1 := by
            have hmaps : leave.image (fun x => x + 1) ⊆ Finset.univ \ fib j0 := by
              intro z hz
              obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
              exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hx).2⟩
            have hinj1 : Set.InjOn (fun x : ZMod p => x + 1) (leave : Set (ZMod p)) :=
              fun _ _ _ _ h => add_right_cancel h
            have hcard_l := Finset.card_le_card hmaps
            rw [Finset.card_image_of_injOn hinj1] at hcard_l
            have hcomp : (Finset.univ \ fib j0).card + (fib j0).card = p := by
              rw [← Finset.card_union_of_disjoint disjoint_sdiff_self_left,
                Finset.sdiff_union_of_subset (Finset.subset_univ _), Finset.card_univ, ZMod.card]
            omega
          have hpart : (fib j0).card = stay.card + leave.card :=
            card_filter_add_not (fib j0) (fun x => x + 1 ∈ fib j0)
          have hhalf : 2 * im.card = p - 1 := by omega
          have hrcard : (fib j0).card = im.card + 2 := by omega
          have hrm1_ne : (((fib j0).card - 1 : ℕ) : ZMod p) ≠ 0 := by
            have : (fib j0).card - 1 = im.card + 1 := by omega
            rw [this]
            exact natCast_ne_zero_of_pos_lt (by omega) (by omega)
          rcases hvieta hhalf with hsum_im | hsum_inv_im
          · have hcalc : (∑ y : ZMod p, a y) = (((fib j0).card - 1 : ℕ) : ZMod p) * j0 := by
              rw [show (∑ y : ZMod p, a y) = ∑ y : ZMod p, id (a y) from rfl, sum_a_eq_sum_fibers a id]
              change ∑ j ∈ im, ((fib j).card : ZMod p) * j = _
              rw [← Finset.add_sum_erase _ _ hj0]
              have hrest : ∑ j ∈ im.erase j0, ((fib j).card : ZMod p) * j = ∑ j ∈ im.erase j0, j := by
                apply Finset.sum_congr rfl; intro j hj; rw [hother1 j hj]; simp
              rw [hrest]
              have hsplit : j0 + ∑ j ∈ im.erase j0, j = 0 :=
                (Finset.add_sum_erase im (fun j => j) hj0).trans hsum_im
              have hcast : ((fib j0).card : ZMod p) = (((fib j0).card - 1 : ℕ) : ZMod p) + 1 := by
                have hnat : (fib j0).card = ((fib j0).card - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
                simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod p)) hnat
              rw [hcast]
              linear_combination hsplit
            rw [sum_a] at hcalc
            exact mul_ne_zero hrm1_ne hj0_nz hcalc.symm
          · have hcalc : (∑ y : ZMod p, (a y)⁻¹) = (((fib j0).card - 1 : ℕ) : ZMod p) * j0⁻¹ := by
              rw [sum_a_eq_sum_fibers a (fun z => z⁻¹)]
              change ∑ j ∈ im, ((fib j).card : ZMod p) * j⁻¹ = _
              rw [← Finset.add_sum_erase _ _ hj0]
              have hrest : ∑ j ∈ im.erase j0, ((fib j).card : ZMod p) * j⁻¹ = ∑ j ∈ im.erase j0, j⁻¹ := by
                apply Finset.sum_congr rfl; intro j hj; rw [hother1 j hj]; simp
              rw [hrest]
              have hsplit : j0⁻¹ + ∑ j ∈ im.erase j0, j⁻¹ = 0 :=
                (Finset.add_sum_erase im (fun j => j⁻¹) hj0).trans hsum_inv_im
              have hcast : ((fib j0).card : ZMod p) = (((fib j0).card - 1 : ℕ) : ZMod p) + 1 := by
                have hnat : (fib j0).card = ((fib j0).card - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
                simpa only [Nat.cast_add, Nat.cast_one] using congrArg (Nat.cast (R := ZMod p)) hnat
              rw [hcast]
              linear_combination hsplit
            rw [sum_inv] at hcalc
            exact mul_ne_zero hrm1_ne (inv_ne_zero hj0_nz) hcalc.symm
      · -- No j in im has β j = 0 => every fiber has size <= 1 => p <= im.card, contradiction
        push Not at hexβ
        have hsum_le : ∑ j ∈ im, (fib j).card ≤ im.card := by
          calc ∑ j ∈ im, (fib j).card ≤ ∑ _j ∈ im, 1 := Finset.sum_le_sum fun j hj => hfib1 j hj (hexβ j hj)
            _ = im.card := by simp
        omega
    · -- U (n + 1) ≠ 0: fiber bounds <= 1 (at β = 0), <= 3 (at γ = 0), <= 2 (elsewhere)
      have hfib_β : ∀ j ∈ im, β j = 0 → (fib j).card ≤ 1 := by
        intro j hj hβ0
        apply card_le_one_of_linear (mul_ne_zero (hkill_ne j hj) hUn1)
          (c0 := (T a b n * j - S a (n + 1)) * V b (n + 1) +
            V b n * j * S a (n + 2) - V b n * j ^ 2 * T a b (n + 1))
        intro y hy
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have h := hmn1_k y; rw [hay, hβ0, mul_zero, zero_mul] at h
        linear_combination h
      have hfib_lin : ∀ j ∈ im, β j ≠ 0 → ∃ lam mu : ZMod p,
          lam ≠ 0 ∧ ∀ y ∈ fib j, b y = lam * y + mu := by
        intro j hj hβne
        have hden : -V b n * β j ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hVn) hβne
        refine ⟨((T a b n * j - S a (n + 1)) * U a (n + 1)) / (-V b n * β j),
          ((T a b n * j - S a (n + 1)) * V b (n + 1) +
            V b n * j * S a (n + 2) - V b n * j ^ 2 * T a b (n + 1)) / (-V b n * β j),
          div_ne_zero (mul_ne_zero (hkill_ne j hj) hUn1) hden, ?_⟩
        intro y hy
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have h := hmn1_k y; rw [hay] at h
        apply mul_left_cancel₀ hden
        rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ hden, mul_div_cancel₀ _ hden]
        linear_combination -h
      have hfib_gen : ∀ j ∈ im, β j ≠ 0 → γ j ≠ 0 → (fib j).card ≤ 2 := by
        intro j hj hβne hγne
        obtain ⟨lam, mu, hlam, hb⟩ := hfib_lin j hj hβne
        have hlead : (-((n + 2 : ℕ) : ZMod p) * V b n * γ j) * lam ^ 2 ≠ 0 :=
          mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn2_ne) hVn) hγne) (pow_ne_zero 2 hlam)
        let A := -((n + 2 : ℕ) : ZMod p) * V b n * γ j
        let B := -2 * V b n * j *
          (((n + 2 : ℕ) : ZMod p) * (S a (n + 2) - j * T a b (n + 1)) - j * S a (n + 2))
        let C0 := -2 * V b n * j ^ 2 * (S a (n + 3) - j * T a b (n + 2))
        let L := 2 * (T a b n * j - S a (n + 1))
        apply card_le_two_of_quad hlead
          (c1 := 2 * A * lam * mu + B * lam - L * U a (n + 2))
          (c0 := A * mu ^ 2 + B * mu + C0 - L * V b (n + 2))
        intro y hy
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have h := hmn2_k y; rw [hay, hb y hy] at h
        dsimp only [A, B, C0, L]
        linear_combination -h
      have hfib_γ : ∀ j ∈ im, γ j = 0 → (fib j).card ≤ 3 := by
        intro j hj hγ0
        have hβne : β j ≠ 0 := fun hβ0 => hγ_of_β j hj hβ0 hγ0
        obtain ⟨lam, mu, hlam, hb⟩ := hfib_lin j hj hβne
        have hjnz : j ≠ 0 := by
          obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj; exact nz y
        have hbrack : ((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
            (3 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * j = -S a (n + 1) * j := by
          dsimp only [γ] at hγ0; linear_combination hγ0
        have hlead : (-((n + 3 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) * V b n *
            (((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
              (3 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * j)) * lam ^ 3 ≠ 0 := by
          rw [hbrack]
          exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hn3_ne) hn2_ne) hVn)
            (mul_ne_zero (neg_ne_zero.mpr hSn1) hjnz)) (pow_ne_zero 3 hlam)
        let A := -((n + 3 : ℕ) : ZMod p) * ((n + 2 : ℕ) : ZMod p) * V b n *
          (((n + 1 : ℕ) : ZMod p) * S a (n + 1) -
            (3 * S a (n + 1) + ((n + 1 : ℕ) : ZMod p) * T a b n) * j)
        let B := -6 * V b n * j *
          (((n + 3).choose (n + 1) : ZMod p) * (S a (n + 2) - j * T a b (n + 1)) -
            ((n + 3 : ℕ) : ZMod p) * j * S a (n + 2))
        let C1 := -6 * V b n * j ^ 2 *
          (((n + 3 : ℕ) : ZMod p) * (S a (n + 3) - j * T a b (n + 2)) - j * S a (n + 3))
        let D0 := -6 * V b n * j ^ 3 * (S a (n + 4) - j * T a b (n + 3))
        let L := 6 * (T a b n * j - S a (n + 1))
        apply card_le_three_of_cubic hlead
          (c2 := 3 * A * lam ^ 2 * mu + B * lam ^ 2)
          (c1 := 3 * A * lam * mu ^ 2 + 2 * B * lam * mu + C1 * lam - L * U a (n + 3))
          (c0 := A * mu ^ 3 + B * mu ^ 2 + C1 * mu + D0 - L * V b (n + 3))
        intro y hy
        have hay : a y = j := (Finset.mem_filter.mp hy).2
        have h := hmn3_k y; rw [hay, hb y hy] at h
        dsimp only [A, B, C1, D0, L]
        linear_combination -h
      -- Count fibers!
      by_cases hexβ : ∃ j1 ∈ im, β j1 = 0
      · obtain ⟨j1, hj1, hβ1⟩ := hexβ
        by_cases hexγ : ∃ j2 ∈ im, γ j2 = 0
        · obtain ⟨j2, hj2, hγ2⟩ := hexγ
          have hj12 : j2 ≠ j1 := fun e => hγ_of_β j1 hj1 hβ1 (e ▸ hγ2)
          have hj2_er : j2 ∈ im.erase j1 := Finset.mem_erase.mpr ⟨hj12, hj2⟩
          have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
            rw [← Finset.add_sum_erase _ _ hj1, ← Finset.add_sum_erase _ _ hj2_er]
            have h1 := hfib_β j1 hj1 hβ1
            have h2 := hfib_γ j2 hj2 hγ2
            have hrest : ∑ j ∈ (im.erase j1).erase j2, (fib j).card ≤
                2 * ((im.erase j1).erase j2).card := by
              calc ∑ j ∈ (im.erase j1).erase j2, (fib j).card
                  ≤ ∑ _j ∈ (im.erase j1).erase j2, 2 := Finset.sum_le_sum fun j hj => by
                      have hjne2 := (Finset.mem_erase.mp hj).1
                      have hjne1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1
                      have hjim := (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).2
                      exact hfib_gen j hjim (fun h0 => hjne1 (hβ_uniq h0 hβ1))
                        (fun h0 => hjne2 (hγ_uniq h0 hγ2))
                _ = 2 * ((im.erase j1).erase j2).card := by simp [mul_comm]
            rw [Finset.card_erase_of_mem hj2_er, Finset.card_erase_of_mem hj1] at hrest
            omega
          omega
        · push Not at hexγ
          have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
            rw [← Finset.add_sum_erase _ _ hj1]
            have h1 := hfib_β j1 hj1 hβ1
            have hrest : ∑ j ∈ im.erase j1, (fib j).card ≤ 2 * (im.erase j1).card := by
              calc ∑ j ∈ im.erase j1, (fib j).card
                  ≤ ∑ _j ∈ im.erase j1, 2 := Finset.sum_le_sum fun j hj => by
                      have hjne1 := (Finset.mem_erase.mp hj).1
                      have hjim := (Finset.mem_erase.mp hj).2
                      exact hfib_gen j hjim (fun h0 => hjne1 (hβ_uniq h0 hβ1)) (hexγ j hjim)
                _ = 2 * (im.erase j1).card := by simp [mul_comm]
            rw [Finset.card_erase_of_mem hj1] at hrest
            omega
          omega
      · push Not at hexβ
        by_cases hexγ : ∃ j2 ∈ im, γ j2 = 0
        · obtain ⟨j2, hj2, hγ2⟩ := hexγ
          have hj2_nz : j2 ≠ 0 := by
            obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hj2; exact nz y
          have hupper : ∀ j ∈ im, (fib j).card ≤ (if j = j2 then 3 else 2) := by
            intro j hj
            by_cases h2 : j = j2
            · simp [h2, hfib_γ j2 hj2 hγ2]
            · simp [h2, hfib_gen j hj (hexβ j hj) (fun h0 => h2 (hγ_uniq h0 hγ2))]
          have hbound : ∑ j ∈ im, (if j = j2 then 3 else 2) = 2 * im.card + 1 := by
            rw [← Finset.add_sum_erase _ _ hj2, if_pos rfl]
            have hrest : ∑ j ∈ im.erase j2, (if j = j2 then 3 else 2) = 2 * (im.erase j2).card := by
              have hcongr : ∑ j ∈ im.erase j2, (if j = j2 then 3 else 2) = ∑ _j ∈ im.erase j2, 2 :=
                Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
              rw [hcongr]; simp [mul_comm]
            rw [hrest, Finset.card_erase_of_mem hj2]
            omega
          have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card + 1 :=
            (Finset.sum_le_sum hupper).trans (le_of_eq hbound)
          have hhalf : 2 * im.card = p - 1 := by omega
          have hpeq : ∑ j ∈ im, (fib j).card = ∑ j ∈ im, (if j = j2 then 3 else 2) := by omega
          have hexact : ∀ j ∈ im, (fib j).card = (if j = j2 then 3 else 2) :=
            fun j hj => (Finset.sum_eq_sum_iff_of_le hupper).mp hpeq j hj
          rcases hvieta hhalf with hsum_im | hsum_inv_im
          · have hcalc : (∑ y : ZMod p, a y) = j2 := by
              rw [show (∑ y : ZMod p, a y) = ∑ y : ZMod p, id (a y) from rfl, sum_a_eq_sum_fibers a id]
              change ∑ j ∈ im, ((fib j).card : ZMod p) * j = j2
              have h1 : ∑ j ∈ im, ((fib j).card : ZMod p) * j =
                  ∑ j ∈ im, (2 * j + (if j = j2 then j else 0)) := by
                apply Finset.sum_congr rfl; intro j hj
                rw [hexact j hj]
                by_cases h2 : j = j2
                · simp [h2]; ring
                · simp [h2]
              rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_im, mul_zero, zero_add,
                Finset.sum_ite_eq' im j2, if_pos hj2]
            rw [sum_a] at hcalc
            exact hj2_nz hcalc.symm
          · have hcalc : (∑ y : ZMod p, (a y)⁻¹) = j2⁻¹ := by
              rw [sum_a_eq_sum_fibers a (fun z => z⁻¹)]
              change ∑ j ∈ im, ((fib j).card : ZMod p) * j⁻¹ = j2⁻¹
              have h1 : ∑ j ∈ im, ((fib j).card : ZMod p) * j⁻¹ =
                  ∑ j ∈ im, (2 * j⁻¹ + (if j = j2 then j⁻¹ else 0)) := by
                apply Finset.sum_congr rfl; intro j hj
                rw [hexact j hj]
                by_cases h2 : j = j2
                · simp [h2]; ring
                · simp [h2]
              rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_inv_im, mul_zero, zero_add,
                Finset.sum_ite_eq' im j2, if_pos hj2]
            rw [sum_inv] at hcalc
            exact inv_ne_zero hj2_nz hcalc.symm
        · push Not at hexγ
          have hsum_le : ∑ j ∈ im, (fib j).card ≤ 2 * im.card := by
            calc ∑ j ∈ im, (fib j).card
                ≤ ∑ _j ∈ im, 2 := Finset.sum_le_sum fun j hj => hfib_gen j hj (hexβ j hj) (hexγ j hj)
              _ = 2 * im.card := by simp [mul_comm]
          omega

theorem singular_prime_line_false (p : ℕ) [Fact p.Prime] (a b : ZMod p → ZMod p)
    (one : a 0 = 1) (unit : b 0 = 1) (nz : ∀ y, a y ≠ 0)
    (dense : 4 ≤ (Finset.univ.image a).card)
    (sum_a : (∑ y : ZMod p, a y) = 0) (sum_inv : (∑ y : ZMod p, (a y)⁻¹) = 0)
    (law : ∀ x y, a y * (a x * (a (a y * x + b y) * y + b (a y * x + b y)) + b x) + b y = x) :
    False := by
  classical
  have hp5 : 5 ≤ p := card_zmod_ge_five nz dense
  obtain ⟨hS0, hS1, hT0, hT1, _, hU1, _, hV1⟩ :=
    base_moments hp5 nz dense sum_a sum_inv law
  have hSp1 : S a (p - 1) ≠ 0 := by
    rw [S_card_sub_one hp5 one hS0]; exact neg_ne_zero.mpr one_ne_zero
  have hex : ∃ m, S a m ≠ 0 ∨ T a b m ≠ 0 := ⟨p - 1, Or.inl hSp1⟩
  let n := Nat.find hex
  have hn_spec : S a n ≠ 0 ∨ T a b n ≠ 0 := Nat.find_spec hex
  have hmin : ∀ j < n, S a j = 0 ∧ T a b j = 0 := by
    intro j hj
    have hnot := Nat.find_min hex hj
    push Not at hnot
    exact hnot
  have hnp : n ≤ p - 1 := Nat.find_min' hex (Or.inl hSp1)
  have hn2 : 2 ≤ n := by
    by_contra hlt
    have h01 : n = 0 ∨ n = 1 := by omega
    rcases h01 with h0 | h1
    · rw [h0] at hn_spec; rcases hn_spec with h | h <;> exact h (by assumption)
    · rw [h1] at hn_spec; rcases hn_spec with h | h <;> exact h (by assumption)
  by_cases hSn : S a n = 0
  · have hTn : T a b n ≠ 0 := hn_spec.resolve_left (not_not.mpr hSn)
    have hnp2 : n ≤ p - 2 := by
      by_contra hgt
      have hneq : n = p - 1 := by omega
      rw [hneq] at hSn
      exact hSp1 hSn
    exact caseC_false hp5 one unit nz dense sum_a sum_inv law hn2 hnp2 hmin hSn hTn
  · by_cases hn_eq2 : n = 2
    · rw [hn_eq2] at hSn
      exact caseA_false hp5 one unit nz law hS0 hS1 hT0 hT1 hU1 hV1 hSn
    · exact caseB_false hp5 one nz dense sum_a law (by omega) hnp hmin hSn

end MainProof

end Eq677H1

theorem OMA.solution : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H1_R1_H1_R1.H1 := by
  intro p _ b u a f one unit nz dense _ sum_a sum_inv _ _ _ law
  exact (Eq677H1.singular_prime_line_false p a b one unit nz dense sum_a sum_inv law).elim

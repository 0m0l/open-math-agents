import OMAStatements.S_mo_226691
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases

namespace OMA.S_mo_226691.Proof

open MvPolynomial
open scoped BigOperators

private lemma hom2_left {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    hom2 (n + 1) x y = x ^ (n + 1) + y * hom2 n x y := by
  unfold hom2
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  conv_lhs => rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  rw [show n + 1 - j = (n - j) + 1 by omega, pow_succ]
  ring

private lemma hom2_right {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    hom2 (n + 1) x y = y ^ (n + 1) + x * hom2 n x y := by
  unfold hom2
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  conv_lhs => rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ]
  ring

private lemma hom3_first {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    hom3 (n + 1) x y z = hom2 (n + 1) y z + x * hom3 n x y z := by
  unfold hom3
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp only [pow_zero, one_mul, Nat.sub_zero]
  conv_lhs => rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show n + 1 - (j + 1) = n - j by omega, pow_succ]
  ring

private lemma hom3_step {R : Type*} [CommRing R] (n : ℕ) (x y z b c : R)
    (h : ∀ j, hom2 (j + 1) y z = b ^ (j + 1) + c * hom2 j y z) :
    hom3 (n + 1) x y z = hom2 (n + 1) x b + c * hom3 n x y z := by
  unfold hom3
  rw [Finset.sum_range_succ, Nat.sub_self]
  have hs : ∑ j ∈ Finset.range (n + 1), x ^ j * hom2 (n + 1 - j) y z =
      ∑ j ∈ Finset.range (n + 1), (x ^ j * b ^ (n + 1 - j) +
        c * (x ^ j * hom2 (n - j) y z)) := by
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    rw [show n + 1 - j = (n - j) + 1 by omega, h]
    ring
  rw [hs, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hb : hom2 (n + 1) x b =
      (∑ j ∈ Finset.range (n + 1), x ^ j * b ^ (n + 1 - j)) + x ^ (n + 1) := by
    unfold hom2
    rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
  rw [hb, show hom2 0 y z = 1 by simp [hom2], mul_one]
  ring

private lemma hom3_second {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    hom3 (n + 1) x y z = hom2 (n + 1) x z + y * hom3 n x y z :=
  hom3_step n x y z z y fun j => hom2_right j y z

private lemma hom3_third {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    hom3 (n + 1) x y z = hom2 (n + 1) x y + z * hom3 n x y z :=
  hom3_step n x y z y z fun j => hom2_left j y z

private lemma hom2_even_odd {R : Type*} [CommRing R] (a : ℕ) (u v : R) :
    hom2 (a + 2) (u ^ 2) (v ^ 2) + (u * v) * hom2 (a + 1) (u ^ 2) (v ^ 2) =
      hom2 (2 * a + 4) u v := by
  induction a with
  | zero =>
    simp only [hom2, Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    ring
  | succ a ih =>
    conv_lhs =>
      congr
      · rw [hom2_right (a + 2) (u ^ 2) (v ^ 2)]
      · rw [hom2_right (a + 1) (u ^ 2) (v ^ 2)]
    calc
      _ = (v ^ 2) ^ (a + 3) + u * v * (v ^ 2) ^ (a + 2) +
          u ^ 2 * (hom2 (a + 2) (u ^ 2) (v ^ 2) + u * v * hom2 (a + 1) (u ^ 2) (v ^ 2)) := by ring
      _ = _ := by
        rw [ih, show 2 * (a + 1) + 4 = (2 * a + 4) + 1 + 1 by omega,
          hom2_right (2 * a + 4 + 1) u v, hom2_right (2 * a + 4) u v]
        ring

private lemma plethysm_char {R : Type*} [CommRing R] (a : ℕ) (u v : R) :
    hom3 a (u ^ 2) (u * v) (v ^ 2) =
      ∑ k ∈ Finset.range (a / 2 + 1), (u * v) ^ (2 * k) * hom2 (2 * a - 4 * k) u v := by
  induction a using Nat.twoStepInduction with
  | zero => simp [hom3, hom2]
  | one =>
    norm_num [hom3, hom2, Finset.sum_range_succ]
  | more a ih _ =>
    rw [hom3_second (a + 1), hom3_second a]
    calc
      _ = (hom2 (a + 2) (u ^ 2) (v ^ 2) + (u * v) * hom2 (a + 1) (u ^ 2) (v ^ 2)) +
          (u * v) ^ 2 * hom3 a (u ^ 2) (u * v) (v ^ 2) := by ring
      _ = _ := by
        rw [hom2_even_odd, ih, show (a + 2) / 2 + 1 = (a / 2 + 1) + 1 by omega]
        conv_rhs => rw [Finset.sum_range_succ', add_comm]
        simp only [mul_zero, pow_zero, Nat.sub_zero, one_mul, Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [show 2 * (a + 2) - 4 * (k + 1) = 2 * a - 4 * k by omega,
          show 2 * (k + 1) = 2 * k + 2 by omega, pow_add]
        ring

private lemma sub_mul_hom2 {R : Type*} [CommRing R] (n : ℕ) (x y : R) :
    (x - y) * hom2 n x y = x ^ (n + 1) - y ^ (n + 1) := by
  linear_combination hom2_left n x y - hom2_right n x y

private lemma vandermonde_hom3 {R : Type*} [CommRing R] (n : ℕ) (x y z : R) :
    vandermonde3 x y z * hom3 n x y z = weylAlt3 n 0 0 x y z := by
  have hxy : (x - y) * hom3 n x y z = hom2 (n + 1) x z - hom2 (n + 1) y z := by
    linear_combination hom3_second n x y z - hom3_first n x y z
  unfold vandermonde3
  calc
    _ = (x - z) * (y - z) * ((x - y) * hom3 n x y z) := by ring
    _ = (y - z) * ((x - z) * hom2 (n + 1) x z) -
        (x - z) * ((y - z) * hom2 (n + 1) y z) := by rw [hxy]; ring
    _ = _ := by rw [sub_mul_hom2, sub_mul_hom2]; simp [weylAlt3]; ring

private lemma weyl_bialternant {R : Type*} [CommRing R] (m r : ℕ) (hmr : m ≤ r) (x y z : R) :
    vandermonde3 x y z * eulerKerChar m r x y z = weylAlt3 r m 0 x y z := by
  have hn := Nat.not_lt.mpr hmr
  cases m with
  | zero => simpa [eulerKerChar] using vandermonde_hom3 r x y z
  | succ m =>
    simp only [eulerKerChar, if_neg hn]
    rw [mul_sub, ← mul_assoc, ← mul_assoc, vandermonde_hom3, vandermonde_hom3]
    simp only [weylAlt3, pow_zero, Nat.zero_add, pow_one, mul_one]
    have hx : hom3 (m + 1) x y z - x * hom3 m x y z = hom2 (m + 1) y z := by
      linear_combination hom3_first m x y z
    have hy : hom3 (m + 1) x y z - y * hom3 m x y z = hom2 (m + 1) x z := by
      linear_combination hom3_second m x y z
    have hz : hom3 (m + 1) x y z - z * hom3 m x y z = hom2 (m + 1) x y := by
      linear_combination hom3_third m x y z
    calc
      _ = x ^ (r + 2) * ((y - z) * (hom3 (m + 1) x y z - x * hom3 m x y z)) -
          y ^ (r + 2) * ((x - z) * (hom3 (m + 1) x y z - y * hom3 m x y z)) +
          z ^ (r + 2) * ((x - y) * (hom3 (m + 1) x y z - z * hom3 m x y z)) := by
            simp only [show r + 1 + 2 = (r + 2) + 1 by omega, pow_succ x (r + 2),
              pow_succ y (r + 2), pow_succ z (r + 2)]
            ring
      _ = _ := by rw [hx, hy, hz, sub_mul_hom2, sub_mul_hom2, sub_mul_hom2]

private lemma shift_weyl {R : Type*} [CommRing R] (c p q s : ℕ) (x y z : R) :
    (x * y * z) ^ c * weylAlt3 p q s x y z = weylAlt3 (p + c) (q + c) (s + c) x y z := by
  simp only [weylAlt3, show p + c + 2 = p + 2 + c by omega,
    show q + c + 1 = q + 1 + c by omega, mul_pow, pow_add]
  ring

private lemma filter_subset_le (a d : ℕ) :
    (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d) ⊆
      (Finset.range (a / 2 + 1)).filter (fun k => 2 * k ≤ d) := by
  intro k hk
  simp only [Finset.mem_filter, Finset.mem_range] at hk ⊢
  exact ⟨hk.1, by omega⟩

private lemma plethysm_decomp {R : Type*} [CommRing R] (a d : ℕ) (x y z : R) :
    vandermonde3 x y z * h0PlethysmChar a d x y z =
      ∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
        weylAlt3 d (2 * a - 2 * k) (2 * k) x y z := by
  rw [h0PlethysmChar, Finset.mul_sum, ← Finset.sum_subset (filter_subset_le a d)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    have hm : 2 * a - 4 * k ≤ d - 2 * k := by omega
    rw [mul_left_comm, weyl_bialternant _ _ hm, shift_weyl]
    rw [show d - 2 * k + 2 * k = d by omega,
      show 2 * a - 4 * k + 2 * k = 2 * a - 2 * k by omega, zero_add]
  · intro k hk hnot
    simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
    have hlt : d - 2 * k < 2 * a - 4 * k := by omega
    simp [eulerKerChar, hlt]

private lemma two_mul_hom3_ones (m : ℕ) :
    2 * hom3 m (1 : ℤ) 1 1 = ((m : ℤ) + 1) * ((m : ℤ) + 2) := by
  induction m with
  | zero => norm_num [hom3, hom2]
  | succ m ih =>
    rw [hom3_first, show hom2 (m + 1) (1 : ℤ) 1 = (m : ℤ) + 2 by
      simp [hom2, Nat.cast_add]; ring, one_mul, mul_add, ih]
    push_cast
    ring

private lemma euler_dimension (m r : ℕ) (hmr : m ≤ r) :
    eulerKerChar m r (1 : ℤ) 1 1 = ↑(weylDim3 r m 0) := by
  let n := (r - m + 1) * (m + 1) * (r + 2)
  change eulerKerChar m r (1 : ℤ) 1 1 = ((n / 2 : ℕ) : ℤ)
  have hn : (n : ℤ) = ((r : ℤ) - m + 1) * (m + 1) * (r + 2) := by
    dsimp [n]
    push_cast [Nat.cast_sub hmr] <;> rfl
  have h : 2 * eulerKerChar m r (1 : ℤ) 1 1 = (n : ℤ) := by
    rw [hn]
    have hnot := Nat.not_lt.mpr hmr
    cases m with
    | zero =>
      simp only [eulerKerChar, if_neg hnot, two_mul_hom3_ones, Nat.cast_zero]
      ring
    | succ m =>
      simp only [eulerKerChar, if_neg hnot]
      apply mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0)
      calc
        _ = (2 * hom3 r (1 : ℤ) 1 1) * (2 * hom3 (m + 1) 1 1 1) -
            (2 * hom3 (r + 1) 1 1 1) * (2 * hom3 m 1 1 1) := by ring
        _ = _ := by simp only [two_mul_hom3_ones, Nat.cast_succ]; ring
  omega

private lemma plethysm_dim (a d : ℕ) :
    h0PlethysmChar a d (1 : ℤ) 1 1 =
      ↑(∑ k ∈ (Finset.range (a / 2 + 1)).filter (fun k => 2 * a - 2 * k ≤ d),
          weylDim3 d (2 * a - 2 * k) (2 * k)) := by
  rw [h0PlethysmChar, Nat.cast_sum, ← Finset.sum_subset (filter_subset_le a d)]
  · refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [mul_one, one_pow, one_mul]
    rw [euler_dimension _ _ (by omega)]
    have he : weylDim3 (d - 2 * k) (2 * a - 4 * k) 0 = weylDim3 d (2 * a - 2 * k) (2 * k) := by
      unfold weylDim3
      rw [Nat.sub_zero, Nat.sub_zero,
        show d - 2 * k - (2 * a - 4 * k) = d - (2 * a - 2 * k) by omega,
        show 2 * a - 4 * k = 2 * a - 2 * k - 2 * k by omega]
    rw [he]
  · intro k hk hnot
    simp only [Finset.mem_filter, Finset.mem_range] at hk hnot
    have hlt : d - 2 * k < 2 * a - 4 * k := by omega
    simp [eulerKerChar, hlt]

private abbrev Poly (K : Type*) [CommRing K] := MvPolynomial (Fin 6) K

private noncomputable def move (K : Type*) [CommRing K] (i j : Fin 6) : Poly K →ₗ[K] Poly K where
  toFun F := X i * pderiv j F
  map_add' F G := by rw [map_add, mul_add]
  map_smul' c F := by simp

private noncomputable def P (K : Type*) [CommRing K] : Poly K →ₗ[K] Poly K :=
  move K 3 0 + move K 4 1 + move K 5 2

private noncomputable def D (K : Type*) [CommRing K] : Poly K →ₗ[K] Poly K :=
  move K 0 3 + move K 1 4 + move K 2 5

private lemma homog_add {K : Type*} [CommRing K] {m r : ℕ} {F G : Poly K}
    (hF : IsBihomog m r F) (hG : IsBihomog m r G) : IsBihomog m r (F + G) := by
  intro e he
  rcases Finset.mem_union.mp (support_add he) with h | h
  · exact hF e h
  · exact hG e h

private lemma homog_smul {K : Type*} [CommRing K] {m r : ℕ} {F : Poly K}
    (c : K) (hF : IsBihomog m r F) : IsBihomog m r (c • F) := by
  intro e he
  apply hF e
  contrapose! he
  rw [notMem_support_iff] at he ⊢
  simp [coeff_smul, he]

private lemma homog_sum {K : Type*} [CommRing K] {ι : Type*} (s : Finset ι) (m r : ℕ)
    (f : ι → Poly K) (hf : ∀ i ∈ s, IsBihomog m r (f i)) :
    IsBihomog m r (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [IsBihomog]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact homog_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma move_monomial {K : Type*} [CommRing K] (i j : Fin 6) (e : Fin 6 →₀ ℕ) (c : K) :
    move K i j (monomial e c) =
      monomial (e - Finsupp.single j 1 + Finsupp.single i 1) ((e j : K) * c) := by
  change X i * pderiv j (monomial e c) = _
  rw [pderiv_monomial, X, monomial_mul, one_mul, add_comm (Finsupp.single i 1), mul_comm c]

private def xDeg (e : Fin 6 →₀ ℕ) : ℕ := e 0 + e 1 + e 2
private def yDeg (e : Fin 6 →₀ ℕ) : ℕ := e 3 + e 4 + e 5

private lemma homog_move {K : Type*} [CommRing K] {m r : ℕ} {F : Poly K}
    (hF : IsBihomog m r F) (i j : Fin 6) (xy : (3 ≤ i.val ∧ j.val < 3) ∨ (i.val < 3 ∧ 3 ≤ j.val)) :
    IsBihomog (if 3 ≤ i.val then m - 1 else m + 1)
      (if 3 ≤ i.val then r + 1 else r - 1) (move K i j F) := by
  conv in (move K i j F) => rw [F.as_sum, map_sum]
  refine homog_sum _ _ _ _ fun e he => ?_
  rw [move_monomial]
  by_cases hz : e j = 0
  · simp [hz, IsBihomog]
  intro f hf
  have heq := support_monomial_subset hf
  rw [Finset.mem_singleton] at heq
  subst f
  obtain ⟨hx, hy⟩ := hF e he
  change xDeg e = m at hx
  change yDeg e = r at hy
  change xDeg _ = _ ∧ yDeg _ = _
  fin_cases i <;> fin_cases j <;> norm_num at xy
  all_goals
    first
    | change e 0 ≠ 0 at hz
    | change e 1 ≠ 0 at hz
    | change e 2 ≠ 0 at hz
    | change e 3 ≠ 0 at hz
    | change e 4 ≠ 0 at hz
    | change e 5 ≠ 0 at hz
    simp only [xDeg, yDeg] at hx hy
    simp (disch := decide) only [xDeg, yDeg, Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply,
      Pi.sub_apply, Finsupp.single_apply, if_pos, if_neg, add_zero, Nat.sub_zero]
    omega

private lemma homog_P {K : Type*} [CommRing K] {m r : ℕ} {F : Poly K}
    (hF : IsBihomog m r F) : IsBihomog (m - 1) (r + 1) (P K F) :=
  homog_add (homog_add (homog_move hF 3 0 (by decide)) (homog_move hF 4 1 (by decide)))
    (homog_move hF 5 2 (by decide))

private lemma homog_D {K : Type*} [CommRing K] {m r : ℕ} {F : Poly K}
    (hF : IsBihomog m r F) : IsBihomog (m + 1) (r - 1) (D K F) :=
  homog_add (homog_add (homog_move hF 0 3 (by decide)) (homog_move hF 1 4 (by decide)))
    (homog_move hF 2 5 (by decide))

private lemma homog_P_iter {K : Type*} [CommRing K] (k m r : ℕ) {F : Poly K}
    (hF : IsBihomog m r F) : IsBihomog (m - k) (r + k) ((P K)^[k] F) := by
  induction k generalizing m r F with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (m - 1) (r + 1) (homog_P hF)
    rwa [show m - 1 - k = m - (k + 1) by omega, show r + 1 + k = r + (k + 1) by omega] at h

private lemma homog_D_iter {K : Type*} [CommRing K] (k m r : ℕ) {F : Poly K}
    (hF : IsBihomog m r F) : IsBihomog (m + k) (r - k) ((D K)^[k] F) := by
  induction k generalizing m r F with
  | zero => simpa using hF
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h := ih (m + 1) (r - 1) (homog_D hF)
    rwa [show m + 1 + k = m + (k + 1) by omega, show r - 1 - k = r - (k + 1) by omega] at h

private lemma move_eq_zero {K : Type*} [CommRing K] (i j : Fin 6) (F : Poly K)
    (h : ∀ e ∈ F.support, e j = 0) : move K i j F = 0 := by
  conv_lhs => rw [F.as_sum, map_sum]
  refine Finset.sum_eq_zero fun e he => ?_
  simp [move_monomial, h e he]

private lemma P_eq_zero {K : Type*} [CommRing K] {r : ℕ} {F : Poly K}
    (hF : IsBihomog 0 r F) : P K F = 0 := by
  have h (e) (he : e ∈ F.support) : e 0 + e 1 + e 2 = 0 := (hF e he).1
  change move K 3 0 F + move K 4 1 F + move K 5 2 F = 0
  rw [move_eq_zero 3 0 F (fun e he => by have := h e he; omega),
    move_eq_zero 4 1 F (fun e he => by have := h e he; omega),
    move_eq_zero 5 2 F (fun e he => by have := h e he; omega), add_zero, add_zero]

private lemma D_eq_zero {K : Type*} [CommRing K] {m : ℕ} {F : Poly K}
    (hF : IsBihomog m 0 F) : D K F = 0 := by
  have h (e) (he : e ∈ F.support) : e 3 + e 4 + e 5 = 0 := (hF e he).2
  change move K 0 3 F + move K 1 4 F + move K 2 5 F = 0
  rw [move_eq_zero 0 3 F (fun e he => by have := h e he; omega),
    move_eq_zero 1 4 F (fun e he => by have := h e he; omega),
    move_eq_zero 2 5 F (fun e he => by have := h e he; omega), add_zero, add_zero]

private lemma move_self {K : Type*} [CommRing K] (i : Fin 6) (e : Fin 6 →₀ ℕ) (c : K) :
    move K i i (monomial e c) = (e i : K) • monomial e c := by
  rw [move_monomial, smul_monomial]
  by_cases h : e i = 0
  · simp [h]
  · suffices e - Finsupp.single i 1 + Finsupp.single i 1 = e by rw [this]; rfl
    ext j
    simp only [Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply, Finsupp.single_apply]
    split <;> rename_i hij
    · subst j; omega
    · omega

private lemma euler_degree {K : Type*} [CommRing K] (d : ℕ) (i j k : Fin 6) (F : Poly K)
    (h : ∀ e ∈ F.support, e i + e j + e k = d) :
    move K i i F + move K j j F + move K k k F = (d : K) • F := by
  conv_lhs => rw [F.as_sum]
  conv_rhs => rw [F.as_sum]
  simp only [map_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e he => ?_
  rw [move_self, move_self, move_self, ← add_smul, ← add_smul, ← Nat.cast_add, ← Nat.cast_add, h e he]

private lemma deriv_comm {K : Type*} [CommRing K] (i j : Fin 6) (F : Poly K) :
    pderiv i (pderiv j F) = pderiv j (pderiv i F) := by
  ext e
  simp only [coeff_pderiv]
  have hadd : e + Finsupp.single i 1 + Finsupp.single j 1 =
      e + Finsupp.single j 1 + Finsupp.single i 1 := by ac_rfl
  by_cases hij : i = j
  · subst j; rfl
  · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hij,
      Finsupp.single_eq_of_ne (Ne.symm hij), add_zero, hadd]
    ring

private lemma move_comm {K : Type*} [CommRing K] (i j k l : Fin 6) (F : Poly K) :
    move K i j (move K k l F) - move K k l (move K i j F) =
      (if k = j then move K i l F else 0) - (if i = l then move K k j F else 0) := by
  simp only [move, LinearMap.coe_mk, AddHom.coe_mk, pderiv_mul, pderiv_X, Pi.single_apply]
  rw [deriv_comm j l]
  split_ifs <;> ring

private lemma euler_comm {K : Type*} [CommRing K] {m r : ℕ}
    {F : Poly K} (hF : IsBihomog m r F) :
    P K (D K F) - D K (P K F) = ((r : K) - (m : K)) • F := by
  have hx := euler_degree m 0 1 2 F fun e he => (hF e he).1
  have hy := euler_degree r 3 4 5 F fun e he => (hF e he).2
  rw [sub_smul, ← hy, ← hx]
  simp only [P, D, LinearMap.add_apply, map_add]
  have h (i j k l : Fin 6) := move_comm i j k l F
  have h00 := h 3 0 0 3
  have h01 := h 3 0 1 4
  have h02 := h 3 0 2 5
  have h10 := h 4 1 0 3
  have h11 := h 4 1 1 4
  have h12 := h 4 1 2 5
  have h20 := h 5 2 0 3
  have h21 := h 5 2 1 4
  have h22 := h 5 2 2 5
  simp (disch := decide) only [if_pos, if_neg, sub_zero] at h00 h01 h02 h10 h11 h12 h20 h21 h22
  linear_combination h00 + h01 + h02 + h10 + h11 + h12 + h20 + h21 + h22

private lemma comm_iter {K : Type*} [CommRing K] (n a b : ℕ) {F : Poly K}
    (hF : IsBihomog a b F) (hn : n ≤ b) :
    P K ((D K)^[n + 1] F) =
      (D K)^[n + 1] (P K F) + (((n + 1 : ℕ) : K) * ((b : K) - a - n)) • (D K)^[n] F := by
  induction n with
  | zero =>
    simpa using sub_eq_iff_eq_add'.mp (euler_comm hF)
  | succ n ih =>
    have h := ih (by omega)
    have hdeg := homog_D_iter (n + 1) a b hF
    rw [Function.iterate_succ_apply' (D K) (n + 1) F]
    rw [sub_eq_iff_eq_add'.mp (euler_comm hdeg), h, map_add, map_smul]
    rw [← Function.iterate_succ_apply' (D K) (n + 1) (P K F),
      ← Function.iterate_succ_apply' (D K) n F, add_assoc, ← add_smul]
    congr 2
    rw [Nat.cast_sub (show n + 1 ≤ b by omega)]
    push_cast
    ring

private lemma D_iter_zero {K : Type*} [CommRing K] (n : ℕ) :
    (D K)^[n] (0 : Poly K) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, map_zero]

private lemma polar_inj {K : Type*} [Field K] [CharZero K] (m r : ℕ) (hrm : r < m)
    (F : Poly K) (hF : IsBihomog m r F) (hker : P K F = 0) : F = 0 := by
  have htop : (D K)^[r + 1] F = 0 := by
    rw [Function.iterate_succ_apply']
    have hdeg := homog_D_iter r m r hF
    rw [Nat.sub_self] at hdeg
    exact D_eq_zero hdeg
  have hdown (t : ℕ) (ht : t ≤ r + 1) : (D K)^[r + 1 - t] F = 0 := by
    induction t with
    | zero => simpa using htop
    | succ t ih =>
      let k := r - t
      have hk : k ≤ r := by dsimp [k]; omega
      have he : r + 1 - t = k + 1 := by dsimp [k]; omega
      have he' : r + 1 - (t + 1) = k := by dsimp [k]; omega
      have hnext := ih (by omega)
      rw [he] at hnext
      have h := comm_iter k m r hF hk
      rw [hnext, map_zero, hker, D_iter_zero, zero_add] at h
      have hc : (((k + 1 : ℕ) : K) * ((r : K) - m - k)) ≠ 0 := by
        apply mul_ne_zero
        · exact_mod_cast (show k + 1 ≠ 0 by omega)
        · exact_mod_cast (show (r : ℤ) - m - k ≠ 0 by omega)
      rw [he']
      exact (smul_eq_zero.mp h.symm).resolve_left hc
  simpa using hdown (r + 1) le_rfl

private lemma polar_surj {K : Type*} [Field K] [CharZero K] (m r : ℕ)
    (hm : 1 ≤ m) (hmr : m ≤ r) (G : Poly K) (hG : IsBihomog (m - 1) (r + 1) G) :
    ∃ F : Poly K, IsBihomog m r F ∧ P K F = G := by
  let c (k : ℕ) : K := ((k + 1 : ℕ) : K) * ((r - m + 2 + k : ℕ) : K)
  have hc (k : ℕ) : c k ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast (show k + 1 ≠ 0 by omega)
    · exact_mod_cast (show r - m + 2 + k ≠ 0 by omega)
  let A (k : ℕ) := (D K)^[k] ((P K)^[k] G)
  let B (k : ℕ) := (D K)^[k + 1] ((P K)^[k] G)
  have hB (k : ℕ) (hk : k < m) : IsBihomog m r (B k) := by
    have h := homog_D_iter (k + 1) _ _ (homog_P_iter k _ _ hG)
    rwa [show m - 1 - k + (k + 1) = m by omega, show r + 1 + k - (k + 1) = r by omega] at h
  have hstep (k : ℕ) (hk : k < m) : P K (B k) = A (k + 1) + c k • A k := by
    have h := comm_iter k _ _ (homog_P_iter k _ _ hG) (by omega)
    simp only [A, B]
    rw [Function.iterate_succ_apply' (P K) k G, h]
    congr 2
    dsimp [c]
    push_cast [Nat.cast_sub (show k ≤ m - 1 by omega), Nat.cast_sub hm, Nat.cast_sub hmr]
    ring
  have htop : A m = 0 := by
    have h := homog_P_iter (m - 1) _ _ hG
    rw [Nat.sub_self] at h
    have hz : (P K)^[m] G = 0 := by
      calc
        _ = (P K)^[m - 1 + 1] G := by rw [Nat.sub_add_cancel hm]
        _ = 0 := by rw [Function.iterate_succ_apply']; exact P_eq_zero h
    simp only [A, hz, D_iter_zero]
  have hdown (t : ℕ) (ht : t ≤ m) : ∃ F : Poly K, IsBihomog m r F ∧ P K F = A (m - t) := by
    induction t with
    | zero => exact ⟨0, by simp [IsBihomog], by simp [htop]⟩
    | succ t ih =>
      let k := m - (t + 1)
      have hk : k < m := by dsimp [k]; omega
      obtain ⟨H, hh, hp⟩ := ih (by omega)
      rw [show m - t = k + 1 by dsimp [k]; omega] at hp
      refine ⟨(c k)⁻¹ • B k + (-(c k)⁻¹) • H,
        homog_add (homog_smul _ (hB k hk)) (homog_smul _ hh), ?_⟩
      simp only [map_add, map_neg, map_smul, hstep k hk, hp, smul_add, smul_smul,
        inv_mul_cancel₀ (hc k), one_smul, neg_smul]
      change (c k)⁻¹ • A (k + 1) + A k + -((c k)⁻¹ • A (k + 1)) = A k
      abel
  simpa [A] using hdown m le_rfl

end OMA.S_mo_226691.Proof

open OMA.S_mo_226691 OMA.S_mo_226691.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_226691.main := by
  refine ⟨?_, ?_, ?_, ?_, plethysm_dim, ?_, ?_⟩
  · intro R _ a u v
    exact plethysm_char a u v
  · intro K _ _ m r
    exact ⟨fun F hF _ => homog_P hF, polar_inj m r, polar_surj m r⟩
  · intro R _ m r hm x y z
    exact weyl_bialternant m r hm x y z
  · intro R _ a d x y z
    exact plethysm_decomp a d x y z
  · intro R _ x y z
    rw [plethysm_decomp]
    norm_num [Finset.filter_singleton]
  · rw [plethysm_dim]
    decide

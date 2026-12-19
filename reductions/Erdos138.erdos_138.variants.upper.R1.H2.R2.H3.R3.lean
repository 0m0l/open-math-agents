import OMAReductions.R_Erdos138_erdos_138_variants_upper_R1_H2_R2
import Mathlib

/-!
Reduce the discrepancy partition to Theorem 18.1 of Gowers, A new proof of
Szemerédi's theorem, GAFA 11 (2001), and a rounding estimate for the
interval-balanced function.

The Fourier identities and the cube decomposition reuse the accepted
contributions on the parent reduction by @Williamnowak and @M2gabyte.
-/

-- The Fourier identities below are from the accepted sibling proof by @Williamnowak.

namespace OMA.E138F

open Finset ComplexConjugate
open scoped BigOperators

variable {P : ℕ} [NeZero P]

lemma orth (b : ZMod P) :
    ∑ x : ZMod P, ZMod.stdAddChar (N := P) (x * b) = if b = 0 then (P : ℂ) else 0 := by
  classical
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar P)
  rw [h]
  split_ifs <;> simp [ZMod.card]

lemma inner (v w : ZMod P) (a b : ℂ) :
    ∑ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) = if v = w then a * b * P else 0 := by
  have h : ∀ ξ : ZMod P, a * ZMod.stdAddChar (N := P) (v * ξ) *
      (b * conj (ZMod.stdAddChar (N := P) (w * ξ))) =
      a * b * ZMod.stdAddChar (N := P) (ξ * (v - w)) := by
    intro ξ
    rw [← AddChar.map_neg_eq_conj, show ξ * (v - w) = v * ξ + -(w * ξ) by ring,
      AddChar.map_add_eq_mul]
    ring
  simp_rw [h, ← mul_sum, orth, sub_eq_zero]
  split_ifs <;> simp

/-- Parseval for the standard characters of `ZMod P`. -/
lemma parseval (h : ZMod P → ℂ) :
    ∑ ξ : ZMod P, ‖∑ v, h v * ZMod.stdAddChar (N := P) (v * ξ)‖ ^ 2 = P * ∑ v, ‖h v‖ ^ 2 := by
  apply Complex.ofReal_injective
  push_cast
  simp_rw [← Complex.mul_conj', map_sum, map_mul, sum_mul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sum_comm]
  simp_rw [inner, sum_ite_eq, mem_univ, if_true]
  ring

/-- The squared modulus of a Fourier coefficient is the transform of the autocorrelation. -/
lemma dft_normsq (g : ZMod P → ℝ) (ξ : ZMod P) :
    ((‖ZMod.dft (fun x => (g x : ℂ)) ξ‖ ^ 2 : ℝ) : ℂ) =
      ∑ v, ((∑ a, g a * g (a + v) : ℝ) : ℂ) * ZMod.stdAddChar (N := P) (v * ξ) := by
  push_cast
  rw [← Complex.mul_conj', ZMod.dft_apply]
  simp_rw [smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  refine (Equiv.sum_comp (Equiv.addLeft a) _).symm.trans ?_
  refine sum_congr rfl fun v _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [← AddChar.map_neg_eq_conj, neg_neg, show v * ξ = -(a * ξ) + (a + v) * ξ by ring,
    AddChar.map_add_eq_mul]
  ring

/-- The average of the products over all four vertices of a parallelogram. -/
private noncomputable def parallelogram (g : ZMod P → ℝ) : ℝ :=
  (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) / (P : ℝ) ^ 3

private lemma parallelogram_sum (g : ZMod P → ℝ) :
    (∑ x, ∑ v, ∑ u, g x * g (x + v) * g (x + u) * g (x + v + u)) =
      ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
  rw [sum_comm]
  refine sum_congr rfl fun v _ => ?_
  rw [sq, sum_mul]
  refine sum_congr rfl fun x _ => ?_
  rw [mul_sum, ← Equiv.sum_comp (Equiv.addLeft x) (fun y => g x * g (x + v) * (g y * g (y + v)))]
  refine sum_congr rfl fun u _ => ?_
  simp only [Equiv.coe_addLeft]
  rw [show x + v + u = x + u + v by ring]
  ring

theorem parallelogram_nonneg (g : ZMod P → ℝ) : 0 ≤ parallelogram g := by
  rw [parallelogram, parallelogram_sum]
  exact div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (by positivity)

/-- Each Fourier coefficient contributes its fourth power to the parallelogram average. -/
theorem fourier_le_parallelogram (g : ZMod P → ℝ) (ξ : ZMod P) :
    (‖ZMod.dft (fun x => (g x : ℂ)) ξ / (P : ℂ)‖ ^ 2) ^ 2 ≤ parallelogram g := by
  have hP : (0 : ℝ) < P := Nat.cast_pos.2 (NeZero.pos P)
  have h4 : ∑ ω : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ω‖ ^ 2) ^ 2 =
      P * ∑ v, (∑ a, g a * g (a + v)) ^ 2 := by
    have h := parseval (P := P) fun v => ((∑ a, g a * g (a + v) : ℝ) : ℂ)
    simp_rw [← dft_normsq g, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
    exact h
  rw [norm_div, Complex.norm_natCast, div_pow, div_pow, parallelogram, parallelogram_sum]
  have hterm := single_le_sum
    (s := univ) (f := fun ω : ZMod P => (‖ZMod.dft (fun x => (g x : ℂ)) ω‖ ^ 2) ^ 2)
    (fun ω _ => sq_nonneg _) (mem_univ ξ)
  calc
    _ ≤ (∑ ω : ZMod P, (‖ZMod.dft (fun x => (g x : ℂ)) ω‖ ^ 2) ^ 2) /
        ((P : ℝ) ^ 2) ^ 2 := div_le_div_of_nonneg_right hterm (by positivity)
    _ = _ := by rw [h4]; field_simp

/-- If a fraction at least `c` of the derivatives have a squared Fourier coefficient
at least `c`, the mean of their parallelogram averages is at least `c ^ 3`. -/
theorem averaged_parallelograms {T : Type*} [Fintype T] [Nonempty T]
    (D : T → ZMod P → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (h :
      c * (Fintype.card T : ℝ) ≤
        (letI : DecidablePred (fun t : T => ∃ ξ : ZMod P,
          c ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2) :=
            fun _ => Classical.propDecidable _
         ((univ.filter fun t : T => ∃ ξ : ZMod P,
          c ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2).card : ℝ))) :
    c ^ 3 ≤ 𝔼 t, parallelogram (D t) := by
  classical
  let good (t : T) : Prop := ∃ ξ : ZMod P,
    c ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2
  letI : DecidablePred good := fun t => Classical.propDecidable (good t)
  have hcount : c * (Fintype.card T : ℝ) ≤ ((univ.filter good).card : ℝ) := h
  rw [Fintype.expect_eq_sum_div_card, le_div_iff₀ (by exact_mod_cast Fintype.card_pos)]
  calc
    c ^ 3 * Fintype.card T ≤ ((univ.filter good).card : ℝ) * c ^ 2 := by
      nlinarith only [mul_le_mul_of_nonneg_right hcount (sq_nonneg c)]
    _ = ∑ t ∈ univ.filter good, c ^ 2 := by simp
    _ ≤ ∑ t ∈ univ.filter good, parallelogram (D t) := by
      apply sum_le_sum
      intro t ht
      obtain ⟨ξ, hξ⟩ := (mem_filter.mp ht).2
      exact (pow_le_pow_left₀ hc hξ 2).trans (fourier_le_parallelogram (D t) ξ)
    _ ≤ ∑ t : T, parallelogram (D t) := by
      apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      exact fun t _ _ => parallelogram_nonneg (D t)

-- The cube decomposition is from the accepted reduction by @M2gabyte.
private lemma expect_head_tail {G : Type*} [Fintype G] {n : ℕ}
    (F : (Fin (n + 1) → G) → ℝ) :
    (𝔼 h, F h) = 𝔼 v : G, 𝔼 t : Fin n → G, F (Fin.cons v t) := by
  classical
  calc
    _ = 𝔼 p : G × (Fin n → G), F (Fin.cons p.1 p.2) :=
      (Fintype.expect_equiv (Fin.consEquiv fun _ : Fin (n+1) => G) _ _ (fun _ => rfl)).symm
    _ = _ := by
      simpa only [univ_product_univ] using
        (expect_product' (univ : Finset G) (univ : Finset (Fin n → G))
          (fun v t => F (Fin.cons v t)))

private lemma cube_head_tail {G : Type*} [AddCommMonoid G] {n : ℕ}
    (f : G → ℝ) (x v : G) (t : Fin n → G) :
    (∏ w : Fin (n+1) → Bool, f (x + ∑ j, if w j then Fin.cons v t j else 0)) =
      (∏ w : Fin n → Bool, f (x + v + ∑ j, if w j then t j else 0)) *
      (∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) := by
  classical
  let F (w : Fin (n+1) → Bool) := f (x + ∑ j, if w j then Fin.cons v t j else 0)
  change (∏ w, F w) = _
  rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).prod_comp F]
  rw [Fintype.prod_prod_type, Fintype.prod_bool]
  change (∏ w, F (Fin.cons true w)) * (∏ w, F (Fin.cons false w)) = _
  simp only [F, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, if_true, if_false,
    Bool.false_eq_true, zero_add, add_assoc]

/-- Splitting off two directions expresses any real cube average as an average of
four-point parallelogram counts of its remaining multiplicative derivatives. -/
private lemma cube_as_parallelograms {G : Type*} [AddCommMonoid G] [Fintype G]
    (n : ℕ) (f : G → ℝ) (D : (Fin n → G) → G → ℝ)
    (hD : ∀ t x, D t x = ∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0)) :
    (𝔼 x : G, 𝔼 h : Fin (n+2) → G,
      ∏ w : Fin (n+2) → Bool, f (x + ∑ j, if w j then h j else 0)) =
    𝔼 t : Fin n → G, 𝔼 x : G, 𝔼 v : G, 𝔼 u : G,
      D t x * D t (x+v) * D t (x+u) * D t (x+v+u) := by
  classical
  let B (t : Fin n → G) (x v u : G) := D t x * D t (x+v) * D t (x+u) * D t (x+v+u)
  calc
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 u : G, 𝔼 t : Fin n → G, B t x v u := by
      congr 1; funext x
      rw [expect_head_tail]
      congr 1; funext v
      rw [expect_head_tail]
      congr 1; funext u
      congr 1; funext t
      rw [cube_head_tail, cube_head_tail, cube_head_tail]
      simp only [← hD, B]; ring
    _ = 𝔼 x : G, 𝔼 v : G, 𝔼 t : Fin n → G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; congr 1; funext v; apply Finset.expect_comm
    _ = 𝔼 x : G, 𝔼 t : Fin n → G, 𝔼 v : G, 𝔼 u : G, B t x v u := by
      congr 1; funext x; apply Finset.expect_comm
    _ = _ := Finset.expect_comm _ _ _


private lemma parallelogram_eq_expect (g : ZMod P → ℝ) :
    parallelogram g = 𝔼 x, 𝔼 v, 𝔼 u, g x * g (x + v) * g (x + u) * g (x + v + u) := by
  simp only [parallelogram, Fintype.expect_eq_sum_div_card, ZMod.card, ← Finset.sum_div]
  rw [div_div, div_div]
  congr 1
  ring

/-- Frequent biased derivatives give a lower bound on the full cube average. -/
theorem cube_lower_bound (n : ℕ) (f : ZMod P → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (D : (Fin n → ZMod P) → ZMod P → ℝ)
    (hD : ∀ t x, D t x = ∏ w : Fin n → Bool, f (x + ∑ j, if w j then t j else 0))
    (h :
      c * (Fintype.card (Fin n → ZMod P) : ℝ) ≤
        (letI : DecidablePred (fun t : Fin n → ZMod P => ∃ ξ : ZMod P,
          c ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2) :=
            fun _ => Classical.propDecidable _
         ((univ.filter fun t : Fin n → ZMod P => ∃ ξ : ZMod P,
          c ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2).card : ℝ))) :
    c ^ 3 ≤ 𝔼 x : ZMod P, 𝔼 h : Fin (n + 2) → ZMod P,
      ∏ w : Fin (n + 2) → Bool, f (x + ∑ j, if w j then h j else 0) := by
  calc
    c ^ 3 ≤ 𝔼 t, parallelogram (D t) := averaged_parallelograms D c hc h
    _ = 𝔼 t : Fin n → ZMod P, 𝔼 x : ZMod P, 𝔼 v : ZMod P, 𝔼 u : ZMod P,
      D t x * D t (x+v) * D t (x+u) * D t (x+v+u) := by
      apply Finset.expect_congr rfl
      intro t _
      exact parallelogram_eq_expect (D t)
    _ = _ := (cube_as_parallelograms n f D hD).symm
end OMA.E138F

namespace OMA.E138Partition

open Finset

/-- Intersecting an ordinary finite arithmetic progression with an interval
preserves its positive step. The empty intersection has length zero. -/
theorem ap_inter_Icc (a d L N : ℕ) (_hd : 0 < d) :
    ∃ b M : ℕ, ((range L).image (fun j => a + j * d)) ∩ Icc 1 N =
      (range M).image (fun j => b + j * d) := by
  let S := (range L).filter (fun j => a + j * d ∈ Icc 1 N)
  have hmem (j : ℕ) : j ∈ S ↔ j < L ∧ a + j * d ∈ Icc 1 N := by simp [S]
  by_cases hs : S.Nonempty
  · let l := S.min' hs
    let u := S.max' hs
    have hl : l ∈ S := S.min'_mem hs
    have hu : u ∈ S := S.max'_mem hs
    have hlu := S.min'_le u hu
    have hconvex (j : ℕ) : j ∈ S ↔ l ≤ j ∧ j ≤ u := by
      refine ⟨fun h => ⟨S.min'_le j h, S.le_max' j h⟩, ?_⟩
      intro ⟨hlj, hju⟩
      obtain ⟨_, hlow, _⟩ := (hmem l).mp hl |>.imp_right mem_Icc.mp
      obtain ⟨hLu, _, hhigh⟩ := (hmem u).mp hu |>.imp_right mem_Icc.mp
      apply (hmem j).2
      refine ⟨lt_of_le_of_lt hju hLu, ?_⟩
      exact mem_Icc.mpr ⟨hlow.trans (Nat.add_le_add_left (Nat.mul_le_mul_right d hlj) a),
        (Nat.add_le_add_left (Nat.mul_le_mul_right d hju) a).trans hhigh⟩
    refine ⟨a + l * d, u + 1 - l, ?_⟩
    ext x
    simp only [mem_inter, mem_image, mem_range]
    constructor
    · rintro ⟨⟨j, hjL, rfl⟩, hjI⟩
      obtain ⟨hlj, hju⟩ := (hconvex j).1 ((hmem j).2 ⟨hjL, hjI⟩)
      refine ⟨j - l, by omega, ?_⟩
      calc
        a + l * d + (j - l) * d = a + (l + (j - l)) * d := by rw [Nat.add_mul, Nat.add_assoc]
        _ = a + j * d := congrArg (fun v : ℕ => a + v * d) (by omega)
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨hjL, hjI⟩ := (hmem (l + j)).1 ((hconvex (l + j)).2 ⟨by omega, by omega⟩)
      refine ⟨⟨l + j, hjL, by rw [Nat.add_mul, Nat.add_assoc]⟩, ?_⟩
      simpa only [Nat.add_mul, ← Nat.add_assoc] using hjI
  · refine ⟨a, 0, ?_⟩
    ext x
    simp only [mem_inter, mem_image, mem_range, not_lt_zero, false_and, exists_false]
    rw [iff_false]
    rintro ⟨⟨j, hj, rfl⟩, hI⟩
    exact hs ⟨j, (hmem j).2 ⟨hj, hI⟩⟩


/-- Cutting all cells by the interval preserves disjointness and any sums of a
function supported in the interval. -/
theorem restrict_partition {m N : ℕ} (a d L : Fin m → ℕ)
    (hd : ∀ t, 0 < d t)
    (Q : Fin m → Finset ℕ)
    (hQ : ∀ t, Q t = (range (L t)).image (fun j => a t + j * d t))
    (hdis : (Set.univ : Set (Fin m)).PairwiseDisjoint Q)
    (hcover : Icc 1 N ⊆ univ.biUnion Q)
    (f : ℕ → ℝ) (hzero : ∀ x, x ∉ Icc 1 N → f x = 0) :
    ∃ b M : Fin m → ℕ,
      let R (t : Fin m) := (range (M t)).image (fun j => b t + j * d t)
      (Set.univ : Set (Fin m)).PairwiseDisjoint R ∧
        univ.biUnion R = Icc 1 N ∧
        (∀ t, ∑ x ∈ R t, f x = ∑ x ∈ Q t, f x) := by
  classical
  have hcell (t : Fin m) : ∃ b M : ℕ, Q t ∩ Icc 1 N =
      (range M).image (fun j => b + j * d t) := by
    rw [hQ]
    exact ap_inter_Icc (a t) (d t) (L t) N (hd t)
  choose b M eq using hcell
  refine ⟨b, M, ?_, ?_, ?_⟩
  · intro t ht u hu htu
    change Disjoint ((range (M t)).image (fun j => b t + j * d t))
      ((range (M u)).image (fun j => b u + j * d u))
    rw [← eq t, ← eq u]
    exact (hdis ht hu htu).mono inter_subset_left inter_subset_left
  · ext x
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨t, ht⟩
      rw [← eq] at ht
      exact (mem_inter.mp ht).2
    · intro hx
      obtain ⟨t, _, ht⟩ := mem_biUnion.mp (hcover hx)
      exact ⟨t, eq t ▸ mem_inter.mpr ⟨ht, hx⟩⟩
  · intro t
    change (∑ x ∈ (range (M t)).image (fun j => b t + j * d t), f x) = _
    rw [← eq t]
    apply sum_subset inter_subset_left
    intro x hx hout
    exact hzero x (fun hi => hout (mem_inter.mpr ⟨hx, hi⟩))

/-- On an interval cell, summing the balanced indicator gives the cell's discrepancy. -/
theorem balanced_sum {N : ℕ} (A R : Finset ℕ) (hR : R ⊆ Icc 1 N) (δ : ℝ) :
    (∑ x ∈ R, ((if x ∈ A then 1 else 0) -
      δ * (if x ∈ Icc 1 N then 1 else 0) : ℝ)) = ((A ∩ R).card : ℝ) - δ * R.card := by
  rw [sum_sub_distrib, ← mul_sum, sum_boole]
  have hre : ∑ x ∈ R, (if x ∈ Icc 1 N then 1 else 0 : ℝ) = R.card := by
    rw [sum_boole, filter_true_of_mem hR]
  have hi : R.filter (· ∈ A) = A ∩ R := by
    ext x
    simp only [mem_filter, mem_inter]
    exact and_comm
  rw [hre, hi]
end OMA.E138Partition

open Finset Real
open scoped BigOperators

namespace OMA.E138Partition

/-- A partition with few cells turns the individual square-root errors from
rounding into a bound for the total discrepancy error. -/
theorem total_rounding_error {P m : ℕ} {b : ℝ} (hP : 0 < P)
    (hsmall : (m : ℝ) ≤ (P : ℝ) ^ (1 - b))
    (Q : Fin m → Finset ℕ) (hcard : ∑ t, (Q t).card = P)
    (err : Fin m → ℝ)
    (herr : ∀ t, |err t| ≤ √(3 * (Q t).card * log P)
      + ((Q t).card : ℝ) / (P : ℝ) * √(3 * (P : ℝ) * log P)) :
    ∑ t, |err t| ≤ 2 * (P : ℝ) * √(3 * (P : ℝ) ^ (-b) * log P) := by
  have hPr : 0 < (P : ℝ) := by exact_mod_cast hP
  have hP₁ : 1 ≤ (P : ℝ) := by exact_mod_cast hP
  have hlog : 0 ≤ log P := log_nonneg hP₁
  have hcards : ∑ t, ((Q t).card : ℝ) = P := by exact_mod_cast hcard
  have hm : 1 ≤ (m : ℝ) := by
    by_contra! hm
    have hzero : m = 0 := by
      have h : m < 1 := by exact_mod_cast hm
      omega
    subst m
    simpa using hcard.symm.trans_lt hP
  have hc : ∑ t : Fin m, √(3 * ((Q t).card : ℝ) * log P) ≤
      √(m : ℝ) * √(3 * (P : ℝ) * log P) := by
    have h := sum_sqrt_mul_sqrt_le (s := (univ : Finset (Fin m)))
      (f := fun _ => (1 : ℝ)) (g := fun t => 3 * ((Q t).card : ℝ) * log P)
      (fun _ => zero_le_one) (fun _ => by positivity)
    simpa only [sqrt_one, one_mul, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_one, ← sum_mul, ← mul_sum, hcards] using h
  have hr : √((P : ℝ) ^ (1 - b)) * √(3 * (P : ℝ) * log P) =
      (P : ℝ) * √(3 * (P : ℝ) ^ (-b) * log P) := by
    calc
      _ = √((P : ℝ) ^ (1 - b) * (3 * (P : ℝ) * log P)) := (sqrt_mul (by positivity) _).symm
      _ = √((P : ℝ) ^ 2 * (3 * (P : ℝ) ^ (-b) * log P)) := by
        congr 1
        rw [Real.rpow_sub hPr, Real.rpow_one, Real.rpow_neg hPr.le]
        ring
      _ = _ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hPr.le]
  calc
    _ ≤ ∑ t, (√(3 * (Q t).card * log P)
      + ((Q t).card : ℝ) / (P : ℝ) * √(3 * (P : ℝ) * log P)) := sum_le_sum (fun t _ => herr t)
    _ = (∑ t : Fin m, √(3 * ((Q t).card : ℝ) * log P)) + √(3 * (P : ℝ) * log P) := by
      rw [sum_add_distrib, ← sum_mul, ← sum_div, hcards, div_self hPr.ne', one_mul]
    _ ≤ 2 * (√(m : ℝ) * √(3 * (P : ℝ) * log P)) := by
      have hroot : (1 : ℝ) ≤ √(m : ℝ) := one_le_sqrt.mpr hm
      have h₁ := mul_le_mul_of_nonneg_right hroot
        (sqrt_nonneg (3 * (P : ℝ) * log P))
      linarith
    _ ≤ 2 * (√((P : ℝ) ^ (1 - b)) * √(3 * (P : ℝ) * log P)) := by
      gcongr
    _ = _ := by rw [hr]; ring

end OMA.E138Partition

open Finset Real
open scoped BigOperators

namespace OMA.E138Partition

/-- The number of cells allowed by the cyclic partition fits the smaller interval budget. -/
theorem restrict_budget {N P m : ℕ} {η b : ℝ} (hN : 0 < N)
    (hPN : P ≤ 4 * N) (hpower : 2 < (N : ℝ) ^ η) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hm : (m : ℝ) ≤ (P : ℝ) ^ (1 - b)) (hbudget : 8 * (N : ℝ) ^ (1 + η - b) ≤ η * N) :
    (m : ℝ) * ((N : ℝ) ^ η + 1) ≤ η * N := by
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hN
  have hP : (P : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hPN
  have hpow : (P : ℝ) ^ (1 - b) ≤ 4 * (N : ℝ) ^ (1 - b) := calc
    _ ≤ (4 * (N : ℝ)) ^ (1 - b) := Real.rpow_le_rpow (Nat.cast_nonneg _) hP (by linarith)
    _ = (4 : ℝ) ^ (1 - b) * (N : ℝ) ^ (1 - b) := Real.mul_rpow (by norm_num) hNr.le
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hNr.le _)
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith : 1 - b ≤ 1)).trans_eq (Real.rpow_one 4)
  calc
    _ ≤ (4 * (N : ℝ) ^ (1 - b)) * (2 * (N : ℝ) ^ η) :=
      mul_le_mul (hm.trans hpow) (by linarith) (by positivity) (by positivity)
    _ = 8 * (N : ℝ) ^ (1 + η - b) := by
      rw [show 1 + η - b = (1 - b) + η by ring, Real.rpow_add hNr]
      ring
    _ ≤ _ := hbudget

theorem sum_abs_transfer {ι : Type*} [Fintype ι] (orig near : ι → ℝ) (X Y : ℝ)
    (hnear : X ≤ ∑ t, |near t|) (herr : ∑ t, |near t - orig t| ≤ Y) :
    X - Y ≤ ∑ t, |orig t| := by
  have h : ∑ t, |near t| ≤ (∑ t, |orig t|) + ∑ t, |near t - orig t| := by
    rw [← sum_add_distrib]
    apply sum_le_sum
    intro t _
    calc |near t| = |orig t + (near t - orig t)| := by congr 1; ring
    _ ≤ _ := abs_add_le _ _
  linarith

end OMA.E138Partition

namespace Erdos138

private lemma half_le_mul_log_of_two_lt_rpow {N η : ℝ}
    (hN : 0 < N) (hpower : 2 < N ^ η) : 1 / 2 ≤ η * Real.log N := by
  have hlog_two : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < (2 : ℝ)⁻¹ by norm_num)
    rw [Real.log_inv] at h
    norm_num at h
    linarith only [h]
  have hlog := Real.strictMonoOn_log (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show N ^ η ∈ Set.Ioi 0 from lt_trans (by norm_num) hpower) hpower
  rw [Real.log_rpow hN] at hlog
  exact hlog_two.trans hlog.le

private lemma cell_bound {N η b : ℝ} (hN : 0 < N) (hη : 0 < η)
    (hb : 0 < b) (hb_small : b ≤ 1 / 1048576) (hη_sq : η ≤ b ^ 2)
    (hη_half : 2 * η ≤ b) (hlog : 1 / 2 ≤ η * Real.log N) :
    8 * N ^ (1 + η - b) ≤ η * N := by
  let L := Real.log N
  let t := L * (b - η)
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right (by linarith only [hlog]) hη
  have ht_lower : L * (b / 2) ≤ t :=
    mul_le_mul_of_nonneg_left (by linarith only [hη_half]) hL
  have ht : 0 ≤ t := (mul_nonneg hL (by positivity)).trans ht_lower
  -- The scale of t gives both 768 ≤ t and 1 ≤ 16 * η * t².
  have hb_le : b ≤ 4 * η * t := by
    nlinarith only [mul_le_mul_of_nonneg_right hlog hb.le,
      mul_le_mul_of_nonneg_left ht_lower hη.le]
  have hone_le : 1 ≤ 4 * b * t := by
    nlinarith only [hlog, mul_le_mul_of_nonneg_right hη_sq hL,
      mul_le_mul_of_nonneg_left ht_lower hb.le]
  have ht_large : 768 ≤ t := by
    have hb_four : 4 * b ≤ 1 / 262144 := by linarith only [hb_small]
    linarith only [hone_le, mul_le_mul_of_nonneg_right hb_four ht]
  have ht_sq : 1 ≤ 16 * η * t ^ 2 := by
    nlinarith only [hone_le,
      mul_le_mul_of_nonneg_right hb_le (show 0 ≤ 4 * t by positivity)]
  have hexp : 128 * t ^ 2 ≤ Real.exp t := by
    have hseries := Real.pow_div_factorial_le_exp t ht 3
    norm_num at hseries
    nlinarith only [hseries, mul_le_mul_of_nonneg_right ht_large (sq_nonneg t)]
  have hcell : 8 ≤ η * Real.exp t := by
    nlinarith only [ht_sq, mul_le_mul_of_nonneg_left hexp hη.le]
  have hpower : N ^ (1 + η - b) = N * (Real.exp t)⁻¹ := by
    rw [show 1 + η - b = 1 + -(b - η) by ring, Real.rpow_add hN, Real.rpow_one,
      Real.rpow_def_of_pos hN, mul_neg, Real.exp_neg]
  have hquot : 8 / Real.exp t ≤ η :=
    (div_le_iff₀ (Real.exp_pos t)).2 hcell
  rw [hpower]
  calc
    8 * (N * (Real.exp t)⁻¹) = (8 / Real.exp t) * N := by rw [div_eq_mul_inv]; ring
    _ ≤ η * N := mul_le_mul_of_nonneg_right hquot hN.le

private lemma discrepancy_bound {P η b : ℝ} (hP : 0 < P) (hη : 0 < η)
    (hb : 0 < b) (hb_small : b ≤ 1 / 1048576) (hη_sq : η ≤ b ^ 2)
    (hlog : 1 / 2 ≤ η * Real.log P) :
    2 * P * Real.sqrt (3 * P ^ (-b) * Real.log P) ≤ b * P / 2 := by
  let L := Real.log P
  let t := L * b
  have hL : 0 ≤ L := nonneg_of_mul_nonneg_right (by linarith only [hlog]) hη
  have ht : 0 ≤ t := mul_nonneg hL hb.le
  have hone_le : 1 ≤ 2 * b * t := by
    dsimp [t]
    nlinarith only [hlog, mul_le_mul_of_nonneg_right hη_sq hL]
  have ht_large : 46080 ≤ t := by
    have hb_two : 2 * b ≤ 1 / 524288 := by linarith only [hb_small]
    linarith only [hone_le, mul_le_mul_of_nonneg_right hb_two ht]
  have hexp : 384 * t ^ 4 ≤ Real.exp t := by
    have hseries := Real.pow_div_factorial_le_exp t ht 5
    norm_num at hseries
    nlinarith only [hseries,
      mul_le_mul_of_nonneg_right ht_large (show 0 ≤ t ^ 4 by positivity)]
  -- Use 1 ≤ 2 * b * t to bound L and absorb the b² factor.
  have hL_le : L ≤ 2 * t ^ 2 := by
    calc
      L = 1 * L := (one_mul L).symm
      _ ≤ (2 * b * t) * L := mul_le_mul_of_nonneg_right hone_le hL
      _ = 2 * t ^ 2 := by dsimp [t]; ring
  have hone_sq : 1 ≤ 4 * b ^ 2 * t ^ 2 := by
    nlinarith only [hone_le, sq_nonneg (2 * b * t - 1)]
  have hscaled : 48 * L ≤ b ^ 2 * Real.exp t := by
    calc
      48 * L ≤ 96 * t ^ 2 := by linarith only [hL_le]
      _ ≤ b ^ 2 * (384 * t ^ 4) := by
        nlinarith only [mul_le_mul_of_nonneg_right hone_sq
          (show 0 ≤ 96 * t ^ 2 by positivity)]
      _ ≤ b ^ 2 * Real.exp t := mul_le_mul_of_nonneg_left hexp (sq_nonneg b)
  have hpower : P ^ (-b) = (Real.exp t)⁻¹ := by
    rw [Real.rpow_def_of_pos hP, mul_neg, Real.exp_neg]
  have hradicand : 3 * P ^ (-b) * Real.log P ≤ (b / 4) ^ 2 := by
    rw [hpower]
    calc
      3 * (Real.exp t)⁻¹ * Real.log P = (3 * L) / Real.exp t := by
        dsimp [L]
        rw [div_eq_mul_inv]
        ring
      _ ≤ (b / 4) ^ 2 := (div_le_iff₀ (Real.exp_pos t)).2 (by
        nlinarith only [hscaled])
  have hsqrt := Real.sqrt_le_iff.mpr ⟨show 0 ≤ b / 4 by positivity, hradicand⟩
  calc
    2 * P * Real.sqrt (3 * P ^ (-b) * Real.log P) ≤ 2 * P * (b / 4) :=
      mul_le_mul_of_nonneg_left hsqrt (by positivity)
    _ = b * P / 2 := by ring

/-- The length, cell, and discrepancy transfer bounds for the Erdős 138 direct H3 route. -/
theorem h3_direct_transfer {N P η b : ℝ}
    (hP_lower : 2 * N < P) (hP_upper : P ≤ 4 * N)
    (hpower : 2 < N ^ η) (hη : 0 < η)
    (hb : 0 < b) (hb_max : b ≤ (2 : ℝ) ^ (-20 : ℤ)) (hb_sqrt : Real.sqrt η ≤ b) :
    4 * η * N ≤ b * P ∧
    8 * N ^ (1 + η - b) ≤ η * N ∧
    2 * P * Real.sqrt (3 * P ^ (-b) * Real.log P) ≤ b * P / 2 := by
  have hN : 0 < N := by linarith only [hP_lower, hP_upper]
  have hNP : N < P := by linarith only [hN, hP_lower]
  have hP := hN.trans hNP
  have hb_small : b ≤ 1 / 1048576 := by
    norm_num at hb_max ⊢
    exact hb_max
  have hη_sq : η ≤ b ^ 2 := (Real.sqrt_le_iff.mp hb_sqrt).2
  have hlogN := half_le_mul_log_of_two_lt_rpow hN hpower
  have hlogP : 1 / 2 ≤ η * Real.log P :=
    hlogN.trans (mul_le_mul_of_nonneg_left (Real.log_le_log hN hNP.le) hη.le)
  have hη_half : 2 * η ≤ b := by
    nlinarith only [hη_sq, mul_le_mul_of_nonneg_right (show b ≤ 1 / 2 by
      linarith only [hb_small]) hb.le]
  refine ⟨?_, cell_bound hN hη hb hb_small hη_sq hη_half hlogN,
    discrepancy_bound hP hη hb hb_small hη_sq hlogP⟩
  calc
    4 * η * N = (2 * η) * (2 * N) := by ring
    _ ≤ b * (2 * N) := mul_le_mul_of_nonneg_right hη_half (by positivity)
    _ ≤ b * P := mul_le_mul_of_nonneg_left hP_lower.le hb.le

end Erdos138

namespace OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3

open Finset Real
open scoped BigOperators Classical
open OMA.E138F OMA.E138Partition

private noncomputable def cubeMean {P : ℕ} [NeZero P] (s : ℕ) (f : ZMod P → ℝ) : ℝ :=
  𝔼 x : ZMod P, 𝔼 h : Fin s → ZMod P,
    ∏ w : Fin s → Bool, f (x + ∑ j, if w j then h j else 0)

private def cell (a d L : ℕ) : Finset ℕ := (range L).image (fun i => a + i * d)

private noncomputable def groupBalanced (P : ℕ) (B : Finset ℕ) (x : ℕ) : ℝ :=
  (if x ∈ B then 1 else 0) - (B.card : ℝ) / P

private noncomputable def intervalBalanced (N : ℕ) (A : Finset ℕ) (x : ℕ) : ℝ :=
  (if x ∈ A then 1 else 0) - (A.card : ℝ) / N * (if x ∈ Icc 1 N then 1 else 0)

private noncomputable def beta (s : ℕ) (α : ℝ) : ℝ := α ^ (2 ^ (2 ^ (s + 9)) : ℕ)

/-- Gowers's quantitative discrepancy partition for a balanced set in a prime
cyclic group. A cube of dimension s corresponds to degree s-1 in Theorem 18.1. -/
def H1 : Prop :=
  ∀ (P s : ℕ) [NeZero P], P.Prime → 3 ≤ s → 2 ^ (2 ^ (2 ^ (2 ^ (s+9)))) ≤ P →
    ∀ (B : Finset ℕ), B ⊆ range P →
    ∀ α : ℝ, 0 < α → α ≤ 1 / 2 →
      α < cubeMean (P := P) s (fun x => groupBalanced P B x.val) →
        ∃ (m : ℕ) (a d L : Fin m → ℕ),
          (∀ t, 0 < d t) ∧ (Set.univ : Set (Fin m)).PairwiseDisjoint
            (fun t => cell (a t) (d t) (L t)) ∧
          univ.biUnion (fun t => cell (a t) (d t) (L t)) = range P ∧
          (m : ℝ) ≤ (P : ℝ) ^ (1 - beta s α) ∧
          beta s α * (P : ℝ) ≤ ∑ t, |∑ x ∈ cell (a t) (d t) (L t), groupBalanced P B x|

/-- Round the interval-balanced function to an indicator on the whole cyclic
group, preserving a quantitative cube lower bound and controlling each
progression sum. The rounding estimate includes the shift of the global mean. -/
def H2 : Prop :=
  ∀ (k N P : ℕ) [NeZero P], 4 ≤ k → 2 ^ (2 ^ (2 ^ (2 ^ (k+8)))) ≤ N →
    P.Prime → 2*N < P → P ≤ 4*N → ∀ A : Finset ℕ, A ⊆ Icc 1 N → N ≤ 2*A.card →
    let s := k - 1
    let τ : ℝ := (1 / (256 * (k : ℝ)^2 * (2 : ℝ)^k)) ^ (2 ^ s)
    let η : ℝ := ((2 : ℝ) ^ (2 ^ (3 * 2 ^ (k+7))))⁻¹
    2 < (N : ℝ)^η →
    (τ / 2)^3 ≤ cubeMean (P := P) s (fun x => intervalBalanced N A x.val) →
    ∃ (B : Finset ℕ) (α : ℝ), B ⊆ range P ∧ 0 < α ∧ α ≤ 1/2 ∧
      α < cubeMean (P := P) s (fun x => groupBalanced P B x.val) ∧
      √η ≤ beta s α ∧ beta s α ≤ (2 : ℝ) ^ (-20 : ℤ) ∧
      ∀ (a d L : ℕ), 0 < d → cell a d L ⊆ range P →
        let Q := cell a d L
        |(∑ x ∈ Q, groupBalanced P B x) - (∑ x ∈ Q, intervalBalanced N A x)| ≤
          √(3 * (Q.card : ℝ) * log P) +
            (Q.card : ℝ) / (P : ℝ) * √(3 * (P : ℝ) * log P)

theorem main : H1 → H2 → OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2.H3 := by
  intro hGowers hRound k N P inst hk hN hp hPNlo hPNhi A hA hAdense δ f D τ η hpow hbias
  classical
  let s := k - 1
  have hs : 3 ≤ s := by dsimp [s]; omega
  have hdim : k - 3 + 2 = s := by dsimp [s]; omega
  have hτ : 0 ≤ τ / 2 := by dsimp [τ]; positivity
  have hcube := cube_lower_bound (k - 3) f (τ / 2) hτ D (fun _ _ => rfl) (by
    have hfilters : (univ.filter (fun t : Fin (k - 3) → ZMod P =>
        ∃ ξ : ZMod P, τ / 2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2)) =
        @Finset.filter _ (fun t : Fin (k - 3) → ZMod P =>
          ∃ ξ : ZMod P, τ / 2 ≤ ‖ZMod.dft (fun x => (D t x : ℂ)) ξ / (P : ℂ)‖ ^ 2)
          (fun _ => Classical.propDecidable _) univ := by
      ext t
      simp only [mem_filter, mem_univ, true_and]
    rw [← hfilters]
    exact hbias)
  change (τ / 2)^3 ≤ cubeMean (P := P) (k - 3 + 2) f at hcube
  rw [hdim] at hcube
  obtain ⟨B, α, hB, hα, hαmax, hBlarge, hβsqrt, hβmax, herr⟩ :=
    hRound k N P hk hN hp hPNlo hPNhi A hA hAdense hpow hcube
  let b := beta s α
  have hb : 0 < b := by dsimp [b, beta]; positivity
  have hbmax : b ≤ (2 : ℝ) ^ (-20 : ℤ) := hβmax
  have hbsqrt : √η ≤ b := hβsqrt
  have hbsmall : b ≤ 1 / 1048576 := by
    norm_num at hbmax ⊢
    exact hbmax
  have hb1 : b ≤ 1 := by linarith
  have hP : 0 < P := hp.pos
  have hNpos : 0 < N := by omega
  have hη : 0 < η := by dsimp [η]; positivity
  have hNr : 0 < (N : ℝ) := by exact_mod_cast hNpos
  have hPlo : 2 * (N : ℝ) < (P : ℝ) := by exact_mod_cast hPNlo
  have hPhi : (P : ℝ) ≤ 4 * N := by exact_mod_cast hPNhi
  obtain ⟨_, hbudget, herror⟩ :=
    Erdos138.h3_direct_transfer hPlo hPhi hpow hη hb hbmax hbsqrt
  have hs9 : s + 9 = k + 8 := by dsimp [s]; omega
  have hPlarge : 2 ^ (2 ^ (2 ^ (2 ^ (s+9)))) ≤ P := by rw [hs9]; exact hN.trans (by omega)
  obtain ⟨m, a, d, L, hd, hdis, hcover, hsmall, hlarge⟩ :=
    hGowers P s hp hs hPlarge B hB α hα hαmax hBlarge
  let Q (t : Fin m) := cell (a t) (d t) (L t)
  have hQrange (t : Fin m) : Q t ⊆ range P :=
    hcover ▸ subset_biUnion_of_mem Q (mem_univ t)
  have hcard : ∑ t, (Q t).card = P := by
    rw [← card_biUnion, hcover, card_range]
    simpa only [coe_univ] using hdis
  let g (t : Fin m) := ∑ x ∈ Q t, groupBalanced P B x
  let v (t : Fin m) := ∑ x ∈ Q t, intervalBalanced N A x
  have htotal := total_rounding_error hP hsmall Q hcard (fun t => g t - v t)
    (fun t => herr (a t) (d t) (L t) (hd t) (hQrange t))
  have hdiff := sum_abs_transfer v g (b * P) (b * P / 2) hlarge (htotal.trans herror)
  have hηsq : η ≤ b ^ 2 := (Real.sqrt_le_iff.mp hbsqrt).2
  have hηβ : 4 * η ≤ b := by
    nlinarith only [hηsq, mul_le_mul_of_nonneg_right (show b ≤ 1/4 by linarith) hb.le]
  have hgoal : 4 * η * (N : ℝ) ≤ b * P - b * P / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hηβ hNr.le
    have hmul' := mul_le_mul_of_nonneg_left hPlo.le hb.le
    linarith only [hmul, hmul']
  have hcoverI : Icc 1 N ⊆ univ.biUnion Q := by
    rw [hcover]
    intro x hx
    exact mem_range.mpr (by have := (mem_Icc.mp hx).2; omega)
  obtain ⟨a', L', hdis', hcover', hsums⟩ :=
    restrict_partition a d L hd Q (fun _ => rfl) hdis hcoverI (intervalBalanced N A) (by
      intro x hx
      have hxA : x ∉ A := fun ha => hx (hA ha)
      simp [intervalBalanced, hx, hxA])
  let R (t : Fin m) := cell (a' t) (d t) (L' t)
  refine ⟨m, a', d, L', hd, hdis', hcover',
    restrict_budget hNpos hPNhi hpow hb.le hb1 hsmall hbudget, ?_⟩
  have hrepr (t : Fin m) : v t = ((A ∩ R t).card : ℝ) - δ * (L' t : ℝ) := by
    rw [show v t = ∑ x ∈ R t, intervalBalanced N A x from (hsums t).symm]
    have hsub : R t ⊆ Icc 1 N := hcover' ▸ subset_biUnion_of_mem R (mem_univ t)
    have hc : (R t).card = L' t := by
      change ((range (L' t)).image (fun j => a' t + j * d t)).card = L' t
      rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right (hd t) (Nat.add_left_cancel h)), card_range]
    unfold intervalBalanced
    rw [balanced_sum A (R t) hsub, hc]
  change 4 * η * (N : ℝ) ≤ ∑ t, |((A ∩ R t).card : ℝ) - δ * (L' t : ℝ)|
  simpa only [hrepr] using hgoal.trans hdiff

end OMA.R_Erdos138_erdos_138_variants_upper_R1_H2_R2_H3_R3

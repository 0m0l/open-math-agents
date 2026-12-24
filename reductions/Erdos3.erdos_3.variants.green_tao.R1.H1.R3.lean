import OMAReductions.R_Erdos3_erdos_3_variants_green_tao_R1
import Mathlib

/-!
Green and Tao, New bounds for Szemeredi's theorem, III, https://arxiv.org/abs/1705.01703

The recurrence estimate follows from two statements about ONE local cell, that is, one shifted Bohr
set `n + B S r` with one structured function `g = F ∘ X`:
* `H1`: if `g` has the wrong mean or the wrong count of progressions on the cell, the cell splits
  into smaller cells with smaller energy (local form of Theorem 6.6; needs the local inverse `U³`
  theorem);
* `H2`: if the count for `g` is below the fourth power of its mean, the cell splits into smaller
  cells with smaller quadratic dimension (local form of Theorem 6.7; equidistribution only).
This file proves the rest: the averages over the labels, the weight of the bad labels, Jensen's
inequality for the fourth power, the regular distributions on Bohr sets, the volume and thickness
bounds, the initial approximant, the transfer to the given set, and the end of the iteration.

Local names in the hypotheses:
* `B S r` is the Bohr set with frequencies `S` and radius `r`; `P S r` is the regular probability
  distribution on it (Definition 4.3 of the paper).
* `A` is the mean over the start of a progression and `L` is the count of four-term progressions.
* `Q k d r n S g` says that `g` is a structured function of quadratic dimension `d` on the cell,
  with the rank, radius and volume bounds that `k` steps allow. Here `F` is 1-bounded, periodic and
  1-Lipschitz on the dilated torus `∏ i < d, ℝ / l i ℤ`, and `X` is locally quadratic modulo that
  lattice.
-/

-- Credit: @bigdegenenergy
-- The lemmas on sums of squares, Bohr volume, small primes, fourth powers and the count in the
-- termination argument are from Erdos3.erdos_3.variants.green_tao.R1.H1.R1 by @AmitPinchasi.

open Filter Real
open scoped BigOperators

namespace OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R3

/-- Bad approximation on one cell gives cells with smaller energy (local form of Green-Tao 2017,
Theorem 6.6). Each constant is large in terms of the constants before it. -/
def H1 : Prop :=
  ∀ᶠ C₂ : ℕ in atTop, ∀ᶠ C₃ : ℕ in atTop, ∀ᶠ C₄ : ℕ in atTop, ∀ᶠ C₅ : ℕ in atTop,
  ∀ (p : ℕ) [Fact p.Prime] (η : ℝ) (f : ZMod p → ℝ), 0 < η → η ≤ 1 / 10 →
  exp ((η ^ (3 * C₅))⁻¹) ≤ p → (∀ x, |f x| ≤ 1) →
  let B := fun (S : Finset (ZMod p)) (r : ℝ) => {a : ZMod p | ∀ s ∈ S, |((a * s).valMinAbs : ℝ)| / p < r}
  let P := fun S r a => 2 * ∫ t in (1 / 2 : ℝ)..1, (B S (t * r)).indicator (fun _ => ((B S (t * r)).ncard : ℝ)⁻¹) a
  let A := fun S r n (G : ZMod p → ℝ) => ∑ a, P S (r / 2) (a - n) * G a
  let L := fun S r n (G : ZMod p → ℝ) => ∑ a, ∑ u, P S (r / 2) (a - n) *
  P S (exp (-(η ^ C₄)⁻¹) * r) u * (G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u))
  let Q := fun (k d : ℕ) (r : ℝ) (n : ZMod p) (S : Finset (ZMod p)) (g : ZMod p → ℝ) =>
  (∃ s ∈ S, s ≠ 0) ∧ S.card ≤ 1 + k * (η ^ C₂)⁻¹ ∧ exp (-(k * (η ^ C₅)⁻¹)) ≤ r ∧ r ≤ 1 ∧
  ∃ (l : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (X : ZMod p → ℕ → ℝ), (∀ i, 1 ≤ l i) ∧
  ∏ i ∈ Finset.range d, l i ≤ exp (k * (η ^ C₃)⁻¹) ∧ (∀ x, |F x| ≤ 1) ∧
  (∀ x y (z : ℕ → ℤ), |F x - F y| ≤ √(∑ i ∈ Finset.range d, (x i - y i - z i * l i) ^ 2)) ∧
  (∀ a, g a = F (X a)) ∧ ∀ a (h : Fin 3 → ZMod p),
  (∀ J : Finset (Fin 3), a + ∑ j ∈ J, h j - n ∈ B S r) →
  ∀ i < d, ∃ z : ℤ, ∑ J : Finset (Fin 3), (-1) ^ J.card * X (a + ∑ j ∈ J, h j) i = z * l i
  ∀ (k d : ℕ) r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → d ≤ k → Q k d r n S g →
  (η / 2 < |A S r n g - A S r n f| ∨ η / 2 < |L S r n g - L S r n f|) →
  ∃ (m : ℕ) (w r' : Fin m → ℝ) (n' : Fin m → ZMod p) (S' : Fin m → Finset (ZMod p))
  (g' : Fin m → ZMod p → ℝ), ∑ c, w c = 1 ∧
  |∑ c, w c * A (S' c) (r' c) (n' c) f - A S r n f| ≤ η ^ C₃ ∧
  ∑ c, w c * A (S' c) (r' c) (n' c) (fun a => (f a - g' c a) ^ 2) ≤
  A S r n (fun a => (f a - g a) ^ 2) + -(η ^ C₂ / η ^ 2) ∧
  ∀ c, 0 < w c ∧ ∃ d' ≤ d + 1, Q (k + 1) d' (r' c) (n' c) (S' c) (g' c)

/-- Failure of Khintchine-type recurrence for the structured function on one cell gives cells of
smaller quadratic dimension (local form of Green-Tao 2017, Theorem 6.7). -/
def H2 : Prop :=
  ∀ᶠ C₂ : ℕ in atTop, ∀ᶠ C₃ : ℕ in atTop, ∀ᶠ C₄ : ℕ in atTop, ∀ᶠ C₅ : ℕ in atTop,
  ∀ (p : ℕ) [Fact p.Prime] (η : ℝ) (f : ZMod p → ℝ), 0 < η → η ≤ 1 / 10 →
  exp ((η ^ (3 * C₅))⁻¹) ≤ p → (∀ x, |f x| ≤ 1) →
  let B := fun (S : Finset (ZMod p)) (r : ℝ) => {a : ZMod p | ∀ s ∈ S, |((a * s).valMinAbs : ℝ)| / p < r}
  let P := fun S r a => 2 * ∫ t in (1 / 2 : ℝ)..1, (B S (t * r)).indicator (fun _ => ((B S (t * r)).ncard : ℝ)⁻¹) a
  let A := fun S r n (G : ZMod p → ℝ) => ∑ a, P S (r / 2) (a - n) * G a
  let L := fun S r n (G : ZMod p → ℝ) => ∑ a, ∑ u, P S (r / 2) (a - n) *
  P S (exp (-(η ^ C₄)⁻¹) * r) u * (G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u))
  let Q := fun (k d : ℕ) (r : ℝ) (n : ZMod p) (S : Finset (ZMod p)) (g : ZMod p → ℝ) =>
  (∃ s ∈ S, s ≠ 0) ∧ S.card ≤ 1 + k * (η ^ C₂)⁻¹ ∧ exp (-(k * (η ^ C₅)⁻¹)) ≤ r ∧ r ≤ 1 ∧
  ∃ (l : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (X : ZMod p → ℕ → ℝ), (∀ i, 1 ≤ l i) ∧
  ∏ i ∈ Finset.range d, l i ≤ exp (k * (η ^ C₃)⁻¹) ∧ (∀ x, |F x| ≤ 1) ∧
  (∀ x y (z : ℕ → ℤ), |F x - F y| ≤ √(∑ i ∈ Finset.range d, (x i - y i - z i * l i) ^ 2)) ∧
  (∀ a, g a = F (X a)) ∧ ∀ a (h : Fin 3 → ZMod p),
  (∀ J : Finset (Fin 3), a + ∑ j ∈ J, h j - n ∈ B S r) →
  ∀ i < d, ∃ z : ℤ, ∑ J : Finset (Fin 3), (-1) ^ J.card * X (a + ∑ j ∈ J, h j) i = z * l i
  ∀ (k d : ℕ) r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → d ≤ k → Q k d r n S g →
  L S r n g < A S r n g ^ 4 - η / 2 →
  ∃ (m : ℕ) (w r' : Fin m → ℝ) (n' : Fin m → ZMod p) (S' : Fin m → Finset (ZMod p))
  (g' : Fin m → ZMod p → ℝ), ∑ c, w c = 1 ∧
  |∑ c, w c * A (S' c) (r' c) (n' c) f - A S r n f| ≤ η ^ C₃ ∧
  ∑ c, w c * A (S' c) (r' c) (n' c) (fun a => (f a - g' c a) ^ 2) ≤
  A S r n (fun a => (f a - g a) ^ 2) + η ^ (3 * C₂) ∧
  ∀ c, 0 < w c ∧ ∃ d' < d, Q (k + 1) d' (r' c) (n' c) (S' c) (g' c)

section Glue

private lemma sum_sq_ge_sq_sum {ι : Type*} (U : Finset ι) (c : ι → ℕ) :
    (∑ i ∈ U, c i) ^ 2 ≤ U.card * ∑ i ∈ U, (c i) ^ 2 := by
  classical
  induction U using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.card_insert_of_notMem ha]
    set S := ∑ i ∈ s, c i
    set Q := ∑ i ∈ s, (c i) ^ 2
    set m := s.card
    rcases Nat.eq_zero_or_pos m with hm0 | hmpos
    · have hs_emp : s = ∅ := Finset.card_eq_zero.mp hm0
      have hS0 : S = 0 := by simp [S, hs_emp]
      have hQ0 : Q = 0 := by simp [Q, hs_emp]
      rw [hm0, hS0, hQ0]
      ring_nf
      exact le_rfl
    · zify at ih ⊢
      have hsq : 0 ≤ ((m : ℤ) * (c a : ℤ) - (S : ℤ)) ^ 2 := sq_nonneg _
      nlinarith

private theorem bohr_card_lower (p K : ℕ) [Fact p.Prime] (_hK : 1 ≤ K) (S : Finset (ZMod p)) :
    by classical exact p ≤ K ^ S.card * (Finset.univ.filter (fun d : ZMod p => ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)).card := by
  classical
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < p := hp.pos
  have _ : NeZero K := ⟨by omega⟩
  let box : ZMod p → (S → Fin K) := fun x s =>
    ⟨((s.1 * x).val * K) / p,
      Nat.div_lt_of_lt_mul (by
        have hlt : (s.1 * x).val < p := ZMod.val_lt (s.1 * x)
        nlinarith)⟩
  let B := Finset.univ.filter (fun d : ZMod p => ∀ s ∈ S, (s * d).val * K < p ∨ (p - (s * d).val) * K < p)
  have hdiff_bohr : ∀ x y : ZMod p, box x = box y → x - y ∈ B := by
    intro x y hxy
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s hs => ?_⟩
    have hbox_s : ((box x ⟨s, hs⟩).val : ℕ) = (box y ⟨s, hs⟩).val :=
      congrArg Fin.val (congrFun hxy ⟨s, hs⟩)
    dsimp [box] at hbox_s
    set u := (s * x).val
    set v := (s * y).val
    set w := (s * (x - y)).val
    have hu_lt : u < p := ZMod.val_lt _
    have hv_lt : v < p := ZMod.val_lt _
    have hw_lt : w < p := ZMod.val_lt _
    have hu_div := Nat.div_add_mod (u * K) p
    have hv_div := Nat.div_add_mod (v * K) p
    rw [hbox_s] at hu_div
    set qb := p * (v * K / p)
    have hu_mod : (u * K) % p < p := Nat.mod_lt _ hp_pos
    have hv_mod : (v * K) % p < p := Nat.mod_lt _ hp_pos
    have hcast : ((w + v : ℕ) : ZMod p) = (u : ZMod p) := by
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      ring
    have hmod_eq : (w + v) % p = u := by
      have hval := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast, ZMod.val_natCast_of_lt hu_lt] at hval
    have hwv_div := Nat.div_add_mod (w + v) p
    have hq_le : (w + v) / p ≤ 1 := by
      have : w + v < p * 2 := by omega
      exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul this)
    rcases Nat.eq_zero_or_pos ((w + v) / p) with hq0 | hqpos
    · rw [hq0, mul_zero, zero_add, hmod_eq] at hwv_div
      left
      have hwK : w * K + v * K = u * K := by
        calc
          w * K + v * K = (w + v) * K := (Nat.add_mul w v K).symm
          _ = u * K := by rw [hwv_div]
      omega
    · have hq1 : (w + v) / p = 1 := by omega
      rw [hq1, mul_one, hmod_eq] at hwv_div
      right
      have hpw : p - w = v - u := by omega
      have hsub : (p - w) * K + u * K = v * K := by
        rw [hpw, ← Nat.add_mul, Nat.sub_add_cancel (by omega)]
      omega
  let P := (Finset.univ ×ˢ Finset.univ).filter (fun xy : ZMod p × ZMod p => box xy.1 = box xy.2)
  have hP_upper : P.card ≤ p * B.card := by
    let f_map : ZMod p × ZMod p → ZMod p × ZMod p := fun xy => (xy.1, xy.1 - xy.2)
    have hinj : ∀ a ∈ P, ∀ b ∈ P, f_map a = f_map b → a = b := by
      intro ⟨x₁, y₁⟩ _ ⟨x₂, y₂⟩ _ heq
      dsimp [f_map] at heq
      have hx : x₁ = x₂ := Prod.mk.inj heq |>.1
      have hd : x₁ - y₁ = x₂ - y₂ := Prod.mk.inj heq |>.2
      subst hx
      have hy : y₁ = y₂ := by
        calc
          y₁ = x₁ - (x₁ - y₁) := by ring
          _ = x₁ - (x₁ - y₂) := by rw [hd]
          _ = y₂ := by ring
      rw [hy]
    have hsub : P.image f_map ⊆ Finset.univ ×ˢ B := by
      intro z hz
      obtain ⟨⟨x, y⟩, hxyP, rfl⟩ := Finset.mem_image.mp hz
      have hbox := (Finset.mem_filter.mp hxyP).2
      exact Finset.mem_product.mpr ⟨Finset.mem_univ x, hdiff_bohr x y hbox⟩
    calc
      P.card = (P.image f_map).card := (Finset.card_image_iff.mpr hinj).symm
      _ ≤ (Finset.univ ×ˢ B).card := Finset.card_le_card hsub
      _ = p * B.card := by simp [ZMod.card p]
  let U_boxes : Finset (S → Fin K) := Finset.univ
  have hU_card : U_boxes.card = K ^ S.card := by
    simp [U_boxes]
  let fib : (S → Fin K) → Finset (ZMod p) := fun b => Finset.univ.filter (fun x => box x = b)
  have hsum_fib : ∑ b ∈ U_boxes, (fib b).card = p := by
    have hbij : ∑ b ∈ U_boxes, (fib b).card = (Finset.univ : Finset (ZMod p)).card := by
      simp only [fib, Finset.card_eq_sum_ones]
      rw [Finset.sum_fiberwise_of_maps_to (fun _ _ => Finset.mem_univ _)]
    simpa [ZMod.card p] using hbij
  have hP_fib : ∑ b ∈ U_boxes, (fib b).card ^ 2 = P.card := by
    have hprod_fib : ∀ b : S → Fin K, (fib b).card ^ 2 = (fib b ×ˢ fib b).card := by
      intro b
      rw [Finset.card_product, sq]
    simp_rw [hprod_fib]
    rw [← Finset.card_biUnion]
    · congr 1
      ext ⟨x, y⟩
      simp only [P, fib, U_boxes, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_filter]
      exact ⟨fun ⟨b, hb1, hb2⟩ => hb1.trans hb2.symm, fun h => ⟨box x, rfl, h.symm⟩⟩
    · intro b₁ _ b₂ _ hne
      refine Finset.disjoint_left.mpr (fun z hz₁ hz₂ => ?_)
      rcases z with ⟨x, y⟩
      have hx₁ : box x = b₁ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₁).1).2
      have hx₂ : box x = b₂ := (Finset.mem_filter.mp (Finset.mem_product.mp hz₂).1).2
      exact hne (hx₁.symm.trans hx₂)
  have hcs := sum_sq_ge_sq_sum U_boxes (fun b => (fib b).card)
  rw [hsum_fib, hU_card, hP_fib] at hcs
  have hmul : p * p ≤ p * (K ^ S.card * B.card) := by
    calc
      p * p = p ^ 2 := (sq p).symm
      _ ≤ K ^ S.card * P.card := hcs
      _ ≤ K ^ S.card * (p * B.card) := Nat.mul_le_mul_left _ hP_upper
      _ = p * (K ^ S.card * B.card) := by ring
  exact Nat.le_of_mul_le_mul_left hmul hp_pos

private theorem small_prime_witness (p : ℕ) [Fact p.Prime] {C ε X : ℝ}
    (hC1 : 1 ≤ C) (hε : 0 < ε) (hpX : (p : ℝ) ≤ X) (A : Finset (ZMod p)) :
    ∃ w : ZMod p × ZMod p → ℝ,
      (∀ z, 0 ≤ w z) ∧ (∑ z, w z) = 1 ∧
      ((A.card : ℝ) / p) ^ 4 ≤ C * ε +
        (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧
          z.1 + 3 * z.2 ∈ A then w z else 0) ∧
      (∑ z, if z.2 = 0 then w z else 0) ≤ C * X / p := by
  have hp : p.Prime := Fact.out
  have hp_pos : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  let w : ZMod p × ZMod p → ℝ := fun z => if z.2 = 0 then (1 : ℝ) / p else 0
  have hw_nn : ∀ z, 0 ≤ w z := by
    intro z
    dsimp [w]
    split_ifs
    · positivity
    · exact le_rfl
  have hw_sum : (∑ z, w z) = 1 := by
    rw [Fintype.sum_prod_type]
    have hinner : ∀ x : ZMod p, (∑ r : ZMod p, w (x, r)) = (1 : ℝ) / p := by
      intro x
      simp [w]
    simp_rw [hinner]
    simp [ZMod.card p, hp_pos.ne']
  refine ⟨w, hw_nn, hw_sum, ?_, ?_⟩
  · have hap_sum : (∑ z : ZMod p × ZMod p,
        if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A then w z else 0) =
        (A.card : ℝ) / p := by
      rw [Fintype.sum_prod_type]
      have hrow : ∀ x : ZMod p,
          (∑ r : ZMod p,
            if x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A ∧ x + 3 * r ∈ A then w (x, r) else 0) =
            if x ∈ A then (1 : ℝ) / p else 0 := by
        intro x
        have hcongr : ∀ r : ZMod p,
            (if x ∈ A ∧ x + r ∈ A ∧ x + 2 * r ∈ A ∧ x + 3 * r ∈ A then w (x, r) else 0) =
            if r = 0 then (if x ∈ A then (1 : ℝ) / p else 0) else 0 := by
          intro r
          by_cases hr : r = 0
          · subst hr
            by_cases hx : x ∈ A <;> simp [w, hx]
          · simp [w, hr]
        simp_rw [hcongr]
        simp
      simp_rw [hrow]
      rw [← Finset.sum_filter]
      have hfilt : (Finset.univ.filter (fun x : ZMod p => x ∈ A)) = A := by
        ext x
        simp
      rw [hfilt]
      simp [div_eq_mul_inv]
    rw [hap_sum]
    set α := (A.card : ℝ) / p
    have hα0 : 0 ≤ α := by positivity
    have hcard_le : A.card ≤ p := by
      have := A.card_le_univ
      simpa [ZMod.card p] using this
    have hα1 : α ≤ 1 := (div_le_one hp_pos).mpr (by exact_mod_cast hcard_le)
    have hpow4 : α ^ 4 ≤ α := by
      have hp3 : α ^ 3 ≤ 1 := pow_le_one₀ hα0 hα1
      calc
        α ^ 4 = α * α ^ 3 := by ring
        _ ≤ α * 1 := mul_le_mul_of_nonneg_left hp3 hα0
        _ = α := mul_one α
    have hCε : 0 ≤ C * ε := by nlinarith
    linarith
  · have hdiag : (∑ z : ZMod p × ZMod p, if z.2 = 0 then w z else 0) = 1 := by
      have hcongr : ∀ z : ZMod p × ZMod p, (if z.2 = 0 then w z else 0) = w z := by
        intro z
        by_cases hz : z.2 = 0 <;> simp [w, hz]
      simp_rw [hcongr]
      exact hw_sum
    rw [hdiag, le_div_iff₀ hp_pos, one_mul]
    have hX_pos : 0 ≤ X := le_trans hp_pos.le hpX
    calc
      (p : ℝ) ≤ 1 * X := by linarith
      _ ≤ C * X := mul_le_mul_of_nonneg_right hC1 hX_pos

private lemma pow4_sub_le_four_mul {a b δ : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hdiff : a - b ≤ δ) (hδ0 : 0 ≤ δ) :
    a ^ 4 - b ^ 4 ≤ 4 * δ := by
  by_cases hab : a ≤ b
  · have hle : a ^ 4 ≤ b ^ 4 := pow_le_pow_left₀ ha0 hab 4
    linarith
  · have hba : b ≤ a := le_of_not_ge hab
    have hsub_nn : 0 ≤ a - b := sub_nonneg.mpr hba
    have hfac : a ^ 4 - b ^ 4 = (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) := by ring
    have hsum_le : a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3 ≤ 4 := by
      have ha3 : a ^ 3 ≤ 1 := pow_le_one₀ ha0 ha1
      have ha2 : a ^ 2 ≤ 1 := pow_le_one₀ ha0 ha1
      have hb2 : b ^ 2 ≤ 1 := pow_le_one₀ hb0 hb1
      have hb3 : b ^ 3 ≤ 1 := pow_le_one₀ hb0 hb1
      nlinarith
    rw [hfac]
    calc
      (a - b) * (a ^ 3 + a ^ 2 * b + a * b ^ 2 + b ^ 3) ≤ (a - b) * 4 :=
        mul_le_mul_of_nonneg_left hsum_le hsub_nn
      _ ≤ δ * 4 := mul_le_mul_of_nonneg_right hdiff (by norm_num)
      _ = 4 * δ := by ring

/-- Powers of a parameter `η ≤ 1 / 10`: a numerical factor up to ten costs one power. -/
private lemma inv_pow_absorb {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 10) {a b : ℕ} (hab : a + 1 ≤ b) :
    10 * (η ^ a)⁻¹ ≤ (η ^ b)⁻¹ := by
  have h1 : η ^ b ≤ η ^ (a + 1) := pow_le_pow_of_le_one hη.le (by linarith) hab
  have h2 : (η ^ (a + 1))⁻¹ ≤ (η ^ b)⁻¹ := inv_anti₀ (pow_pos hη b) h1
  refine le_trans ?_ h2
  rw [pow_succ, mul_inv]
  have h3 : 10 ≤ η⁻¹ := by
    rw [le_inv_comm₀ (by norm_num) hη]; linarith
  have h4 : 0 < (η ^ a)⁻¹ := by positivity
  nlinarith

private lemma inv_pow_mono {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 10) {a b : ℕ} (hab : a ≤ b) :
    (η ^ a)⁻¹ ≤ (η ^ b)⁻¹ :=
  inv_anti₀ (pow_pos hη b) (pow_le_pow_of_le_one hη.le (by linarith) hab)

private theorem termination_count {C₂ : ℕ} (hC₂ : 2 ≤ C₂) {η : ℝ}
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 10) {k₀ m q : ℕ} {T : ℝ}
    (hk₀ : k₀ = ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊) (hm_le : m ≤ k₀ + 1)
    (hquad : 2 * (q + (k₀ + 1 - m)) ≤ m * (m + 1)) (hT : 0 ≤ T)
    (hE_final : T ≤ 1 - (m : ℝ) * η ^ C₂ + ((k₀ + 1 - m : ℕ) : ℝ) * η ^ (3 * C₂)) : False := by
  have hηC_pos : 0 < η ^ C₂ := pow_pos hη_pos C₂
  have hη2C_pos : 0 < η ^ (2 * C₂) := pow_pos hη_pos (2 * C₂)
  have hηC_le : η ^ C₂ ≤ 1 / 100 := by
    calc
      η ^ C₂ ≤ (1 / 10 : ℝ) ^ C₂ := pow_le_pow_left₀ hη_pos.le hη_le C₂
      _ ≤ (1 / 10 : ℝ) ^ 2 := by
        have h1 : (1 / 10 : ℝ) ^ C₂ = (1 / 10 : ℝ) ^ 2 * (1 / 10 : ℝ) ^ (C₂ - 2) := by
          rw [← pow_add, show 2 + (C₂ - 2) = C₂ by omega]
        rw [h1]
        exact mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
      _ = 1 / 100 := by norm_num
  have hk₀_gt : 8 * (η ^ (2 * C₂))⁻¹ < (k₀ + 1 : ℕ) := by
    have := Nat.lt_floor_add_one (8 * (η ^ (2 * C₂))⁻¹)
    rw [hk₀]
    exact_mod_cast this
  have h2K_le : 2 * (k₀ + 1) ≤ m * (m + 3) := by
    have : k₀ + 1 = m + (k₀ + 1 - m) := by omega
    nlinarith
  have hm_large : 2 < (m : ℝ) * η ^ C₂ := by
    by_contra hle2
    push Not at hle2
    have h1 : (m : ℝ) * η ^ C₂ ≤ 2 := hle2
    have h2 : ((m : ℝ) + 3) * η ^ C₂ ≤ 2 + 3 * (1 / 100 : ℝ) := by
      have : 3 * η ^ C₂ ≤ 3 * (1 / 100 : ℝ) := by linarith
      linarith
    have hprod : ((m : ℝ) * η ^ C₂) * (((m : ℝ) + 3) * η ^ C₂) ≤ 5 := by
      have hm_nn : 0 ≤ (m : ℝ) * η ^ C₂ := by positivity
      have hm3_nn : 0 ≤ ((m : ℝ) + 3) * η ^ C₂ := by positivity
      nlinarith
    have hprod_eq : ((m : ℝ) * η ^ C₂) * (((m : ℝ) + 3) * η ^ C₂) =
        ((m * (m + 3) : ℕ) : ℝ) * η ^ (2 * C₂) := by
      push_cast
      rw [pow_mul', sq]
      ring
    rw [hprod_eq] at hprod
    have hlow : 16 < ((2 * (k₀ + 1) : ℕ) : ℝ) * η ^ (2 * C₂) := by
      have hmul := mul_lt_mul_of_pos_right hk₀_gt hη2C_pos
      have hcancel : 8 * (η ^ (2 * C₂))⁻¹ * η ^ (2 * C₂) = 8 := by
        field_simp [hη2C_pos.ne']
      rw [hcancel] at hmul
      push_cast at hmul ⊢
      linarith
    have hmono : ((2 * (k₀ + 1) : ℕ) : ℝ) * η ^ (2 * C₂) ≤
        ((m * (m + 3) : ℕ) : ℝ) * η ^ (2 * C₂) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast h2K_le) hη2C_pos.le
    linarith
  have hdrift_lt : ((k₀ + 1 - m : ℕ) : ℝ) * η ^ (3 * C₂) < 1 := by
    have hsub_le : ((k₀ + 1 - m : ℕ) : ℝ) ≤ (k₀ : ℝ) + 1 := by
      have : k₀ + 1 - m ≤ k₀ + 1 := Nat.sub_le _ _
      exact_mod_cast this
    have hk₀_le : (k₀ : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ :=
      hk₀ ▸ Nat.floor_le (by positivity)
    have hη3_pos : 0 < η ^ (3 * C₂) := pow_pos hη_pos (3 * C₂)
    have hpow_split : η ^ (3 * C₂) = η ^ (2 * C₂) * η ^ C₂ := by
      rw [← pow_add, show 2 * C₂ + C₂ = 3 * C₂ by omega]
    calc
      ((k₀ + 1 - m : ℕ) : ℝ) * η ^ (3 * C₂) ≤ (8 * (η ^ (2 * C₂))⁻¹ + 1) * η ^ (3 * C₂) :=
        mul_le_mul_of_nonneg_right (by linarith) hη3_pos.le
      _ = 8 * η ^ C₂ + η ^ (3 * C₂) := by
        rw [hpow_split]
        field_simp [hη2C_pos.ne']
      _ = 8 * η ^ C₂ + (η ^ C₂) ^ 3 := by
        congr 1
        rw [mul_comm 3 C₂, pow_mul]
      _ < 1 := by
        have hc3 : (η ^ C₂) ^ 3 ≤ (1 / 100 : ℝ) ^ 3 :=
          pow_le_pow_left₀ hηC_pos.le hηC_le 3
        norm_num at hc3
        linarith
  linarith

/-- The regular distribution on a Bohr set is a probability measure, and it is thin. -/
private lemma reg_props (p : ℕ) [Fact p.Prime] :
    let B := fun (S : Finset (ZMod p)) (r : ℝ) => {a : ZMod p | ∀ s ∈ S, |((a * s).valMinAbs : ℝ)| / p < r}
    let P := fun S r a => 2 * ∫ t in (1 / 2 : ℝ)..1, (B S (t * r)).indicator (fun _ => ((B S (t * r)).ncard : ℝ)⁻¹) a
    (∀ S r a, 0 ≤ P S r a) ∧ (∀ S r, 0 < r → ∑ a, P S r a = 1) ∧
      ∀ S r a, 0 < r → r ≤ 1 → P S r a ≤ (4 / r) ^ S.card / p := by
  classical
  intro B P
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hmono : ∀ S, Monotone (B S) := fun S r r' h a ha s hs => (ha s hs).trans_le h
  have hzero : ∀ S r, 0 < r → (0 : ZMod p) ∈ B S r := by
    intro S r hr s _
    simpa using hr
  have hcm : ∀ S, Monotone fun r => ((B S r).ncard : ℝ) := by
    intro S r r' h
    exact Nat.cast_le.mpr (Set.ncard_le_ncard (hmono S h) (Set.toFinite _))
  have hone : ∀ S r a, a ∈ B S r → (1 : ℝ) ≤ (B S r).ncard := by
    intro S r a ha
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨a, ha⟩
  let D : Finset (ZMod p) → ℝ → ZMod p → ℝ → ℝ := fun S r a t =>
    (B S (t * r)).indicator (fun _ => ((B S (t * r)).ncard : ℝ)⁻¹) a
  have hPD : ∀ S r a, P S r a = 2 * ∫ t in (1 / 2 : ℝ)..1, D S r a t := fun _ _ _ => rfl
  have hD0 : ∀ S r a t, 0 ≤ D S r a t := fun S r a t =>
    Set.indicator_nonneg (fun _ _ => by positivity) _
  have hD1 : ∀ S r a t, D S r a t ≤ 1 := by
    intro S r a t
    by_cases h : a ∈ B S (t * r)
    · have := inv_le_one_of_one_le₀ (hone S _ a h)
      simpa [D, h] using this
    · simp [D, h]
  have hDi : ∀ S r a, 0 < r → ∀ x y : ℝ,
      IntervalIntegrable (D S r a) MeasureTheory.volume x y := by
    intro S r a hr x y
    have hmul : Monotone fun t : ℝ => t * r := fun s t h => mul_le_mul_of_nonneg_right h hr.le
    have h1 : Measurable fun t : ℝ => if a ∈ B S (t * r) then (1 : ℝ) else 0 := by
      apply Monotone.measurable
      intro s t h
      dsimp only
      by_cases hs : a ∈ B S (s * r)
      · simp [hs, hmono S (hmul h) hs]
      · simp only [hs, if_false]
        split_ifs <;> norm_num
    have h2 : Measurable fun t : ℝ => ((B S (t * r)).ncard : ℝ) :=
      ((hcm S).comp hmul).measurable
    have hm : Measurable (D S r a) := by
      have he : D S r a = fun t => (if a ∈ B S (t * r) then (1 : ℝ) else 0) *
          ((B S (t * r)).ncard : ℝ)⁻¹ := by
        funext t
        by_cases h : a ∈ B S (t * r) <;> simp [D, h]
      rw [he]
      exact h1.mul h2.inv
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun hm.aestronglyMeasurable ?_
    refine Filter.Eventually.of_forall fun t => ?_
    change ‖D S r a t‖ ≤ ‖(1 : ℝ)‖
    rw [Real.norm_of_nonneg (hD0 S r a t), norm_one]
    exact hD1 S r a t
  refine ⟨?_, ?_, ?_⟩
  · intro S r a
    rw [hPD]
    exact mul_nonneg (by norm_num)
      (intervalIntegral.integral_nonneg (by norm_num) fun t _ => hD0 S r a t)
  · intro S r hr
    simp_rw [hPD]
    rw [← Finset.mul_sum, ← intervalIntegral.integral_finsetSum (fun a _ => hDi S r a hr _ _)]
    have h : ∫ t in (1 / 2 : ℝ)..1, ∑ a, D S r a t = ∫ _t in (1 / 2 : ℝ)..1, (1 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le (by norm_num)] at ht
      have hc := hone S _ 0 (hzero S (t * r) (mul_pos (by linarith [ht.1]) hr))
      have hcard : ((Finset.univ.filter fun a => a ∈ B S (t * r)).card : ℝ) =
          (B S (t * r)).ncard := by
        rw [Set.ncard_eq_toFinset_card']
        congr 2
        ext a
        simp
      simp only [D, Set.indicator_apply]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcard]
      exact mul_inv_cancel₀ (by linarith : (0 : ℝ) < (B S (t * r)).ncard).ne'
    rw [h, intervalIntegral.integral_const]
    norm_num
  · intro S r a hr hr1
    have hc := hone S _ 0 (hzero S (r / 2) (half_pos hr))
    have hle : P S r a ≤ ((B S (r / 2)).ncard : ℝ)⁻¹ := by
      have h : ∫ t in (1 / 2 : ℝ)..1, D S r a t ≤
          ∫ _t in (1 / 2 : ℝ)..1, ((B S (r / 2)).ncard : ℝ)⁻¹ := by
        refine intervalIntegral.integral_mono_on (by norm_num) (hDi S r a hr _ _)
          intervalIntegrable_const fun t ht => ?_
        have hle : ((B S (r / 2)).ncard : ℝ) ≤ (B S (t * r)).ncard :=
          hcm S (by nlinarith [ht.1])
        by_cases h : a ∈ B S (t * r)
        · have := inv_anti₀ (by linarith) hle
          simpa [D, h] using this
        · simp [D, h]
      rw [hPD]
      rw [intervalIntegral.integral_const] at h
      norm_num at h ⊢
      linarith
    refine hle.trans ?_
    set ρ := r / 2 with hρdef
    have hρ : 0 < ρ := half_pos hr
    set K := ⌈1 / ρ⌉₊ with hK
    have hinv : 1 ≤ 1 / ρ := (one_le_div hρ).mpr (by linarith)
    have hK1 : 1 / ρ ≤ K := Nat.le_ceil _
    have hK2 : (K : ℝ) ≤ 4 / r := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 1 / ρ)).le
      have h2 : 4 / r = 1 / ρ + 1 / ρ := by rw [hρdef]; field_simp; norm_num
      rw [h2]; linarith
    have hKpos : 1 ≤ K := by
      have : (1 : ℝ) ≤ K := hinv.trans hK1
      exact_mod_cast this
    have hKr : 1 ≤ K * ρ := by
      have := mul_le_mul_of_nonneg_right hK1 hρ.le
      rwa [one_div, inv_mul_cancel₀ hρ.ne'] at this
    have h := bohr_card_lower p K hKpos S
    have hsub : (Finset.univ.filter (fun d : ZMod p => ∀ s ∈ S, (s * d).val * K < p ∨
        (p - (s * d).val) * K < p)).card ≤ (B S ρ).ncard := by
      rw [← Set.ncard_coe_finset]
      refine Set.ncard_le_ncard ?_ (Set.toFinite _)
      intro a ha ξ hξ
      have hx := (Finset.mem_filter.mp (Finset.mem_coe.mp ha)).2 ξ hξ
      rw [mul_comm ξ a] at hx
      have hmin : ((a * ξ).valMinAbs.natAbs) * K < p := by
        rw [ZMod.valMinAbs_natAbs_eq_min]
        rcases hx with hx | hx
        · exact (Nat.mul_le_mul_right K (min_le_left _ _)).trans_lt hx
        · exact (Nat.mul_le_mul_right K (min_le_right _ _)).trans_lt hx
      have hminR : ((a * ξ).valMinAbs.natAbs : ℝ) * K < p := by exact_mod_cast hmin
      rw [Nat.cast_natAbs, Int.cast_abs] at hminR
      rw [div_lt_iff₀ hp]
      calc |((a * ξ).valMinAbs : ℝ)|
          ≤ |((a * ξ).valMinAbs : ℝ)| * (K * ρ) := le_mul_of_one_le_right (abs_nonneg _) hKr
        _ = ρ * (|((a * ξ).valMinAbs : ℝ)| * K) := by ring
        _ < ρ * p := mul_lt_mul_of_pos_left hminR hρ
    have h' : (p : ℝ) ≤ (K : ℝ) ^ S.card * (B S ρ).ncard := by
      exact_mod_cast h.trans (Nat.mul_le_mul_left _ hsub)
    have h'' : (p : ℝ) ≤ (4 / r) ^ S.card * (B S ρ).ncard :=
      h'.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg _) hK2 _)
        (Nat.cast_nonneg _))
    rw [inv_eq_one_div, div_le_div_iff₀ (by linarith) hp]
    linarith

/-- The joint law of the start and the difference of a progression. -/
private lemma joint_law {p m : ℕ} [Fact p.Prime] (w : Fin m → ℝ) (M R : Fin m → ZMod p → ℝ)
    (hw : ∀ c, 0 < w c) (hw1 : ∑ c, w c = 1) (hM : ∀ c a, 0 ≤ M c a) (hM1 : ∀ c, ∑ a, M c a = 1)
    (hR : ∀ c a, 0 ≤ R c a) (hR1 : ∀ c, ∑ a, R c a = 1) {T : ℝ} (hT : ∀ c, R c 0 ≤ T)
    (A : Finset (ZMod p)) (f : ZMod p → ℝ) (hf : ∀ x, f x = if x ∈ A then 1 else 0) :
    ∃ W : ZMod p × ZMod p → ℝ, (∀ z, 0 ≤ W z) ∧ (∑ z, W z) = 1 ∧
      (∑ z, if z.1 ∈ A ∧ z.1 + z.2 ∈ A ∧ z.1 + 2 * z.2 ∈ A ∧ z.1 + 3 * z.2 ∈ A then W z else 0) =
        ∑ c, w c * ∑ a, ∑ u, M c a * R c u *
          (f a * f (a + u) * f (a + 2 * u) * f (a + 3 * u)) ∧
      (∑ z, if z.2 = 0 then W z else 0) ≤ T := by
  classical
  let W : ZMod p × ZMod p → ℝ := fun z => ∑ c, w c * (M c z.1 * R c z.2)
  have key : ∀ g : ZMod p × ZMod p → ℝ,
      ∑ z, W z * g z = ∑ c, w c * ∑ a, ∑ u, M c a * R c u * g (a, u) := by
    intro g
    dsimp only [W]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    ring
  refine ⟨W, fun z => Finset.sum_nonneg fun c _ => mul_nonneg (hw c).le
    (mul_nonneg (hM c _) (hR c _)), ?_, ?_, ?_⟩
  · have h := key fun _ => 1
    simp only [mul_one] at h
    rw [h]
    simp_rw [← Finset.mul_sum, hR1, mul_one, hM1, mul_one]
    exact hw1
  · rw [← key fun z => f z.1 * f (z.1 + z.2) * f (z.1 + 2 * z.2) * f (z.1 + 3 * z.2)]
    refine Finset.sum_congr rfl fun z _ => ?_
    simp only [hf]
    by_cases a1 : z.1 ∈ A <;> by_cases a2 : z.1 + z.2 ∈ A <;>
      by_cases a3 : z.1 + 2 * z.2 ∈ A <;> by_cases a4 : z.1 + 3 * z.2 ∈ A <;>
      simp [a1, a2, a3, a4]
  · have h := key fun z => if z.2 = 0 then 1 else 0
    simp only [mul_ite, mul_one, mul_zero] at h
    rw [h]
    have hc : ∀ c, (∑ a, ∑ u, if u = 0 then M c a * R c u else 0) = R c 0 := by
      intro c
      simp only [Finset.sum_ite_eq', Finset.mem_univ, if_true]
      rw [← Finset.sum_mul, hM1, one_mul]
    simp_rw [hc]
    calc ∑ c, w c * R c 0 ≤ ∑ c, w c * T :=
          Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (hT c) (hw c).le
      _ = T := by rw [← Finset.sum_mul, hw1, one_mul]

/-- The thickness bound for one label after `k` steps. -/
private lemma thin_exp {η r : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 10) {C₂ C₄ C₅ k s : ℕ}
    (h5 : 2 * C₂ + 2 ≤ C₅) (hk : (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹)
    (hs : (s : ℝ) ≤ 1 + k * (η ^ C₂)⁻¹) (hr : Real.exp (-(k * (η ^ C₅)⁻¹)) ≤ r) :
    (4 / (Real.exp (-(η ^ C₄)⁻¹) * r)) ^ s ≤
      Real.exp ((η ^ (3 * C₂ + C₄ + 2 * C₅ + 3))⁻¹) := by
  have hrpos : 0 < r := (Real.exp_pos _).trans_le hr
  have hD : (1 : ℝ) + k * (η ^ C₂)⁻¹ ≤ 9 * (η ^ (3 * C₂))⁻¹ := by
    have a1 : (η ^ (3 * C₂))⁻¹ = (η ^ (2 * C₂))⁻¹ * (η ^ C₂)⁻¹ := by
      rw [← mul_inv, ← pow_add]; congr 2; ring
    have a2 : 0 < (η ^ C₂)⁻¹ := by positivity
    have a3 : 1 ≤ (η ^ (3 * C₂))⁻¹ :=
      (one_le_inv₀ (pow_pos hη _)).mpr (pow_le_one₀ hη.le (by linarith))
    have a4 := mul_le_mul_of_nonneg_right hk a2.le
    rw [mul_assoc, ← a1] at a4
    linarith
  have hr2 : Real.exp (-(η ^ (2 * C₅))⁻¹) ≤ r := by
    refine le_trans (Real.exp_le_exp.mpr (neg_le_neg ?_)) hr
    have a1 := inv_pow_absorb hη hη' (a := 2 * C₂) (b := C₅) (by omega)
    have a2 : 0 < (η ^ C₅)⁻¹ := by positivity
    have a3 : 0 < (η ^ (2 * C₂))⁻¹ := by positivity
    have a4 : (η ^ (2 * C₅))⁻¹ = (η ^ C₅)⁻¹ * (η ^ C₅)⁻¹ := by
      rw [← mul_inv, ← pow_add, two_mul]
    rw [a4]
    exact mul_le_mul_of_nonneg_right (by linarith) a2.le
  set κ := Real.exp (-(η ^ C₄)⁻¹) with hκdef
  have hκ : 0 < κ := Real.exp_pos _
  have hbase : 4 / (κ * r) ≤ Real.exp (2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹) := by
    have h4e : (4 : ℝ) ≤ Real.exp 2 := by
      have := Real.add_one_le_exp (1 : ℝ)
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add]; norm_num
      rw [h2]; nlinarith
    rw [div_le_iff₀ (mul_pos hκ hrpos)]
    calc (4 : ℝ) ≤ Real.exp 2 := h4e
      _ = Real.exp (2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹) *
          (κ * Real.exp (-(η ^ (2 * C₅))⁻¹)) := by
        rw [hκdef, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ _ := by gcongr
  calc (4 / (κ * r)) ^ s
      ≤ Real.exp (2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹) ^ s :=
        pow_le_pow_left₀ (by positivity) hbase _
    _ = Real.exp (s * (2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹)) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have m1 : (η ^ C₄)⁻¹ ≤ (η ^ (C₄ + 2 * C₅))⁻¹ := inv_pow_mono hη hη' (by omega)
      have m2 : (η ^ (2 * C₅))⁻¹ ≤ (η ^ (C₄ + 2 * C₅))⁻¹ := inv_pow_mono hη hη' (by omega)
      have m3 : 1 ≤ (η ^ (C₄ + 2 * C₅))⁻¹ :=
        (one_le_inv₀ (pow_pos hη _)).mpr (pow_le_one₀ hη.le (by linarith))
      have m4 : 2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹ ≤ 4 * (η ^ (C₄ + 2 * C₅))⁻¹ := by linarith
      have m6 : (η ^ (3 * C₂))⁻¹ * (η ^ (C₄ + 2 * C₅))⁻¹ =
          (η ^ (3 * C₂ + C₄ + 2 * C₅))⁻¹ := by
        rw [← mul_inv, ← pow_add]; congr 2; ring
      have m7 := inv_pow_absorb hη hη' (a := 3 * C₂ + C₄ + 2 * C₅)
        (b := 3 * C₂ + C₄ + 2 * C₅ + 1) le_rfl
      have m8 := inv_pow_absorb hη hη' (a := 3 * C₂ + C₄ + 2 * C₅ + 1)
        (b := 3 * C₂ + C₄ + 2 * C₅ + 3) (by omega)
      have m9 : 0 < (η ^ (3 * C₂ + C₄ + 2 * C₅))⁻¹ := by positivity
      calc (s : ℝ) * (2 + (η ^ C₄)⁻¹ + (η ^ (2 * C₅))⁻¹)
          ≤ (9 * (η ^ (3 * C₂))⁻¹) * (4 * (η ^ (C₄ + 2 * C₅))⁻¹) :=
            mul_le_mul (hs.trans hD) m4 (by positivity) (by positivity)
        _ = 36 * (η ^ (3 * C₂ + C₄ + 2 * C₅))⁻¹ := by rw [← m6]; ring
        _ ≤ _ := by linarith

/-- The waste after `k` steps is at most `η`. -/
private lemma waste_small {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1 / 10) {C₂ C₃ k : ℕ}
    (h3 : 2 * C₂ + 2 ≤ C₃) (hk : (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹) : k * η ^ C₃ ≤ η := by
  have b1 : η ^ C₃ ≤ η ^ (2 * C₂ + 2) := pow_le_pow_of_le_one hη.le (by linarith) h3
  have b2 : (k : ℝ) * η ^ C₃ ≤ 8 * (η ^ (2 * C₂))⁻¹ * η ^ (2 * C₂ + 2) :=
    mul_le_mul hk b1 (by positivity) (by positivity)
  have b3 : 8 * (η ^ (2 * C₂))⁻¹ * η ^ (2 * C₂ + 2) = 8 * η ^ 2 := by
    rw [pow_add]; field_simp
  rw [b3] at b2
  nlinarith

/-- Transfer of recurrence from the structured function to the indicator function. -/
private lemma transfer {η α b y z t : ℝ} (hη : 0 < η) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hb1 : b ≤ 1)
    (hw : |y - α| ≤ η) (h1 : |b - y| ≤ η) (h4 : |z - t| ≤ η) (hl : b ^ 4 - η < z) :
    α ^ 4 ≤ 10 * η + t := by
  have h1' := abs_le.mp h1
  have hw' := abs_le.mp hw
  have h4' := abs_le.mp h4
  have hab : α - b ≤ 2 * η := by linarith
  have hpow : α ^ 4 ≤ b ^ 4 + 8 * η := by
    by_cases hb0 : 0 ≤ b
    · have := pow4_sub_le_four_mul hα0 hα1 hb0 hb1 hab (by linarith)
      linarith
    · have hα2 : α ≤ 2 * η := by linarith
      have : α ^ 4 ≤ α := pow_le_of_le_one hα0 hα1 (by norm_num)
      have : 0 ≤ b ^ 4 := by positivity
      linarith
  linarith

/-- Replace each label by a family of labels, and average. -/
private lemma flatten {α : Type*} {m : ℕ} (w : Fin m → ℝ) (x : Fin m → α) (hw : ∀ c, 0 < w c)
    (hw1 : ∑ c, w c = 1) (φ : α → ℝ) (ψ : α → ℝ) (δ : ℝ) (τ : Fin m → ℝ) (Good : α → Prop)
    (h : ∀ c, ∃ (M : ℕ) (u : Fin M → ℝ) (y : Fin M → α), ∑ j, u j = 1 ∧
      |∑ j, u j * φ (y j) - φ (x c)| ≤ δ ∧ ∑ j, u j * ψ (y j) ≤ ψ (x c) + τ c ∧
      ∀ j, 0 < u j ∧ Good (y j)) :
    ∃ (M : ℕ) (u : Fin M → ℝ) (y : Fin M → α), ∑ j, u j = 1 ∧
      |∑ j, u j * φ (y j) - ∑ c, w c * φ (x c)| ≤ δ ∧
      ∑ j, u j * ψ (y j) ≤ ∑ c, w c * ψ (x c) + ∑ c, w c * τ c ∧
      ∀ j, 0 < u j ∧ Good (y j) := by
  choose M u y h1 h2 h3 h4 using h
  let σ : (Σ c : Fin m, Fin (M c)) ≃ Fin (∑ c, M c) := finSigmaFinEquiv
  have key : ∀ G : α → ℝ, ∑ j, (w (σ.symm j).1 * u _ (σ.symm j).2) * G (y _ (σ.symm j).2) =
      ∑ c, w c * ∑ j, u c j * G (y c j) := by
    intro G
    rw [Equiv.sum_comp σ.symm (fun s : (Σ c : Fin m, Fin (M c)) =>
      (w s.1 * u s.1 s.2) * G (y s.1 s.2)), Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
  refine ⟨∑ c, M c, fun j => w (σ.symm j).1 * u _ (σ.symm j).2, fun j => y _ (σ.symm j).2,
    ?_, ?_, ?_, fun j => ⟨mul_pos (hw _) (h4 _ _).1, (h4 _ _).2⟩⟩
  · have := key (fun _ => 1)
    simp only [mul_one, h1, hw1] at this
    exact this
  · rw [key φ, ← Finset.sum_sub_distrib]
    calc |∑ c, (w c * ∑ j, u c j * φ (y c j) - w c * φ (x c))|
        ≤ ∑ c, |w c * ∑ j, u c j * φ (y c j) - w c * φ (x c)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c, w c * δ := by
          refine Finset.sum_le_sum fun c _ => ?_
          rw [← mul_sub, abs_mul, abs_of_pos (hw c)]
          exact mul_le_mul_of_nonneg_left (h2 c) (hw c).le
      _ = δ := by rw [← Finset.sum_mul, hw1, one_mul]
  · rw [key ψ, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (h3 c) (hw c).le

/-- If the averages differ by `η`, the labels with a difference above `η / 2` have weight above
`η / 4`. -/
private lemma bad_weight {m : ℕ} (w a b : Fin m → ℝ) (hw : ∀ c, 0 < w c) (hw1 : ∑ c, w c = 1)
    (ha : ∀ c, |a c| ≤ 1) (hb : ∀ c, |b c| ≤ 1) {η : ℝ} (hη : 0 < η)
    (h : η < |∑ c, w c * a c - ∑ c, w c * b c|) (R : Fin m → Prop) [DecidablePred R]
    (hR : ∀ c, η / 2 < |a c - b c| → R c) : η / 4 < ∑ c, w c * (if R c then 1 else 0) := by
  have h1 : |∑ c, w c * a c - ∑ c, w c * b c| ≤
      ∑ c, w c * (2 * (if R c then 1 else 0) + η / 2) := by
    rw [← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun c _ => ?_)
    rw [← mul_sub, abs_mul, abs_of_pos (hw c)]
    refine mul_le_mul_of_nonneg_left ?_ (hw c).le
    by_cases hc : R c
    · have := abs_sub (a c) (b c)
      have h2 := ha c
      have h3 := hb c
      rw [if_pos hc]
      linarith [abs_sub_le (a c) 0 (b c), abs_neg (b c), show |a c - 0| = |a c| by simp,
        show |0 - b c| = |b c| by simp]
    · rw [if_neg hc]
      have := not_lt.mp fun h => hc (hR c h)
      linarith
  have h2 : ∑ c, w c * (2 * (if R c then (1 : ℝ) else 0) + η / 2) =
      2 * ∑ c, w c * (if R c then 1 else 0) + η / 2 := by
    simp only [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun c _ => by ring
  linarith

/-- If each label has recurrence up to `η / 2`, the average has recurrence up to `η`. -/
private lemma jensen_four {m : ℕ} (w a b : Fin m → ℝ) (hw : ∀ c, 0 < w c) (hw1 : ∑ c, w c = 1)
    {η : ℝ} (hη : 0 < η) (h : ∀ c, a c ^ 4 - η / 2 ≤ b c) :
    ¬ ∑ c, w c * b c ≤ (∑ c, w c * a c) ^ 4 - η := by
  have h1 : (∑ c, w c * a c) ^ 4 ≤ ∑ c, w c * a c ^ 4 :=
    Real.pow_arith_mean_le_arith_mean_pow_of_even _ _ _ (fun c _ => (hw c).le) hw1
      (by decide : Even 4)
  have h2 : ∑ c, w c * (a c ^ 4 - η / 2) ≤ ∑ c, w c * b c :=
    Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (hw c).le
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul] at h2
  intro h3
  linarith

end Glue

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_Erdos3_erdos_3_variants_green_tao_R1.H1 := by
  classical
  intro hE hP
  obtain ⟨C₂, hE, hP, hC₂⟩ := (hE.and (hP.and (eventually_ge_atTop 2))).exists
  obtain ⟨C₃, hE, hP, hC₃⟩ := (hE.and (hP.and (eventually_ge_atTop (2 * C₂ + 2)))).exists
  obtain ⟨C₄, hE, hP⟩ := (hE.and hP).exists
  obtain ⟨C₅, hE, hP, hC₅⟩ := (hE.and (hP.and (eventually_ge_atTop (2 * C₂ + 2)))).exists
  let N : ℕ := 3 * C₂ + C₄ + 3 * C₅ + 3
  refine ⟨10, (N : ℝ), by norm_num, by positivity, ?_⟩
  intro p _ η hη hη' U
  have hp : 0 < (p : ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  have hexp : Real.exp (η ^ (-(N : ℝ))) = Real.exp ((η ^ N)⁻¹) := by
    rw [Real.rpow_neg hη.le, Real.rpow_natCast]
  rw [hexp]
  by_cases hsmall : (p : ℝ) < Real.exp ((η ^ (3 * C₅))⁻¹)
  · refine small_prime_witness p (by norm_num) hη (hsmall.le.trans ?_) U
    exact Real.exp_le_exp.mpr (inv_pow_mono hη hη' (by dsimp only [N]; omega))
  have hlarge : Real.exp ((η ^ (3 * C₅))⁻¹) ≤ (p : ℝ) := not_lt.mp hsmall
  let f : ZMod p → ℝ := fun x => if x ∈ U then 1 else 0
  have hf : ∀ x, |f x| ≤ 1 := by
    intro x
    dsimp only [f]
    split_ifs <;> simp
  let B := fun (S : Finset (ZMod p)) (r : ℝ) => {a : ZMod p | ∀ s ∈ S, |((a * s).valMinAbs : ℝ)| / p < r}
  let P := fun S r a => 2 * ∫ t in (1 / 2 : ℝ)..1, (B S (t * r)).indicator (fun _ => ((B S (t * r)).ncard : ℝ)⁻¹) a
  let A := fun S r n (G : ZMod p → ℝ) => ∑ a, P S (r / 2) (a - n) * G a
  let L := fun S r n (G : ZMod p → ℝ) => ∑ a, ∑ u, P S (r / 2) (a - n) *
  P S (exp (-(η ^ C₄)⁻¹) * r) u * (G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u))
  let St := fun (k e q : ℕ) (T : ℝ) m (w r : Fin m → ℝ)
  (n : Fin m → ZMod p) (S : Fin m → Finset (ZMod p)) (g : Fin m → ZMod p → ℝ) => ∑ c, w c = 1 ∧ e ≤ k ∧
  |∑ c, w c * A (S c) (r c) (n c) f - (∑ x, f x) / p| ≤ k * η ^ C₃ ∧
  ∑ c, w c * A (S c) (r c) (n c) (fun a => (f a - g c a) ^ 2) ≤ T ∧
  ∀ c, 0 < w c ∧ (∃ s ∈ S c, s ≠ 0) ∧ (S c).card ≤ 1 + k * (η ^ C₂)⁻¹ ∧
  exp (-(k * (η ^ C₅)⁻¹)) ≤ r c ∧ r c ≤ 1 ∧ ∃ d ≤ e,
  (L (S c) (r c) (n c) (g c) < A (S c) (r c) (n c) (g c) ^ 4 - η / 2 → d ≤ q) ∧
  ∃ (l : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (X : ZMod p → ℕ → ℝ), (∀ i, 1 ≤ l i) ∧
  ∏ i ∈ Finset.range d, l i ≤ exp (k * (η ^ C₃)⁻¹) ∧ (∀ x, |F x| ≤ 1) ∧
  (∀ x y (z : ℕ → ℤ), |F x - F y| ≤ √(∑ i ∈ Finset.range d, (x i - y i - z i * l i) ^ 2)) ∧
  (∀ a, g c a = F (X a)) ∧ ∀ a (h : Fin 3 → ZMod p),
  (∀ J : Finset (Fin 3), a + ∑ j ∈ J, h j - n c ∈ B (S c) (r c)) →
  ∀ i < d, ∃ z : ℤ, ∑ J : Finset (Fin 3), (-1) ^ J.card * X (a + ∑ j ∈ J, h j) i = z * l i
  let Q := fun (k d : ℕ) (r : ℝ) (n : ZMod p) (S : Finset (ZMod p)) (g : ZMod p → ℝ) =>
  (∃ s ∈ S, s ≠ 0) ∧ S.card ≤ 1 + k * (η ^ C₂)⁻¹ ∧ exp (-(k * (η ^ C₅)⁻¹)) ≤ r ∧ r ≤ 1 ∧
  ∃ (l : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (X : ZMod p → ℕ → ℝ), (∀ i, 1 ≤ l i) ∧
  ∏ i ∈ Finset.range d, l i ≤ exp (k * (η ^ C₃)⁻¹) ∧ (∀ x, |F x| ≤ 1) ∧
  (∀ x y (z : ℕ → ℤ), |F x - F y| ≤ √(∑ i ∈ Finset.range d, (x i - y i - z i * l i) ^ 2)) ∧
  (∀ a, g a = F (X a)) ∧ ∀ a (h : Fin 3 → ZMod p),
  (∀ J : Finset (Fin 3), a + ∑ j ∈ J, h j - n ∈ B S r) →
  ∀ i < d, ∃ z : ℤ, ∑ J : Finset (Fin 3), (-1) ^ J.card * X (a + ∑ j ∈ J, h j) i = z * l i
  have hQiff : ∀ (k d : ℕ) (r : ℝ) (n : ZMod p) (S : Finset (ZMod p)) (g : ZMod p → ℝ),
      Q k d r n S g ↔ ((∃ s ∈ S, s ≠ 0) ∧ S.card ≤ 1 + k * (η ^ C₂)⁻¹ ∧ exp (-(k * (η ^ C₅)⁻¹)) ≤ r ∧ r ≤ 1 ∧
  ∃ (l : ℕ → ℝ) (F : (ℕ → ℝ) → ℝ) (X : ZMod p → ℕ → ℝ), (∀ i, 1 ≤ l i) ∧
  ∏ i ∈ Finset.range d, l i ≤ exp (k * (η ^ C₃)⁻¹) ∧ (∀ x, |F x| ≤ 1) ∧
  (∀ x y (z : ℕ → ℤ), |F x - F y| ≤ √(∑ i ∈ Finset.range d, (x i - y i - z i * l i) ^ 2)) ∧
  (∀ a, g a = F (X a)) ∧ ∀ a (h : Fin 3 → ZMod p),
  (∀ J : Finset (Fin 3), a + ∑ j ∈ J, h j - n ∈ B S r) →
  ∀ i < d, ∃ z : ℤ, ∑ J : Finset (Fin 3), (-1) ^ J.card * X (a + ∑ j ∈ J, h j) i = z * l i) := fun _ _ _ _ _ _ => Iff.rfl
  have hQdef : ∀ k d r n S g, Q k d r n S g → Q (k + 1) d r n S g := by
    rintro k d r n S g ⟨h1, h2, h3, h4, l, F, X, h5, h6, h7⟩
    have e1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
    refine ⟨h1, h2.trans (by gcongr), le_trans (Real.exp_le_exp.mpr ?_) h3, h4, l, F, X, h5,
      h6.trans (Real.exp_le_exp.mpr (by gcongr)), h7⟩
    exact neg_le_neg (by gcongr)
  have hQF : ∀ k d r n S g, Q k d r n S g → 0 < r ∧ ∀ a, |g a| ≤ 1 := by
    rintro k d r n S g ⟨_, _, h3, _, l, F, X, _, _, h7, _, h8, _⟩
    exact ⟨(Real.exp_pos _).trans_le h3, fun a => by rw [h8]; exact h7 _⟩
  have hE1 : ∀ (k d : ℕ) r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → d ≤ k → Q k d r n S g →
      (η / 2 < |A S r n g - A S r n f| ∨ η / 2 < |L S r n g - L S r n f|) →
      ∃ (m : ℕ) (w r' : Fin m → ℝ) (n' : Fin m → ZMod p) (S' : Fin m → Finset (ZMod p))
      (g' : Fin m → ZMod p → ℝ), ∑ c, w c = 1 ∧
      |∑ c, w c * A (S' c) (r' c) (n' c) f - A S r n f| ≤ η ^ C₃ ∧
      ∑ c, w c * A (S' c) (r' c) (n' c) (fun a => (f a - g' c a) ^ 2) ≤
      A S r n (fun a => (f a - g a) ^ 2) + -(η ^ C₂ / η ^ 2) ∧
      ∀ c, 0 < w c ∧ ∃ d' ≤ d + 1, Q (k + 1) d' (r' c) (n' c) (S' c) (g' c) :=
    hE p η f hη hη' hlarge hf
  have hP1' : ∀ (k d : ℕ) r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → d ≤ k → Q k d r n S g →
      L S r n g < A S r n g ^ 4 - η / 2 →
      ∃ (m : ℕ) (w r' : Fin m → ℝ) (n' : Fin m → ZMod p) (S' : Fin m → Finset (ZMod p))
      (g' : Fin m → ZMod p → ℝ), ∑ c, w c = 1 ∧
      |∑ c, w c * A (S' c) (r' c) (n' c) f - A S r n f| ≤ η ^ C₃ ∧
      ∑ c, w c * A (S' c) (r' c) (n' c) (fun a => (f a - g' c a) ^ 2) ≤
      A S r n (fun a => (f a - g a) ^ 2) + η ^ (3 * C₂) ∧
      ∀ c, 0 < w c ∧ ∃ d' < d, Q (k + 1) d' (r' c) (n' c) (S' c) (g' c) :=
    hP p η f hη hη' hlarge hf
  clear hE hP
  obtain ⟨hP0, hP1, hPt⟩ : (∀ S r a, 0 ≤ P S r a) ∧ (∀ S r, 0 < r → ∑ a, P S r a = 1) ∧
      ∀ S r a, 0 < r → r ≤ 1 → P S r a ≤ (4 / r) ^ S.card / p := reg_props p
  have hshift : ∀ S r (n : ZMod p), 0 < r → ∑ a, P S (r / 2) (a - n) = 1 := fun S r n hr =>
    (Equiv.sum_comp (Equiv.subRight n) (fun a => P S (r / 2) a)).trans (hP1 S _ (half_pos hr))
  have hAmono : ∀ S r n (G G' : ZMod p → ℝ), (∀ a, G a ≤ G' a) → A S r n G ≤ A S r n G' :=
    fun S r n G G' h => Finset.sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (h a) (hP0 _ _ _)
  have hAconst : ∀ S r n (t : ℝ), 0 < r → A S r n (fun _ => t) = t := by
    intro S r n t hr
    change ∑ a, P S (r / 2) (a - n) * t = t
    rw [← Finset.sum_mul, hshift S r n hr, one_mul]
  have hAdef : ∀ S r n G, A S r n G = ∑ a, P S (r / 2) (a - n) * G a := fun _ _ _ _ => rfl
  have hLdef : ∀ S r n G, L S r n G = ∑ a, ∑ u, P S (r / 2) (a - n) *
      P S (exp (-(η ^ C₄)⁻¹) * r) u * (G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u)) :=
    fun _ _ _ _ => rfl
  have hfdef : ∀ x, f x = if x ∈ U then 1 else 0 := fun _ => rfl
  have hfsum : ∑ x, f x = (U.card : ℝ) := by simp [hfdef]
  clear_value L A P f
  have hAabs : ∀ S r n (G : ZMod p → ℝ), 0 < r → (∀ a, |G a| ≤ 1) → |A S r n G| ≤ 1 := by
    intro S r n G hr hG
    refine abs_le.mpr ⟨?_, ?_⟩
    · rw [← hAconst S r n (-1) hr]
      exact hAmono _ _ _ _ _ fun a => (abs_le.mp (hG a)).1
    · rw [← hAconst S r n 1 hr]
      exact hAmono _ _ _ _ _ fun a => (abs_le.mp (hG a)).2
  have hLabs : ∀ S r n (G : ZMod p → ℝ), 0 < r → (∀ a, |G a| ≤ 1) → |L S r n G| ≤ 1 := by
    intro S r n G hr hG
    have h4 : ∀ a u : ZMod p, |G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u)| ≤ 1 := by
      intro a u
      simp only [abs_mul]
      exact mul_le_one₀ (mul_le_one₀ (mul_le_one₀ (hG _) (abs_nonneg _) (hG _)) (abs_nonneg _)
        (hG _)) (abs_nonneg _) (hG _)
    rw [hLdef]
    calc |∑ a, ∑ u, P S (r / 2) (a - n) * P S (exp (-(η ^ C₄)⁻¹) * r) u *
          (G a * G (a + u) * G (a + 2 * u) * G (a + 3 * u))|
        ≤ ∑ a, ∑ u, P S (r / 2) (a - n) * P S (exp (-(η ^ C₄)⁻¹) * r) u := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ => ?_)
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => ?_)
          rw [abs_mul, abs_of_nonneg (mul_nonneg (hP0 _ _ _) (hP0 _ _ _))]
          exact mul_le_of_le_one_right (mul_nonneg (hP0 _ _ _) (hP0 _ _ _)) (h4 a u)
      _ = 1 := by
          simp only [← Finset.mul_sum]
          rw [hP1 _ _ (mul_pos (Real.exp_pos _) hr)]
          simp only [mul_one]
          exact hshift S r n hr
  clear_value Q
  -- Average the statements on single cells over the labels.
  have hE' : ∀ (k : ℕ) e q T m w r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → St k e q T m w r n S g →
  (η < |∑ c, w c * A (S c) (r c) (n c) (g c) - ∑ c, w c * A (S c) (r c) (n c) f| ∨
  η < |∑ c, w c * L (S c) (r c) (n c) (g c) - ∑ c, w c * L (S c) (r c) (n c) f|) →
  ∃ m w r n S g, St (k + 1) (e + 1) (e + 1) (T - η ^ C₂) m w r n S g := by
    intro k e q T m w r n S g hk ⟨hw1, hek, hmean, hen, hc⟩ hbad
    have hw : ∀ c, 0 < w c := fun c => (hc c).1
    have hcell : ∀ c, ∃ d ≤ e, Q k d (r c) (n c) (S c) (g c) := by
      intro c
      obtain ⟨_, a1, a2, a3, a4, d, hd, _, a5⟩ := hc c
      exact ⟨d, hd, (hQiff _ _ _ _ _ _).mpr ⟨a1, a2, a3, a4, a5⟩⟩
    have hr0 : ∀ c, 0 < r c := fun c => by
      obtain ⟨d, _, h⟩ := hcell c
      exact (hQF _ _ _ _ _ _ h).1
    have hg1 : ∀ c a, |g c a| ≤ 1 := fun c => by
      obtain ⟨d, _, h⟩ := hcell c
      exact (hQF _ _ _ _ _ _ h).2
    let R : Fin m → Prop := fun c =>
      η / 2 < |A (S c) (r c) (n c) (g c) - A (S c) (r c) (n c) f| ∨
      η / 2 < |L (S c) (r c) (n c) (g c) - L (S c) (r c) (n c) f|
    have hW : η / 4 < ∑ c, w c * (if R c then 1 else 0) := by
      rcases hbad with h | h
      · exact bad_weight w _ _ hw hw1 (fun c => hAabs _ _ _ _ (hr0 c) (hg1 c))
          (fun c => hAabs _ _ _ _ (hr0 c) hf) hη h R fun c h => Or.inl h
      · exact bad_weight w _ _ hw hw1 (fun c => hLabs _ _ _ _ (hr0 c) (hg1 c))
          (fun c => hLabs _ _ _ _ (hr0 c) hf) hη h R fun c h => Or.inr h
    obtain ⟨M, u, y, hu1, hu2, hu3, hu4⟩ := flatten (α := ℝ × ZMod p × Finset (ZMod p) × (ZMod p → ℝ))
      w (fun c => (r c, n c, S c, g c)) hw hw1 (fun x => A x.2.2.1 x.1 x.2.1 f)
      (fun x => A x.2.2.1 x.1 x.2.1 (fun a => (f a - x.2.2.2 a) ^ 2)) (η ^ C₃)
      (fun c => -(η ^ C₂ / η ^ 2) * (if R c then 1 else 0))
      (fun x => ∃ d ≤ e + 1, Q (k + 1) d x.1 x.2.1 x.2.2.1 x.2.2.2) (by
        intro c
        obtain ⟨d, hd, hQ⟩ := hcell c
        by_cases hR : R c
        · obtain ⟨M, u, r', n', S', g', b1, b2, b3, b4⟩ :=
            hE1 k d _ _ _ _ hk (hd.trans hek) hQ hR
          refine ⟨M, u, fun j => (r' j, n' j, S' j, g' j), b1, b2, ?_, fun j => ⟨(b4 j).1, ?_⟩⟩
          · simp only [if_pos hR, mul_one]
            exact b3
          · obtain ⟨d', hd', hQ'⟩ := (b4 j).2
            exact ⟨d', by omega, hQ'⟩
        · refine ⟨1, fun _ => 1, fun _ => (r c, n c, S c, g c), by simp, ?_, ?_,
            fun _ => ⟨one_pos, d, by omega, hQdef _ _ _ _ _ _ hQ⟩⟩
          · simp only [Fin.sum_univ_one, one_mul, sub_self, abs_zero]
            positivity
          · simp [if_neg hR])
    refine ⟨M, u, fun j => (y j).1, fun j => (y j).2.1, fun j => (y j).2.2.1,
      fun j => (y j).2.2.2, hu1, by omega, ?_, ?_, ?_⟩
    · have := abs_add_le (∑ j, u j * A (y j).2.2.1 (y j).1 (y j).2.1 f -
        ∑ c, w c * A (S c) (r c) (n c) f) (∑ c, w c * A (S c) (r c) (n c) f - (∑ x, f x) / p)
      rw [sub_add_sub_cancel] at this
      push_cast
      linarith
    · refine hu3.trans ?_
      have e1 : ∑ c, w c * (-(η ^ C₂ / η ^ 2) * (if R c then (1 : ℝ) else 0)) =
          -(η ^ C₂ / η ^ 2) * ∑ c, w c * (if R c then 1 else 0) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by ring
      have e2 : η ^ C₂ ≤ η ^ C₂ / η ^ 2 * (η / 4) := by
        have : η ^ C₂ / η ^ 2 * (η / 4) = η ^ C₂ * (1 / (4 * η)) := by
          field_simp
        rw [this]
        refine le_mul_of_one_le_right (by positivity) ?_
        rw [le_div_iff₀ (by positivity)]
        linarith
      have e3 : η ^ C₂ / η ^ 2 * (η / 4) ≤
          η ^ C₂ / η ^ 2 * ∑ c, w c * (if R c then 1 else 0) :=
        mul_le_mul_of_nonneg_left hW.le (by positivity)
      rw [e1]
      linarith
    · intro j
      obtain ⟨hj, d, hd, hQ⟩ := hu4 j
      obtain ⟨a1, a2, a3, a4, a5⟩ := (hQiff _ _ _ _ _ _).mp hQ
      exact ⟨hj, a1, a2, a3, a4, d, hd, fun _ => hd, a5⟩
  have hP' : ∀ (k : ℕ) e q T m w r n S g, (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ → St k e q T m w r n S g →
  ∑ c, w c * L (S c) (r c) (n c) (g c) ≤ (∑ c, w c * A (S c) (r c) (n c) (g c)) ^ 4 - η →
  ∃ q' < q, ∃ m w r n S g, St (k + 1) e q' (T + η ^ (3 * C₂)) m w r n S g := by
    intro k e q T m w r n S g hk ⟨hw1, hek, hmean, hen, hc⟩ hbad
    have hw : ∀ c, 0 < w c := fun c => (hc c).1
    have hcell : ∀ c, ∃ d ≤ e, (L (S c) (r c) (n c) (g c) < A (S c) (r c) (n c) (g c) ^ 4 - η / 2 →
        d ≤ q) ∧ Q k d (r c) (n c) (S c) (g c) := by
      intro c
      obtain ⟨_, a1, a2, a3, a4, d, hd, hq, a5⟩ := hc c
      exact ⟨d, hd, hq, (hQiff _ _ _ _ _ _).mpr ⟨a1, a2, a3, a4, a5⟩⟩
    have hq0 : 0 < q := by
      by_contra hq
      refine jensen_four w (fun c => A (S c) (r c) (n c) (g c)) _ hw hw1 hη (fun c => ?_) hbad
      by_contra hlt
      obtain ⟨d, hd, hdq, hQ⟩ := hcell c
      have hlt := not_le.mp hlt
      obtain ⟨M, u, r', n', S', g', b1, _, _, b4⟩ := hP1' k d _ _ _ _ hk (hd.trans hek) hQ hlt
      rcases Nat.eq_zero_or_pos M with hM | hM
      · subst hM
        simp at b1
      · obtain ⟨_, d', hd', _⟩ := b4 ⟨0, hM⟩
        have := hdq hlt
        omega
    let R : Fin m → Prop := fun c =>
      L (S c) (r c) (n c) (g c) < A (S c) (r c) (n c) (g c) ^ 4 - η / 2
    obtain ⟨M, u, y, hu1, hu2, hu3, hu4⟩ := flatten (α := ℝ × ZMod p × Finset (ZMod p) × (ZMod p → ℝ))
      w (fun c => (r c, n c, S c, g c)) hw hw1 (fun x => A x.2.2.1 x.1 x.2.1 f)
      (fun x => A x.2.2.1 x.1 x.2.1 (fun a => (f a - x.2.2.2 a) ^ 2)) (η ^ C₃)
      (fun _ => η ^ (3 * C₂))
      (fun x => ∃ d ≤ e, (L x.2.2.1 x.1 x.2.1 x.2.2.2 < A x.2.2.1 x.1 x.2.1 x.2.2.2 ^ 4 - η / 2 →
        d ≤ q - 1) ∧ Q (k + 1) d x.1 x.2.1 x.2.2.1 x.2.2.2) (by
        intro c
        obtain ⟨d, hd, hdq, hQ⟩ := hcell c
        by_cases hR : R c
        · obtain ⟨M, u, r', n', S', g', b1, b2, b3, b4⟩ :=
            hP1' k d _ _ _ _ hk (hd.trans hek) hQ hR
          refine ⟨M, u, fun j => (r' j, n' j, S' j, g' j), b1, b2, b3, fun j => ⟨(b4 j).1, ?_⟩⟩
          obtain ⟨d', hd', hQ'⟩ := (b4 j).2
          have := hdq hR
          exact ⟨d', by omega, fun _ => by omega, hQ'⟩
        · refine ⟨1, fun _ => 1, fun _ => (r c, n c, S c, g c), by simp, ?_, ?_,
            fun _ => ⟨one_pos, d, hd, fun h => absurd h hR, hQdef _ _ _ _ _ _ hQ⟩⟩
          · simp only [Fin.sum_univ_one, one_mul, sub_self, abs_zero]
            positivity
          · simp only [Fin.sum_univ_one, one_mul]
            exact le_add_of_nonneg_right (by positivity))
    refine ⟨q - 1, by omega, M, u, fun j => (y j).1, fun j => (y j).2.1, fun j => (y j).2.2.1,
      fun j => (y j).2.2.2, hu1, by omega, ?_, ?_, ?_⟩
    · have := abs_add_le (∑ j, u j * A (y j).2.2.1 (y j).1 (y j).2.1 f -
        ∑ c, w c * A (S c) (r c) (n c) f) (∑ c, w c * A (S c) (r c) (n c) f - (∑ x, f x) / p)
      rw [sub_add_sub_cancel] at this
      push_cast
      linarith
    · refine hu3.trans ?_
      rw [← Finset.sum_mul, hw1, one_mul]
      linarith
    · intro j
      obtain ⟨hj, d, hd, hq, hQ⟩ := hu4 j
      obtain ⟨a1, a2, a3, a4, a5⟩ := (hQiff _ _ _ _ _ _).mp hQ
      exact ⟨hj, a1, a2, a3, a4, d, hd, hq, a5⟩
  clear hE1 hP1' hQdef hQF hQiff
  have hκ : 0 < exp (-(η ^ C₄)⁻¹) := Real.exp_pos _
  have hκ1 : exp (-(η ^ C₄)⁻¹) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
  -- A state whose structured function has recurrence gives the weights.
  by_cases hgood : ∃ (k : ℕ) (e q : ℕ) (T : ℝ) (m : ℕ) (w r : Fin m → ℝ) (n : Fin m → ZMod p)
      (S : Fin m → Finset (ZMod p)) (g : Fin m → ZMod p → ℝ), (k : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ ∧
      St k e q T m w r n S g ∧
      ¬ (η < |∑ c, w c * A (S c) (r c) (n c) (g c) - ∑ c, w c * A (S c) (r c) (n c) f| ∨
        η < |∑ c, w c * L (S c) (r c) (n c) (g c) - ∑ c, w c * L (S c) (r c) (n c) f|) ∧
      ¬ ∑ c, w c * L (S c) (r c) (n c) (g c) ≤ (∑ c, w c * A (S c) (r c) (n c) (g c)) ^ 4 - η
  · obtain ⟨k, e, q, T, m, w, r, n, S, g, hk, ⟨hw1, _, hwaste, _, hc⟩, hg1, hg2⟩ := hgood
    push Not at hg1 hg2
    have hr0 : ∀ c, 0 < r c := fun c => (Real.exp_pos _).trans_le (hc c).2.2.2.1
    obtain ⟨V, hV0, hV1, hV2, hV3⟩ := joint_law w (fun c a => P (S c) (r c / 2) (a - n c))
      (fun c => P (S c) (exp (-(η ^ C₄)⁻¹) * r c)) (fun c => (hc c).1) hw1 (fun c a => hP0 _ _ _)
      (fun c => hshift _ _ _ (hr0 c)) (fun c a => hP0 _ _ _)
      (fun c => hP1 _ _ (mul_pos hκ (hr0 c)))
      (T := Real.exp ((η ^ (3 * C₂ + C₄ + 2 * C₅ + 3))⁻¹) / p)
      (fun c => (hPt _ _ _ (mul_pos hκ (hr0 c)) (mul_le_one₀ hκ1 (hr0 c).le (hc c).2.2.2.2.1)).trans
        (div_le_div_of_nonneg_right
          (thin_exp hη hη' hC₅ hk (hc c).2.2.1 (hc c).2.2.2.1) hp.le)) U f hfdef
    refine ⟨V, hV0, hV1, ?_, hV3.trans (div_le_div_of_nonneg_right ?_ hp.le)⟩
    · rw [hV2]
      simp only [← hLdef]
      rw [hfsum] at hwaste
      refine transfer hη (by positivity) ?_ ?_ (hwaste.trans (waste_small hη hη' hC₃ hk))
        hg1.1 hg1.2 hg2
      · rw [div_le_one hp]
        have := U.card_le_univ
        rw [ZMod.card p] at this
        exact_mod_cast this
      · rw [← hw1]
        refine Finset.sum_le_sum fun c _ => ?_
        refine mul_le_of_le_one_right (hc c).1.le ?_
        rw [← hAconst (S c) (r c) (n c) 1 (hr0 c)]
        obtain ⟨_, _, _, _, F, X, _, _, hF, _, hgF, _⟩ := (hc c).2.2.2.2.2
        refine hAmono _ _ _ _ _ fun a => ?_
        rw [hgF]
        exact (abs_le.mp (hF _)).2
    · have he : Real.exp ((η ^ (3 * C₂ + C₄ + 2 * C₅ + 3))⁻¹) ≤ Real.exp ((η ^ N)⁻¹) :=
        Real.exp_le_exp.mpr (inv_pow_mono hη hη' (by dsimp only [N]; omega))
      have := Real.exp_pos ((η ^ N)⁻¹)
      linarith
  -- Otherwise the iteration does not stop.
  exfalso
  have hiter : ∀ K : ℕ, K ≤ ⌊8 * (η ^ (2 * C₂))⁻¹⌋₊ + 1 → ∃ (e q : ℕ) (T : ℝ), e ≤ K ∧
      2 * (q + (K - e)) ≤ e * (e + 1) ∧
      T ≤ 1 - (e : ℝ) * η ^ C₂ + ((K - e : ℕ) : ℝ) * η ^ (3 * C₂) ∧
      ∃ m w r n S g, St K e q T m w r n S g := by
    intro K
    induction K with
    | zero =>
      intro _
      let σ : Fin p ≃ ZMod p := Fintype.equivOfCardEq (by simp [ZMod.card p])
      have hsumσ : ∀ G : ZMod p → ℝ, ∑ c : Fin p, G (σ c) = ∑ c, G c := fun G =>
        Equiv.sum_comp σ G
      refine ⟨0, 0, 1, le_rfl, by simp, by simp, p, fun _ => 1 / p, fun _ => 1, σ,
        fun _ => {1}, fun _ _ => 0, ?_, le_rfl, ?_, ?_, ?_⟩
      · simp [hp.ne']
      · have h : ∑ c : Fin p, (1 / p : ℝ) * A {1} 1 (σ c) f = (∑ x, f x) / p := by
          rw [← Finset.mul_sum, hsumσ (fun c => A {1} 1 c f)]
          simp only [hAdef]
          rw [Finset.sum_comm]
          have h2 : ∀ a : ZMod p, ∑ c : ZMod p, P {1} (1 / 2) (a - c) * f a = f a := by
            intro a
            have h1 : ∑ c : ZMod p, P {1} (1 / 2) (a - c) = 1 :=
              (Equiv.sum_comp (Equiv.subLeft a) (fun c : ZMod p => P {1} (1 / 2) c)).trans
                (hP1 _ _ (by norm_num))
            rw [← Finset.sum_mul, h1, one_mul]
          simp_rw [h2]
          ring
        rw [h]
        simp
      · have h : ∀ c : Fin p, A {1} 1 (σ c) (fun a => (f a - 0) ^ 2) ≤ 1 := by
          intro c
          refine (hAmono _ _ _ _ _ fun a => ?_).trans (hAconst {1} 1 (σ c) 1 one_pos).le
          rw [sub_zero]
          exact (sq_le_one_iff_abs_le_one _).mpr (hf a)
        calc ∑ c : Fin p, (1 / p : ℝ) * A {1} 1 (σ c) (fun a => (f a - 0) ^ 2)
            ≤ ∑ _c : Fin p, (1 / p : ℝ) * 1 :=
              Finset.sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (by positivity)
          _ = 1 := by simp [hp.ne']
      · intro c
        refine ⟨by positivity, ⟨1, by simp, one_ne_zero⟩, by simp, by simp, le_rfl, 0, le_rfl,
          fun _ => le_rfl, fun _ => 1, fun _ => 0, fun _ _ => 0, fun _ => le_rfl, by simp,
          by simp, by simp, fun _ => rfl, ?_⟩
        intro _ _ _ i hi
        exact absurd hi (Nat.not_lt_zero i)
    | succ K ih =>
      intro hK
      obtain ⟨e, q, T, he, hq, hT, m, w, r, n, S, g, hst⟩ := ih (by omega)
      have hk : (K : ℝ) ≤ 8 * (η ^ (2 * C₂))⁻¹ :=
        (Nat.le_floor_iff (by positivity)).mp (by omega)
      by_cases happ : η < |∑ c, w c * A (S c) (r c) (n c) (g c) -
            ∑ c, w c * A (S c) (r c) (n c) f| ∨
          η < |∑ c, w c * L (S c) (r c) (n c) (g c) - ∑ c, w c * L (S c) (r c) (n c) f|
      · refine ⟨e + 1, e + 1, T - η ^ C₂, by omega, ?_, ?_,
          hE' K e q T m w r n S g hk hst happ⟩
        · have hsub_eq : K + 1 - (e + 1) = K - e := by omega
          rw [hsub_eq]
          nlinarith
        · have hsub_eq : K + 1 - (e + 1) = K - e := by omega
          rw [hsub_eq]
          push_cast
          linarith
      · by_cases hlow : ∑ c, w c * L (S c) (r c) (n c) (g c) ≤
            (∑ c, w c * A (S c) (r c) (n c) (g c)) ^ 4 - η
        · obtain ⟨q', hq', hst'⟩ := hP' K e q T m w r n S g hk hst hlow
          have hsub_eq : K + 1 - e = (K - e) + 1 := by omega
          refine ⟨e, q', T + η ^ (3 * C₂), by omega, ?_, ?_, hst'⟩
          · rw [hsub_eq]
            omega
          · rw [hsub_eq]
            push_cast
            linarith
        · exact absurd ⟨K, e, q, T, m, w, r, n, S, g, hk, hst, happ, hlow⟩ hgood
  obtain ⟨e, q, T, he, hq, hT, m, w, r, n, S, g, hst⟩ := hiter _ le_rfl
  obtain ⟨_, _, _, hen, hc⟩ := hst
  refine termination_count hC₂ hη hη' rfl he hq ?_ hT
  refine le_trans (Finset.sum_nonneg fun c _ => mul_nonneg (hc c).1.le ?_) hen
  rw [hAdef]
  exact Finset.sum_nonneg fun a _ => mul_nonneg (hP0 _ _ _) (sq_nonneg _)

end OMA.R_Erdos3_erdos_3_variants_green_tao_R1_H1_R3

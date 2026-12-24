import OMAReductions.R_wpc_entropy_influence_conjecture_R1_H2_R1

/-!
# Within-level spectral entropy by squared-coefficient value

The singleton level costs at most total influence. Every level of degree k
with at most 4^k occupied Fourier atoms costs at most twice its own influence.
The proof groups equal squared coefficients. Only classes with more than 4^k
atoms, and levels with more than 4^k distinct positive values, remain. A class of
multiplicity m and atom mass v contributes m v log m for choosing the atom and
m v log (W / (m v)) for choosing the class, where W is the layer mass.
-/

namespace OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1_H2_R1

open OMA.S_wpc_entropy_influence_conjecture

private lemma walsh_kernel {n : ℕ} (x y : Fin n → Bool) :
    ∑ S : Finset (Fin n), (∏ j ∈ S, sgn (x j)) * (∏ j ∈ S, sgn (y j)) =
      if x = y then (2 : ℝ) ^ n else 0 := by
  classical
  simp_rw [← Finset.prod_mul_distrib]
  have h := Finset.prod_one_add (s := Finset.univ) (f := fun j => sgn (x j) * sgn (y j))
  rw [Finset.powerset_univ] at h
  rw [← h]
  by_cases he : x = y
  · subst y
    have hx (j : Fin n) : 1 + sgn (x j) * sgn (x j) = 2 := by
      cases x j <;> norm_num [sgn]
    simp [hx]
  · rw [if_neg he]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp he
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    cases h₁ : x j <;> cases h₂ : y j <;> simp_all [sgn]

/-- Parseval for the real Walsh transform in the uniform normalization of the statement. -/
private lemma real_parseval {n : ℕ} (g : (Fin n → Bool) → ℝ) :
    ∑ S : Finset (Fin n),
      ((1 / (2 : ℝ)^n) * ∑ x, g x * ∏ j ∈ S, sgn (x j)) ^ 2 =
      (1 / (2 : ℝ)^n) * ∑ x, (g x)^2 := by
  classical
  let c : ℝ := 1 / 2^n
  let a (x : Fin n → Bool) (S : Finset (Fin n)) := ∏ j ∈ S, sgn (x j)
  change (∑ S, (c * ∑ x, g x * a x S)^2) = c * ∑ x, (g x)^2
  have expand (S : Finset (Fin n)) :
      (c * ∑ x, g x * a x S)^2 =
        c^2 * ∑ x, ∑ y, (g x * g y) * (a x S * a y S) := by
    rw [mul_pow]
    congr 1
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  simp_rw [expand]
  rw [← Finset.mul_sum, Finset.sum_comm]
  conv_lhs =>
    enter [2, 2, x]
    rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, show ∀ x y, (∑ S, a x S * a y S) =
    if x = y then (2 : ℝ)^n else 0 from walsh_kernel]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true, ← sq,
    ← Finset.sum_mul]
  dsimp [c]
  field_simp

private lemma flip_walsh {n : ℕ} (i : Fin n) (S : Finset (Fin n)) (x : Fin n → Bool) :
    (∏ j ∈ S, sgn (Function.update x i (!x i) j)) =
      if i ∈ S then -(∏ j ∈ S, sgn (x j)) else ∏ j ∈ S, sgn (x j) := by
  classical
  by_cases hi : i ∈ S
  · rw [if_pos hi, ← Finset.mul_prod_erase _ _ hi, ← Finset.mul_prod_erase S (fun j => sgn (x j)) hi,
      Function.update_self]
    have h : sgn (!x i) = -sgn (x i) := by cases x i <;> simp [sgn]
    rw [h, neg_mul]
    congr 2
    exact Finset.prod_congr rfl fun j hj => by rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]
  · rw [if_neg hi]
    exact Finset.prod_congr rfl fun j hj => by
      rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

/-- Every nonempty coefficient is bounded in absolute value by each incident coordinate influence. -/
private lemma coefficient_le_coordinate {n : ℕ} (f : (Fin n → Bool) → Bool)
    (S : Finset (Fin n)) (i : Fin n) (hi : i ∈ S) :
    |fourier f S| ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T),
      fourier f T ^ 2 := by
  classical
  let c : ℝ := 1 / 2^n
  let χ (T : Finset (Fin n)) (x : Fin n → Bool) := ∏ j ∈ T, sgn (x j)
  let flip (x : Fin n → Bool) := Function.update x i (!x i)
  have invol : Function.Involutive flip := by
    intro x
    ext j
    by_cases e : j = i
    · subst j; simp [flip]
    · simp [flip, Function.update_of_ne e]
  let e := invol.toPerm flip
  let d (x : Fin n → Bool) := (sgn (f x) - sgn (f (flip x))) / 2
  have hχ (T : Finset (Fin n)) (x : Fin n → Bool) :
      χ T (flip x) = if i ∈ T then -χ T x else χ T x := flip_walsh i T x
  have coeff (T : Finset (Fin n)) :
      c * ∑ x, d x * χ T x = if i ∈ T then fourier f T else 0 := by
    have reflsum : ∑ x, sgn (f (flip x)) * χ T x =
        ∑ x, sgn (f x) * χ T (flip x) := by
      have he := Equiv.sum_comp e (fun x => sgn (f (flip x)) * χ T x)
      change (∑ x, sgn (f (flip (flip x))) * χ T (flip x)) = _ at he
      have cancel (x : Fin n → Bool) : flip (flip x) = x := invol x
      simpa only [cancel] using he.symm
    have split (x : Fin n → Bool) :
        d x * χ T x = (sgn (f x) * χ T x - sgn (f (flip x)) * χ T x) / 2 := by
      dsimp [d]; ring
    simp_rw [split]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, reflsum]
    by_cases h : i ∈ T
    · simp only [hχ, h, if_true, mul_neg, Finset.sum_neg_distrib, sub_neg_eq_add]
      change c * ((_ + _) / 2) = c * _
      ring
    · simp [hχ, h]
  have energy := real_parseval d
  change (∑ T, (c * ∑ x, d x * χ T x)^2) = c * ∑ x, (d x)^2 at energy
  simp_rw [coeff, ite_pow, zero_pow (by decide : 2 ≠ 0)] at energy
  rw [← Finset.sum_filter] at energy
  have bound (x : Fin n → Bool) : |d x * χ S x| = (d x)^2 := by
    have absχ : |χ S x| = 1 := by
      rw [show χ S x = ∏ j ∈ S, sgn (x j) from rfl, Finset.abs_prod]
      exact Finset.prod_eq_one fun j _ => by cases x j <;> norm_num [sgn]
    rw [abs_mul, absχ, mul_one]
    dsimp [d]
    cases f x <;> cases f (flip x) <;> norm_num [sgn]
  have key := coeff S
  rw [if_pos hi] at key
  rw [← key, energy, abs_mul, abs_of_nonneg (show 0 ≤ c by dsimp [c]; positivity)]
  apply mul_le_mul_of_nonneg_left _ (by dsimp [c]; positivity)
  calc
    |∑ x, d x * χ S x| ≤ ∑ x, |d x * χ S x| := Finset.abs_sum_le_sum_abs _ _
    _ = _ := Finset.sum_congr rfl fun x _ => bound x

/-- Parseval specialized to the Boolean sign convention of the assigned statement. -/
private lemma unit_mass {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S : Finset (Fin n), fourier f S ^ 2 = 1 := by
  rw [show (∑ S : Finset (Fin n), fourier f S ^ 2) =
    (1 / (2:ℝ)^n) * ∑ x, sgn (f x)^2 from real_parseval (fun x => sgn (f x))]
  have h (x : Fin n → Bool) : sgn (f x)^2 = 1 := by cases f x <;> norm_num [sgn]
  simp [h]

/-- A single atom of mass a² in a layer of mass at most one costs at most |a| nats. -/
private lemma atom_cost (a W : ℝ) (hW : 0 ≤ W) (hW1 : W ≤ 1) :
    a^2 * Real.log (W / a^2) ≤ |a| := by
  by_cases ha : a = 0
  · simp [ha]
  rcases eq_or_lt_of_le hW with hz | hW
  · simp [← hz]
  let t := |a|
  have ht : 0 < t := abs_pos.mpr ha
  have hs : a^2 = t^2 := (sq_abs a).symm
  rw [hs]
  change t^2 * Real.log (W / t^2) ≤ t
  have hlog : Real.log (W / t^2) ≤ Real.log (1 / t^2) :=
    Real.log_le_log (by positivity) (div_le_div_of_nonneg_right hW1 (sq_nonneg t))
  have htangent := Real.log_le_sub_one_of_pos (show 0 < (1/t) / 2 by positivity)
  rw [Real.log_div (by positivity) (by norm_num)] at htangent
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have hbound : 2 * Real.log (1/t) ≤ 1/t := by linarith
  rw [show (1:ℝ)/t^2 = (1/t)^2 by ring, Real.log_pow] at hlog
  have hprod := mul_le_mul_of_nonneg_left (hlog.trans hbound) (sq_nonneg t)
  rwa [show t^2*(1/t)=t by field_simp] at hprod

/-- The sum of the natural-log within-level terms on singletons is at most total influence. -/
lemma singleton_level {n : ℕ} (f : (Fin n → Bool) → Bool) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1),
      fourier f S ^ 2 * Real.log ((∑ T ∈ Finset.univ.filter
        (fun T : Finset (Fin n) => T.card = 1), fourier f T ^ 2) / fourier f S ^ 2) ≤
      totalInfluence f := by
  classical
  let p (T : Finset (Fin n)) := fourier f T ^ 2
  let L := Finset.univ.filter (fun S : Finset (Fin n) => S.card = 1)
  let W := ∑ T ∈ L, p T
  have hW : 0 ≤ W := Finset.sum_nonneg fun T _ => sq_nonneg _
  have hW1 : W ≤ 1 := (Finset.sum_le_univ_sum_of_nonneg (s := L)
    (fun T : Finset (Fin n) => sq_nonneg (fourier f T))).trans_eq (unit_mass f)
  have singleton_image : L = Finset.univ.image (fun i : Fin n => ({i} : Finset (Fin n))) := by
    ext S
    simp [L, Finset.card_eq_one, eq_comm]
  change (∑ S ∈ L, p S * Real.log (W / p S)) ≤ _
  calc
    _ ≤ ∑ S ∈ L, |fourier f S| := Finset.sum_le_sum fun S _ => atom_cost _ _ hW hW1
    _ = ∑ i : Fin n, |fourier f {i}| := by
      rw [singleton_image, Finset.sum_image]
      exact fun _ _ _ _ h => Finset.singleton_injective h
    _ ≤ ∑ i : Fin n, ∑ T ∈ Finset.univ.filter (fun T : Finset (Fin n) => i ∈ T), p T :=
      Finset.sum_le_sum fun i _ => coefficient_le_coordinate f {i} i (Finset.mem_singleton_self i)
    _ = totalInfluence f := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ => ?_
      simp [Finset.sum_ite_mem, nsmul_eq_mul, p]

/-- The uniform comparison distribution bounds the entropy of any finite list of
nonnegative weights by its total mass times the log of its number of possible outcomes. -/
private lemma entropy_card_bound {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (M : ℝ) (hM : 0 < M) (hs : (s.card : ℝ) ≤ M) :
    ∑ i ∈ s, p i * Real.log ((∑ j ∈ s, p j) / p i) ≤ (∑ i ∈ s, p i) * Real.log M := by
  classical
  let W := ∑ j ∈ s, p j
  change (∑ i ∈ s, p i * Real.log (W / p i)) ≤ W * Real.log M
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hp j
  rcases eq_or_lt_of_le hW with hz | hW
  · simp [← hz]
  have tangent (i : α) :
      p i * Real.log (W / p i) ≤ p i * Real.log M + W/M - p i := by
    rcases eq_or_lt_of_le (hp i) with hz | hx
    · simp [← hz, div_nonneg hW.le hM.le]
    have hratio : W / p i = M * ((W/M) / p i) := by field_simp
    rw [hratio, Real.log_mul hM.ne' (by positivity), mul_add]
    have hlog := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (show 0 < W / M / p i by positivity)) hx.le
    have hc : p i * (W / M / p i - 1) = W / M - p i := by field_simp
    linarith
  calc
    _ ≤ ∑ i ∈ s, (p i * Real.log M + W / M - p i) :=
      Finset.sum_le_sum fun i _ => tangent i
    _ = W * Real.log M + (s.card : ℝ) * (W/M) - W := by
      rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.sum_mul,
        Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_right hs (div_nonneg hW.le hM.le)
      have he : M * (W/M) = W := by field_simp
      linarith


private lemma log_four_pow (k : ℕ) : Real.log ((4 : ℝ)^k) ≤ 2*k := by
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow, Real.log_pow]
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have ht : Real.log 2 ≤ 1 := by linarith
  have hk := mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) k)
  push_cast
  nlinarith

/-- A complete layer with at most 4^k nonzero atoms costs at most twice its influence. -/
lemma sparse_layer {α : Type*} (s : Finset α) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) (k : ℕ)
    (hs : (s.filter (fun i => p i ≠ 0)).card ≤ 4^k) :
    ∑ i ∈ s, p i * Real.log ((∑ j ∈ s, p j) / p i) ≤ (2 * k) * ∑ i ∈ s, p i := by
  classical
  let B := s.filter (fun i => p i ≠ 0)
  have hmass : (∑ i ∈ B, p i) = ∑ i ∈ s, p i := Finset.sum_filter_ne_zero _
  have cost := entropy_card_bound B p hp ((4:ℝ)^k) (by positivity) (by exact_mod_cast hs)
  rw [hmass] at cost
  have trim : (∑ i ∈ B, p i * Real.log ((∑ j ∈ s, p j) / p i)) =
      ∑ i ∈ s, p i * Real.log ((∑ j ∈ s, p j) / p i) :=
    Finset.sum_filter_of_ne fun i _ h => by
      contrapose! h
      simp [h]
  rw [trim] at cost
  calc
    _ ≤ _ := cost
    _ ≤ _ := by
      rw [mul_comm (2 * (k:ℝ))]
      exact mul_le_mul_of_nonneg_left (log_four_pow k) (Finset.sum_nonneg fun i _ => hp i)

/-- Grouping by equal mass separates the uniform choice inside a magnitude
class from the choice of the class. Zero weights are included with zero cost. -/
lemma magnitude_chain {α : Type*} (s : Finset α) (p : α → ℝ) (hp : ∀ i, 0 ≤ p i) :
    let W := ∑ i ∈ s, p i
    let m (v : ℝ) : ℝ := (s.filter (fun i => p i = v)).card
    ∑ i ∈ s, p i * Real.log (W / p i) =
      (∑ v ∈ s.image p, m v * v * Real.log (m v)) +
       ∑ v ∈ s.image p, m v * v * Real.log (W / (m v * v)) := by
  classical
  intro W m
  rw [← Finset.sum_add_distrib, ← Finset.sum_fiberwise_of_maps_to
    (s := s) (t := s.image p) (g := p) (fun i hi => Finset.mem_image_of_mem p hi)]
  refine Finset.sum_congr rfl fun v hv => ?_
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  have hgroup : ∑ i ∈ s.filter (fun i => p i = p a), p i * Real.log (W/p i) =
      m (p a) * (p a * Real.log (W / p a)) := by
    calc
      _ = ∑ _i ∈ s.filter (fun i => p i = p a), p a * Real.log (W/p a) :=
        Finset.sum_congr rfl fun i hi => by rw [(Finset.mem_filter.mp hi).2]
      _ = _ := by simp [m, nsmul_eq_mul]
  rw [hgroup]
  rcases eq_or_lt_of_le (hp a) with hz | hv
  · simp [← hz]
  have hm : 0 < m (p a) := by
    change 0 < (((s.filter (fun i => p i = p a)).card : ℕ) : ℝ)
    exact_mod_cast (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩ :
      0 < (s.filter (fun i => p i = p a)).card)
  have hW : 0 < W := hv.trans_le (Finset.single_le_sum (fun i _ => hp i) ha)
  rw [← mul_add, ← Real.log_mul hm.ne' (div_ne_zero hW.ne' (mul_pos hm hv).ne')]
  have h : m (p a) * (W / (m (p a) * p a)) = W / p a := by field_simp
  rw [h, mul_assoc]

/-- Summing the first moment over any selection of complete levels gives at most total influence. -/
private lemma selected_influence {n : ℕ} (f : (Fin n → Bool) → Bool) (A : Finset ℕ) :
    ∑ k ∈ A, (k:ℝ) * ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
      fourier f S ^ 2 ≤ totalInfluence f := by
  classical
  calc
    _ = ∑ k ∈ A, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.card = k),
        (S.card:ℝ) * fourier f S ^ 2 := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun S hS => by rw [(Finset.mem_filter.mp hS).2]
    _ = _ := Finset.sum_fiberwise_eq_sum_filter Finset.univ A Finset.card _
    _ ≤ totalInfluence f := Finset.sum_le_univ_sum_of_nonneg fun S => by positivity

private lemma class_weight {α : Type*} (s : Finset α) (p : α → ℝ) (v : ℝ) :
    ((s.filter (fun i => p i = v)).card : ℝ) * v = ∑ i ∈ s.filter (fun i => p i = v), p i := by
  classical
  calc
    _ = ∑ _i ∈ s.filter (fun i => p i = v), v := by simp [nsmul_eq_mul]
    _ = _ := Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2.symm

private lemma class_weights_sum {α : Type*} (s : Finset α) (p : α → ℝ) :
    (∑ v ∈ s.image p, ((s.filter (fun i => p i = v)).card : ℝ) * v) = ∑ i ∈ s, p i := by
  classical
  simp_rw [class_weight]
  exact Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_image_of_mem p hi) p

private lemma class_multiplicity_pos {α : Type*} (s : Finset α) (p : α → ℝ)
    (v : ℝ) (hv : v ∈ s.image p) : 0 < ((s.filter (fun i => p i = v)).card : ℝ) := by
  classical
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
  exact_mod_cast (Finset.card_pos.mpr ⟨a, Finset.mem_filter.mpr ⟨ha, rfl⟩⟩ :
    0 < (s.filter (fun i => p i = p a)).card)

/-- Only magnitude classes of multiplicity above 4^k can have excess within-class cost. -/
private lemma low_multiplicity_cost {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) :
    let m (v : ℝ) : ℝ := (s.filter (fun i => p i = v)).card
    (∑ v ∈ s.image p, m v * v * Real.log (m v)) ≤
      (∑ v ∈ (s.image p).filter (fun v => (4:ℝ)^k < m v), m v * v * Real.log (m v)) +
      (2 * k) * ∑ i ∈ s, p i := by
  classical
  intro m
  let B := (s.image p).filter (fun v => ¬(4:ℝ)^k < m v)
  have hq (v : ℝ) : 0 ≤ m v * v := by
    change 0 ≤ ((s.filter (fun i => p i = v)).card : ℝ) * v
    rw [class_weight]
    exact Finset.sum_nonneg fun i _ => hp i
  have bound : (∑ v ∈ B, m v * v * Real.log (m v)) ≤ (2*k) * ∑ i ∈ s, p i := by
    calc
      _ ≤ ∑ v ∈ B, m v * v * (2*k) := by
        refine Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left ?_ (hq v)
        have h := Finset.mem_filter.mp hv
        exact (Real.log_le_log (class_multiplicity_pos s p v h.1) (le_of_not_gt h.2)).trans
          (log_four_pow k)
      _ ≤ ∑ v ∈ s.image p, m v * v * (2*k) :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun v _ _ =>
          mul_nonneg (hq v) (by positivity)
      _ = _ := by rw [← Finset.sum_mul, class_weights_sum, mul_comm]
  change _ ≤ _ + _
  rw [← Finset.sum_filter_add_sum_filter_not (s.image p) (fun v => (4:ℝ)^k < m v)
    (fun v => m v * v * Real.log (m v))]
  exact add_le_add le_rfl bound

/-- When a level has at most 4^k different positive masses, the entropy of its
class choice is at most twice the influence of the level, regardless of multiplicities. -/
private lemma few_values_cost {α : Type*} (s : Finset α) (p : α → ℝ)
    (hp : ∀ i, 0 ≤ p i) (k : ℕ) (h : ((s.image p).filter (fun v => v ≠ 0)).card ≤ 4^k) :
    let m (v : ℝ) : ℝ := (s.filter (fun i => p i = v)).card
    ∑ v ∈ s.image p, m v * v * Real.log ((∑ i ∈ s, p i) / (m v * v)) ≤
      (2*k) * ∑ i ∈ s, p i := by
  classical
  intro m
  let q (v : ℝ) := m v * v
  have hq (v : ℝ) : 0 ≤ q v := by
    change 0 ≤ ((s.filter (fun i => p i = v)).card : ℝ) * v
    rw [class_weight]
    exact Finset.sum_nonneg fun i _ => hp i
  have he : (s.image p).filter (fun v => q v ≠ 0) = (s.image p).filter (fun v => v ≠ 0) := by
    ext v
    by_cases hv : v ∈ s.image p
    · have hm : m v ≠ 0 := (class_multiplicity_pos s p v hv).ne'
      simp [hv, q, hm]
    · simp [hv]
  have hs := sparse_layer (s.image p) q hq k (by rwa [he])
  change ∑ v ∈ s.image p, q v * Real.log ((∑ i ∈ s, p i) / q v) ≤ _
  have hw : (∑ v ∈ s.image p, q v) = ∑ i ∈ s, p i := class_weights_sum s p
  simpa only [hw] using hs

/-- Within a degree k, only the coefficient values occurring more than 4^k
times enter this bound. The mass of a class of size m and value v is m v. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    let p (S : Finset (Fin n)) := fourier f S ^ 2
    let L (k : ℕ) := Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)
    let m (k : ℕ) (v : ℝ) : ℝ := ((L k).filter (fun T => p T = v)).card
    ∑ k ∈ Finset.Ico 2 n, ∑ v ∈ ((L k).image p).filter (fun v => (4:ℝ)^k < m k v),
      m k v * v * Real.log (m k v) ≤ (C:ℝ) * totalInfluence f

/-- Entropy of the choice of coefficient value, restricted to degrees with
more than 4^k distinct positive squared coefficients. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, 2 ≤ n → ∀ f : (Fin n → Bool) → Bool,
    let p (S : Finset (Fin n)) := fourier f S ^ 2
    let L (k : ℕ) := Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)
    let m (k : ℕ) (v : ℝ) : ℝ := ((L k).filter (fun T => p T = v)).card
    ∑ k ∈ (Finset.Ico 2 n).filter (fun k => 4^k < (((L k).image p).filter (fun v => v ≠ 0)).card),
      ∑ v ∈ (L k).image p, m k v * v * Real.log ((∑ T ∈ L k, p T) / (m k v * v))
      ≤ (C:ℝ) * totalInfluence f

theorem main : H1 → H2 → OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1.H2 := by
  classical
  rintro ⟨C, hC⟩ ⟨D, hD⟩
  refine ⟨C + D + 5, ?_⟩
  intro n hn f
  let p (S : Finset (Fin n)) := fourier f S ^ 2
  let L (k : ℕ) := Finset.univ.filter (fun S : Finset (Fin n) => S.card = k)
  let W (k : ℕ) := ∑ S ∈ L k, p S
  let E (k : ℕ) := ∑ S ∈ L k, p S * Real.log (W k / p S)
  let V (k : ℕ) := (L k).image p
  let m (k : ℕ) (v : ℝ) : ℝ := ((L k).filter (fun T => p T = v)).card
  let J (k : ℕ) := ∑ v ∈ V k, m k v * v * Real.log (m k v)
  let tail (k : ℕ) := ∑ v ∈ (V k).filter (fun v => (4:ℝ)^k < m k v),
    m k v * v * Real.log (m k v)
  let B (k : ℕ) := ∑ v ∈ V k, m k v * v * Real.log (W k / (m k v * v))
  let deg := Finset.Ico 2 n
  let diverse (k : ℕ) := 4^k < ((V k).filter (fun v => v ≠ 0)).card
  have hp (S : Finset (Fin n)) : 0 ≤ p S := sq_nonneg _
  have total (A : Finset ℕ) : (∑ k ∈ A, (2*k) * W k) ≤ 2 * totalInfluence f := by
    calc
      _ = 2 * ∑ k ∈ A, (k:ℝ) * W k := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (selected_influence f A) (by norm_num)
  have first : (∑ k ∈ deg, J k) ≤ (C:ℝ) * totalInfluence f + 2 * totalInfluence f := by
    calc
      _ ≤ ∑ k ∈ deg, (tail k + (2*k) * W k) :=
        Finset.sum_le_sum fun k _ => low_multiplicity_cost (L k) p hp k
      _ ≤ _ := by rw [Finset.sum_add_distrib]; exact add_le_add (hC n hn f) (total deg)
  have second : (∑ k ∈ deg, B k) ≤ (D:ℝ) * totalInfluence f + 2 * totalInfluence f := by
    have few : (∑ k ∈ deg.filter (fun k => ¬ diverse k), B k) ≤ 2 * totalInfluence f := by
      refine le_trans (Finset.sum_le_sum fun k hk => ?_) (total _)
      exact few_values_cost (L k) p hp k (Nat.le_of_not_gt (Finset.mem_filter.mp hk).2)
    rw [← Finset.sum_filter_add_sum_filter_not deg diverse B]
    exact add_le_add (hD n hn f) few
  have interior : (∑ k ∈ deg, E k) = (∑ k ∈ deg, J k) + ∑ k ∈ deg, B k := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => magnitude_chain (L k) p hp
  have hgroup :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => 1 ≤ S.card ∧ S.card < n),
        p S * Real.log (W S.card / p S)) = ∑ k ∈ Finset.Ico 1 n, E k := by
    calc
      _ = ∑ k ∈ Finset.Ico 1 n, ∑ S ∈ L k, p S * Real.log (W S.card / p S) := by
        simpa only [Finset.mem_Ico, L] using
          (Finset.sum_fiberwise_eq_sum_filter Finset.univ (Finset.Ico 1 n)
            (fun S : Finset (Fin n) => S.card) (fun S => p S * Real.log (W S.card / p S))).symm
      _ = _ := Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun S hS =>
        by rw [(Finset.mem_filter.mp hS).2]
  have levels : Finset.Ico 1 n = insert 1 (Finset.Ico 2 n) := by
    ext k
    simp only [Finset.mem_Ico, Finset.mem_insert]
    omega
  change (∑ S ∈ Finset.univ.filter _, p S * Real.log (W S.card / p S)) ≤ _
  rw [hgroup, levels, Finset.sum_insert (by simp)]
  change E 1 + (∑ k ∈ deg, E k) ≤ _
  rw [interior]
  have lone : E 1 ≤ totalInfluence f := singleton_level f
  push_cast
  linarith

end OMA.R_wpc_entropy_influence_conjecture_R1_H2_R1_H2_R1

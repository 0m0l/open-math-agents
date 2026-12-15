import OMAReductions.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Int.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exact certificate for the Vega13 mass stratum. The proof checks every selector row, half-mass identity and graph-energy inequality. -/

namespace W22Vega13.AffineSelectors
open scoped BigOperators
variable {V : Type*} [Fintype V]
noncomputable def line (A : V → V → ℤ) (w : V → ℝ) (i : V) : ℝ :=
  ∑ j, (A i j : ℝ) * w j
noncomputable def energy (R : V → V → Prop) [DecidableRel R] (s : V → ℝ) : ℝ :=
  ∑ i, ∑ j, if R i j then s i * s j else 0
theorem doubled_mass (A : V → V → ℤ) (D : ℤ) (w : V → ℝ)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D) :
    2 * (∑ i, line A w i) = (D : ℝ) * ∑ j, w j := by
  unfold line
  rw [Finset.sum_comm, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  have hc : (2 : ℝ) * (∑ i, (A i j : ℝ)) = (D : ℝ) := by exact_mod_cast hcol j
  rw [hc]
theorem energy_div (R : V → V → Prop) [DecidableRel R] (L : V → ℝ) (D : ℝ) :
    energy R (fun i => L i / D) = energy R L / D ^ 2 := by
  unfold energy
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, div_mul_div_comm, pow_two]
  · simp only [if_neg h, zero_div]
theorem half_of_margin
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : V → V → ℤ) (D : ℤ) (hD : 0 < D)
    (hcol : ∀ j, 2 * (∑ i, A i j) = D)
    (hrow : ∀ i, 0 ≤ line A w i ∧ line A w i ≤ (D : ℝ) * w i)
    (hm : 0 ≤ (∑ j, w j)^2 - 25 * energy R (line A w) / (D : ℝ)^2) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  have hd : 0 < (D : ℝ) := by exact_mod_cast hD
  refine ⟨fun i => line A w i / (D : ℝ), ?_, ?_, ?_⟩
  · intro i
    exact ⟨div_nonneg (hrow i).1 hd.le, (div_le_iff₀ hd).2 (by
      simpa only [mul_comm (D : ℝ)] using (hrow i).2)⟩
  · rw [← Finset.sum_div]
    apply (div_eq_iff (ne_of_gt hd)).2
    have h := doubled_mass A D w hcol
    rw [hw, mul_one] at h
    linarith
  · rw [energy_div, ← mul_div_assoc]
    rw [hw, one_pow] at hm
    linarith
theorem half_of_mixture {K : Type*} [Fintype K] [Nonempty K]
    (R : V → V → Prop) [DecidableRel R] (w : V → ℝ) (hw : (∑ j, w j) = 1)
    (A : K → V → V → ℤ) (D : K → ℤ) (a : K → ℝ)
    (hD : ∀ k, 0 < D k) (ha : ∀ k, 0 < a k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = D k)
    (hrow : ∀ k i, 0 ≤ line (A k) w i ∧ line (A k) w i ≤ (D k : ℝ) * w i)
    (hm : 0 ≤ ∑ k, a k * ((∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2)) :
    ∃ s : V → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ w i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  classical
  let m (k : K) := (∑ j, w j)^2 - 25 * energy R (line (A k) w) / (D k : ℝ)^2
  have hx : ∃ k, 0 ≤ m k := by
    by_contra h
    have hneg (k : K) : a k * m k < 0 :=
      mul_neg_of_pos_of_neg (ha k) (lt_of_not_ge (fun hk => h ⟨k, hk⟩))
    have hn : (∑ k, a k * m k) < ∑ _k : K, (0 : ℝ) := by
      apply Finset.sum_lt_sum
      · exact fun k _ => (hneg k).le
      · obtain ⟨k⟩ := ‹Nonempty K›
        exact ⟨k, Finset.mem_univ k, hneg k⟩
    rw [Finset.sum_const_zero] at hn
    exact (not_lt_of_ge hm) hn
  obtain ⟨k, hk⟩ := hx
  exact half_of_margin R w hw (A k) (D k) (hD k) (hcol k) (hrow k) hk
end W22Vega13.AffineSelectors

namespace W22Vega13.PackedRadix
abbrev Coeff (n : ℕ) := Fin n → ℤ
def pack (base : ℤ) : {n : ℕ} → Coeff n → ℤ
  | 0, _ => 0
  | _ + 1, f => f 0 + base * pack base (fun i => f i.succ)
theorem pack_add (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i + g i) = pack base f + pack base g := by
  induction n with
  | zero => simp only [pack, add_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_sub (base : ℤ) {n : ℕ} (f g : Coeff n) :
    pack base (fun i => f i - g i) = pack base f - pack base g := by
  induction n with
  | zero => simp only [pack, sub_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ) (fun i => g i.succ)]
    ring
theorem pack_scale (base k : ℤ) {n : ℕ} (f : Coeff n) :
    pack base (fun i => k * f i) = k * pack base f := by
  induction n with
  | zero => simp only [pack, mul_zero]
  | succ n ih =>
    simp only [pack]
    rw [ih (fun i => f i.succ)]
    ring
theorem pack_zero (base : ℤ) (n : ℕ) : pack base (fun _ : Fin n => (0 : ℤ)) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [pack, ih, mul_zero, add_zero]
def linearCombination {n : ℕ} (terms : List (ℕ × Coeff n)) : Coeff n :=
  fun i => (terms.map fun t => (t.1 : ℤ) * t.2 i).sum
theorem pack_combination (base : ℤ) {n : ℕ} (terms : List (ℕ × Coeff n)) :
    pack base (linearCombination terms) =
      (terms.map fun t => (t.1 : ℤ) * pack base t.2).sum := by
  induction terms with
  | nil =>
    exact pack_zero base n
  | cons a t ih =>
    have heq : linearCombination (a :: t) =
        fun i => (a.1 : ℤ) * a.2 i + linearCombination t i := by
      funext i
      simp only [linearCombination, List.map_cons, List.sum_cons]
    rw [heq, pack_add, pack_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def checkGuards (base guard : ℤ) : ℕ → ℤ → Bool
  | 0, _ => true
  | n + 1, value => decide (guard ≤ value % base) && checkGuards base guard n (value / base)
theorem checkGuards_sound (base guard : ℤ) {n : ℕ} (f : Coeff n)
    (hb : 0 < base) (hbound : ∀ i, 0 ≤ guard + f i ∧ guard + f i < base)
    (hc : checkGuards base guard n (pack base (fun i => guard + f i)) = true) :
    ∀ i, 0 ≤ f i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    let tail : Coeff n := fun i => f i.succ
    let tv : ℤ := pack base (fun i => guard + tail i)
    change (decide (guard ≤ (guard + f 0 + base * tv) % base) &&
      checkGuards base guard n ((guard + f 0 + base * tv) / base)) = true at hc
    obtain ⟨hhead, htail⟩ := Bool.and_eq_true_iff.mp hc
    have hh : 0 ≤ f 0 := by
      have hh' := of_decide_eq_true hhead
      rw [Int.add_mul_emod_self_left, Int.emod_eq_of_lt (hbound 0).1 (hbound 0).2] at hh'
      linarith
    have hq : (guard + f 0 + base * tv) / base = tv := by
      rw [Int.add_mul_ediv_left _ _ (ne_of_gt hb),
        Int.ediv_eq_zero_of_lt (hbound 0).1 (hbound 0).2, zero_add]
    rw [hq] at htail
    have htail' : ∀ i, 0 ≤ tail i := ih tail (fun i => hbound i.succ) htail
    exact Fin.cases hh (fun i => htail' i)
def sumPacked (terms : List (ℕ × ℤ)) : ℤ :=
  (terms.map fun t => (t.1 : ℤ) * t.2).sum
def totalWeight {α : Type*} (terms : List (ℕ × α)) : ℕ := (terms.map Prod.fst).sum
theorem combination_abs_bound {n : ℕ} (terms : List (ℕ × Coeff n)) (bound : ℤ)
    (_hb : 0 ≤ bound) (ht : ∀ t ∈ terms, ∀ i, -bound ≤ t.2 i ∧ t.2 i ≤ bound) :
    ∀ i, -(totalWeight terms : ℤ) * bound ≤ linearCombination terms i ∧
       linearCombination terms i ≤ (totalWeight terms : ℤ) * bound := by
  induction terms with
  | nil =>
    intro i
    simp only [totalWeight, linearCombination, List.map_nil, List.sum_nil, Int.natCast_zero,
      neg_zero, zero_mul, le_refl, and_self]
  | cons a t ih =>
    intro i
    have ha := ht a (List.mem_cons_self) i
    have hrest := ih (fun u hu => ht u (List.mem_cons_of_mem a hu)) i
    have hw : (0 : ℤ) ≤ a.1 := Int.natCast_nonneg _
    have hlo := mul_le_mul_of_nonneg_left ha.1 hw
    have hhi := mul_le_mul_of_nonneg_left ha.2 hw
    simp only [totalWeight, linearCombination, List.map_cons, List.sum_cons, Int.natCast_add]
    dsimp only [totalWeight, linearCombination] at hrest
    constructor <;> nlinarith only [hrest.1, hrest.2, hlo, hhi]
structure Entry (n : ℕ) where
  coeff : Coeff n
  value : ℤ
def entriesCoeff {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × Coeff n) :=
  ts.map fun t => (t.1, t.2.coeff)
def entriesValue {n : ℕ} (ts : List (ℕ × Entry n)) : List (ℕ × ℤ) :=
  ts.map fun t => (t.1, t.2.value)
def Correct {n : ℕ} (base bound : ℤ) (e : Entry n) : Prop :=
  e.value = pack base e.coeff ∧ ∀ i, -bound ≤ e.coeff i ∧ e.coeff i ≤ bound
theorem entries_pack {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (ht : ∀ t ∈ ts, Correct base bound t.2) :
    pack base (linearCombination (entriesCoeff ts)) = sumPacked (entriesValue ts) := by
  rw [pack_combination]
  unfold sumPacked entriesValue entriesCoeff
  simp only [List.map_map]
  congr 1
  apply List.map_congr_left
  intro t hmem
  dsimp only [Function.comp_apply]
  rw [(ht t hmem).1]
theorem entries_bound {n : ℕ} (base bound : ℤ) (ts : List (ℕ × Entry n))
    (hb : 0 ≤ bound) (ht : ∀ t ∈ ts, Correct base bound t.2) (i : Fin n) :
    -(totalWeight ts : ℤ) * bound ≤ linearCombination (entriesCoeff ts) i ∧
      linearCombination (entriesCoeff ts) i ≤ (totalWeight ts : ℤ) * bound := by
  have h := combination_abs_bound (entriesCoeff ts) bound hb
    (by
      intro t hmem j
      obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hmem
      exact (ht u hu).2 j) i
  have hweight : totalWeight (entriesCoeff ts) = totalWeight ts := by
    clear h ht
    induction ts with
    | nil => rfl
    | cons u us ih =>
      change u.1 + totalWeight (entriesCoeff us) = u.1 + totalWeight us
      rw [ih]
  rw [hweight] at h
  exact h
def checkPacked {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n)) : Bool :=
  decide (0 ≤ bound ∧ bound * ((totalWeight lhs : ℤ) + (totalWeight rhs : ℤ)) < guard ∧
    2 * guard ≤ base) &&
    checkGuards base guard n (pack base (fun _ : Fin n => guard) +
      sumPacked (entriesValue lhs) - sumPacked (entriesValue rhs))
theorem checkPacked_sound {n : ℕ} (base guard bound : ℤ) (lhs rhs : List (ℕ × Entry n))
    (hl : ∀ t ∈ lhs, Correct base bound t.2) (hr : ∀ t ∈ rhs, Correct base bound t.2)
    (hc : checkPacked base guard bound lhs rhs = true) :
    ∀ i, 0 ≤ linearCombination (entriesCoeff lhs) i - linearCombination (entriesCoeff rhs) i := by
  obtain ⟨hbound', hcheck⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hsize, hbase⟩ := of_decide_eq_true hbound'
  let l := linearCombination (entriesCoeff lhs)
  let r := linearCombination (entriesCoeff rhs)
  have hmass : 0 ≤ (totalWeight lhs : ℤ) + (totalWeight rhs : ℤ) :=
    add_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
  have hg : 0 < guard := lt_of_le_of_lt (mul_nonneg hb hmass) hsize
  have hpos : 0 < base := by linarith
  have hlim (i : Fin n) : 0 ≤ guard + (l i - r i) ∧ guard + (l i - r i) < base := by
    have hli := entries_bound base bound lhs hb hl i
    have hri := entries_bound base bound rhs hb hr i
    change -(totalWeight lhs : ℤ) * bound ≤ l i ∧ l i ≤ (totalWeight lhs : ℤ) * bound at hli
    change -(totalWeight rhs : ℤ) * bound ≤ r i ∧ r i ≤ (totalWeight rhs : ℤ) * bound at hri
    constructor <;> nlinarith only [hsize, hbase, hli.1, hli.2, hri.1, hri.2]
  have heq : pack base (fun i => guard + (l i - r i)) =
      pack base (fun _ : Fin n => guard) + sumPacked (entriesValue lhs) -
        sumPacked (entriesValue rhs) := by
    rw [pack_add, pack_sub, entries_pack base bound lhs hl, entries_pack base bound rhs hr]
    ring
  apply checkGuards_sound base guard (fun i => l i - r i) hpos hlim
  rw [heq]
  exact hcheck
end W22Vega13.PackedRadix

namespace W22Vega13.QuadraticCertificate
open scoped BigOperators
abbrev Linear (n : ℕ) := Fin n → ℤ
abbrev Quadratic (n : ℕ) := Fin n → Fin n → ℤ
noncomputable def evalLinear {n : ℕ} (l : Linear n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, (l i : ℝ) * x i
noncomputable def eval {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, (q i j : ℝ) * x i * x j
def add {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j + r i j
def sub {n : ℕ} (q r : Quadratic n) : Quadratic n := fun i j => q i j - r i j
def scale {n : ℕ} (a : ℕ) (q : Quadratic n) : Quadratic n := fun i j => (a : ℤ) * q i j
def transpose {n : ℕ} (q : Quadratic n) : Quadratic n := fun i j => q j i
def outer {n : ℕ} (l m : Linear n) : Quadratic n := fun i j => l i * m j
theorem eval_add {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (add q r) x = eval q x + eval r x := by
  simp only [eval, add, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_sub {n : ℕ} (q r : Quadratic n) (x : Fin n → ℝ) :
    eval (sub q r) x = eval q x - eval r x := by
  simp only [eval, sub, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_scale {n : ℕ} (a : ℕ) (q : Quadratic n) (x : Fin n → ℝ) :
    eval (scale a q) x = (a : ℝ) * eval q x := by
  simp only [eval, scale, Int.cast_mul, Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem eval_transpose {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ) :
    eval (transpose q) x = eval q x := by
  unfold eval transpose
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring
theorem eval_outer {n : ℕ} (l m : Linear n) (x : Fin n → ℝ) :
    eval (outer l m) x = evalLinear l x * evalLinear m x := by
  calc
    _ = ∑ i, ∑ j, ((l i : ℝ) * x i) * ((m j : ℝ) * x j) := by
      unfold eval outer
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Int.cast_mul]
      ring
    _ = _ := by
      unfold evalLinear
      symm
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
theorem eval_nonneg_of_coefficients {n : ℕ} (q : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hq : ∀ i j, 0 ≤ q i j) : 0 ≤ eval q x := by
  unfold eval
  refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
  exact mul_nonneg (mul_nonneg (Int.cast_nonneg (hq i j)) (hx i)) (hx j)
theorem eval_nonneg_of_symmetric_coefficients {n : ℕ}
    (q : Quadratic n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hq : ∀ i j, i ≤ j → 0 ≤ q i j + q j i) : 0 ≤ eval q x := by
  have hall (i j : Fin n) : 0 ≤ q i j + q j i := by
    by_cases hij : i ≤ j
    · exact hq i j hij
    · simpa only [add_comm] using hq j i (le_of_not_ge hij)
  have hs := eval_nonneg_of_coefficients (add q (transpose q)) x hx hall
  rw [eval_add, eval_transpose] at hs
  linarith
def combination {n : ℕ} (terms : List (ℕ × Quadratic n)) : Quadratic n :=
  fun i j => (terms.map fun t => (t.1 : ℤ) * t.2 i j).sum
theorem combination_cons {n : ℕ} (t : ℕ × Quadratic n)
    (terms : List (ℕ × Quadratic n)) :
    combination (t :: terms) = add (scale t.1 t.2) (combination terms) := by
  funext i j
  simp only [combination, List.map_cons, List.sum_cons, add, scale]
theorem eval_combination {n : ℕ} (terms : List (ℕ × Quadratic n)) (x : Fin n → ℝ) :
    eval (combination terms) x = (terms.map fun t => (t.1 : ℝ) * eval t.2 x).sum := by
  induction terms with
  | nil =>
    simp only [combination, List.map_nil, List.sum_nil, eval, Int.cast_zero,
      zero_mul, Finset.sum_const_zero]
  | cons t terms ih =>
    rw [combination_cons, eval_add, eval_scale, ih]
    simp only [List.map_cons, List.sum_cons]
theorem eval_combination_nonneg {n : ℕ} (terms : List (ℕ × Quadratic n))
    (x : Fin n → ℝ) (ht : ∀ t ∈ terms, 0 ≤ eval t.2 x) :
    0 ≤ eval (combination terms) x := by
  rw [eval_combination]
  apply List.sum_nonneg
  intro a ha
  obtain ⟨t, ht', rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg t.1) (ht t ht')
abbrev ProductTerm (m : ℕ) := ℕ × Fin m × Fin m
abbrev SquareTerm (n : ℕ) := ℕ × Linear n
def products {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer (forms t.2.1) (forms t.2.2)))
def squares {n : ℕ} (terms : List (SquareTerm n)) : Quadratic n :=
  combination (terms.map fun t => (t.1, outer t.2 t.2))
def generators {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Quadratic n :=
  add (add (products forms pt) (squares st)) (scale d density)
theorem eval_products_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (terms : List (ProductTerm m)) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) : 0 ≤ eval (products forms terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_nonneg (hf u.2.1) (hf u.2.2)
theorem eval_squares_nonneg {n : ℕ} (terms : List (SquareTerm n))
    (x : Fin n → ℝ) : 0 ≤ eval (squares terms) x := by
  apply eval_combination_nonneg
  intro t ht
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rw [eval_outer]
  exact mul_self_nonneg _
theorem eval_generators_nonneg {n m : ℕ} (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hf : ∀ i, 0 ≤ evalLinear (forms i) x) (hd : 0 ≤ eval density x) :
    0 ≤ eval (generators forms pt st d density) x := by
  rw [generators, eval_add, eval_add, eval_scale]
  exact add_nonneg (add_nonneg (eval_products_nonneg forms pt x hf)
    (eval_squares_nonneg st x)) (mul_nonneg (Nat.cast_nonneg d) hd)
def check {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) : Bool :=
  decide (∀ i j : Fin n, i ≤ j →
    0 ≤ sub lhs (generators forms pt st d density) i j +
      sub lhs (generators forms pt st d density) j i)
theorem check_sound {n m : ℕ} (lhs : Quadratic n) (forms : Fin m → Linear n)
    (pt : List (ProductTerm m)) (st : List (SquareTerm n))
    (d : ℕ) (density : Quadratic n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ i, 0 ≤ evalLinear (forms i) x)
    (hd : 0 ≤ eval density x) (hc : check lhs forms pt st d density = true) :
    0 ≤ eval lhs x := by
  have hr : ∀ i j : Fin n, i ≤ j →
      0 ≤ sub lhs (generators forms pt st d density) i j +
        sub lhs (generators forms pt st d density) j i := of_decide_eq_true hc
  have hs := eval_nonneg_of_symmetric_coefficients
    (sub lhs (generators forms pt st d density)) x hx hr
  rw [eval_sub] at hs
  have hg := eval_generators_nonneg forms pt st d density x hf hd
  linarith
end W22Vega13.QuadraticCertificate

namespace W22Vega13.PackedMatrix
open scoped BigOperators
def pairs : List (Fin 13 × Fin 13) :=
  ((List.finRange 13).flatMap fun i => (List.finRange 13).map fun j => (i, j)).filter
    fun u => decide (u.1 ≤ u.2)
theorem pairs_length : pairs.length = 91 := by decide
def position (k : Fin 91) : Fin 13 × Fin 13 := pairs.get (k.cast pairs_length.symm)
theorem position_complete : ∀ i j : Fin 13, i ≤ j → ∃ k : Fin 91, position k = (i, j) := by
  intro i j hij
  have hmem : (i, j) ∈ pairs := by
    apply List.mem_filter.mpr
    refine ⟨List.mem_flatMap.mpr ⟨i, List.mem_finRange i, ?_⟩, decide_eq_true hij⟩
    exact List.mem_map.mpr ⟨j, List.mem_finRange j, rfl⟩
  obtain ⟨k, hk⟩ := List.get_of_mem hmem
  exact ⟨k.cast pairs_length, hk⟩
def coeffAt (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) : ℤ :=
  if i = j then q i i else q i j + q j i
def coeff (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (k : Fin 91) : ℤ := coeffAt q (position k).1 (position k).2
theorem coeffAt_add (q r : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.add q r) i j = coeffAt q i j + coeffAt r i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.add]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.add]
    ring
theorem coeffAt_scale (a : ℕ) (q : (W22Vega13.QuadraticCertificate.Quadratic 13)) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.scale a q) i j = (a : ℤ) * coeffAt q i j := by
  by_cases hij : i = j
  · simp only [coeffAt, if_pos hij, QuadraticCertificate.scale]
  · simp only [coeffAt, if_neg hij, QuadraticCertificate.scale, mul_add]
theorem coeffAt_combination (terms : List (ℕ × (W22Vega13.QuadraticCertificate.Quadratic 13))) (i j : Fin 13) :
    coeffAt (QuadraticCertificate.combination terms) i j =
      (terms.map fun t => (t.1 : ℤ) * coeffAt t.2 i j).sum := by
  induction terms with
  | nil =>
    by_cases hij : i = j <;>
      simp only [coeffAt, QuadraticCertificate.combination, List.map_nil, List.sum_nil,
        add_zero, ite_self]
  | cons t ts ih =>
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    simp only [List.map_cons, List.sum_cons]
structure MatrixEntry where
  matrix : (W22Vega13.QuadraticCertificate.Quadratic 13)
  value : ℤ
def entry (e : MatrixEntry) : PackedRadix.Entry 91 := ⟨coeff e.matrix, e.value⟩
def asEntries (ts : List (ℕ × MatrixEntry)) : List (ℕ × PackedRadix.Entry 91) :=
  ts.map fun t => (t.1, entry t.2)
def asMatrices (ts : List (ℕ × MatrixEntry)) : List (ℕ × (W22Vega13.QuadraticCertificate.Quadratic 13)) :=
  ts.map fun t => (t.1, t.2.matrix)
theorem entry_coefficients (ts : List (ℕ × MatrixEntry)) (k : Fin 91) :
    PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination (asMatrices ts)) k := by
  induction ts with
  | nil =>
    change 0 = coeffAt (QuadraticCertificate.combination []) (position k).1 (position k).2
    rw [coeffAt_combination]
    rfl
  | cons t ts ih =>
    change (t.1 : ℤ) * coeff t.2.matrix k +
        PackedRadix.linearCombination (PackedRadix.entriesCoeff (asEntries ts)) k =
      coeff (QuadraticCertificate.combination ((t.1, t.2.matrix) :: asMatrices ts)) k
    unfold coeff
    rw [QuadraticCertificate.combination_cons, coeffAt_add, coeffAt_scale, ih]
    rfl
def check (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry)) : Bool :=
  PackedRadix.checkPacked base guard bound (asEntries lhs) (asEntries rhs)
theorem check_sound (base guard bound : ℤ) (lhs rhs : List (ℕ × MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : check base guard bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (asMatrices lhs)) x := by
  have hl' (t) (ht : t ∈ asEntries lhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hl u hu
  have hr' (t) (ht : t ∈ asEntries rhs) : PackedRadix.Correct base bound t.2 := by
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hr u hu
  have hp := PackedRadix.checkPacked_sound base guard bound (asEntries lhs) (asEntries rhs)
    hl' hr' hc
  let a := QuadraticCertificate.combination (asMatrices lhs)
  let b := QuadraticCertificate.combination (asMatrices rhs)
  have hcoeff (i j : Fin 13) (hij : i ≤ j) : 0 ≤
      QuadraticCertificate.sub a b i j + QuadraticCertificate.sub a b j i := by
    obtain ⟨k, hk⟩ := position_complete i j hij
    have h := hp k
    rw [entry_coefficients lhs k, entry_coefficients rhs k] at h
    change 0 ≤ coeffAt a (position k).1 (position k).2 -
      coeffAt b (position k).1 (position k).2 at h
    rw [hk] at h
    change 0 ≤ coeffAt a i j - coeffAt b i j at h
    change 0 ≤ (a i j - b i j) + (a j i - b j i)
    by_cases hdiag : i = j
    · subst j
      simp only [coeffAt, if_true] at h
      linarith
    · simp only [coeffAt, if_neg hdiag] at h
      linarith
  have he := QuadraticCertificate.eval_nonneg_of_symmetric_coefficients
    (QuadraticCertificate.sub a b) x hx hcoeff
  rw [QuadraticCertificate.eval_sub] at he
  exact sub_nonneg.mp he
end W22Vega13.PackedMatrix

namespace W22Vega13.QuadraticCertificate
open scoped BigOperators
structure Constraint (n : ℕ) where
  form : Linear n
  strict : Bool
abbrev Context (n : ℕ) := List (Constraint n)
def Holds {n : ℕ} (c : Constraint n) (x : Fin n → ℝ) : Prop :=
  if c.strict then 0 < evalLinear c.form x else 0 ≤ evalLinear c.form x
def Valid {n : ℕ} (ctx : Context n) (x : Fin n → ℝ) : Prop :=
  ∀ c ∈ ctx, Holds c x
theorem Holds.nonneg {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) : 0 ≤ evalLinear c.form x := by
  cases hc : c.strict
  · simpa only [Holds, hc, Bool.false_eq_true, if_false] using h
  · exact le_of_lt (by simpa only [Holds, hc, if_true] using h)
theorem Holds.pos {n : ℕ} {c : Constraint n} {x : Fin n → ℝ}
    (h : Holds c x) (hc : c.strict = true) : 0 < evalLinear c.form x := by
  simpa only [Holds, hc, if_true] using h
def negLinear {n : ℕ} (l : Linear n) : Linear n := fun i => -l i
theorem evalLinear_neg {n : ℕ} (l : Linear n) (x : Fin n → ℝ) :
    evalLinear (negLinear l) x = -evalLinear l x := by
  simp only [evalLinear, negLinear, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
def linearCombination {n : ℕ} (ts : List (ℕ × Constraint n)) : Linear n :=
  fun i => (ts.map fun t => (t.1 : ℤ) * t.2.form i).sum
theorem evalLinear_combination {n : ℕ} (ts : List (ℕ × Constraint n)) (x : Fin n → ℝ) :
    evalLinear (linearCombination ts) x =
      (ts.map fun t => (t.1 : ℝ) * evalLinear t.2.form x).sum := by
  induction ts with
  | nil => simp only [evalLinear, linearCombination, List.map_nil, List.sum_nil,
      Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    have hstep : evalLinear (linearCombination (t :: ts)) x =
        (t.1 : ℝ) * evalLinear t.2.form x + evalLinear (linearCombination ts) x := by
      simp only [evalLinear, linearCombination, List.map_cons, List.sum_cons,
        Int.cast_add, Int.cast_mul, Int.cast_natCast, add_mul, mul_assoc,
        Finset.sum_add_distrib, Finset.mul_sum]
    rw [hstep, ih]
    simp only [List.map_cons, List.sum_cons]
theorem term_values_nonneg {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hc : Valid ctx x) :
    ∀ a ∈ (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x), 0 ≤ a := by
  intro a ha
  obtain ⟨⟨k, c⟩, hkc, rfl⟩ := List.mem_map.mp ha
  exact mul_nonneg (Nat.cast_nonneg k) (hc c (List.of_mem_zip hkc).2).nonneg
def checkImplication {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) : Bool :=
  decide (∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i)
theorem checkImplication_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (target : Linear n) (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : Valid ctx x) (hcheck : checkImplication ctx weights target = true) :
    0 ≤ evalLinear target x := by
  have hcoef : ∀ i, 0 ≤ target i - linearCombination (weights.zip ctx) i :=
    of_decide_eq_true hcheck
  have hl : evalLinear (linearCombination (weights.zip ctx)) x ≤ evalLinear target x := by
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_right (Int.cast_le.mpr (sub_nonneg.mp (hcoef i))) (hx i)
  have hn : 0 ≤ evalLinear (linearCombination (weights.zip ctx)) x := by
    rw [evalLinear_combination]
    exact List.sum_nonneg (term_values_nonneg ctx weights x hc)
  exact le_trans hn hl
def checkClosure {n : ℕ} (ctx : Context n) (weights : List ℕ) : Bool :=
  decide (∀ i, linearCombination (weights.zip ctx) i ≤ 0) &&
    (weights.zip ctx).any (fun t => decide (0 < t.1) && t.2.strict)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (weights : List ℕ)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x)
    (hcheck : checkClosure ctx weights = true) : False := by
  obtain ⟨hcoef', hpos'⟩ := Bool.and_eq_true_iff.mp hcheck
  have hcoef : ∀ i, linearCombination (weights.zip ctx) i ≤ 0 :=
    of_decide_eq_true hcoef'
  obtain ⟨⟨k, c⟩, hkc, hstrict⟩ := List.any_eq_true.mp hpos'
  obtain ⟨hk', hs⟩ := Bool.and_eq_true_iff.mp hstrict
  have hk : 0 < k := of_decide_eq_true hk'
  have hcv := hc c (List.of_mem_zip hkc).2
  have hn : evalLinear (linearCombination (weights.zip ctx)) x ≤ 0 := by
    unfold evalLinear
    exact Finset.sum_nonpos fun i _ =>
      mul_nonpos_of_nonpos_of_nonneg (Int.cast_nonpos.mpr (hcoef i)) (hx i)
  have hterm : 0 < (k : ℝ) * evalLinear c.form x :=
    mul_pos (Nat.cast_pos.mpr hk) (hcv.pos hs)
  have hm : (k : ℝ) * evalLinear c.form x ∈
      (weights.zip ctx).map (fun t => (t.1 : ℝ) * evalLinear t.2.form x) :=
    List.mem_map.mpr ⟨(k, c), hkc, rfl⟩
  have hle := List.single_le_sum (term_values_nonneg ctx weights x hc) _ hm
  rw [evalLinear_combination] at hn
  exact (not_lt_of_ge hn) (lt_of_lt_of_le hterm hle)
inductive CaseTree (n : ℕ) (Payload : Type*) where
  | leaf (payload : Payload)
  | closed (weights : List ℕ)
  | split (form : Linear n) (nonnegative negative : CaseTree n Payload)
def checkTree {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (ctx : Context n) : CaseTree n Payload → Bool
  | .leaf payload => leafCheck ctx payload
  | .closed weights => checkClosure ctx weights
  | .split l yes no =>
      checkTree leafCheck (ctx ++ [⟨l, false⟩]) yes &&
      checkTree leafCheck (ctx ++ [⟨negLinear l, true⟩]) no
theorem checkTree_sound {n : ℕ} {Payload : Type*}
    (leafCheck : Context n → Payload → Bool) (goal : (Fin n → ℝ) → Prop)
    (leafSound : ∀ ctx payload x, (∀ i, 0 ≤ x i) → Valid ctx x →
      leafCheck ctx payload = true → goal x)
    (tree : CaseTree n Payload) (ctx : Context n) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hc : Valid ctx x) (hcheck : checkTree leafCheck ctx tree = true) :
    goal x := by
  induction tree generalizing ctx with
  | leaf p => exact leafSound ctx p x hx hc hcheck
  | closed weights => exact False.elim (checkClosure_sound ctx weights x hx hc hcheck)
  | split l yes no ihY ihN =>
    obtain ⟨hY, hN⟩ := Bool.and_eq_true_iff.mp hcheck
    by_cases hl : 0 ≤ evalLinear l x
    · apply ihY (ctx ++ [⟨l, false⟩]) _ hY
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        simpa only [Holds, Bool.false_eq_true, if_false] using hl
    · apply ihN (ctx ++ [⟨negLinear l, true⟩]) _ hN
      intro c hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hc c h
      · have heq := List.mem_singleton.mp h
        subst c
        have hneg : 0 < -evalLinear l x := neg_pos.mpr (lt_of_not_ge hl)
        simpa only [Holds, if_true, evalLinear_neg] using hneg
end W22Vega13.QuadraticCertificate

namespace W22Vega13.PackedLeaf
open scoped BigOperators
theorem exists_nonnegative_of_nat_mixture {α : Type*} (ts : List (ℕ × α)) (r : α → ℝ)
    (hp : ∃ t ∈ ts, 0 < t.1)
    (hm : 0 ≤ (ts.map fun t => (t.1 : ℝ) * r t.2).sum) :
    ∃ t ∈ ts, 0 < t.1 ∧ 0 ≤ r t.2 := by
  by_contra h
  have hn (t : ℕ × α) (ht : t ∈ ts) (hp' : 0 < t.1) : r t.2 < 0 :=
    lt_of_not_ge fun hr => h ⟨t, ht, hp', hr⟩
  have hall (t : ℕ × α) (ht : t ∈ ts) : (t.1 : ℝ) * r t.2 ≤ 0 := by
    by_cases hz : t.1 = 0
    · simp only [hz, Nat.cast_zero, zero_mul, le_refl]
    · exact le_of_lt (mul_neg_of_pos_of_neg (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hz))
        (hn t ht (Nat.pos_of_ne_zero hz)))
  obtain ⟨t, ht, hp'⟩ := hp
  have hs := List.sum_lt_sum (fun u : ℕ × α => (u.1 : ℝ) * r u.2)
    (fun _ : ℕ × α => (0 : ℝ)) hall
    ⟨t, ht, mul_neg_of_pos_of_neg (Nat.cast_pos.mpr hp') (hn t ht hp')⟩
  have hz : (ts.map (fun _ : ℕ × α => (0 : ℝ))).sum = 0 := by simp
  rw [hz] at hs
  exact (not_lt_of_ge hm) hs
theorem packed_endpoint_leaf_sound (goal : Prop) (base guard bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct base bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hc : PackedMatrix.check base guard bound lhs rhs = true)
    (hp : ∃ t ∈ lhs, 0 < t.1)
    (hgenerators : ∀ t ∈ rhs, 0 ≤ QuadraticCertificate.eval t.2.matrix x)
    (hendpoint : ∀ t ∈ lhs, 0 < t.1 → 0 ≤ QuadraticCertificate.eval t.2.matrix x → goal) :
    goal := by
  have hcmp := PackedMatrix.check_sound base guard bound lhs rhs hl hr x hx hc
  have hnon : 0 ≤ QuadraticCertificate.eval
      (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x := by
    apply QuadraticCertificate.eval_combination_nonneg
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    exact hgenerators u hu
  have hmix := le_trans hnon hcmp
  rw [QuadraticCertificate.eval_combination] at hmix
  have hm : 0 ≤ (lhs.map fun t => (t.1 : ℝ) * QuadraticCertificate.eval t.2.matrix x).sum := by
    simpa only [PackedMatrix.asMatrices, List.map_map, Function.comp_def] using hmix
  obtain ⟨t, ht, hp', hval⟩ :=
    exists_nonnegative_of_nat_mixture lhs (fun e => QuadraticCertificate.eval e.matrix x) hp hm
  exact hendpoint t ht hp' hval
def scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n) :
    QuadraticCertificate.Linear n := fun i => (d : ℤ) * l i
theorem eval_scaledLinear {n : ℕ} (d : ℕ) (l : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) :
    QuadraticCertificate.evalLinear (scaledLinear d l) x =
      (d : ℝ) * QuadraticCertificate.evalLinear l x := by
  simp only [QuadraticCertificate.evalLinear, scaledLinear, Int.cast_mul,
    Int.cast_natCast, mul_assoc, Finset.mul_sum]
theorem check_scaled_implication_sound {n : ℕ} (ctx : QuadraticCertificate.Context n)
    (weights : List ℕ) (d : ℕ) (target : QuadraticCertificate.Linear n)
    (x : Fin n → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : QuadraticCertificate.Valid ctx x)
    (hd : 0 < d)
    (hcheck : QuadraticCertificate.checkImplication ctx weights (scaledLinear d target) = true) :
    0 ≤ QuadraticCertificate.evalLinear target x := by
  have hs := QuadraticCertificate.checkImplication_sound ctx weights (scaledLinear d target)
    x hx hc hcheck
  rw [eval_scaledLinear] at hs
  exact nonneg_of_mul_nonneg_right hs (Nat.cast_pos.mpr hd)
end W22Vega13.PackedLeaf

namespace W22Vega13.AffineCapacity
open scoped BigOperators
open QuadraticCertificate
structure Implication (m : ℕ) where
  denominator : ℕ
  terms : List (ℕ × Fin m)
def premises {m n : ℕ} (forms : Fin m → Linear n) (c : Implication m) : Context n :=
  c.terms.map fun u => ⟨forms u.2, false⟩
def checkRow {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) : Bool :=
  decide (0 < c.denominator) &&
    checkImplication (premises forms c) (c.terms.map Prod.fst)
      (PackedLeaf.scaledLinear c.denominator target)
theorem checkRow_sound {n m : ℕ} (forms : Fin m → Linear n) (target : Linear n)
    (c : Implication m) (x : Fin n → ℝ) (hx : ∀ j, 0 ≤ x j)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hcheck : checkRow forms target c = true) :
    0 ≤ evalLinear target x := by
  obtain ⟨hd, hrow⟩ := Bool.and_eq_true_iff.mp hcheck
  apply PackedLeaf.check_scaled_implication_sound (premises forms c) (c.terms.map Prod.fst)
    c.denominator target x hx _ (of_decide_eq_true hd) hrow
  intro z hz
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
  exact hf u.2
def basis {n : ℕ} (D : ℕ) (i : Fin n) : Linear n := fun j =>
  if j = i then (D : ℤ) else 0
def upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) : Linear n := fun j =>
  basis D i j - A i j
theorem eval_basis {n : ℕ} (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (basis D i) x = (D : ℝ) * x i := by
  unfold evalLinear basis
  simp only [apply_ite, Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul]
  simp
theorem eval_upperRow {n : ℕ} (A : Quadratic n) (D : ℕ) (i : Fin n) (x : Fin n → ℝ) :
    evalLinear (upperRow A D i) x = (D : ℝ) * x i - AffineSelectors.line A x i := by
  rw [← eval_basis]
  simp only [evalLinear, upperRow, Int.cast_sub, sub_mul, Finset.sum_sub_distrib,
    AffineSelectors.line]
def checkPolicy {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) : Bool :=
  decide (0 < D) && (decide (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) &&
    decide (∀ i, checkRow forms (A i) (lower i) = true ∧
      checkRow forms (upperRow A D i) (upper i) = true))
theorem checkPolicy_sound {n m : ℕ} (forms : Fin m → Linear n) (D : ℕ) (A : Quadratic n)
    (lower upper : Fin n → Implication m) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (hcheck : checkPolicy forms D A lower upper = true) :
    0 < D ∧ (∀ j, 2 * (∑ i, A i j) = (D : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line A x i ∧ AffineSelectors.line A x i ≤ (D : ℝ) * x i := by
  obtain ⟨hd, rest⟩ := Bool.and_eq_true_iff.mp hcheck
  obtain ⟨hc, hr⟩ := Bool.and_eq_true_iff.mp rest
  refine ⟨of_decide_eq_true hd, of_decide_eq_true hc, ?_⟩
  intro i
  obtain ⟨hl, hu⟩ := (of_decide_eq_true hr) i
  have hlo := checkRow_sound forms (A i) (lower i) x hx hf hl
  have hup := checkRow_sound forms (upperRow A D i) (upper i) x hx hf hu
  rw [eval_upperRow] at hup
  exact ⟨hlo, sub_nonneg.mp hup⟩
end W22Vega13.AffineCapacity

namespace W22Vega13.AffineCodec
open QuadraticCertificate AffineCapacity
abbrev Reader := StateT (List ℕ) Option
def reject {α : Type} : Reader α := fun _ => none
def readU : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | b :: bs =>
    if b < 128 then some (b, bs)
    else if b < 256 then do
      let (tailValue, rest) ← readU bs
      return (b - 128 + 128 * tailValue, rest)
    else none
def unzigzag (n : ℕ) : ℤ :=
  if n % 2 = 0 then (n / 2 : ℕ) else -((n / 2 + 1 : ℕ) : ℤ)
def readZ : Reader ℤ := do return unzigzag (← readU)
def repeatRead {α : Type} (r : Reader α) : ℕ → Reader (List α)
  | 0 => pure []
  | n + 1 => do
      let a ← r
      return a :: (← repeatRead r n)
def readVector : Reader (Linear 13) := do
  let mask ← readU
  if mask ≥ 8192 then return ← reject
  let coeffs ← (List.finRange 13).mapM fun i =>
    if mask.testBit i.val then readZ else pure 0
  return fun i => coeffs.getD i.val 0
def readTerm (m : ℕ) : Reader (ℕ × Fin m) := do
  let i ← readU
  let q ← readU
  if hi : i < m then
    if 0 < q then return (q, ⟨i, hi⟩) else reject
  else reject
def readImplication (m : ℕ) : Reader (Implication m) := do
  let code ← readU
  let d ← if code % 2 = 1 then readU else pure 1
  if d = 0 then return ← reject
  let ts ← repeatRead (readTerm m) (code / 2)
  return ⟨d, ts⟩
def numerator {m : ℕ} (forms : Fin m → Linear 13) (c : Implication m) : Linear 13 :=
  fun i => (c.terms.map fun t => (t.1 : ℤ) * forms t.2 i).sum
structure Row (m : ℕ) where
  coefficients : Linear 13
  lower : Implication m
  upper : Implication m
def emptyRow (m : ℕ) : Row m := ⟨fun _ => 0, ⟨1, []⟩, ⟨1, []⟩⟩
def diagonalProof {m : ℕ} (i : Fin m) (k : ℕ) : Implication m :=
  ⟨1, if k = 0 then [] else [(k, i)]⟩
def diagonalRow (m D : ℕ) (i : Fin 13) (z : ℕ) : Reader (Row m) := do
  if hi : i.val < m then
    if z ≤ D then
      return ⟨basis z i, diagonalProof ⟨i.val, hi⟩ z, diagonalProof ⟨i.val, hi⟩ (D-z)⟩
    else reject
  else reject
def readRow {m : ℕ} (forms : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Reader (Row m) := do
  match ← readU with
  | 0 => diagonalRow m D i 0
  | 1 => diagonalRow m D i D
  | 2 => diagonalRow m D i (← readU)
  | 3 =>
      let low ← readImplication m
      let up ← readImplication m
      let lo := numerator forms low
      let hi := numerator forms up
      let row : Linear 13 := fun j => lo j / (low.denominator : ℤ)
      if (∀ j, lo j % (low.denominator : ℤ) = 0) ∧
          (∀ j, hi j = (up.denominator : ℤ) * (basis D i j - row j)) then
        return ⟨row, low, up⟩
      else reject
  | _ => reject
structure Policy (m : ℕ) where
  denominator : ℕ
  weight : ℕ
  matrix : Quadratic 13
  lower : Fin 13 → Implication m
  upper : Fin 13 → Implication m
def readPolicy {m : ℕ} (forms : Fin m → Linear 13) : Reader (Policy m) := do
  let D ← readU
  let a ← readU
  if D = 0 ∨ a = 0 then return ← reject
  let rows ← (List.finRange 13).mapM (readRow forms D)
  let row := fun (i : Fin 13) => rows.getD i.val (emptyRow m)
  return ⟨D, a, fun i => (row i).coefficients, fun i => (row i).lower, fun i => (row i).upper⟩
def checkDecoded {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m) : Bool :=
  decide (0 < p.weight) && checkPolicy forms p.denominator p.matrix p.lower p.upper
theorem checkDecoded_sound {m : ℕ} (forms : Fin m → Linear 13) (p : Policy m)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (forms j) x)
    (h : checkDecoded forms p = true) :
    0 < p.weight ∧ 0 < p.denominator ∧ (∀ j, 2 * (∑ i, p.matrix i j) = (p.denominator : ℤ)) ∧
      ∀ i, 0 ≤ AffineSelectors.line p.matrix x i ∧
        AffineSelectors.line p.matrix x i ≤ (p.denominator : ℝ) * x i := by
  obtain ⟨ha, hc⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true ha, checkPolicy_sound forms p.denominator p.matrix p.lower p.upper x hx hf hc⟩
example : readU [194, 243, 93, 11] = some (1538498, [11]) := by decide
example : readU [255] = none := by decide
example : readU [283] = none := by decide
example : readZ [3, 17] = some (-2, [17]) := by decide
example : ((readVector [5, 4, 5, 99]).map fun p => (p.1 0, p.1 1, p.1 2, p.2)) =
    some (2, 0, -3, [99]) := by decide
example : (readImplication 3 [3, 0, 0, 2]).isNone := by decide
example : (readImplication 3 [2, 3, 1]).isNone := by decide
example : (readImplication 3 [2, 0, 0]).isNone := by decide
end W22Vega13.AffineCodec

namespace W22Vega13.AffineClosure
open scoped BigOperators
open QuadraticCertificate AffineCapacity
inductive Kind where
  | negativeTotal
  | strictPositiveZero
  deriving DecidableEq
def total {n : ℕ} : Constraint n := ⟨fun _ => 1, true⟩
theorem total_holds {n : ℕ} (x : Fin n → ℝ) (hs : (∑ i, x i) = 1) :
    Holds total x := by
  simp only [Holds, total, if_true, evalLinear, Int.cast_one, one_mul, hs, zero_lt_one]
def withTotal {n : ℕ} (ctx : Context n) : Context n := total :: ctx
def cited {n : ℕ} (ctx : Context n) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  c.terms.map fun t => (t.1, (withTotal ctx).get t.2)
def uses {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) :
    List (ℕ × Constraint n) :=
  match kind with
  | .negativeTotal => (c.denominator, total) :: cited ctx c
  | .strictPositiveZero => cited ctx c
def check {n : ℕ} (ctx : Context n) (kind : Kind) (c : Implication (withTotal ctx).length) : Bool :=
  let u := uses ctx kind c
  decide (0 < c.denominator) && QuadraticCertificate.checkClosure (u.map Prod.snd) (u.map Prod.fst)
theorem checkClosure_sound {n : ℕ} (ctx : Context n) (kind : Kind)
    (c : Implication (withTotal ctx).length) (x : Fin n → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hs : (∑ i, x i) = 1) (hctx : Valid ctx x)
    (hcheck : check ctx kind c = true) : False := by
  obtain ⟨_, hclose⟩ := Bool.and_eq_true_iff.mp hcheck
  have hT := total_holds x hs
  have hwith : Valid (withTotal ctx) x := by
    intro a ha
    rcases List.mem_cons.mp ha with h | h
    · subst a; exact hT
    · exact hctx a h
  have hcit (t) (ht : t ∈ cited ctx c) : Holds t.2 x := by
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
    exact hwith _ (List.get_mem ..)
  have hu (t) (ht : t ∈ uses ctx kind c) : Holds t.2 x := by
    cases kind with
    | negativeTotal =>
      rcases List.mem_cons.mp ht with h | h
      · subst t; exact hT
      · exact hcit t h
    | strictPositiveZero => exact hcit t ht
  apply QuadraticCertificate.checkClosure_sound _ _ x hx _ hclose
  intro a ha
  obtain ⟨t, ht, rfl⟩ := List.mem_map.mp ha
  exact hu t ht
def readClosure {n : ℕ} (ctx : Context n) :
    AffineCodec.Reader (Kind × Implication (withTotal ctx).length) := do
  match ← AffineCodec.readU with
  | 0 => return (.negativeTotal, ← AffineCodec.readImplication _)
  | 1 => return (.strictPositiveZero, ← AffineCodec.readImplication _)
  | _ => AffineCodec.reject
def same {n : ℕ} (a b : Linear n) : Bool := decide (∀ i, a i = b i)
def strengthen {n : ℕ} (a b : Constraint n) : Constraint n :=
  ⟨a.form, a.strict || b.strict⟩
theorem strengthen_holds {n : ℕ} (a b : Constraint n) (x : Fin n → ℝ)
    (eqf : ∀ i, a.form i = b.form i) (ha : Holds a x) (hb : Holds b x) :
    Holds (strengthen a b) x := by
  have he := funext eqf
  unfold Holds at *
  rw [← he] at hb
  cases e1 : a.strict <;> cases e2 : b.strict <;> simp_all only [strengthen,
    Bool.false_or, Bool.true_or, Bool.false_eq_true, if_false, if_true]
def mergeForm {n : ℕ} (d : Constraint n) : Context n → Context n
  | [] => [d]
  | c :: cs => if same c.form d.form then strengthen c d :: cs else c :: mergeForm d cs
theorem merge_valid {n : ℕ} (d : Constraint n) (x : Fin n → ℝ) (hd : Holds d x) :
    ∀ ctx, Valid ctx x → Valid (mergeForm d ctx) x := by
  intro ctx
  induction ctx with
  | nil =>
    intro hc a ha
    have he := List.mem_singleton.mp ha
    subst a; exact hd
  | cons c cs ih =>
    intro hc a ha
    have hhead := hc c (List.mem_cons_self ..)
    have htail : Valid cs x := fun z hz => hc z (List.mem_cons_of_mem _ hz)
    rw [mergeForm] at ha
    split_ifs at ha with h
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact strengthen_holds c d x (of_decide_eq_true h) hhead hd
      · exact htail _ ht
    · rcases List.mem_cons.mp ha with he | ht
      · subst a; exact hhead
      · exact ih htail a ht
def pushAfter {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n) : Context n :=
  ctx.take baseCount ++ mergeForm d (ctx.drop baseCount)
theorem push_valid {n : ℕ} (baseCount : ℕ) (ctx : Context n) (d : Constraint n)
    (x : Fin n → ℝ) (hc : Valid ctx x) (hd : Holds d x) :
    Valid (pushAfter baseCount ctx d) x := by
  intro z hz
  rcases List.mem_append.mp hz with hp | hm
  · exact hc z (List.mem_of_mem_take hp)
  · exact merge_valid d x hd _ (fun a ha => hc a (List.mem_of_mem_drop ha)) z hm
def positive {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨l, false⟩
def negative {n : ℕ} (ctx : Context n) (l : Linear n) := pushAfter 38 ctx ⟨negLinear l, true⟩
theorem wireSplit {n : ℕ} (ctx : Context n) (l : Linear n) (x : Fin n → ℝ)
    (hc : Valid ctx x) : Valid (positive ctx l) x ∨ Valid (negative ctx l) x := by
  by_cases h : 0 ≤ evalLinear l x
  · left
    apply push_valid 38 ctx _ x hc
    exact h
  · right
    apply push_valid 38 ctx _ x hc
    simpa only [Holds, if_true, evalLinear_neg] using neg_pos.mpr (lt_of_not_ge h)
example : (readClosure ([] : Context 1) [2]).isNone := by decide
end W22Vega13.AffineClosure

namespace W22Vega13.FlatCases
open QuadraticCertificate
open scoped BigOperators
def masks : Fin 13 → ℕ := ![300,312,593,579,1158,3139,4268,2384,4739,3340,4656,4768,3392]
def base : Fin 38 → Linear 13 := ![![1,0,0,0,0,0,0,0,0,0,0,0,0],![0,1,0,0,0,0,0,0,0,0,0,0,0],![0,0,1,0,0,0,0,0,0,0,0,0,0],![0,0,0,1,0,0,0,0,0,0,0,0,0],![0,0,0,0,1,0,0,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,0,0,0,0,0],![0,0,0,0,0,0,1,0,0,0,0,0,0],![0,0,0,0,0,0,0,1,0,0,0,0,0],![0,0,0,0,0,0,0,0,1,0,0,0,0],![0,0,0,0,0,0,0,0,0,1,0,0,0],![0,0,0,0,0,0,0,0,0,0,1,0,0],![0,0,0,0,0,0,0,0,0,0,0,1,0],![0,0,0,0,0,0,0,0,0,0,0,0,1],![2,2,-3,-3,2,-3,2,2,-3,2,2,2,2],![2,2,2,-3,-3,-3,2,2,-3,2,2,2,2],![-3,-3,2,2,2,2,-3,2,2,-3,2,2,2],![-3,2,2,2,-3,2,-3,2,2,-3,2,2,2],![-3,-3,2,2,2,2,2,-3,2,2,-3,2,2],![2,-3,-3,2,2,2,2,-3,2,2,-3,2,2],![2,2,-3,-3,2,2,2,-3,2,2,-3,2,2],![-3,2,2,2,-3,2,-3,2,2,2,2,-3,2],![2,2,2,-3,-3,2,2,2,-3,2,2,-3,2],![2,2,2,2,-3,2,-3,2,-3,2,2,-3,2],![2,-3,-3,2,2,2,2,2,2,2,-3,-3,2],![-3,-3,2,2,2,2,-3,2,2,2,-3,-3,2],![2,2,-3,-3,2,2,2,2,-3,2,-3,-3,2],![2,2,2,2,2,2,-3,2,-3,2,-3,-3,2],![2,2,2,-3,-3,-3,2,2,2,2,2,2,-3],![2,-3,-3,2,2,2,2,-3,2,2,2,2,-3],![2,2,-3,-3,2,-3,2,-3,2,2,2,2,-3],![-3,2,2,2,-3,2,2,2,2,-3,2,2,-3],![2,2,2,2,-3,-3,2,2,2,-3,2,2,-3],![-3,-3,2,2,2,2,2,-3,2,-3,2,2,-3],![2,2,2,2,2,-3,2,-3,2,-3,2,2,-3],![0,0,0,0,0,1,-1,0,0,0,0,0,0],![0,0,0,0,0,1,0,0,-1,0,0,0,0],![0,0,0,0,0,0,0,0,1,-1,0,0,0],![1,1,1,1,1,-1,-1,-1,-1,-1,-1,-1,-1]]
def strict : Fin 38 → Bool := ![false,false,false,false,true,false,false,false,false,false,false,false,false,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,true,false,false,false,true]
def low : Fin 5 → Linear 13 := ![![-39,-39,11,11,11,11,11,11,11,11,11,11,11],![-39,11,11,11,-39,11,11,11,11,11,11,11,11],![11,-39,-39,11,11,11,11,11,11,11,11,11,11],![11,11,-39,-39,11,11,11,11,11,11,11,11,11],![11,11,11,-39,-39,11,11,11,11,11,11,11,11]]
def high : Fin 5 → Linear 13 := ![![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1],![-1,1,1,1,-1,1,-1,1,1,-1,1,-1,-1],![1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1],![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,-1],![1,1,1,-1,-1,-1,1,1,-1,1,1,-1,-1]]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
def goal (x : Fin 13 → ℝ) : Prop :=
  ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
    25 * AffineSelectors.energy graph s ≤ 1
def bit (cell : ℕ) (i : Fin 5) := cell.testBit (4-i.val)
def region (b : Bool) (i : Fin 5) := if b then high i else low i
def roots (cell : ℕ) (strong : Bool) : Context 13 :=
  ((List.finRange 38).map (fun i => ⟨base i,strict i⟩) ++
    (List.finRange 5).map (fun i => ⟨region (bit cell i) i,false⟩)) ++
    (if strong then ((List.finRange 5).filter (bit cell)).map
      (fun i => ⟨negLinear (low i),false⟩) else [])
def form (ctx : Context 13) (i : Fin ctx.length) : Linear 13 := (ctx.get i).form
theorem form_nonneg {ctx : Context 13} (x : Fin 13 → ℝ) (hc : Valid ctx x)
    (i : Fin ctx.length) : 0 ≤ evalLinear (form ctx i) x := (hc _ (List.get_mem ..)).nonneg
end W22Vega13.FlatCases

namespace W22Vega13
open scoped BigOperators
theorem fill_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F) (m : ℝ)
    (hF_le : (∑ x ∈ F, w x) ≤ m)
    (hFv_ge : m ≤ (∑ x ∈ F, w x) + w v) :
    ∃ s : V → ℝ,
      (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = m ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        (∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * (m - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0) := by
  let r : ℝ := m - ∑ x ∈ F, w x
  have hr0 : 0 ≤ r := sub_nonneg.mpr hF_le
  have hr_le : r ≤ w v := by dsimp only [r]; linarith
  let s : V → ℝ := fun z => if z ∈ F then w z else if z = v then r else 0
  refine ⟨s, ?_, ?_, ?_⟩
  · intro z
    dsimp only [s]
    split_ifs
    · exact ⟨hw0 z, le_refl _⟩
    · subst z; exact ⟨hr0, hr_le⟩
    · exact ⟨le_refl 0, hw0 z⟩
  · have hsupp : ∑ z, s z = ∑ z ∈ insert v F, s z := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun z _ hz => ?_
      simp only [Finset.mem_insert, not_or] at hz
      simp only [s, if_neg hz.2, if_neg hz.1]
    rw [hsupp, Finset.sum_insert hvF]
    have hsv : s v = r := by simp only [s, if_neg hvF, ite_true]
    have hsF : ∑ z ∈ F, s z = ∑ z ∈ F, w z :=
      Finset.sum_congr rfl fun z hz => by simp only [s, if_pos hz]
    rw [hsv, hsF]
    dsimp only [r]
    ring
  · have hsupp_xy : (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ∑ x ∈ insert v F, ∑ y ∈ insert v F, if R x y then s x * s y else 0 := by
      symm
      refine Finset.sum_subset_zero_on_sdiff (Finset.subset_univ _) ?_ ?_
      · intro x hx
        have hx' : x ≠ v ∧ x ∉ F := by
          simpa [Finset.mem_sdiff, Finset.mem_insert, not_or] using hx
        refine Finset.sum_eq_zero fun y _ => by
          simp only [s, if_neg hx'.2, if_neg hx'.1, zero_mul, ite_self]
      · intro x _
        refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
        simp only [Finset.mem_insert, not_or] at hy
        simp only [s, if_neg hy.2, if_neg hy.1, mul_zero, ite_self]
    rw [hsupp_xy, Finset.sum_insert hvF]
    simp_rw [Finset.sum_insert hvF]
    rw [Finset.sum_add_distrib, if_neg (hirrefl v), zero_add]
    have hFF : (∑ x ∈ F, ∑ y ∈ F, if R x y then s x * s y else 0) =
        ∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0 :=
      Finset.sum_congr rfl fun x hx => Finset.sum_congr rfl fun y hy => by
        simp only [s, if_pos hx, if_pos hy]
    have hFv : (∑ x ∈ F, if R x v then s x * s v else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    have hvF' : (∑ x ∈ F, if R v x then s v * s x else 0) =
        r * (∑ x ∈ F, if R x v then w x else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x hx => ?_
      simp only [hsymm v x, s, if_pos hx, if_neg hvF, ite_true]
      split_ifs <;> ring
    rw [hFF, hFv, hvF']
    dsimp only [r]
    ring
theorem sparse_half_of_full_set_and_one_vertex
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hF_le : (∑ x ∈ F, w x) ≤ 1 / 2)
    (hFv_ge : 1 / 2 ≤ (∑ x ∈ F, w x) + w v)
    (hcost : 25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
      2 * (1 / 2 - ∑ x ∈ F, w x) * (∑ x ∈ F, if R x v then w x else 0)) ≤ 1) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ⟩ :=
    fill_one_vertex R hsymm hirrefl w hw0 F v hvF (1 / 2) hF_le hFv_ge
  refine ⟨s, hs0, hsm, ?_⟩
  rw [hsQ]
  exact hcost
theorem sparse_half_of_homogeneous_certificate
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x) (hirrefl : ∀ x, ¬ R x x)
    (w : V → ℝ) (hw0 : ∀ z, 0 ≤ w z) (hwsum : (∑ z, w z) = 1)
    (F : Finset V) (v : V) (hvF : v ∉ F)
    (hA : 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x))
    (hB : 0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z))
    (hP : 0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if R x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if R x v then w x else 0))) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  refine sparse_half_of_full_set_and_one_vertex R hsymm hirrefl w hw0 F v hvF ?_ ?_ ?_
  · rw [hwsum] at hA
    linarith
  · rw [hwsum] at hB
    linarith
  · simpa only [hwsum, one_pow] using (sub_nonneg.mp hP)
end W22Vega13
namespace W22Vega13
open scoped BigOperators
abbrev Vertex := Fin 5 ⊕ Fin 8
abbrev p (i : Fin 5) : Vertex := Sum.inl i
abbrev t (i : Fin 8) : Vertex := Sum.inr i
def Adj (x y : Vertex) : Prop :=
  match x, y with
  | Sum.inl p, Sum.inl q =>
      2 ≤ (q.val + 5 - p.val) % 5 ∧ (q.val + 5 - p.val) % 5 ≤ 3
  | Sum.inl p, Sum.inr t | Sum.inr t, Sum.inl p =>
      ((t.val = 0 ∨ t.val = 3) ∧ p.val < 2) ∨
      ((t.val = 4 ∨ t.val = 1) ∧ 2 ≤ p.val ∧ p.val < 4) ∨
      ((t.val = 2 ∨ t.val = 5) ∧ 4 ≤ p.val)
  | Sum.inr t₁, Sum.inr t₂ =>
      (t₁.val < 6 ∧ t₂.val < 6 ∧ ((t₁.val + 1) % 6 = t₂.val ∨ (t₂.val + 1) % 6 = t₁.val)) ∨
      (t₁.val = 6 ∧ (t₂.val = 0 ∨ t₂.val = 4 ∨ t₂.val = 2 ∨ t₂.val = 7)) ∨
      (t₂.val = 6 ∧ (t₁.val = 0 ∨ t₁.val = 4 ∨ t₁.val = 2 ∨ t₁.val = 7)) ∨
      (t₁.val = 7 ∧ (t₂.val = 3 ∨ t₂.val = 1 ∨ t₂.val = 5 ∨ t₂.val = 6)) ∨
      (t₂.val = 7 ∧ (t₁.val = 3 ∨ t₁.val = 1 ∨ t₁.val = 5 ∨ t₁.val = 6))
instance instDecidableAdj : DecidableRel Adj := fun x y => by
  cases x <;> cases y <;> unfold Adj <;> infer_instance
theorem adj_symm (x y : Vertex) : Adj x y ↔ Adj y x := by
  revert x y
  decide
theorem adj_irrefl (x : Vertex) : ¬ Adj x x := by
  revert x
  decide
def independentSet (k : Fin 21) : Finset Vertex :=
  match k.val with
  | 0 => {p 2, p 3, t 0, t 3}
  | 1 => {p 3, p 4, t 0, t 3}
  | 2 => {p 0, p 1, t 1, t 4}
  | 3 => {p 0, p 4, t 1, t 4}
  | 4 => {p 0, p 1, t 2, t 5}
  | 5 => {p 1, p 2, t 2, t 5}
  | 6 => {p 2, p 3, t 2, t 5}
  | 7 => {p 0, p 4, t 1, t 6}
  | 8 => {p 3, p 4, t 3, t 6}
  | 9 => {p 4, t 1, t 3, t 6}
  | 10 => {p 1, p 2, t 5, t 6}
  | 11 => {p 0, p 1, t 1, t 5, t 6}
  | 12 => {p 2, p 3, t 3, t 5, t 6}
  | 13 => {t 1, t 3, t 5, t 6}
  | 14 => {p 3, p 4, t 0, t 7}
  | 15 => {p 1, p 2, t 2, t 7}
  | 16 => {p 2, p 3, t 0, t 2, t 7}
  | 17 => {p 0, p 4, t 4, t 7}
  | 18 => {p 4, t 0, t 4, t 7}
  | 19 => {p 0, p 1, t 2, t 4, t 7}
  | _ => {t 0, t 2, t 4, t 7}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem independentSet_independent (k : Fin 21) :
    ∀ x ∈ independentSet k, ∀ y ∈ independentSet k, ¬ Adj x y := by
  revert k
  decide
theorem independent_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 < 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) := by
  have hk := hI (independentSet k) (independentSet_independent k)
  rw [hwsum]
  linarith
theorem independent_form_nonneg (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hI : ∀ I : Finset Vertex,
      (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5)
    (k : Fin 21) :
    0 ≤ 2 * (∑ z, w z) - 5 * (∑ z ∈ independentSet k, w z) :=
  le_of_lt (independent_form_pos w hwsum hI k)
theorem pentagon_form_pos (w : Vertex → ℝ) (hwsum : (∑ z, w z) = 1)
    (hP : 1 / 2 < ∑ i : Fin 5, w (p i)) :
    0 < 2 * (∑ i : Fin 5, w (p i)) - (∑ z, w z) := by
  rw [hwsum]
  linarith
theorem sum_weights (w : Vertex → ℝ) :
    (∑ z, w z) =
      w (p 0) + w (p 1) + w (p 2) + w (p 3) + w (p 4) +
      w (t 0) + w (t 1) + w (t 2) + w (t 3) + w (t 4) +
      w (t 5) + w (t 6) + w (t 7) := by
  simp [Fintype.sum_sum_type, Fin.sum_univ_succ]
  ring
end W22Vega13
namespace W22Vega13
open scoped BigOperators
theorem crown_quadratic_identity
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
      a ^ 2 * (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) =
        a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) := by
    by_cases hxy : R x y
    · rw [if_pos hxy, if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, _, _⟩ := hz x y hxy
      calc
        _ = f x * f y + a * (f x * g y) + a * (f x * h y) +
            a * (g x * f y) + a * (h x * f y) +
            a ^ 2 * ((g x + h x) * (g y + h y)) := by ring
        _ = _ := by rw [hff, hfg, hfh, hgf, hhf]; ring
    · simp only [if_neg hxy, mul_zero]
  calc
    _ = ∑ x, ∑ y, a ^ 2 * (if R x y then (g x + h x) * (g y + h y) else 0) :=
      Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => hp x y
    _ = _ := by simp only [Finset.mul_sum]
theorem crown_quadratic_bound
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (f g h : V → ℝ) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (a : ℝ) :
    (∑ x, ∑ y, if R x y then
      (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
      2 * a ^ 2 * (∑ x, g x) * (∑ x, h x) := by
  have hp (x y : V) :
      (if R x y then
        (f x + a * g x + a * h x) * (f y + a * g y + a * h y) else 0) ≤
        a ^ 2 * (g x * h y + h x * g y) := by
    by_cases hxy : R x y
    · rw [if_pos hxy]
      obtain ⟨hff, hfg, hfh, hgf, hhf, hgg, hhh⟩ := hz x y hxy
      have heq : (f x + a * g x + a * h x) * (f y + a * g y + a * h y) =
          f x * f y + a * (f x * g y) + a * (f x * h y) +
          a * (g x * f y) + a * (h x * f y) + a ^ 2 * (g x * g y) +
          a ^ 2 * (h x * h y) + a ^ 2 * (g x * h y + h x * g y) := by ring
      rw [heq, hff, hfg, hfh, hgf, hhf, hgg, hhh]
      simp
    · rw [if_neg hxy]
      exact mul_nonneg (sq_nonneg a)
        (add_nonneg (mul_nonneg (hg x) (hh y)) (mul_nonneg (hh x) (hg y)))
  calc
    _ ≤ ∑ x, ∑ y, a ^ 2 * (g x * h y + h x * g y) :=
      Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hp x y
    _ = a ^ 2 * ((∑ x, g x) * (∑ y, h y) + (∑ x, h x) * (∑ y, g y)) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, Finset.sum_mul]
      congr 1 <;> rw [Finset.sum_comm]
    _ = _ := by ring
theorem scaled_crown_functions
    {V : Type*} [Fintype V]
    (R : V → V → Prop) [DecidableRel R]
    (w f g h : V → ℝ)
    (hf : ∀ x, 0 ≤ f x) (hg : ∀ x, 0 ≤ g x) (hh : ∀ x, 0 ≤ h x)
    (hdom : ∀ x, f x + g x + h x ≤ w x)
    (hz : ∀ x y, R x y →
      f x * f y = 0 ∧ f x * g y = 0 ∧ f x * h y = 0 ∧
      g x * f y = 0 ∧ h x * f y = 0 ∧ g x * g y = 0 ∧ h x * h y = 0)
    (hcore : (∑ x, f x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x, f x) + (∑ x, g x) + (∑ x, h x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x, f x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x, f x) / ((∑ x, g x) + (∑ x, h x))) ^ 2 *
          (∑ x, ∑ y, if R x y then (g x + h x) * (g y + h y) else 0) := by
  let u : ℝ := ∑ x, f x
  let b : ℝ := ∑ x, g x
  let c : ℝ := ∑ x, h x
  let z : ℝ := b + c
  let r : ℝ := 1 / 2 - u
  let a : ℝ := r / z
  have hb0 : 0 ≤ b := Finset.sum_nonneg fun x _ => hg x
  have hc0 : 0 ≤ c := Finset.sum_nonneg fun x _ => hh x
  have hz0 : 0 ≤ z := add_nonneg hb0 hc0
  have hr0 : 0 ≤ r := sub_nonneg.mpr hcore
  have hrz : r ≤ z := by dsimp only [r, z, u, b, c]; linarith
  have ha0 : 0 ≤ a := div_nonneg hr0 hz0
  have ha1 : a ≤ 1 := by
    by_cases hz' : z = 0
    · simp [a, hz']
    · exact (div_le_one (lt_of_le_of_ne hz0 (Ne.symm hz'))).mpr hrz
  have haz : a * z = r := by
    by_cases hz' : z = 0
    · have hr' : r = 0 := le_antisymm (by simpa [hz'] using hrz) hr0
      simp [a, hz', hr']
    · exact div_mul_cancel₀ r hz'
  let s : V → ℝ := fun x => f x + a * g x + a * h x
  refine ⟨s, ?_, ?_, ?_, ?_⟩
  · intro x
    have hag : a * g x ≤ g x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hg x)
    have hah : a * h x ≤ h x := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right ha1 (hh x)
    refine ⟨add_nonneg (add_nonneg (hf x) (mul_nonneg ha0 (hg x)))
      (mul_nonneg ha0 (hh x)), ?_⟩
    exact le_trans (add_le_add (add_le_add (le_refl (f x)) hag) hah) (hdom x)
  · have hsum : (∑ x, s x) = u + a * b + a * c := by
      simp only [s, u, b, c, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsum]
    dsimp only [z, r] at haz
    nlinarith only [haz]
  · have hquad := crown_quadratic_bound R f g h hg hh hz a
    change (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 2 * a ^ 2 * b * c at hquad
    have hbc : 2 * b * c ≤ (b + c) ^ 2 / 2 := by nlinarith [sq_nonneg (b - c)]
    calc
      _ ≤ 2 * a ^ 2 * b * c := hquad
      _ ≤ a ^ 2 * z ^ 2 / 2 := by
        have hm := mul_le_mul_of_nonneg_left hbc (sq_nonneg a)
        dsimp only [z]
        nlinarith only [hm]
      _ = (a * z) ^ 2 / 2 := by ring
      _ = r ^ 2 / 2 := by rw [haz]
      _ = _ := rfl
  · exact crown_quadratic_identity R f g h hz a
def restrictWeights {V : Type*} [DecidableEq V] (F : Finset V) (w : V → ℝ) : V → ℝ :=
  fun x => if x ∈ F then w x else 0
theorem restrictWeights_nonneg {V : Type*} [DecidableEq V]
    (F : Finset V) (w : V → ℝ) (hw : ∀ x, 0 ≤ w x) (x : V) :
    0 ≤ restrictWeights F w x := by
  unfold restrictWeights
  split_ifs <;> first | exact hw x | exact le_refl 0
theorem restrictWeights_sum {V : Type*} [Fintype V] [DecidableEq V]
    (F : Finset V) (w : V → ℝ) :
    (∑ x, restrictWeights F w x) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ x ∈ F, restrictWeights F w x := by
      symm
      refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
      simp only [restrictWeights, if_neg hx]
    _ = _ := Finset.sum_congr rfl fun x hx => by simp only [restrictWeights, if_pos hx]
theorem restrictWeights_mul_zero {V : Type*} [DecidableEq V]
    (R : V → V → Prop) (F G : Finset V)
    (hFG : ∀ x ∈ F, ∀ y ∈ G, ¬ R x y) (w : V → ℝ)
    (x y : V) (hxy : R x y) :
    restrictWeights F w x * restrictWeights G w y = 0 := by
  by_cases hx : x ∈ F
  · by_cases hy : y ∈ G
    · exact False.elim (hFG x hx y hy hxy)
    · simp only [restrictWeights, if_neg hy, mul_zero]
  · simp only [restrictWeights, if_neg hx, zero_mul]
theorem scaled_crown
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x)) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) ≤
        (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ∧
      (∑ x, ∑ y, if R x y then s x * s y else 0) =
        ((1 / 2 - ∑ x ∈ I, w x) / ((∑ x ∈ A, w x) + (∑ x ∈ B, w x))) ^ 2 *
          (∑ x, ∑ y, if R x y then
            (restrictWeights A w x + restrictWeights B w x) *
            (restrictWeights A w y + restrictWeights B w y) else 0) := by
  have hII' : ∀ x ∈ I, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
  have hIA' : ∀ x ∈ I, ∀ y ∈ A, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inl (Or.inr hy))
  have hIB' : ∀ x ∈ I, ∀ y ∈ B, ¬ R x y := by
    intro x hx y hy
    exact hI x hx y (by simp only [Finset.mem_union]; exact Or.inr hy)
  have hAI' : ∀ x ∈ A, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIA' y hy x hx ((hsymm x y).mp hxy)
  have hBI' : ∀ x ∈ B, ∀ y ∈ I, ¬ R x y := by
    intro x hx y hy hxy
    exact hIB' y hy x hx ((hsymm x y).mp hxy)
  have hdom (x : V) :
      restrictWeights I w x + restrictWeights A w x + restrictWeights B w x ≤ w x := by
    by_cases hi : x ∈ I
    · have ha : x ∉ A := fun ha => Finset.disjoint_left.mp hIA hi ha
      have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hIB hi hb
      simp only [restrictWeights, if_pos hi, if_neg ha, if_neg hb, add_zero, le_refl]
    · by_cases ha : x ∈ A
      · have hb : x ∉ B := fun hb => Finset.disjoint_left.mp hAB ha hb
        simp only [restrictWeights, if_neg hi, if_pos ha, if_neg hb, zero_add, add_zero, le_refl]
      · by_cases hb : x ∈ B
        · simp only [restrictWeights, if_neg hi, if_neg ha, if_pos hb, zero_add, le_refl]
        · simpa only [restrictWeights, if_neg hi, if_neg ha, if_neg hb, zero_add] using hw x
  have hzero (x y : V) (hxy : R x y) :=
    And.intro (restrictWeights_mul_zero R I I hII' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I A hIA' w x y hxy)
      (And.intro (restrictWeights_mul_zero R I B hIB' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A I hAI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R B I hBI' w x y hxy)
      (And.intro (restrictWeights_mul_zero R A A hA w x y hxy)
        (restrictWeights_mul_zero R B B hB w x y hxy))))))
  have hs := scaled_crown_functions R w (restrictWeights I w) (restrictWeights A w)
    (restrictWeights B w) (restrictWeights_nonneg I w hw) (restrictWeights_nonneg A w hw)
    (restrictWeights_nonneg B w hw) hdom hzero
    (by simpa only [restrictWeights_sum] using hcore)
    (by simpa only [restrictWeights_sum] using hcover)
  simpa only [restrictWeights_sum] using hs
theorem scaled_crown_sparse_half
    {V : Type*} [Fintype V] [DecidableEq V]
    (R : V → V → Prop) [DecidableRel R]
    (hsymm : ∀ x y, R x y ↔ R y x)
    (w : V → ℝ) (hw : ∀ x, 0 ≤ w x)
    (I A B : Finset V)
    (hIA : Disjoint I A) (hIB : Disjoint I B) (hAB : Disjoint A B)
    (hI : ∀ x ∈ I, ∀ y ∈ I ∪ A ∪ B, ¬ R x y)
    (hA : ∀ x ∈ A, ∀ y ∈ A, ¬ R x y)
    (hB : ∀ x ∈ B, ∀ y ∈ B, ¬ R x y)
    (hcore : (∑ x ∈ I, w x) ≤ 1 / 2)
    (hcover : 1 / 2 ≤ (∑ x ∈ I, w x) + (∑ x ∈ A, w x) + (∑ x ∈ B, w x))
    (hcost : (1 / 2 - ∑ x ∈ I, w x) ^ 2 / 2 ≤ 1 / 25) :
    ∃ s : V → ℝ, (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
      25 * (∑ x, ∑ y, if R x y then s x * s y else 0) ≤ 1 := by
  obtain ⟨s, hs0, hsm, hsQ, _⟩ :=
    scaled_crown R hsymm w hw I A B hIA hIB hAB hI hA hB hcore hcover
  refine ⟨s, hs0, hsm, ?_⟩
  linarith
end W22Vega13
namespace W22Vega13
open scoped BigOperators
structure Admissible (w : Vertex → ℝ) : Prop where
  nonneg : ∀ z, 0 ≤ w z
  mass : (∑ z, w z) = 1
  p4_pos : 0 < w (p 4)
  sym10 : w (t 1) ≤ w (t 0)
  sym30 : w (t 3) ≤ w (t 0)
  sym43 : w (t 4) ≤ w (t 3)
  pentagon : 1 / 2 < ∑ i : Fin 5, w (p i)
  dense : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0)
  independent : ∀ I : Finset Vertex,
    (∀ x ∈ I, ∀ y ∈ I, ¬ Adj x y) → (∑ z ∈ I, w z) < 2 / 5
def SparseHalf (w : Vertex → ℝ) : Prop :=
  ∃ s : Vertex → ℝ,
    (∀ z, 0 ≤ s z ∧ s z ≤ w z) ∧ (∑ z, s z) = 1 / 2 ∧
    25 * (∑ x, ∑ y, if Adj x y then s x * s y else 0) ≤ 1
theorem quadratic_eq_classical (w : Vertex → ℝ) :
    (∑ x, ∑ y, if Adj x y then w x * w y else 0) =
      ∑ x, ∑ y, @ite ℝ (Adj x y) (Classical.propDecidable (Adj x y))
        (w x * w y) 0 := by
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
  by_cases hxy : Adj x y
  · simp only [if_pos hxy]
  · simp only [if_neg hxy]
def FullSetCertificate (w : Vertex → ℝ) : Prop :=
  ∃ (F : Finset Vertex) (v : Vertex), v ∉ F ∧
    0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F, w x) ∧
    0 ≤ 2 * ((∑ x ∈ F, w x) + w v) - (∑ z, w z) ∧
    0 ≤ (∑ z, w z) ^ 2 -
      25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
        2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
          (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_certificate (w : Vertex → ℝ) (ha : Admissible w)
    (hc : FullSetCertificate w) : SparseHalf w := by
  obtain ⟨F, v, hvF, hA, hB, hP⟩ := hc
  exact sparse_half_of_homogeneous_certificate Adj adj_symm adj_irrefl
    w ha.nonneg ha.mass F v hvF hA hB hP
theorem h2_of_sparse_half
    (solve : ∀ w : Vertex → ℝ, Admissible w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 := by
  intro w hw0 hsum hp4 h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  obtain ⟨s, hs0, hsum', hcost⟩ :=
    solve w ⟨hw0, hsum, hp4, h10, h30, h43, hP, hQ', hI⟩
  refine ⟨s, hs0, hsum', ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13

namespace W22Vega13.FlatTransport
open scoped BigOperators
open W22Vega13.AffineSelectors
theorem energy_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (t : U → ℝ) : energy R (fun v => t (e v)) = energy S t := by
  let f (i j : U) : ℝ := if S i j then t i * t j else 0
  calc
    _ = ∑ v : V, ∑ u : V, f (e v) (e u) := by
      unfold energy
      refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun u _ => ?_
      simp only [f, h v u]
    _ = ∑ v : V, ∑ j : U, f (e v) j :=
      Finset.sum_congr rfl fun v _ => e.sum_comp (f (e v))
    _ = _ := e.sum_comp (fun i : U => ∑ j : U, f i j)
theorem sparse_half_transport {V U : Type*} [Fintype V] [Fintype U]
    (e : V ≃ U) (R : V → V → Prop) [DecidableRel R]
    (S : U → U → Prop) [DecidableRel S] (h : ∀ v u, R v u ↔ S (e v) (e u))
    (w : V → ℝ)
    (hs : ∃ t : U → ℝ, (∀ i, 0 ≤ t i ∧ t i ≤ w (e.symm i)) ∧
      (∑ i, t i) = 1/2 ∧ 25 * energy S t ≤ 1) :
    ∃ s : V → ℝ, (∀ v, 0 ≤ s v ∧ s v ≤ w v) ∧
      (∑ v, s v) = 1/2 ∧ 25 * energy R s ≤ 1 := by
  obtain ⟨t, ht, htMass, htCost⟩ := hs
  exact ⟨fun v => t (e v), fun v => by simpa only [e.symm_apply_apply] using ht (e v),
    (e.sum_comp t).trans htMass, by rwa [energy_transport e R S h t]⟩
end W22Vega13.FlatTransport

namespace W22Vega13.FlatVega
open scoped BigOperators
open AffineSelectors
def masks : Fin 13 → ℕ := ![300, 312, 593, 579, 1158, 3139, 4268, 2384, 4739, 3340, 4656, 4768, 3392]
def graph (i j : Fin 13) : Prop := (masks i).testBit j.val = true
instance : DecidableRel graph := fun _ _ => inferInstanceAs (Decidable (_ = true))
abbrev flatten : Vertex ≃ Fin 13 := finSumFinEquiv
def weights (w : Vertex → ℝ) (i : Fin 13) : ℝ := w (flatten.symm i)
set_option maxRecDepth 100000 in
theorem graph_agrees (v u : Vertex) : Adj v u ↔ graph (flatten v) (flatten u) := by
  revert v u
  decide +kernel
theorem weights_mass (w : Vertex → ℝ) (h : Admissible w) : (∑ i, weights w i) = 1 :=
  (flatten.symm.sum_comp w).trans h.mass
theorem sparse_half_of_flat (w : Vertex → ℝ)
    (hs : ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ weights w i) ∧
      (∑ i, s i) = 1/2 ∧ 25 * energy graph s ≤ 1) : SparseHalf w :=
  FlatTransport.sparse_half_transport flatten Adj graph graph_agrees w hs
end W22Vega13.FlatVega

namespace W22Vega13
open scoped BigOperators
theorem exists_positive_weight_nonneg
    {ι : Type*} [Fintype ι] (a r : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hsum : (∑ i, a i) = 1)
    (hmix : 0 ≤ ∑ i, a i * r i) :
    ∃ i, 0 < a i ∧ 0 ≤ r i := by
  classical
  by_contra h
  have hr (i : ι) (hi : 0 < a i) : r i < 0 :=
    lt_of_not_ge fun hi' => h ⟨i, hi, hi'⟩
  have hterm (i : ι) : a i * r i ≤ 0 := by
    by_cases hi : a i = 0
    · simp only [hi, zero_mul, le_refl]
    · have hi' : 0 < a i := lt_of_le_of_ne (ha i) (Ne.symm hi)
      exact le_of_lt (mul_neg_of_pos_of_neg hi' (hr i hi'))
  have hex : ∃ i, 0 < a i := by
    by_contra hpos
    have hi (i : ι) : a i ≤ 0 := le_of_not_gt fun hi' => hpos ⟨i, hi'⟩
    have hz : (∑ i, a i) ≤ 0 := Finset.sum_nonpos fun i _ => hi i
    rw [hsum] at hz
    linarith
  obtain ⟨i, hi⟩ := hex
  have hneg : (∑ j, a j * r j) < ∑ _j : ι, (0 : ℝ) := by
    apply Finset.sum_lt_sum
    · intro j _
      exact hterm j
    · exact ⟨i, Finset.mem_univ i, mul_neg_of_pos_of_neg hi (hr i hi)⟩
  have hneg' : (∑ j, a j * r j) < 0 := by simpa only [Finset.sum_const_zero] using hneg
  exact (not_lt_of_ge hmix) hneg'
noncomputable def endpointMargin (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) : ℝ :=
  (∑ z, w z) ^ 2 -
    25 * ((∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0) +
      2 * ((∑ z, w z) / 2 - ∑ x ∈ F, w x) *
        (∑ x ∈ F, if Adj x v then w x else 0))
theorem sparse_half_of_endpoint_mixture
    {ι : Type*} [Fintype ι]
    (w : Vertex → ℝ) (hw : Admissible w)
    (F : ι → Finset Vertex) (v : ι → Vertex) (a : ι → ℝ)
    (ha : ∀ i, 0 ≤ a i) (hasum : (∑ i, a i) = 1)
    (hvF : ∀ i, v i ∉ F i)
    (hA : ∀ i, 0 ≤ (∑ z, w z) - 2 * (∑ x ∈ F i, w x))
    (hB : ∀ i, 0 ≤ 2 * ((∑ x ∈ F i, w x) + w (v i)) - (∑ z, w z))
    (hmix : 0 ≤ ∑ i, a i * endpointMargin w (F i) (v i)) : SparseHalf w := by
  obtain ⟨i, _, hi⟩ :=
    exists_positive_weight_nonneg a (fun i => endpointMargin w (F i) (v i)) ha hasum hmix
  exact sparse_half_of_certificate w hw ⟨F i, v i, hvF i, hA i, hB i, hi⟩
end W22Vega13

namespace W22Vega13.GraphMatrixBridge
open W22Vega13
open W22Vega13.QuadraticCertificate
open scoped BigOperators
abbrev indexEquiv : Vertex ≃ Fin 13 := finSumFinEquiv
def coordinates (w : Vertex → ℝ) : Fin 13 → ℝ := fun i => w (indexEquiv.symm i)
def ones : Linear 13 := fun _ => 1
def indicator (F : Finset Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F then 1 else 0
def gap (F : Finset Vertex) : Linear 13 := fun i => 1 - 2 * indicator F i
def neighbors (F : Finset Vertex) (v : Vertex) : Linear 13 :=
  fun i => if indexEquiv.symm i ∈ F ∧ Adj (indexEquiv.symm i) v then 1 else 0
def edges (F : Finset Vertex) : Quadratic 13 :=
  fun i j => if indexEquiv.symm i ∈ F ∧ indexEquiv.symm j ∈ F ∧
    Adj (indexEquiv.symm i) (indexEquiv.symm j) then 1 else 0
def endpoint (F : Finset Vertex) (v : Vertex) : Quadratic 13 :=
  sub (outer ones ones) (scale 25 (add (edges F) (outer (gap F) (neighbors F v))))
theorem eval_reindex (f : Vertex → ℝ) :
    (∑ i : Fin 13, f (indexEquiv.symm i)) = ∑ x, f x :=
  indexEquiv.symm.sum_comp f
theorem eval_ones (w : Vertex → ℝ) :
    evalLinear ones (coordinates w) = ∑ x, w x := by
  simpa only [evalLinear, ones, Int.cast_one, one_mul, coordinates] using eval_reindex w
theorem eval_indicator (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (indicator F) (coordinates w) = ∑ x ∈ F, w x := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then w (indexEquiv.symm i) else 0 := by
      unfold evalLinear indicator coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      split_ifs <;> simp
    _ = ∑ x : Vertex, if x ∈ F then w x else 0 := eval_reindex (fun x : Vertex => if x ∈ F then w x else 0)
    _ = _ := by simp
theorem eval_gap (w : Vertex → ℝ) (F : Finset Vertex) :
    evalLinear (gap F) (coordinates w) = (∑ x, w x) - 2 * (∑ x ∈ F, w x) := by
  rw [← eval_ones, ← eval_indicator]
  simp only [evalLinear, gap, ones, Int.cast_sub, Int.cast_mul, Int.cast_one,
    Int.cast_ofNat, sub_mul, one_mul, Finset.sum_sub_distrib, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring
theorem eval_neighbors (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    evalLinear (neighbors F v) (coordinates w) =
    ∑ x ∈ F, if Adj x v then w x else 0 := by
  calc
    _ = ∑ i : Fin 13, if indexEquiv.symm i ∈ F then
          (if Adj (indexEquiv.symm i) v then w (indexEquiv.symm i) else 0) else 0 := by
      unfold evalLinear neighbors coordinates
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hF : indexEquiv.symm i ∈ F <;> by_cases hA : Adj (indexEquiv.symm i) v <;>
        simp [hF, hA]
    _ = ∑ x : Vertex, if x ∈ F then (if Adj x v then w x else 0) else 0 :=
      eval_reindex (fun x : Vertex => if x ∈ F then (if Adj x v then w x else 0) else 0)
    _ = _ := by simp
theorem eval_edges (w : Vertex → ℝ) (F : Finset Vertex) :
    eval (edges F) (coordinates w) =
      ∑ x ∈ F, ∑ y ∈ F, if Adj x y then w x * w y else 0 := by
  let f : Vertex → Vertex → ℝ := fun x y =>
    if x ∈ F then (if y ∈ F then (if Adj x y then w x * w y else 0) else 0) else 0
  calc
    _ = ∑ i : Fin 13, ∑ j : Fin 13, f (indexEquiv.symm i) (indexEquiv.symm j) := by
      unfold eval edges coordinates
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      by_cases hi : indexEquiv.symm i ∈ F <;> by_cases hj : indexEquiv.symm j ∈ F <;>
        by_cases ha : Adj (indexEquiv.symm i) (indexEquiv.symm j) <;> simp [f, hi, hj, ha]
    _ = ∑ i : Fin 13, ∑ y : Vertex, f (indexEquiv.symm i) y :=
      Finset.sum_congr rfl fun i _ => eval_reindex (f (indexEquiv.symm i))
    _ = ∑ x : Vertex, ∑ y : Vertex, f x y := eval_reindex (fun x : Vertex => ∑ y : Vertex, f x y)
    _ = _ := by
      calc
        _ = ∑ x : Vertex, if x ∈ F then
              (∑ y ∈ F, if Adj x y then w x * w y else 0) else 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          by_cases hx : x ∈ F <;> simp [f, hx]
        _ = _ := by simp
theorem eval_endpoint (w : Vertex → ℝ) (F : Finset Vertex) (v : Vertex) :
    eval (endpoint F v) (coordinates w) = endpointMargin w F v := by
  rw [endpoint, eval_sub, eval_outer, eval_scale, eval_add, eval_edges, eval_outer,
    eval_ones, eval_gap, eval_neighbors]
  unfold endpointMargin
  push_cast
  ring
end W22Vega13.GraphMatrixBridge

namespace W22Vega13.CanonicalForms
open scoped BigOperators
open QuadraticCertificate
def subtract (a b : Linear 13) : Linear 13 := fun i => a i - b i
def times (d : ℤ) (a : Linear 13) : Linear 13 := fun i => d * a i
theorem eval_subtract (a b : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (subtract a b) x = evalLinear a x - evalLinear b x := by
  simp only [evalLinear, subtract, Int.cast_sub, sub_mul, Finset.sum_sub_distrib]
theorem eval_times (d : ℤ) (a : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (times d a) x = (d : ℝ) * evalLinear a x := by
  simp only [evalLinear, times, Int.cast_mul, mul_assoc, Finset.mul_sum]
def massAt (u : Vertex) : Linear 13 := GraphMatrixBridge.indicator {u}
theorem eval_massAt (w : Vertex → ℝ) (u : Vertex) :
    evalLinear (massAt u) (GraphMatrixBridge.coordinates w) = w u := by
  simpa only [massAt, Finset.sum_singleton] using GraphMatrixBridge.eval_indicator w {u}
def pentagon : Finset Vertex := Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
theorem pentagon_sum (w : Vertex → ℝ) :
    (∑ z ∈ pentagon, w z) = ∑ i : Fin 5, w (p i) := by
  simp only [pentagon, Finset.sum_map, Function.Embedding.coeFn_mk, p]
def coordinate (i : Fin 13) : Constraint 13 :=
  ⟨massAt (GraphMatrixBridge.indexEquiv.symm i), decide (i = 4)⟩
def independence (k : Fin 21) : Constraint 13 :=
  ⟨subtract (times 2 GraphMatrixBridge.ones) (times 5 (GraphMatrixBridge.indicator (independentSet k))), true⟩
def symmetry (a b : Fin 8) : Constraint 13 := ⟨subtract (massAt (t a)) (massAt (t b)), false⟩
def pentagonHeavy : Constraint 13 :=
  ⟨subtract (times 2 (GraphMatrixBridge.indicator pentagon)) GraphMatrixBridge.ones, true⟩
def semantic (k : Fin 38) : Constraint 13 :=
  if h : k.val < 13 then coordinate ⟨k.val, h⟩
  else if h' : k.val < 34 then independence ⟨k.val - 13, by omega⟩
  else match k.val with
    | 34 => symmetry 0 1
    | 35 => symmetry 0 3
    | 36 => symmetry 3 4
    | _ => pentagonHeavy
theorem coordinate_holds (w : Vertex → ℝ) (hw : Admissible w) (i : Fin 13) :
    Holds (coordinate i) (GraphMatrixBridge.coordinates w) := by
  by_cases hi : i = 4
  · subst i
    have hv : GraphMatrixBridge.indexEquiv.symm (4 : Fin 13) = p 4 := by decide
    simpa only [Holds, coordinate, decide_true, if_true, eval_massAt, hv] using hw.p4_pos
  · simpa only [Holds, coordinate, decide_eq_false hi, Bool.false_eq_true, if_false,
      eval_massAt] using hw.nonneg (GraphMatrixBridge.indexEquiv.symm i)
theorem independence_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 21) :
    Holds (independence k) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, independence, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_ones, GraphMatrixBridge.eval_indicator] using
    independent_form_pos w hw.mass hw.independent k
theorem symmetry_holds (w : Vertex → ℝ) (a b : Fin 8) (hab : w (t b) ≤ w (t a)) :
    Holds (symmetry a b) (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, symmetry, Bool.false_eq_true, if_false, eval_subtract, eval_massAt] using
    (sub_nonneg.mpr hab)
theorem pentagonHeavy_holds (w : Vertex → ℝ) (hw : Admissible w) :
    Holds pentagonHeavy (GraphMatrixBridge.coordinates w) := by
  simpa only [Holds, pentagonHeavy, if_true, eval_subtract, eval_times, Int.cast_ofNat,
    GraphMatrixBridge.eval_indicator, GraphMatrixBridge.eval_ones, pentagon_sum] using
    pentagon_form_pos w hw.mass hw.pentagon
theorem semantic_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (semantic k) (GraphMatrixBridge.coordinates w) := by
  unfold semantic
  split_ifs with h h'
  · exact coordinate_holds w hw _
  · exact independence_holds w hw _
  · have ht : k.val = 34 ∨ k.val = 35 ∨ k.val = 36 ∨ k.val = 37 := by omega
    rcases ht with ha | hb | hc | hd
    · simpa only [ha] using symmetry_holds w 0 1 hw.sym10
    · simpa only [hb] using symmetry_holds w 0 3 hw.sym30
    · simpa only [hc] using symmetry_holds w 3 4 hw.sym43
    · simpa only [hd] using pentagonHeavy_holds w hw
def literalForms : Fin 38 → Linear 13 :=
  ![![1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
    ![2, 2, -3, -3, 2, -3, 2, 2, -3, 2, 2, 2, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, -3, 2, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, -3, 2, 2, 2],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2, 2],
    ![-3, 2, 2, 2, -3, 2, -3, 2, 2, 2, 2, -3, 2],
    ![2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3, 2],
    ![2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3, 2],
    ![2, -3, -3, 2, 2, 2, 2, 2, 2, 2, -3, -3, 2],
    ![-3, -3, 2, 2, 2, 2, -3, 2, 2, 2, -3, -3, 2],
    ![2, 2, -3, -3, 2, 2, 2, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, 2, 2, 2, -3, 2, -3, 2, -3, -3, 2],
    ![2, 2, 2, -3, -3, -3, 2, 2, 2, 2, 2, 2, -3],
    ![2, -3, -3, 2, 2, 2, 2, -3, 2, 2, 2, 2, -3],
    ![2, 2, -3, -3, 2, -3, 2, -3, 2, 2, 2, 2, -3],
    ![-3, 2, 2, 2, -3, 2, 2, 2, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, -3, -3, 2, 2, 2, -3, 2, 2, -3],
    ![-3, -3, 2, 2, 2, 2, 2, -3, 2, -3, 2, 2, -3],
    ![2, 2, 2, 2, 2, -3, 2, -3, 2, -3, 2, 2, -3],
    ![0, 0, 0, 0, 0, 1, -1, 0, 0, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 1, 0, 0, -1, 0, 0, 0, 0],
    ![0, 0, 0, 0, 0, 0, 0, 0, 1, -1, 0, 0, 0],
    ![1, 1, 1, 1, 1, -1, -1, -1, -1, -1, -1, -1, -1]]
def strictFlag (k : Fin 38) : Bool := decide (k = 4 ∨ (13 ≤ k.val ∧ k.val < 34) ∨ k = 37)
def raw (k : Fin 38) : Constraint 13 := ⟨literalForms k, strictFlag k⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem literal_coefficients (k : Fin 38) (i : Fin 13) :
    (raw k).form i = (semantic k).form i := by
  revert k i
  decide +kernel
theorem literal_strictness (k : Fin 38) : (raw k).strict = (semantic k).strict := by
  revert k
  decide +kernel
theorem raw_holds (w : Vertex → ℝ) (hw : Admissible w) (k : Fin 38) :
    Holds (raw k) (GraphMatrixBridge.coordinates w) := by
  unfold Holds
  rw [literal_strictness, show (raw k).form = (semantic k).form from funext (literal_coefficients k)]
  exact semantic_holds w hw k
def baseContext : Context 13 := (List.finRange 38).map raw
theorem base_valid (w : Vertex → ℝ) (hw : Admissible w) :
    Valid baseContext (GraphMatrixBridge.coordinates w) := by
  intro c hc
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp hc
  exact raw_holds w hw k
end W22Vega13.CanonicalForms

namespace W22Vega13
open scoped BigOperators
def crownI (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {p 0, p 1}
  | 1 => {p 1, p 2}
  | 2 => {p 2, p 3}
  | 3 => {p 3, p 4}
  | _ => {p 4, p 0}
def crownA (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 2, t 4, t 7}
  | 1 => {t 2, t 7}
  | 2 => {t 0, t 2, t 7}
  | 3 => {t 0, t 7}
  | _ => {t 4, t 7}
def crownB (k : Fin 5) : Finset Vertex :=
  match k.val with
  | 0 => {t 1, t 5, t 6}
  | 1 => {t 5, t 6}
  | 2 => {t 3, t 5, t 6}
  | 3 => {t 3, t 6}
  | _ => {t 1, t 6}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem crown_properties (k : Fin 5) :
    Disjoint (crownI k) (crownA k) ∧
    Disjoint (crownI k) (crownB k) ∧
    Disjoint (crownA k) (crownB k) ∧
    (∀ x ∈ crownI k, ∀ y ∈ crownI k ∪ crownA k ∪ crownB k, ¬ Adj x y) ∧
    (∀ x ∈ crownA k, ∀ y ∈ crownA k, ¬ Adj x y) ∧
    (∀ x ∈ crownB k, ∀ y ∈ crownB k, ¬ Adj x y) := by
  have sep : ∀ (j : Fin 5) (x : Vertex),
      ¬ (x ∈ crownI j ∧ x ∈ crownA j) ∧
      ¬ (x ∈ crownI j ∧ x ∈ crownB j) ∧
      ¬ (x ∈ crownA j ∧ x ∈ crownB j) := by decide +kernel
  have edge : ∀ (j : Fin 5) (x y : Vertex),
      ¬ (x ∈ crownI j ∧ y ∈ crownI j ∪ crownA j ∪ crownB j ∧ Adj x y) ∧
      ¬ (x ∈ crownA j ∧ y ∈ crownA j ∧ Adj x y) ∧
      ¬ (x ∈ crownB j ∧ y ∈ crownB j ∧ Adj x y) := by decide +kernel
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_,
    Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro x hx hy
    exact (sep k x).1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.1 ⟨hx, hy⟩
  · intro x hx hy
    exact (sep k x).2.2 ⟨hx, hy⟩
  · intro x hx y hy ha
    exact (edge k x y).1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.1 ⟨hx, hy, ha⟩
  · intro x hx y hy ha
    exact (edge k x y).2.2 ⟨hx, hy, ha⟩
theorem crown_core_mass_lt (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w) :
    (∑ x ∈ crownI k, w x) < 2 / 5 := by
  apply ha.independent
  intro x hx y hy
  exact (crown_properties k).2.2.2.1 x hx y
    (by simp only [Finset.mem_union]; exact Or.inl (Or.inl hy))
theorem sparse_half_from_crown_mass (k : Fin 5) (w : Vertex → ℝ) (ha : Admissible w)
    (hcover : 1 / 2 ≤ (∑ x ∈ crownI k, w x) +
      (∑ x ∈ crownA k, w x) + (∑ x ∈ crownB k, w x))
    (hlarge : 109 / 500 ≤ ∑ x ∈ crownI k, w x) : SparseHalf w := by
  obtain ⟨hIA, hIB, hAB, hI, hA, hB⟩ := crown_properties k
  have hcore : (∑ x ∈ crownI k, w x) ≤ 1 / 2 := by
    have hi := crown_core_mass_lt k w ha
    linarith
  apply scaled_crown_sparse_half Adj adj_symm w ha.nonneg (crownI k) (crownA k)
    (crownB k) hIA hIB hAB hI hA hB hcore hcover
  nlinarith [mul_nonneg (show 0 ≤ (∑ x ∈ crownI k, w x) - 109 / 500 by linarith)
    (show 0 ≤ 1 / 2 - ∑ x ∈ crownI k, w x by linarith)]
end W22Vega13

namespace W22Vega13.ThresholdPartition
def Cell {I : Type*} (L T : ℝ) (u v : I → ℝ) (b : I → Bool) : Prop :=
  ∀ i, if b i then L ≤ u i ∧ v i ≤ T else u i ≤ L
theorem cover {I : Type*} (L T : ℝ) (u v : I → ℝ) (P : Prop)
    (positive : ∀ i, L ≤ u i → T ≤ v i → P)
    (residual : ∀ b : I → Bool, Cell L T u v b → P) : P := by
  classical
  by_cases h : ∃ i, L ≤ u i ∧ T ≤ v i
  · obtain ⟨i, hi, hj⟩ := h
    exact positive i hi hj
  · let b : I → Bool := fun i => decide (L ≤ u i)
    apply residual b
    intro i
    by_cases hi : L ≤ u i
    · simp only [b, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun hj => h ⟨i, hi, hj⟩))⟩
    · simp only [b, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
theorem forget {I : Type*} {L T : ℝ} {u v : I → ℝ} {b : I → Bool}
    (h : Cell L T u v b) (i : I) : if b i then v i ≤ T else u i ≤ L := by
  have hi := h i
  cases hb : b i <;> simp only [hb, Bool.false_eq_true, if_false, if_true] at hi ⊢
  · exact hi
  · exact hi.2
end W22Vega13.ThresholdPartition

namespace W22Vega13
open scoped BigOperators
def cellTemplate (i : Fin 5) : Fin 5 :=
  match i.val with
  | 0 => 0
  | 1 => 4
  | 2 => 1
  | 3 => 2
  | _ => 3
noncomputable def pairMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  ∑ x ∈ crownI (cellTemplate i), w x
noncomputable def availableMass (w : Vertex → ℝ) (i : Fin 5) : ℝ :=
  pairMass w i + (∑ x ∈ crownA (cellTemplate i), w x) +
    (∑ x ∈ crownB (cellTemplate i), w x)
def InComplementCell (bits : Fin 5 → Bool) (w : Vertex → ℝ) : Prop :=
  ∀ i, if bits i then availableMass w i ≤ 1 / 2 else pairMass w i ≤ 11 / 50
theorem h2_of_all_complement_cells
    (solve : ∀ (bits : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InComplementCell bits w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  classical
  by_cases hg : ∃ i : Fin 5, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hl, hc⟩ := hg
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109 / 500 ≤ pairMass w i
    linarith only [hl]
  · let bits : Fin 5 → Bool := fun i => decide (11 / 50 ≤ pairMass w i)
    apply solve bits w hw
    intro i
    by_cases hl : 11 / 50 ≤ pairMass w i
    · simp only [bits, decide_eq_true hl, if_true]
      exact le_of_lt (lt_of_not_ge fun hc => hg ⟨i, hl, hc⟩)
    · simp only [bits, decide_eq_false hl, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hl)
end W22Vega13
namespace W22Vega13
abbrev InStrongCell (bs : Fin 5 → Bool) (w : Vertex → ℝ) :=
  ThresholdPartition.Cell (11/50) (1/2) (pairMass w) (availableMass w) bs
theorem strongCell_broad {bs : Fin 5 → Bool} {w : Vertex → ℝ}
    (h : InStrongCell bs w) : InComplementCell bs w := ThresholdPartition.forget h
theorem h2_of_all_strong_cells
    (solve : ∀ (bs : Fin 5 → Bool) (w : Vertex → ℝ),
      Admissible w → InStrongCell bs w → SparseHalf w) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1.H2 := by
  apply h2_of_sparse_half
  intro w hw
  apply ThresholdPartition.cover (11/50) (1/2) (pairMass w) (availableMass w) (SparseHalf w)
  · intro i hl hc
    apply sparse_half_from_crown_mass (cellTemplate i) w hw hc
    change 109/500 ≤ pairMass w i
    linarith only [hl]
  · exact fun bs h => solve bs w hw h
end W22Vega13
namespace W22Vega13.OuterForms
open scoped BigOperators
open QuadraticCertificate GraphMatrixBridge
def plus (L M : Linear 13) : Linear 13 := fun z => L z + M z
def scaledDiff (a b : ℤ) (L M : Linear 13) : Linear 13 := fun z => a * L z - b * M z
theorem eval_plus (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (plus L M) x = evalLinear L x + evalLinear M x := by
  simp only [evalLinear, plus, Int.cast_add, add_mul, Finset.sum_add_distrib]
theorem eval_scaledDiff (a b : ℤ) (L M : Linear 13) (x : Fin 13 → ℝ) :
    evalLinear (scaledDiff a b L M) x = (a : ℝ) * evalLinear L x - (b : ℝ) * evalLinear M x := by
  simp only [evalLinear, scaledDiff, Int.cast_sub, Int.cast_mul, sub_mul,
    Finset.sum_sub_distrib, Finset.mul_sum, mul_assoc]
def pair (i : Fin 5) := indicator (crownI (cellTemplate i))
def available (i : Fin 5) :=
  plus (plus (pair i) (indicator (crownA (cellTemplate i)))) (indicator (crownB (cellTemplate i)))
theorem pair_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (pair i) (coordinates w) = pairMass w i := eval_indicator w _
theorem available_value (i : Fin 5) (w : Vertex → ℝ) :
    evalLinear (available i) (coordinates w) = availableMass w i := by
  simp only [available, eval_plus, pair_value, eval_indicator, availableMass]
def bits (cell : ℕ) (i : Fin 5) : Bool := cell.testBit (4 - i.val)
def region (b : Bool) (i : Fin 5) : Linear 13 :=
  if b then scaledDiff 1 2 ones (available i) else scaledDiff 11 50 ones (pair i)
theorem region_value_nonneg (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InComplementCell sel w) (i : Fin 5) :
    0 ≤ evalLinear (region (sel i) i) (coordinates w) := by
  have hi := hh i
  cases hb : sel i with
  | false =>
    simp only [hb, Bool.false_eq_true, if_false] at hi
    simp only [region, Bool.false_eq_true, if_false, eval_scaledDiff, eval_ones, hw.mass,
      pair_value, Int.cast_ofNat, mul_one]
    linarith only [hi]
  | true =>
    simp only [hb, if_true] at hi
    simp only [region, if_true, eval_scaledDiff, eval_ones, hw.mass, available_value,
      Int.cast_one, Int.cast_ofNat, mul_one]
    linarith only [hi]
end W22Vega13.OuterForms
namespace W22Vega13.OuterForms
open GraphMatrixBridge QuadraticCertificate
def lowerThreshold (i : Fin 5) := scaledDiff 50 11 (pair i) ones
theorem threshold_value (w : Vertex → ℝ) (hw : Admissible w) (sel : Fin 5 → Bool)
    (hh : InStrongCell sel w) (i : Fin 5) (hi : sel i = true) :
    0 ≤ evalLinear (lowerThreshold i) (coordinates w) := by
  have hu := hh i
  simp only [hi, if_true] at hu
  simp only [lowerThreshold, eval_scaledDiff, pair_value, eval_ones, hw.mass,
    Int.cast_ofNat, mul_one]
  linarith only [hu.1]
end W22Vega13.OuterForms

namespace W22Vega13.AffineWireTree
open scoped BigOperators
open QuadraticCertificate AffineClosure
abbrev Bytes := List ℕ
abbrev Handler := Context 13 → Bytes → Option Bytes
def Solves {n : ℕ} (ctx : Context n) (goal : (Fin n → ℝ) → Prop) : Prop :=
  ∀ x, (∀ i, 0 ≤ x i) → (∑ i, x i) = 1 → Valid ctx x → goal x
theorem combine {n : ℕ} (ctx : Context n) (l : Linear n) (goal : (Fin n → ℝ) → Prop)
    (yes : Solves (positive ctx l) goal) (no : Solves (negative ctx l) goal) : Solves ctx goal := by
  intro x hx hs hc
  rcases wireSplit ctx l x hc with hy | hn
  · exact yes x hx hs hy
  · exact no x hx hs hn
inductive Head (ctx : Context 13) where
  | split (l : Linear 13)
  | leaf
  | closed (kind : Kind) (c : AffineCapacity.Implication (withTotal ctx).length)
def readHead (ctx : Context 13) : AffineCodec.Reader (Head ctx) := do
  match ← AffineCodec.readU with
  | 0 => return .split (← AffineCodec.readVector)
  | 1 => return .leaf
  | 2 =>
      let (kind, c) ← readClosure ctx
      return .closed kind c
  | _ => AffineCodec.reject
def walk (leaf : Handler) : ℕ → Context 13 → Bytes → Option Bytes
  | 0, _, _ => none
  | depth + 1, ctx, bytes =>
      match readHead ctx bytes with
      | none => none
      | some (.leaf, rest) => leaf ctx rest
      | some (.closed kind c, rest) => if AffineClosure.check ctx kind c then some rest else none
      | some (.split l, rest) =>
          (walk leaf depth (positive ctx l) rest).bind (walk leaf depth (negative ctx l))
theorem walk_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal) :
    ∀ depth ctx bytes rest, walk leaf depth ctx bytes = some rest → Solves ctx goal := by
  intro depth
  induction depth with
  | zero =>
    intro ctx bytes rest hrun
    change none = some rest at hrun
    cases hrun
  | succ depth ih =>
    intro ctx bytes rest hrun
    cases hh : readHead ctx bytes with
    | none => simp [walk, hh] at hrun
    | some result =>
      obtain ⟨head, input⟩ := result
      cases head with
      | leaf => exact leafSound ctx input rest (by simpa only [walk, hh] using hrun)
      | closed kind c =>
        by_cases hc : AffineClosure.check ctx kind c = true
        · intro x hx hs hctx
          exact False.elim (AffineClosure.checkClosure_sound ctx kind c x hx hs hctx hc)
        · simp only [walk, hh, if_neg hc] at hrun
          cases hrun
      | split l =>
        cases hy : walk leaf depth (positive ctx l) input with
        | none => simp [walk, hh, hy] at hrun
        | some middle =>
          have hn : walk leaf depth (negative ctx l) middle = some rest := by
            simpa only [walk, hh, hy, Option.bind_some] using hrun
          exact combine ctx l goal (ih _ _ _ hy) (ih _ _ _ hn)
def checkBody (leaf : Handler) (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  decide (walk leaf depth ctx bytes = some [])
theorem checkBody_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) (h : checkBody leaf depth ctx bytes = true) :
    Solves ctx goal := walk_sound leaf goal leafSound depth ctx bytes [] (of_decide_eq_true h)
inductive Version where
  | v1
  | v2
def versionByte : Version → ℕ
  | .v1 => 49
  | .v2 => 50
def bodyFor (v : Version) (cell : Fin 32) : Bytes → Option Bytes
  | 79 :: 77 :: 65 :: 97 :: 102 :: ver :: xs =>
      if ver = versionByte v then do
        let (c, bytes) ← AffineCodec.readU xs
        if c = cell.val then some bytes else none
      else none
  | _ => none
def checkPacket (leaf : Handler) (v : Version) (cell : Fin 32)
    (depth : ℕ) (ctx : Context 13) (bytes : Bytes) : Bool :=
  match bodyFor v cell bytes with
  | none => false
  | some body => checkBody leaf depth ctx body
theorem checkPacket_sound (leaf : Handler) (goal : (Fin 13 → ℝ) → Prop)
    (leafSound : ∀ ctx bytes rest, leaf ctx bytes = some rest → Solves ctx goal)
    (v : Version) (cell : Fin 32) (depth : ℕ) (ctx : Context 13) (bytes : Bytes)
    (h : checkPacket leaf v cell depth ctx bytes = true) : Solves ctx goal := by
  cases hh : bodyFor v cell bytes with
  | none => simp [checkPacket, hh] at h
  | some body =>
    exact checkBody_sound leaf goal leafSound depth ctx body (by simpa only [checkPacket, hh] using h)
def fixtureLeaf : Handler := fun _ bytes =>
  match bytes with
  | 7 :: rest => some rest
  | _ => none
def fixturePacket : Bytes := [79,77,65,97,102,49,17,0,1,2,1,7,1,7]
example : checkPacket fixtureLeaf .v1 17 2 [] fixturePacket = true := by decide
example : checkPacket fixtureLeaf .v1 17 1 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v2 17 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 18 2 [] fixturePacket = false := by decide
example : checkPacket fixtureLeaf .v1 17 2 [] (fixturePacket ++ [0]) = false := by decide
example : checkBody fixtureLeaf 2 [] [0,1,2,1,7] = false := by decide
example : checkBody fixtureLeaf 2 [] [3] = false := by decide
end W22Vega13.AffineWireTree

namespace W22Vega13.CanonicalCaseTable
open scoped BigOperators
open QuadraticCertificate
set_option maxRecDepth 100000 in
theorem base_agrees : ∀ i j, FlatCases.base i j = CanonicalForms.literalForms i j := by decide +kernel
theorem strict_agrees : ∀ i, FlatCases.strict i = CanonicalForms.strictFlag i := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 2400000 in
theorem region_agrees : ∀ b i j, FlatCases.region b i j = OuterForms.region b i j := by decide +kernel
set_option maxRecDepth 100000 in
theorem lower_agrees : ∀ i j, negLinear (FlatCases.low i) j = OuterForms.lowerThreshold i j := by decide +kernel
theorem valid (cell : ℕ) (strong : Bool) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits cell) w) :
    Valid (FlatCases.roots cell strong) (FlatVega.weights w) := by
  intro c hc0
  rw [FlatCases.roots, List.mem_append] at hc0
  rcases hc0 with hbase | hextra
  · rcases List.mem_append.mp hbase with hb | hr
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hb
      have hrow : (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) = CanonicalForms.raw i := by
        change Constraint.mk (FlatCases.base i) (FlatCases.strict i) =
          Constraint.mk (CanonicalForms.literalForms i) (CanonicalForms.strictFlag i)
        rw [strict_agrees i, show FlatCases.base i = CanonicalForms.literalForms i
          from funext (base_agrees i)]
      change Holds (⟨FlatCases.base i, FlatCases.strict i⟩ : Constraint 13) (FlatVega.weights w)
      rw [hrow]
      exact CanonicalForms.raw_holds w hw i
    · obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
      change 0 ≤ evalLinear (FlatCases.region (FlatCases.bit cell i) i) _
      rw [show FlatCases.region (FlatCases.bit cell i) i = OuterForms.region (OuterForms.bits cell i) i
        from funext (region_agrees _ i)]
      exact OuterForms.region_value_nonneg w hw _ (strongCell_broad hc) i
  · cases strong with
    | false => simp at hextra
    | true =>
      simp only [if_true] at hextra
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hextra
      change 0 ≤ evalLinear (negLinear (FlatCases.low i)) _
      rw [show negLinear (FlatCases.low i) = OuterForms.lowerThreshold i from funext (lower_agrees i)]
      exact OuterForms.threshold_value w hw _ hc i (List.mem_filter.mp hi).2
theorem transfer (cell : ℕ) (strong : Bool)
    (cert : AffineWireTree.Solves (FlatCases.roots cell strong) FlatCases.goal)
    (w : Vertex → ℝ) (hw : Admissible w) (hc : InStrongCell (OuterForms.bits cell) w) : SparseHalf w := by
  apply FlatVega.sparse_half_of_flat
  exact cert (FlatVega.weights w) (fun i => hw.nonneg _) (FlatVega.weights_mass w hw)
    (valid cell strong w hw hc)
noncomputable def chosen (w : Vertex → ℝ) (i : Fin 5) : Bool :=
  decide (11 / 50 ≤ pairMass w i)
theorem chosen_case (w : Vertex → ℝ) (hw : Admissible w)
    (use : InStrongCell (chosen w) w → SparseHalf w) : SparseHalf w := by
  by_cases h : ∃ i, 11 / 50 ≤ pairMass w i ∧ 1 / 2 ≤ availableMass w i
  · obtain ⟨i, hp, ha⟩ := h
    apply sparse_half_from_crown_mass (cellTemplate i) w hw ha
    change 109 / 500 ≤ pairMass w i
    linarith only [hp]
  · apply use
    intro i
    by_cases hi : 11 / 50 ≤ pairMass w i
    · simp only [chosen, decide_eq_true hi, if_true]
      exact ⟨hi, le_of_lt (lt_of_not_ge (fun ha => h ⟨i, hi, ha⟩))⟩
    · simp only [chosen, decide_eq_false hi, Bool.false_eq_true, if_false]
      exact le_of_lt (lt_of_not_ge hi)
end W22Vega13.CanonicalCaseTable

namespace W22Vega13.StrongContext
open QuadraticCertificate GraphMatrixBridge OuterForms
def flags (cell : ℕ) : List (Fin 5) :=
  (List.finRange 5).filter (OuterForms.bits cell)
def rows (cell : ℕ) : List (Linear 13) :=
  ((List.finRange 38).map CanonicalForms.literalForms ++
    (List.finRange 5).map (fun i => region (OuterForms.bits cell i) i)) ++
    (flags cell).map lowerThreshold
def form (cell : ℕ) (k : Fin (rows cell).length) := (rows cell).get k
theorem valid (cell : ℕ) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (OuterForms.bits cell) w) (k : Fin (rows cell).length) :
    0 ≤ evalLinear (form cell k) (coordinates w) := by
  have hm : form cell k ∈ rows cell := List.get_mem _ _
  rw [rows, List.mem_append, List.mem_append] at hm
  rcases hm with (hm | hm) | hm
  · obtain ⟨j, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact (CanonicalForms.raw_holds w hw j).nonneg
  · obtain ⟨i, _, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact region_value_nonneg w hw (OuterForms.bits cell) (strongCell_broad h) i
  · obtain ⟨i, hi, e⟩ := List.mem_map.mp hm
    rw [← e]
    exact threshold_value w hw (OuterForms.bits cell) h i (List.mem_filter.mp hi).2
end W22Vega13.StrongContext

namespace W22Vega13
open scoped BigOperators
private def cell19I : Finset Vertex := {p 3, t 0, t 3}
private def cell19A : Finset Vertex := {p 2}
private def cell19B : Finset Vertex := {p 4}
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
private theorem cell19_graph :
    Disjoint cell19I cell19A ∧ Disjoint cell19I cell19B ∧ Disjoint cell19A cell19B ∧
    (∀ x ∈ cell19I, ∀ y ∈ cell19I ∪ cell19A ∪ cell19B, ¬ Adj x y) ∧
    (∀ x ∈ cell19A, ∀ y ∈ cell19A, ¬ Adj x y) ∧
    (∀ x ∈ cell19B, ∀ y ∈ cell19B, ¬ Adj x y) := by
  have hi0 : cell19I ⊆ independentSet 0 := by decide
  have hi1 : cell19I ⊆ independentSet 1 := by decide
  have ha0 : cell19A ⊆ independentSet 0 := by decide
  have hb1 : cell19B ⊆ independentSet 1 := by decide
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply Finset.disjoint_left.mpr
    intro x hx ha
    have he : x = p 2 := Finset.mem_singleton.mp ha
    exact (by decide : p 2 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19I) (he ▸ hx)
  · apply Finset.disjoint_left.mpr
    intro x hx hb
    have he : x = p 4 := Finset.mem_singleton.mp hb
    exact (by decide : p 4 ∉ cell19A) (he ▸ hx)
  · intro x hx y hy
    rcases Finset.mem_union.mp hy with hy | hy
    · rcases Finset.mem_union.mp hy with hy | hy
      · exact independentSet_independent 0 x (hi0 hx) y (hi0 hy)
      · exact independentSet_independent 0 x (hi0 hx) y (ha0 hy)
    · exact independentSet_independent 1 x (hi1 hx) y (hb1 hy)
  · exact fun x hx y hy => independentSet_independent 0 x (ha0 hx) y (ha0 hy)
  · exact fun x hx y hy => independentSet_independent 1 x (hb1 hx) y (hb1 hy)
private theorem cell19_I_sum (w : Vertex → ℝ) :
    (∑ z ∈ cell19I, w z) = w (p 3) + w (t 0) + w (t 3) := by
  unfold cell19I
  rw [Finset.sum_insert (by decide : p 3 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring
private theorem cell19_J_sum (w : Vertex → ℝ) :
    (∑ z ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w z) =
      w (p 3) + w (p 4) + w (t 0) + w (t 3) := by
  rw [Finset.sum_insert (by decide : p 3 ∉ ({p 4, t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : p 4 ∉ ({t 0, t 3} : Finset Vertex)),
      Finset.sum_insert (by decide : t 0 ∉ ({t 3} : Finset Vertex)),
      Finset.sum_singleton]
  ring
private theorem cell19_cost (u : ℝ) (hl : 11/50 ≤ u) (hu : u ≤ 1/2) : (1/2-u)^2/2 ≤ 1/25 := by
  nlinarith only [mul_nonneg (show 0 ≤ u-11/50 by linarith only [hl])
    (show 0 ≤ 1/2-u by linarith only [hu]), hl, hu]
theorem sparse_half_support316 (w : Vertex → ℝ) (ha : Admissible w)
    (hlarge : 11/50 ≤ w (p 3) + w (t 0) + w (t 3))
    (hcover : 1/2 ≤ w (p 3) + w (t 0) + w (t 3) + w (p 2) + w (p 4)) :
    SparseHalf w := by
  have hi := ha.independent (independentSet 1) (independentSet_independent 1)
  change (∑ x ∈ ({p 3, p 4, t 0, t 3} : Finset Vertex), w x) < 2/5 at hi
  rw [cell19_J_sum] at hi
  have hup : (∑ x ∈ cell19I, w x) ≤ 1/2 := by
    rw [cell19_I_sum]
    linarith only [hi, ha.nonneg (p 4)]
  have hlo : 11/50 ≤ ∑ x ∈ cell19I, w x := by rwa [cell19_I_sum]
  have hc : 1/2 ≤ (∑ x ∈ cell19I, w x) + (∑ x ∈ cell19A, w x) +
      (∑ x ∈ cell19B, w x) := by
    simpa only [cell19_I_sum, cell19A, cell19B, Finset.sum_singleton] using hcover
  obtain ⟨hIA,hIB,hAB,hI,hA,hB⟩ := cell19_graph
  exact scaled_crown_sparse_half Adj adj_symm w ha.nonneg cell19I cell19A cell19B
    hIA hIB hAB hI hA hB hup hc (cell19_cost _ hlo hup)
end W22Vega13
namespace W22Vega13.CrownDispatch
open QuadraticCertificate GraphMatrixBridge OuterForms CanonicalForms
def iso := plus (plus (massAt (p 3)) (massAt (t 0))) (massAt (t 3))
def support := plus (plus iso (massAt (p 2))) (massAt (p 4))
def lower := scaledDiff 50 11 iso ones
def capacity := scaledDiff 2 1 support ones
def row : ℕ → ℕ × List (ℕ × ℕ)
  | 0 => (13,[(30,16),(30,23),(30,28),(500,34),(500,36),(10,39),(7,40),(250,41),(10,43)])
  | 1 => (25,[(50,34),(50,36),(1,38),(25,41),(1,43)])
  | 2 => (13,[(30,18),(30,20),(30,30),(500,34),(500,36),(7,39),(10,40),(250,41),(10,43)])
  | 3 => (2,[(40,16),(10,24),(10,32),(50,34),(50,36),(4,40),(125,41),(2,42),(3,44)])
  | 4 => (25,[(50,34),(50,36),(1,38),(25,41),(1,44)])
  | 5 => (4,[(30,24),(30,32),(25,38),(4,39),(4,40),(7,43)])
  | 6 => (1,[(1,38)])
  | 7 => (11,[(140,16),(20,18),(20,20),(20,30),(225,38),(16,40),(350,41),(7,42),(2,43),(7,45)])
  | _ => (0,[])
def route : Fin 8 → ℕ × ℕ × ℕ := ![(2,0,1),(3,2,1),(10,3,4),(16,5,6),(17,5,6),(18,5,6),(19,5,6),(26,7,6)]
def cell (i : Fin 8) := (route i).1
def witness (i : Fin 8) (r : ℕ) : AffineCapacity.Implication (StrongContext.rows (cell i)).length :=
  ⟨(row r).1,(row r).2.filterMap fun z =>
    if h : z.2 < (StrongContext.rows (cell i)).length then some (z.1,⟨z.2,h⟩) else none⟩
def ok (i : Fin 8) : Bool :=
  AffineCapacity.checkRow (StrongContext.form (cell i)) lower (witness i (route i).2.1) &&
  AffineCapacity.checkRow (StrongContext.form (cell i)) capacity (witness i (route i).2.2)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem checked (i : Fin 8) : ok i = true := by
  revert i
  decide +kernel
theorem eight (i : Fin 8) (w : Vertex → ℝ) (hw : Admissible w)
    (h : InStrongCell (bits (cell i)) w) : SparseHalf w := by
  have hpair := Bool.and_eq_true_iff.mp (checked i)
  have hf := StrongContext.valid (cell i) w hw h
  have hx : ∀ j, 0 ≤ coordinates w j := fun j => hw.nonneg (indexEquiv.symm j)
  have hu := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) lower
    (witness i (route i).2.1) (coordinates w) hx hf hpair.1
  have hc := AffineCapacity.checkRow_sound (StrongContext.form (cell i)) capacity
    (witness i (route i).2.2) (coordinates w) hx hf hpair.2
  simp only [lower,capacity,support,iso,eval_scaledDiff,eval_plus,eval_massAt,
    eval_ones,hw.mass,Int.cast_ofNat,Int.cast_one,mul_one] at hu hc
  exact sparse_half_support316 w hw (by linarith only [hu]) (by linarith only [hc])
end W22Vega13.CrownDispatch

namespace W22Vega13.C20
open QuadraticCertificate FlatCases
def t0 := roots 20 true
def l0 : Linear 13 := ![-3,-3,-3,-2,-3,3,3,3,3,3,3,3,3]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l2 : Linear 13 := ![-11,-11,18,18,18,18,-11,-46,18,-46,-11,-11,-46]
def t3 := AffineClosure.positive t2 l2
def t4 := AffineClosure.negative t2 l2
end W22Vega13.C20

namespace W22Vega13.PolicyRadix
open AffineCodec QuadraticCertificate
def bytes : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, v => (v % 256) :: bytes k (v / 256)
def invalid (m : ℕ) : Policy m :=
  ⟨0, 0, fun _ _ => 0, fun _ => ⟨0, []⟩, fun _ => ⟨0, []⟩⟩
def policy {m : ℕ} (forms : Fin m → Linear 13) (len val : ℕ) : Policy m :=
  match readPolicy forms (bytes len val) with
  | some (p, []) => p
  | _ => invalid m
end W22Vega13.PolicyRadix

namespace W22Vega13.AffineEnergy
open scoped BigOperators
open W22Vega13.QuadraticCertificate
open W22Vega13.AffineSelectors
def sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n) : Quadratic n :=
  fun i j => ∑ k ∈ s, f k i j
theorem eval_sumMatrices {K : Type*} {n : ℕ} (s : Finset K) (f : K → Quadratic n)
    (x : Fin n → ℝ) : eval (sumMatrices s f) x = ∑ k ∈ s, eval (f k) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [sumMatrices, Finset.sum_empty, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have hi : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [hi, eval_add, ih, Finset.sum_insert hk]
def pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (A : Quadratic n) :
    Quadratic n :=
  sumMatrices Finset.univ (fun i => sumMatrices Finset.univ (fun j =>
    if R i j then outer (A i) (A j) else (fun _ _ => 0)))
theorem eval_pullback {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (A : Quadratic n) (x : Fin n → ℝ) : eval (pullback R A) x = energy R (line A x) := by
  unfold pullback energy
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [eval_sumMatrices]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, eval_outer, line, evalLinear]
  · simp only [if_neg h, eval, Int.cast_zero, zero_mul, Finset.sum_const_zero]
def margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] (D : ℕ)
    (A : Quadratic n) : Quadratic n :=
  sub (scale (D^2) (outer (fun _ => 1) (fun _ => 1))) (scale 25 (pullback R A))
theorem eval_margin {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R]
    (D : ℕ) (A : Quadratic n) (x : Fin n → ℝ) :
    eval (margin R D A) x = (D : ℝ)^2 * (∑ j, x j)^2 - 25 * energy R (line A x) := by
  simp only [margin, eval_sub, eval_scale, eval_outer, evalLinear, Int.cast_one, one_mul,
    Nat.cast_ofNat, eval_pullback, sq, Nat.cast_mul]
theorem half_of_integer_margins {K : Type*} [Fintype K] [Nonempty K] {n : ℕ}
    (R : Fin n → Fin n → Prop) [DecidableRel R] (x : Fin n → ℝ) (hs : (∑ j, x j) = 1)
    (A : K → Quadratic n) (D b : K → ℕ) (hD : ∀ k, 0 < D k) (hb : ∀ k, 0 < b k)
    (hcol : ∀ k j, 2 * (∑ i, A k i j) = (D k : ℤ))
    (hrow : ∀ k i, 0 ≤ line (A k) x i ∧ line (A k) x i ≤ (D k : ℝ) * x i)
    (hcert : 0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x) :
    ∃ s : Fin n → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1/2 ∧
      25 * energy R s ≤ 1 := by
  apply half_of_mixture R x hs A (fun k => (D k : ℤ)) (fun k => (b k : ℝ) * (D k : ℝ)^2)
  · intro k
    exact_mod_cast hD k
  · intro k
    exact mul_pos (Nat.cast_pos.mpr (hb k)) (sq_pos_of_pos (Nat.cast_pos.mpr (hD k)))
  · exact hcol
  · simpa only [Int.cast_natCast] using hrow
  · convert hcert using 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [eval_margin, Int.cast_natCast]
    have hd : (D k : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hD k))
    field_simp [hd]
end W22Vega13.AffineEnergy

namespace W22Vega13.AffineCoeffBound
open scoped BigOperators
open QuadraticCertificate AffineEnergy
abbrev Cap (q : Quadratic 13) (b : ℤ) := ∀ i j, |q i j| ≤ b
def linNorm (l : Linear 13) : ℤ := ∑ i, |l i|
def matNorm (A : Quadratic 13) : ℤ := ∑ i, linNorm (A i)
theorem norm_nonneg (l : Linear 13) : 0 ≤ linNorm l :=
  Finset.sum_nonneg fun i _ => abs_nonneg (l i)
theorem entry_le (l : Linear 13) (i : Fin 13) : |l i| ≤ linNorm l :=
  Finset.single_le_sum (fun k _ => abs_nonneg (l k)) (Finset.mem_univ i)
theorem cap_outer (l m : Linear 13) : Cap (outer l m) (linNorm l * linNorm m) := by
  intro i j
  rw [outer, abs_mul]
  exact mul_le_mul (entry_le l i) (entry_le m j) (abs_nonneg _) (norm_nonneg l)
theorem cap_add {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (add q r) (a+b) := fun i j => (abs_add_le _ _).trans (add_le_add (hq i j) (hr i j))
theorem cap_sub {a b : ℤ} {q r : Quadratic 13} (hq : Cap q a) (hr : Cap r b) :
    Cap (sub q r) (a+b) := by
  intro i j
  change |q i j - r i j| ≤ a + b
  have h := abs_sub_le (q i j) 0 (r i j)
  simp only [sub_zero, zero_sub, abs_neg] at h
  exact h.trans (add_le_add (hq i j) (hr i j))
theorem cap_scale {b : ℤ} {q : Quadratic 13} (a : ℕ) (hq : Cap q b) :
    Cap (scale a q) ((a : ℤ)*b) := by
  intro i j
  unfold scale
  rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg a)]
  exact mul_le_mul_of_nonneg_left (hq i j) (Int.natCast_nonneg a)
theorem cap_sum {K : Type*} (s : Finset K) (f : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ k ∈ s, Cap (f k) (b k)) : Cap (sumMatrices s f) (∑ k ∈ s, b k) := by
  intro i j
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k hk => h k hk i j)
theorem cap_pull (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Quadratic 13) :
    Cap (pullback R A) ((matNorm A)^2) := by
  have he : (matNorm A)^2 = ∑ i, ∑ j, linNorm (A i) * linNorm (A j) := by
    simp only [matNorm, sq, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_comm
  rw [he]
  apply cap_sum
  intro i _
  apply cap_sum
  intro j _
  by_cases h : R i j
  · simp only [if_pos h]
    exact cap_outer _ _
  · simp only [if_neg h]
    intro _ _
    simpa only [abs_zero] using mul_nonneg (norm_nonneg (A i)) (norm_nonneg (A j))
def marginBound (D : ℕ) (A : Quadratic 13) : ℤ := ((D^2 : ℕ) : ℤ) + 25*(matNorm A)^2
theorem cap_margin (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Quadratic 13) :
    Cap (margin R D A) (marginBound D A) := by
  have ho : Cap (outer (fun _ => 1) (fun _ => 1)) 1 := by
    intro i j
    change |(1:ℤ)*1| ≤ 1
    decide
  simpa only [margin, marginBound, Nat.cast_ofNat, mul_one] using
    cap_sub (cap_scale (D^2) ho) (cap_scale 25 (cap_pull R A))
theorem cap_combination {K : Type*} (ts : List K) (a : K → ℕ) (q : K → Quadratic 13) (b : K → ℤ)
    (h : ∀ t ∈ ts, Cap (q t) (b t)) :
    Cap (combination (ts.map fun v => (a v,q v))) ((ts.map fun v => (a v : ℤ)*b v).sum) := by
  induction ts with
  | nil => intro i j; simp only [List.map_nil, List.sum_nil, combination, abs_zero, le_refl]
  | cons t ts ih =>
    simp only [List.map_cons, List.sum_cons, combination_cons]
    exact cap_add (cap_scale _ (h t List.mem_cons_self)) (ih fun u hu => h u (List.mem_cons_of_mem t hu))
def genBound {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (B : ℤ) : ℤ :=
  (pt.map (fun t => (t.1:ℤ)*(linNorm (forms t.2.1)*linNorm (forms t.2.2)))).sum +
  (st.map (fun t => (t.1:ℤ)*(linNorm t.2*linNorm t.2))).sum + (d:ℤ)*B
theorem cap_generators {m : ℕ} (forms : Fin m → Linear 13) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Quadratic 13) (B : ℤ) (hd : Cap density B) :
    Cap (generators forms pt st d density) (genBound forms pt st d B) := by
  apply cap_add _ (cap_scale d hd)
  apply cap_add
  · exact cap_combination pt Prod.fst (fun t => outer (forms t.2.1) (forms t.2.2))
      (fun t => linNorm (forms t.2.1) * linNorm (forms t.2.2)) (fun _ _ => cap_outer _ _)
  · exact cap_combination st Prod.fst (fun t => outer t.2 t.2)
      (fun t => linNorm t.2 * linNorm t.2) (fun _ _ => cap_outer _ _)
end W22Vega13.AffineCoeffBound

namespace W22Vega13.SidonPacking
open scoped BigOperators
abbrev Q := QuadraticCertificate.Quadratic 13
abbrev L := QuadraticCertificate.Linear 13
def mark : Fin 13 → ℕ := ![0, 7, 8, 17, 21, 36, 47, 63, 69, 81, 101, 104, 106]
theorem mark_le (i : Fin 13) : mark i ≤ 106 := by revert i; decide
def slot (i j : Fin 13) : Fin 213 :=
  ⟨mark i + mark j, by have hi := mark_le i; have hj := mark_le j; omega⟩
set_option maxRecDepth 100000 in
set_option maxHeartbeats 800000 in
theorem marks_sidon : ∀ i j a b : Fin 13,
    mark i + mark j = mark a + mark b → (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  decide +kernel
theorem slot_eq_iff (i j a b : Fin 13) :
    slot i j = slot a b ↔ (i = a ∧ j = b) ∨ (i = b ∧ j = a) := by
  constructor
  · intro h
    exact marks_sidon i j a b (congrArg Fin.val h)
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · apply Fin.ext
      exact Nat.add_comm _ _
def coefficients (q : Q) (k : Fin 213) : ℤ :=
  ∑ i, ∑ j, if k = slot i j then q i j else 0
def linearValue (base : ℤ) (l : L) : ℤ := ∑ i, l i * base ^ mark i
def matrixValue (base : ℤ) (q : Q) : ℤ := ∑ i, ∑ j, q i j * base ^ (mark i + mark j)
theorem pack_single (base : ℤ) {n : ℕ} (k : Fin n) (v : ℤ) :
    PackedRadix.pack base (fun i => if i = k then v else 0) = v * base ^ k.val := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ n ih =>
    refine Fin.cases ?_ (fun j => ?_) k
    · simp only [PackedRadix.pack, Fin.succ_ne_zero, ↓reduceIte,
        PackedRadix.pack_zero, mul_zero, add_zero, Fin.val_zero, pow_zero, mul_one]
    · have hz : (0 : Fin (n + 1)) ≠ j.succ := Ne.symm (Fin.succ_ne_zero j)
      simp only [PackedRadix.pack, if_neg hz, zero_add, Fin.succ_inj,
        ih, Fin.val_succ, pow_succ]
      ring
theorem pack_sum (base : ℤ) {n : ℕ} {α : Type*} (s : Finset α)
    (f : α → PackedRadix.Coeff n) :
    PackedRadix.pack base (fun i => ∑ a ∈ s, f a i) =
      ∑ a ∈ s, PackedRadix.pack base (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, PackedRadix.pack_zero]
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [PackedRadix.pack_add, ih]
theorem pack_coefficients (base : ℤ) (q : Q) :
    PackedRadix.pack base (coefficients q) = matrixValue base q := by
  unfold coefficients matrixValue
  rw [pack_sum]
  simp_rw [pack_sum, pack_single]
  rfl
theorem matrixValue_outer (base : ℤ) (l m : L) :
    matrixValue base (QuadraticCertificate.outer l m) = linearValue base l * linearValue base m := by
  unfold matrixValue linearValue QuadraticCertificate.outer
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [pow_add]
  ring
theorem pack_outer (base : ℤ) (l m : L) :
    PackedRadix.pack base (coefficients (QuadraticCertificate.outer l m)) =
      linearValue base l * linearValue base m := by
  rw [pack_coefficients, matrixValue_outer]
theorem coefficients_slot (q : Q) (i j : Fin 13) :
    coefficients q (slot i j) = if i = j then q i i else q i j + q j i := by
  by_cases hdiag : i = j
  · subst j
    have he (a b : Fin 13) :
        (if slot i i = slot a b then q a b else 0) =
          if a = i then (if b = i then q i i else 0) else 0 := by
      by_cases ha : a = i
      · subst a
        by_cases hb : b = i
        · subst b; simp [slot_eq_iff]
        · simp [slot_eq_iff, hb, Ne.symm hb]
      · by_cases hb : b = i
        · subst b; simp [slot_eq_iff, ha, Ne.symm ha]
        · simp [slot_eq_iff, ha, Ne.symm ha, hb, Ne.symm hb]
    unfold coefficients
    simp_rw [he]
    simp
  · have he (a b : Fin 13) :
        (if slot i j = slot a b then q a b else 0) =
          (if a = i then (if b = j then q i j else 0) else 0) +
          (if a = j then (if b = i then q j i else 0) else 0) := by
      by_cases hai : a = i <;> by_cases haj : a = j <;>
        by_cases hbi : b = i <;> by_cases hbj : b = j <;>
        simp_all [slot_eq_iff, eq_comm]
    unfold coefficients
    simp_rw [he, Finset.sum_add_distrib]
    simp [hdiag]
end W22Vega13.SidonPacking

namespace W22Vega13.AffinePackedValue
open scoped BigOperators
open QuadraticCertificate AffineEnergy SidonPacking
theorem mv_add (base : ℤ) (q r : Q) :
    matrixValue base (add q r) = matrixValue base q + matrixValue base r := by
  simp only [matrixValue, add, add_mul, Finset.sum_add_distrib]
theorem mv_sub (base : ℤ) (q r : Q) :
    matrixValue base (sub q r) = matrixValue base q - matrixValue base r := by
  simp only [matrixValue, sub, sub_mul, Finset.sum_sub_distrib]
theorem mv_scale (base : ℤ) (a : ℕ) (q : Q) :
    matrixValue base (scale a q) = (a : ℤ) * matrixValue base q := by
  simp only [matrixValue, scale, mul_assoc, Finset.mul_sum]
theorem mv_sum {K : Type*} (base : ℤ) (s : Finset K) (f : K → Q) :
    matrixValue base (sumMatrices s f) = ∑ k ∈ s, matrixValue base (f k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [matrixValue, sumMatrices, Finset.sum_empty, zero_mul, Finset.sum_const_zero]
  | @insert k s hk ih =>
    have he : sumMatrices (insert k s) f = add (f k) (sumMatrices s f) := by
      funext i j
      simp only [sumMatrices, add, Finset.sum_insert hk]
    rw [he, mv_add, ih, Finset.sum_insert hk]
def policyVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) : ℤ :=
  ∑ i, ∑ j, if R i j then linearValue base (A i) * linearValue base (A j) else 0
theorem mv_pull (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (A : Q) :
    matrixValue base (pullback R A) = policyVal base R A := by
  unfold pullback policyVal
  rw [mv_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mv_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : R i j
  · simp only [if_pos h, matrixValue_outer]
  · simp only [if_neg h, matrixValue, zero_mul, Finset.sum_const_zero]
def marginVal (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) : ℤ :=
  (D : ℤ)^2 * (linearValue base (fun _ => 1))^2 - 25 * policyVal base R A
theorem mv_margin (base : ℤ) (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (D : ℕ) (A : Q) :
    matrixValue base (margin R D A) = marginVal base R D A := by
  simp only [margin, marginVal, mv_sub, mv_scale, mv_pull, matrixValue_outer, sq,
    Nat.cast_mul, Nat.cast_ofNat]
theorem mv_combination (base : ℤ) (ts : List (ℕ × Q)) :
    matrixValue base (combination ts) = (ts.map (fun t => (t.1 : ℤ) * matrixValue base t.2)).sum := by
  induction ts with
  | nil => simp only [combination, matrixValue, List.map_nil, List.sum_nil, zero_mul, Finset.sum_const_zero]
  | cons t ts ih =>
    rw [combination_cons, mv_add, mv_scale, ih]
    simp only [List.map_cons, List.sum_cons]
def genVal {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (pt.map (fun t => (t.1 : ℤ) * (linearValue base (forms t.2.1) * linearValue base (forms t.2.2)))).sum +
  (st.map (fun t => (t.1 : ℤ) * (linearValue base t.2 * linearValue base t.2))).sum +
  (d : ℤ) * densityValue
theorem mv_generators {m : ℕ} (base : ℤ) (forms : Fin m → L) (pt : List (ProductTerm m))
    (st : List (SquareTerm 13)) (d : ℕ) (density : Q) :
    matrixValue base (generators forms pt st d density) =
      genVal base forms pt st d (matrixValue base density) := by
  simp only [generators, products, squares, genVal, mv_add, mv_scale, mv_combination,
    List.map_map, Function.comp_def, matrixValue_outer]
end W22Vega13.AffinePackedValue

namespace W22Vega13.PackedGuardMask
def mask (bits : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => 2 ^ bits + 2 ^ (bits + 1) * mask bits n
theorem guard_lt_base (bits : ℕ) : (2 : ℕ) ^ bits < 2 ^ (bits + 1) := by
  have h : 0 < (2 : ℕ) ^ bits := Nat.pow_pos (by decide)
  rw [pow_succ]
  omega
theorem mask_mod (bits n : ℕ) : mask bits (n + 1) % 2 ^ (bits + 1) = 2 ^ bits := by
  rw [mask, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (guard_lt_base bits)]
theorem mask_div (bits n : ℕ) : mask bits (n + 1) / 2 ^ (bits + 1) = mask bits n := by
  rw [mask, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),
    Nat.div_eq_of_lt (guard_lt_base bits), Nat.zero_add]
theorem mask_implies_guards (bits n value : ℕ)
    (hm : value &&& mask bits n = mask bits n) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ)
      n (value : ℤ) = true := by
  induction n generalizing value with
  | zero => rfl
  | succ n ih =>
    have head := congrArg (fun z : ℕ => z % 2 ^ (bits + 1)) hm
    change (value &&& mask bits (n + 1)) % 2 ^ (bits + 1) =
      mask bits (n + 1) % 2 ^ (bits + 1) at head
    rw [Nat.and_mod_two_pow, mask_mod] at head
    have hhead : 2 ^ bits ≤ value % 2 ^ (bits + 1) := by
      rw [← head]
      exact Nat.and_le_left
    have tail := congrArg (fun z : ℕ => z >>> (bits + 1)) hm
    change (value &&& mask bits (n + 1)) >>> (bits + 1) =
      mask bits (n + 1) >>> (bits + 1) at tail
    rw [Nat.shiftRight_and_distrib] at tail
    simp only [Nat.shiftRight_eq_div_pow, mask_div] at tail
    have ht := ih (value / 2 ^ (bits + 1)) tail
    rw [PackedRadix.checkGuards]
    apply Bool.and_eq_true_iff.mpr
    constructor
    · apply decide_eq_true
      exact_mod_cast hhead
    · simpa only [Int.natCast_ediv] using ht
def check (bits n : ℕ) (value : ℤ) : Bool :=
  decide (0 ≤ value) && decide (value.toNat &&& mask bits n = mask bits n)
theorem check_sound (bits n : ℕ) (value : ℤ) (hc : check bits n value = true) :
    PackedRadix.checkGuards ((2 : ℕ) ^ (bits + 1) : ℕ) ((2 : ℕ) ^ bits : ℕ) n value = true := by
  obtain ⟨hv', hm'⟩ := Bool.and_eq_true_iff.mp hc
  have hv : 0 ≤ value := of_decide_eq_true hv'
  have hm : value.toNat &&& mask bits n = mask bits n := of_decide_eq_true hm'
  have h := mask_implies_guards bits n value.toNat hm
  rwa [Int.toNat_of_nonneg hv] at h
end W22Vega13.PackedGuardMask

namespace W22Vega13.FastPacked
def guard (bits : ℕ) : ℤ := ((2 : ℕ) ^ bits : ℕ)
def base (bits : ℕ) : ℤ := ((2 : ℕ) ^ (bits + 1) : ℕ)
def check {n : ℕ} (bits : ℕ) (bound : ℤ) (lhs rhs : List (ℕ × PackedRadix.Entry n)) : Bool :=
  decide (0 ≤ bound ∧
    bound * ((PackedRadix.totalWeight lhs : ℤ) + (PackedRadix.totalWeight rhs : ℤ)) < guard bits) &&
    PackedGuardMask.check bits n (PackedRadix.pack (base bits) (fun _ : Fin n => guard bits) +
      PackedRadix.sumPacked (PackedRadix.entriesValue lhs) - PackedRadix.sumPacked (PackedRadix.entriesValue rhs))
theorem implies_digit_check {n : ℕ} (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedRadix.Entry n)) (hc : check bits bound lhs rhs = true) :
    PackedRadix.checkPacked (base bits) (guard bits) bound lhs rhs = true := by
  obtain ⟨hb', hm⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hb, hmass⟩ := of_decide_eq_true hb'
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply decide_eq_true
    refine ⟨hb, hmass, ?_⟩
    simp only [guard, base, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    omega
  · exact PackedGuardMask.check_sound bits n _ hm
def checkMatrix (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry)) : Bool :=
  check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs)
theorem checkMatrix_sound (bits : ℕ) (bound : ℤ)
    (lhs rhs : List (ℕ × PackedMatrix.MatrixEntry))
    (hl : ∀ t ∈ lhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (hr : ∀ t ∈ rhs, PackedRadix.Correct (base bits) bound (PackedMatrix.entry t.2))
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hc : checkMatrix bits bound lhs rhs = true) :
    QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices rhs)) x ≤
      QuadraticCertificate.eval (QuadraticCertificate.combination (PackedMatrix.asMatrices lhs)) x :=
  PackedMatrix.check_sound (base bits) (guard bits) bound lhs rhs hl hr x hx
    (implies_digit_check bits bound (PackedMatrix.asEntries lhs) (PackedMatrix.asEntries rhs) hc)
end W22Vega13.FastPacked

namespace W22Vega13.SidonResidual
open SidonPacking
theorem coefficient_bounds (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M) (k : Fin 213) :
    -(2*M) ≤ coefficients q k ∧ coefficients q k ≤ 2*M := by
  by_cases h : ∃ (i j : Fin 13), k = slot i j
  · obtain ⟨i, j, rfl⟩ := h
    rw [coefficients_slot]
    by_cases hdiag : i = j
    · subst j
      simp only [if_true]
      have hb := hEntries i i
      omega
    · simp only [if_neg hdiag]
      have hb := hEntries i j
      have hb' := hEntries j i
      omega
  · have empty (i j : Fin 13) : k ≠ slot i j := fun he => h ⟨i, j, he⟩
    simp only [coefficients, if_neg (empty _ _), Finset.sum_const_zero]
    omega
theorem pack_constant_guard (bits n : ℕ) :
    PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) =
      (PackedGuardMask.mask bits n : ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change FastPacked.guard bits + FastPacked.base bits *
      PackedRadix.pack (FastPacked.base bits) (fun _ : Fin n => FastPacked.guard bits) = _
    rw [ih, PackedGuardMask.mask]
    simp only [Nat.cast_add, Nat.cast_mul, FastPacked.guard, FastPacked.base]
def maskedValue (bits : ℕ) (q : Q) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) + matrixValue (FastPacked.base bits) q
theorem eval_nonneg_of_mask (bits : ℕ) (M : ℤ) (q : Q) (hM : 0 ≤ M)
    (hEntries : ∀ i j, -M ≤ q i j ∧ q i j ≤ M)
    (hGuard : 2*M < FastPacked.guard bits)
    (hMask : PackedGuardMask.check bits 213 (maskedValue bits q) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) : 0 ≤ QuadraticCertificate.eval q x := by
  have hb : FastPacked.base bits = 2 * FastPacked.guard bits := by
    simp only [FastPacked.base, FastPacked.guard, pow_succ, Nat.cast_mul, Nat.cast_ofNat]
    ring
  have hbase : 0 < FastPacked.base bits := by rw [hb]; omega
  have he : PackedRadix.pack (FastPacked.base bits)
      (fun k => FastPacked.guard bits + coefficients q k) = maskedValue bits q := by
    calc
      _ = PackedRadix.pack (FastPacked.base bits) (fun _ : Fin 213 => FastPacked.guard bits) +
          PackedRadix.pack (FastPacked.base bits) (coefficients q) :=
        PackedRadix.pack_add _ _ _
      _ = _ := by rw [pack_constant_guard, pack_coefficients]; rfl
  have hc := PackedGuardMask.check_sound bits 213 (maskedValue bits q) hMask
  have hn := PackedRadix.checkGuards_sound (FastPacked.base bits) (FastPacked.guard bits)
    (coefficients q) hbase (fun k => by
      have hu := coefficient_bounds M q hM hEntries k
      omega) (by rw [he]; exact hc)
  apply QuadraticCertificate.eval_nonneg_of_symmetric_coefficients q x hx
  intro i j _
  have hpos := hn (slot i j)
  rw [coefficients_slot] at hpos
  by_cases h : i = j
  · subst j
    simp only [if_true] at hpos
    omega
  · simpa only [if_neg h] using hpos
end W22Vega13.SidonResidual

namespace W22Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
def lhs {K : Type*} [Fintype K] (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) : Quadratic 13 :=
  sumMatrices Finset.univ fun k => scale (b k) (margin R (D k) (A k))
def bound {K : Type*} [Fintype K] {m : ℕ}
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityBound : ℤ) : ℤ :=
  (∑ k, (b k : ℤ) * marginBound (D k) (A k)) + genBound forms pt st d densityBound
def masked {K : Type*} [Fintype K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (densityValue : ℤ) : ℤ :=
  (PackedGuardMask.mask bits 213 : ℤ) +
    ((∑ k, (b k : ℤ) * marginVal (FastPacked.base bits) R (D k) (A k)) -
      genVal (FastPacked.base bits) forms pt st d densityValue)
theorem sound {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (lo hi : K → Fin 13 → Implication m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hb : ∀ k, 0 < b k) (hc : ∀ k, checkPolicy forms (D k) (A k) (lo k) (hi k) = true)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hS : (∑ j, x j) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  have capacity (k : K) := checkPolicy_sound forms (D k) (A k) (lo k) (hi k) x hx hf (hc k)
  apply half_of_integer_margins R x hS A D b (fun k => (capacity k).1) hb
    (fun k => (capacity k).2.1) (fun k => (capacity k).2.2)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W22Vega13.PackedAffineProgram

namespace W22Vega13.CompactAffineLeaf
open scoped BigOperators
open AffineCodec QuadraticCertificate
def mulProd {m : ℕ} (sc : ℕ) (ts : List (ProductTerm m)) : List (ProductTerm m) :=
  ts.map fun t => (sc * t.1, t.2)
def mulSq (sc : ℕ) (ts : List (SquareTerm 13)) : List (SquareTerm 13) :=
  ts.map fun t => (sc * t.1, t.2)
def mix {m : ℕ} (sc : ℕ) (p : Policy m) : ℕ :=
  p.weight * (sc / p.denominator ^ 2)
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m) :=
  decide (∀ i, checkDecoded f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).denominator) (fun i => mix sc (p i))
    (fun i => (p i).matrix) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).denominator) (fun i => mix sc (p i)) (fun i => (p i).matrix)
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → Policy m)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  apply PackedAffineProgram.sound bits R (fun i => (p i).denominator)
    (fun i => mix sc (p i)) (fun i => (p i).matrix) f
    (fun i => (p i).lower) (fun i => (p i).upper)
    (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact hp
  · intro i
    exact (Bool.and_eq_true_iff.mp (of_decide_eq_true hc i)).2
  · exact of_decide_eq_true hg
  · exact hm
  · exact hs
  · exact hx
  · exact hf
  · simp [eval]
end W22Vega13.CompactAffineLeaf

namespace W22Vega13.CachedRows
open scoped BigOperators
open QuadraticCertificate AffineCapacity AffineCodec
inductive Row where
  | diag (z : ℕ)
  | raw (bits value len cert : ℕ)
structure Data where
  D : ℕ
  a : ℕ
  tags : ℕ
  extras : List Row
def atRow (p : Data) (i : Fin 13) : Row :=
  let tag := (p.tags >>> (4*i.val)) % 16
  if tag = 0 then .diag 0 else if tag = 1 then .diag p.D
  else p.extras.getD (tag-2) (.diag 0)
def digit (bits value : ℕ) (j : Fin 13) : ℤ :=
  (((value >>> (bits*j.val)) % (2^bits) : ℕ) : ℤ) - ((2^(bits-1):ℕ):ℤ)
def row (i : Fin 13) : Row → Linear 13
  | .diag z => basis z i
  | .raw bits value _ _ => digit bits value
def matrix (p : Data) : Quadratic 13 := fun i => row i (atRow p i)
def pairReader (m : ℕ) : Reader (Implication m × Implication m) := do
  let l ← readImplication m
  let u ← readImplication m
  return (l,u)
def bounds (m len v : ℕ) : Option (Implication m × Implication m) :=
  match pairReader m (PolicyRadix.bytes len v) with
  | some (p,[]) => some p
  | _ => none
def checkOne {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) : Row → Bool
  | .diag z => decide (z ≤ D)
  | .raw bits value len cert =>
    match bounds m len cert with
    | none => false
    | some (lo,hi) => checkRow f (digit bits value) lo &&
      checkRow f (fun j => basis D i j - digit bits value j) hi
theorem checkOne_sound {m : ℕ} (f : Fin m → Linear 13) (D : ℕ) (i : Fin 13) (r : Row)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x)
    (hc : checkOne f D i r = true) :
    0 ≤ evalLinear (row i r) x ∧ evalLinear (row i r) x ≤ (D : ℝ)*x i := by
  cases r with
  | diag z =>
    simp only [row, eval_basis]
    have hz : z ≤ D := of_decide_eq_true hc
    exact ⟨mul_nonneg (Nat.cast_nonneg _) (hx _),
      mul_le_mul_of_nonneg_right (by exact_mod_cast hz) (hx _)⟩
  | raw bits v len cert =>
    cases hb : bounds m len cert with
    | none => simp [checkOne,hb] at hc
    | some p =>
      rcases p with ⟨lo,hi⟩
      simp only [checkOne,hb,Bool.and_eq_true] at hc
      have hl := checkRow_sound f (digit bits v) lo x hx hf hc.1
      have hu := checkRow_sound f (upperRow (fun _ => digit bits v) D i) hi x hx hf hc.2
      rw [eval_upperRow] at hu
      exact ⟨hl, sub_nonneg.mp hu⟩
def check {m : ℕ} (f : Fin m → Linear 13) (p : Data) : Bool :=
  decide (0 < p.D) && (decide (∀ i, checkOne f p.D i (atRow p i) = true) &&
    decide (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)))
theorem sound {m : ℕ} (f : Fin m → Linear 13) (p : Data) (x : Fin 13 → ℝ)
    (hx : ∀ i, 0 ≤ x i) (hf : ∀ j, 0 ≤ evalLinear (f j) x) (hc : check f p = true) :
    0 < p.D ∧ (∀ j, 2 * (∑ i, matrix p i j) = (p.D : ℤ)) ∧
    ∀ i, 0 ≤ AffineSelectors.line (matrix p) x i ∧
      AffineSelectors.line (matrix p) x i ≤ (p.D : ℝ) * x i := by
  obtain ⟨hd,h⟩ := Bool.and_eq_true_iff.mp hc
  obtain ⟨hr,hm⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨of_decide_eq_true hd, of_decide_eq_true hm,
    fun i => checkOne_sound f p.D i (atRow p i) x hx hf (of_decide_eq_true hr i)⟩
end W22Vega13.CachedRows

namespace W22Vega13.PackedAffineProgram
open scoped BigOperators
open QuadraticCertificate AffineEnergy AffinePackedValue AffineCoeffBound AffineCapacity
theorem energy_only {K : Type*} [Fintype K] [Nonempty K] {m : ℕ} (bits : ℕ)
    (R : Fin 13 → Fin 13 → Prop) [DecidableRel R]
    (D b : K → ℕ) (A : K → Quadratic 13) (forms : Fin m → Linear 13)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) (d : ℕ) (den : Quadratic 13)
    (Mden Vden : ℤ) (hdB : Cap den Mden)
    (hdV : SidonPacking.matrixValue (FastPacked.base bits) den = Vden)
    (hguard : 2 * bound D b A forms pt st d Mden < FastPacked.guard bits)
    (hpacked : PackedGuardMask.check bits 213 (masked bits R D b A forms pt st d Vden) = true)
    (x : Fin 13 → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ j, 0 ≤ evalLinear (forms j) x) (hd : 0 ≤ eval den x) :
    0 ≤ ∑ k, (b k : ℝ) * eval (margin R (D k) (A k)) x := by
  let q := sub (lhs R D b A) (generators forms pt st d den)
  let M := bound D b A forms pt st d Mden
  have hcap : Cap q M := by
    apply cap_sub _ (cap_generators forms pt st d den Mden hdB)
    exact cap_sum Finset.univ _ _ (fun k _ => cap_scale (b k) (cap_margin R (D k) (A k)))
  have hcMask : PackedGuardMask.check bits 213 (SidonResidual.maskedValue bits q) = true := by
    simpa only [q, lhs, SidonResidual.maskedValue, mv_sub, mv_sum, mv_scale, mv_margin,
      mv_generators, hdV, masked] using hpacked
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hcap 0 0)
  have hpos := SidonResidual.eval_nonneg_of_mask bits M q hM0
    (fun i j => abs_le.mp (hcap i j)) hguard hcMask x hx
  change 0 ≤ eval (sub (lhs R D b A) (generators forms pt st d den)) x at hpos
  rw [eval_sub] at hpos
  have hTot := (eval_generators_nonneg forms pt st d den x hf hd).trans (sub_nonneg.mp hpos)
  simpa only [lhs, eval_sumMatrices, eval_scale] using hTot
end W22Vega13.PackedAffineProgram

namespace W22Vega13.CachedLeaf
open scoped BigOperators
open QuadraticCertificate CachedRows
open CompactAffineLeaf (mulProd mulSq)
def mix (sc : ℕ) (p : CachedRows.Data) : ℕ :=
  (p.a * sc) / p.D ^ 2
def capOK {m k : ℕ} (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data) :=
  decide (∀ i, CachedRows.check f (p i) = true)
def boundOK {m k : ℕ} (bits sc : ℕ) (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  decide (2 * PackedAffineProgram.bound (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 0 < FastPacked.guard bits)
def maskOK {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13)) :=
  PackedGuardMask.check bits 213 (PackedAffineProgram.masked bits R
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => matrix (p i))
    f (mulProd sc pt) (mulSq sc st) 0 0)
theorem sound {m k : ℕ} (R : Fin 13 → Fin 13 → Prop) [DecidableRel R] (bits sc : ℕ)
    (f : Fin m → Linear 13) (p : Fin (k+1) → CachedRows.Data)
    (pt : List (ProductTerm m)) (st : List (SquareTerm 13))
    (hp : ∀ i, 0 < mix sc (p i)) (hc : capOK f p = true)
    (hg : boundOK bits sc f p pt st = true) (hm : maskOK R bits sc f p pt st = true)
    (x : Fin 13 → ℝ) (hs : (∑ i, x i) = 1) (hx : ∀ i, 0 ≤ x i)
    (hf : ∀ i, 0 ≤ evalLinear (f i) x) :
    ∃ s : Fin 13 → ℝ, (∀ i, 0 ≤ s i ∧ s i ≤ x i) ∧ (∑ i, s i) = 1 / 2 ∧
      25 * AffineSelectors.energy R s ≤ 1 := by
  have hr (i) := CachedRows.sound f (p i) x hx hf (of_decide_eq_true hc i)
  apply AffineEnergy.half_of_integer_margins R x hs (fun i => matrix (p i))
    (fun i => (p i).D) (fun i => mix sc (p i)) (fun i => (hr i).1) hp
    (fun i => (hr i).2.1) (fun i => (hr i).2.2)
  apply PackedAffineProgram.energy_only bits R (fun i => (p i).D) (fun i => mix sc (p i))
    (fun i => matrix (p i)) f (mulProd sc pt) (mulSq sc st) 0 (fun _ _ => 0) 0 0
  · intro i j; simp
  · simp [SidonPacking.matrixValue]
  · exact of_decide_eq_true hg
  · exact hm
  · exact hx
  · exact hf
  · simp [eval]
end W22Vega13.CachedLeaf

namespace W22Vega13.C20.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 1 → CachedRows.Data := ![⟨2,2048,0x100121100,[.raw 2 0x3fdf75f 25 0x12602642d022a01290182210a2001821a0a1803b40d08a911]⟩]
def pts : List (ProductTerm t1.length) := [(21756,2,3),(4774,3,26),(4774,3,33),(435,3,41),(92,13,45),(126,19,45),(46,23,45),(641,26,45),(430,27,45),(46,30,45),(29,33,43),(641,33,45),(51200,2,38),(963,2,43),(512,4,43),(3214,4,45),(476,15,45),(350,17,45),(46,20,45),(430,21,45),(29,26,43),(46,28,45),(9,41,43)]
def sqs : List (SquareTerm 13) := [(25600,![0,0,1,0,-1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 34
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N1

namespace W22Vega13.C20.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨4094,0xe7960f9f4,0x4000130121100,[.raw 12 0x384fffffffff001384fff001fff001001ffffff 43 0xfff2e6ff918069ee00c069ee00720097d2e05d52d57271ca9230baa1d06e61c05d50e1aa90d2297090513,.diag 3195,.diag 3195]⟩,⟨2,0xa30c2c3a6c,0x1111011000211,[.raw 2 0x1575ff5 30 0x22a022719210a1c051b191a0a17051505110f0f760e140d02c019012602]⟩,⟨122,0x3d9857df38,0x4003100111200,[.raw 7 0x3dfbf5003fbf418307f7efd 32 0x3d2e03ab1810800c17a0092009052e0191240191231d1f7a0e1d0d01af07050f,.diag 93,.diag 64]⟩,⟨4094,0xeb7b162ed8,0x3000100111200,[.raw 12 0x384fffffffff001ffffff001001001fffffffff 42 0xfff2e6ff918069ee00c20077d2e05d52d57271ca92306e61c0baa1b1aa90e05d50d2297094495070515,.diag 3195]⟩,⟨4094,0x9220710914,0x1111031020011,[.raw 12 0x1001001001fffc7c001ffffffffffff001001 45 0x7d2e05d52d57271ca9230baa1d06e61205d50e1aa90d5ae90c21fe0a22970905170fff2e6ff918069ee0072007,.diag 899]⟩,⟨7548,0x272bd6ac90,0x8171061540321,[.raw 14 0x20006de20008002000800200080020008002000f5f2000 62 0x9880b020186d5c02e24e9b0c02d4e8de02b04cf92aa2905fbc2aa270bbed68c2109ae86e41a0290cfa81907aed6c01709bfa5e8140dbbe0800d059ec117,.raw 12 0xc14c14c141e2c14c141e2c14c14c14c141e21e2 60 0xcafbd2e0198f7802d02dae02703bfc0200be6801c019cb6c01b56ccab180fa5c01703bfc0160198f78015019cb6c01101add2800e29a019048a0f02,.raw 13 0x89f17a8bd513fbe9d46a27f7d3be9df4efa45ea2f5 52 0x1c82e0baa2d1d2738d22316d41d02a21224a80d01a7fc0c38d20b43fc0a36d809051713a52e01cfc31808fbc00702eac0062009,.raw 12 0x6c16c16c16c16c16c16c16c16c16c16c1c6bc6b 55 0x17a1c52e1b92982a05a290291b92982707cbaba02301f58ba01c0181e8f01a01dae0d0192181f3181aaad01701f58ba00f3ec0171d2b02,.diag 348,.diag 6388,.diag 4938]⟩,⟨1057450,0x10459f198e4,0x8710610543120,[.raw 22 0x1f23c47c8f11f23c4852969f23c47c8f1214a5a7c8f12065a47c8f11f23c4c0ac9214a5a 50 0x180e0105bbe0f0464d12b03addb290684cd2701dbba852523a4aa1e12f6ca1d12f6ca1923a4aa1423a4aa1323a4aa0d0b15,.diag 0x283c0,.raw 18 0x2ab31aacc4e2bfaacc6ab3138afeab31aacc6ab31aacc4e2bf45a06def3 56 0x88c2c17aef82601fe8d2502e2a02165d21e65d21b03c7f21965d21814da1103c7f20f0a92820d07f8b40a0deba0091a02892b01b6ca1204,.raw 20 0x3f808174481744851080fce803f808da7eafce80e8ca0d4ac03f80805bd0af068 60 0x2bc9b2e01b3c02c05afa02750bc802302e3b2d0220199bd180781c00f2dd2c00e2dd2c00d081355f82e0cf02a0cf02970981c07cba0170aef82060c,.raw 21 0xdf020839f041cf8321695073e06f81041cf820e7c1073e0839f037c0820e7c12f7a0 32 0x19e02736bdea240281c01d048380180281c00e0a19e02b0281c01c22aeea0906,.diag 0xe5a38,.diag 0xe5a38]⟩]
def pts : List (ProductTerm t3.length) := [(0x8b143e3ca9,3,7),(0x15f64179296,3,11),(0x43bf5d7e64,3,15),(0x1fd3f90bfe1d,7,10),(0x2497618a8596,7,12),(0x33883936c0,9,14),(0x2526c664561,9,35),(0x99680cb9b05,10,11),(0x5f6b43b8e18,10,13),(0x928a1707fe,10,14),(0xba3940312e,10,31),(0x103f97045e2,10,35),(0x5e581c6923,10,39),(0x1b24f52140,10,45),(0x98e5f76e43,10,46),(0x14fb015be5d,11,14),(0xf824abbfbd,11,46),(0x18e49e5977a,12,24),(0x14aa1306be14,12,35),(0x46904a9b9a3,12,45),(0x5cc68d9123,13,14),(0x1174c4b7f1,13,22),(0x1d8745e089,13,28),(0x26f6441672,13,39),(0x264da7abef,13,43),(0x9ea6d06ffa,14,14),(0x10e44f6af2,14,22),(0xd6c3dbee4f,14,28),(0x34903234c2,14,39),(0x2f64436197,14,43),(0x14ca694bac,15,37),(0x80071cee9,15,39),(0x9d2850ea2,15,43),(0x28efdc540d,18,35),(0xb06f249e5,22,43),(0x33fe54f415,23,24),(0x342bb35858,24,34),(0x391415cd3,24,41),(0xee5c4d371,27,39),(0x7119d1068,32,43),(0x277d6552ef,34,39),(0x12e8a40e7,39,39),(0x5702b9190,39,45),(0x2f43471f4,39,46),(0x300e2777d93,9,12),(0x30636169c27,11,12),(0x3b9ec98e96,6,28),(0x151def28b,7,15),(0x1a1e1ca29,7,20),(0x33853fac,12,14),(0x108d2437d,12,25),(0x8b95d8d4,12,46),(0x586461ae,13,15),(0x36e12814,13,20),(0x1c852e1f2f,13,34),(0x1f5778a02a,14,34),(0x14580a427,18,43),(0x28611bda,18,46),(0x75b53e6e,19,43),(0x5812814e89,20,35),(0x1bdc01743,20,43),(0x89492f8cd,22,39),(0x1afe88fd,23,23),(0x48528cb40,28,43),(0x384659867,29,39),(0x16259f7ed,31,39),(0x968263d84,33,43),(0x19a3d239,39,43),(0x284793ea,43,43),(0x1da395f8,43,44),(0x7d073fad,0,43),(0x51e00490,1,43),(0x16b19dc0c,2,43),(0x2d24a80fb,3,14),(0x38867a752b,3,16),(0xa7419ce9e,3,28),(0x6d5598c7,3,43),(0x26bf69fc9,4,43),(0x142aa795d,5,43),(0xd4b04116,6,10),(0x276c7ce0,7,16),(0xeac074d,7,23),(0xb454dfda,7,31),(0xab1a7610e,7,36),(0x7334005e,7,39),(0x4a15b938,9,42),(0xb9d80095,9,43),(0x3d23fbb7,10,25),(0xc1a1ef6a3,10,27),(0x116c9edc,10,28),(0x221ecdc,10,29),(0x294d18f35,10,37),(0x52c4b051,10,40),(0x12a3e10e2b,10,43),(0x69c06be7,11,35),(0x68eca5683,11,39),(0x503b50b65,11,43),(0x15d9df66,12,13),(0x28fd0fc5b9,12,27),(0x7751f9c4,12,29),(0x28efa507e,12,34),(0x5dc7f7310,12,38),(0x4c1f37f47,12,43),(0x2f536d933,12,44),(0x2704cf9e5,13,16),(0x1d7fa80,13,18),(0x39495e2f,14,16),(0x2f704e70,14,18),(0x108b1d18,15,31),(0x14354cc1,15,35),(0x49aca364e,15,45),(0x7216860,15,46),(0xc51ceee57,16,37),(0xa7f0872a5,16,39),(0xff29a907f,16,43),(0xf642ccecf,16,45),(0x760c9ec,16,46),(0x287e7bb5b,17,43),(0x841e237d,20,39),(0xca35e67c,21,43),(0x1b9d1382a,24,35),(0x8c623d85,24,42),(0x1bc62055,24,43),(0x6acbad98,26,43),(0x5a3c880,27,43),(0x792179242,28,31),(0x23e3e1750a,28,35),(0x79d76ef,28,39),(0xdfc48097,28,46),(0x5348a052b,29,43),(0x85253755,30,39),(0x17941c7c,30,43),(0x26429be68,34,43),(0x548c2a33f,35,39),(0x12820166f,35,43),(0x67177abe,37,39),(0x7d903e55,37,43),(0x2b9039b1,39,44),(0x7a4f2176,41,43),(0x7b2290ed,42,43),(0x23a2da5e,43,45),(0x254443e1,43,46)]
def sqs : List (SquareTerm 13) := [(0x40926a7214,![2,0,-2,-1,1,-1,2,-3,-1,2,4,4,-2]),(0x3cfd47726c4,![1,0,0,0,-1,0,1,0,0,0,1,1,-2]),(0x93a5e62d3,![4,-4,-10,4,-3,4,14,-8,4,16,-9,-6,1]),(0x460b14b3a,![12,-8,10,3,-8,3,2,16,3,-4,8,-15,-15]),(0x1cddc7f6a1,![1,-2,1,1,-1,1,1,2,1,3,-8,-5,5]),(0x6e62ddd17,![2,-2,1,2,-3,2,2,4,2,6,-16,-9,9]),(0x54da35b18,![1,-1,10,-1,0,-1,-9,12,-1,-4,-3,-16,6]),(0x11316d8796,![4,-3,0,2,-3,2,4,1,2,4,-3,-3,-2])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N3

namespace W22Vega13.C20.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x3ee642,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022719210a1c051b191a0a17051505110f0f018a0d02c019012602]⟩,⟨2,0xc9288b,0x1111011000211,[.raw 2 0x1575ff5 29 0xa2e6321231e231c1d1b401a401523131d11400f03d20e0a9e17012602]⟩,⟨68,0x64d732,0x4300100121100,[.raw 7 0x3aa78b11ec588f623c7b162 35 0x2226280c0f0b06322d1928012701fa23641d01ac0d02ac0a01fa0906a00701fa061415,.diag 15,.diag 40]⟩,⟨3063900,0x2a0879,0x1610510403120,[.raw 23 0x55556bb09b26f8896eaaab5b682f3aaaad761364db4179b6b01138af767d3f8f6715bd58289 65 0x1d0fb273dd2bc262eb3882502b088145ce6900a0bf0a8030c0193fc2e05d82c01cd8a2b01e9d72734ab9c240abbec1d14f7d81901f7980e07f7800d68d6b80b14,.diag 0x261efc,.raw 22 0x18f92334c9f58f923924aae4ece763e48ed8e47c219be4bfc9924aae492ab63e48e4bfc9 50 0x76e4290db32704c3d82434ab9c2328baf42208aff0102f8da60b0e01e72917c6d32817c6d3265a9e2409b5ee15239cfe060c,.raw 23 0x1a51446308a8c61151ebc0c5bf05434a288c6115282b665bf054a0ad9912f5118c22a3d1ddc 37 0x2d3b02e76e427018ccdd42409a3e80e0876e42b54ec802609a3e81d09a3e81c2fe7c4090a,.diag 0x205bca]⟩,⟨1360,0x6143d8,0x5400100111320,[.raw 7 0x4b972e5cb972e599972e599 25 0x188297d272ac02506b01e06b01406b01306b00d0b0f012702,.raw 11 0x4778efa774e94dd3ba74a697f29ba774eecf 36 0x12705a82604a60c04a60b08322d1928321b321501ac0e02ac0a01fa0902ac0701fa0612,.diag 550,.diag 550]⟩,⟨9030,0x7cdb1,0x1870610543120,[.raw 15 0x3fa47fd4ffaa2023bc47f48ffaa012402440bd00931983fea 38 0x22e08e0243fc603064b2e3fc62c07802b36e62907802703b5c02357c01d4df71846800d3213,.diag 8134,.raw 12 0xd40020020d40d40d40d40d40d40d40020020d40 32 0x14972c0399ab2602a62166861c02a61902a61866860f0289e40d131105a01702,.raw 13 0xa5e52f297b2454c252f74f29854c2a6129794bd922 39 0x1bd2c4d2a01bd2901852733fa24019bee235cfc2204b0100ee20f05130ee22801e00e089a0606,.raw 14 0xf1b7cf5f3d7cf6bdd3c6df3d9df677d9df5bbb6fd6357 40 0x3f92e01a82b02fa2703d6a8241dc41d42b9182f840e0a0f01d92b70273f902608e01d17c21c050b,.diag 8190,.diag 8190]⟩]
def pts : List (ProductTerm t4.length) := [(0x2f1ab56,3,10),(13013,3,16),(0x2c24d9a,3,34),(0x77019f,3,35),(0x7f39057,3,38),(0x657ab,3,44),(0x4868246,6,28),(0x1ece2b,6,46),(0x2939742d,7,10),(0x97a7bbb,7,12),(0x25afc73,9,23),(0x528059a,9,36),(0x4ffccc8,10,11),(0x1763748,10,31),(0x6fe05a7,10,35),(0x455b48b,12,35),(0x30de71,12,45),(0x222dea,13,28),(0x100a76,13,29),(0x1ba610,13,43),(0x284092,14,18),(0x15b95b,14,23),(0x123f78,14,39),(0x5f4a3,15,43),(0x541238,18,45),(0xf8018,21,43),(0xad6bc,22,23),(0x61524b,23,34),(0x53069,23,39),(0x630b3,23,43),(0x1cba14,23,46),(0x3f9d1,25,39),(0x3597f,26,43),(0xcda1a,27,39),(0x1e521d,28,31),(0xbffe6,28,43),(0x76d7fb,29,35),(0x106220,31,43),(0x2b5f301,34,36),(0x1e9d6f6,35,38),(0x463a6ce,36,38),(0x84c1c2,36,45),(0x9bef8,39,45),(0x296d4,43,46),(0x6c4ab,45,46),(0xaa1625,6,10),(0x733490,11,12),(0x5a735e,2,43),(0x1c1dd6,3,39),(0x2aea52,3,45),(4480,6,39),(0x159947,6,43),(0x512cd,10,13),(0x7d0a09,10,23),(0x6a322c,11,36),(0x12c6bc,11,43),(0x114caf,12,25),(0x2037ddb,12,38),(0x1faef,13,39),(0x4ddf0,13,46),(0xd5efa,14,28),(0x2f9709,15,38),(0x509fa,17,39),(63564,18,43),(20324,19,43),(0x975ba,21,39),(0x1abf40,28,35),(39295,28,39),(34782,29,31),(0x8afd09,38,38),(80865,39,46)]
def sqs : List (SquareTerm 13) := [(21766,![-38,-38,-8,51,47,46,-44,-14,41,-19,-44,-44,-14]),(6092,![18,-13,-27,-19,-13,24,64,-62,17,41,27,4,-38]),(0x15c3e0,![1,-2,2,0,1,2,-2,0,-1,0,-2,-4,2]),(7294,![21,-20,47,-15,-20,-13,-43,64,32,-19,-35,-29,33]),(424,![146,-98,86,68,-98,0,224,-256,-109,60,83,173,-64]),(0x35792,![3,-5,14,-3,-5,-1,0,0,-5,10,-16,-9,8]),(0x294de8,![2,-1,-1,-1,-1,0,2,-1,1,0,4,4,-3]),(3785,![37,-23,-10,-17,-23,-6,39,-21,18,-4,64,58,-50]),(0x343c6,![7,-3,3,-5,-3,-7,0,16,-6,10,6,-5,2]),(0x25044,![0,2,-16,-3,2,-2,8,-3,14,1,9,13,-16]),(679,![17,0,-38,-29,0,-108,256,-168,18,86,-13,137,-79]),(17820,![23,-3,-3,-33,-3,-40,22,64,-51,58,27,-9,39]),(866,![90,-29,51,148,-29,-138,133,-107,43,-117,203,256,-225]),(63,![8,-34,183,225,-34,-9,-234,169,95,-256,-88,-96,-49])]
def scale : ℕ := 0x8b3afd7c843ddd20
def width : ℕ := 112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t4 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C20.N4

namespace W22Vega13.C20
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve4
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C20

namespace W22Vega13.C21
open QuadraticCertificate FlatCases
def t0 := roots 21 true
end W22Vega13.C21

namespace W22Vega13.C21.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0x25154d3e82350,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨330,0xe363b43c04b4,0x1111011004321,[.raw 10 0x21685a1685a1685a16859b26ca16d8216 20 0x22d02022c022b0321171e031a17141713170d10,.raw 9 0x5b2d96cb7a52d96f4ba5d2e94b65b 32 0x212702ca2102ca1b02ca1a02ca1502ca1202ca0f0db40e02ca0d1f1301a52602,.raw 8 0x6a6a6a6a6a6a6a6acece6a6a6a 35 0x2ad2d02a92701842116961f421c01841a4217169616169612420f420d018217022d02]⟩,⟨2,0xcb2d7cbb8064,0x1111001020011,[.raw 2 0x157dff5 21 0x12d2823101d02130a0e500c0a0a2d0f0126020704]⟩,⟨11475000,0x77c21eda8c40,0x7101601543021,[.raw 24 0x955181955181955181955181955181955181955181955181346aab955181955181955181346aab 49 0x33ee8a2d33ee8a2c33ee8a2b55a3812903a2f1932154dfed1e03a2f1931a54dfed1454dfed1354dfed0d0b1507e0a32702,.raw 24 0x6b359464bbc49b842e6b35945dbacc8d823e64bbc472368c7f85c6ca98ea8d823e9b842e9b842e 54 0x4d1d62d0585bc2716feb61f0b9ab01806ccf61632b6d81205cd980e0e04f1c62d018fb82b1c81f8231bb8a21f20cfb2163883f00a0c,.raw 25 0xd917106c8b884e975a1b22e20d917109d2eb43645c41b22e21882f486c8b884e975a274bad0d91710 30 0x4de8f8120207e48c2c02de989c26018c89d80d03858cd80a03858cd8070a,.raw 24 0x3700ed82363f9288913700edcdf2b93700ed82363febb353c853139350f53700ed611f59ac54ab 73 0x296d22b068291272cb39a2601eac3c42317c1e22211e1a41937bbb01849ece80e41a4d20b1201af932d03afa62b049ee7296a828f2602acead22401d1f5f6233c95aa1c41a4d20a10,.raw 24 0xbca2e453195059d07497d4d2bd7606c35a085319508b39ac5319508b39acc35a088b39ac531950 48 0x292f782242cf3ac1d27c3d81c05afd4120803f9fc2b03f9fc2701ae8ab62405afd41b54b7841805afd41427c3d80e0e,.diag 0x8a4a26]⟩]
def pts : List (ProductTerm t0.length) := [(0x12cd87c93bfa2,6,28),(0x6101af163a5f2,6,34),(0x15ca8013877706,10,35),(0xa05abd9bb7e8,10,41),(0x242643fd31f2,10,43),(0x571b7d60dbba,11,29),(0x153bed094e30da,11,36),(0x24d1cc78bdf8e,12,24),(0x2710529625d062,12,35),(0x24da32cdab65,13,43),(0x17993b14364,14,23),(0xe66c5df4dc7a,14,27),(0x15a335b57ef9b,14,28),(0xe1b183e1da0,14,31),(0x9e12771db41,15,45),(0x11fc60444867a,18,25),(0x52c53f53031a,18,27),(0x10a8281a33bde,18,29),(0x22b844c779ec3,18,38),(0x31d1d7bd5b007,18,42),(0x165696e991a2,18,45),(0x1c26253d2891,20,43),(0x193a1765adc4,21,43),(0xe84a5f45e406,23,24),(0x15d8f12dbbec,24,41),(0x402d09d220662,27,36),(0x994755762d2d,28,29),(0x7847c11b31a,28,31),(0x4ded9882dc108,29,35),(0x6acdf07d3b7e2,29,36),(0x71dff1690a8,29,41),(0x85ca624cbbd,29,43),(0xbedcaf5e68b,29,45),(0x3745cd68ee7,32,39),(0x897391fa58,32,45),(0x14b6edd2236a73,34,38),(0x835bf44f9ee5,34,45),(0x37806fa533159,36,38),(0x121270fbafd3,38,41),(0x39ccb824535b,39,40),(0x769e1688bfcb,39,42),(0x1f1df102bb4,45,45),(0x410002be26b2,10,10),(0x369eb189d3a33,12,12),(0x29afece0cb42,10,13),(0x1d2e577466451,10,36),(0x2deec422e1624,11,27),(0x3473455405c8,11,38),(0x14f313f0dc814,11,45),(0x35588a0260a8,12,20),(0x44cd16fb6ae18,12,21),(0x58cd6aec5488,12,25),(0x57d7d292d455,12,38),(0x2733cda616ef,12,43),(0x15e64b298fdd0,12,45),(0x483ca99fa969,13,28),(0x3d238880170,14,22),(0x712ae0d45bc4,14,24),(0x2d3d9a68f6cf,14,43),(0x7efd7fc01c2,18,24),(0x7bd162d50f8,18,39),(0xcf8f4d3f6ae,18,43),(0x6547e5e7308,20,41),(0x102c5a3b3ac3,21,39),(0x1011ff13f972,23,23),(0x2421123bad3d0,23,34),(0x5b81405907ca,27,31),(0xbc79ee12e6d1,28,36),(0xf4866a8e27d,28,39),(0x183ac4eeedd1,28,45),(0x52a251f1fd6,29,34),(0xe13b8c9bb12,29,39),(0x3055459c31dd4,32,36),(0xc713d8f254,32,43),(0x681a8787c6,33,39),(0x373370e0657,33,43),(0x1f1e26fb2ac759,34,36),(0xcb6c3e33ce84,36,45),(0xc73b51cec25,38,39),(0x3fef9e60efa4,38,45),(0x111adca1c67,39,39),(0x1064c11f7ab,39,43),(0x74d40ea819,39,45),(0x1b08fa1e1c,43,43),(0x925e098fe6,43,45),(0x35805a7c8e3,0,43),(0x1878a053e40,1,43),(0x414180b100a,3,43),(0x1f072184140,6,39),(0x26b919d662f,6,43),(0x119248ef13ed,7,28),(0x477272a241e,8,43),(0x47ed36a9acde,9,23),(0x1f7a9b55fcb,9,41),(0x30735682140,9,43),(0x202c9b8731a,10,25),(0x58de1306cee,10,39),(0x3eb38f073645,10,45),(0xd9ea3a59264,11,28),(0xbb9f83d9a484,12,22),(0x1a62d599abff4,12,34),(0x139b45d167d,12,39),(0x113fc157a55,12,44),(0x4973af0f38f,14,14),(0x1b9f0db52d2a,14,20),(0x8e322c447e37,14,36),(0x33ec24dd6ad,14,39),(0x67c1550a9b06,15,36),(0x10c0a9c2945,15,43),(0x7ffb712d5b43,16,36),(0x6bdd17a336,16,43),(0x518a7155b7f,16,45),(0x1e841740909,17,39),(0x50a46fd7f6,17,43),(0x51fd9d112a,18,23),(0x33371d48652,18,40),(0xecf9a045b,18,44),(0x9f59cf7b62,19,43),(0x451006746d40,20,35),(0x3fb6980675,20,39),(0xe81a525bbeea,21,34),(0x1dd24c2a083,22,36),(0x4d30c5458e,22,39),(0x4da9e1910c6,22,43),(0x62736cd911,23,39),(0x328b021108f,23,41),(0x72ee3bb8e7d,23,43),(0x247974eeff4,24,35),(0x13ee05c152a,25,28),(0xc2bf616a9044,25,34),(0x7770e2feeb,25,39),(0x2eae42deaa,25,43),(0x5779a12563,26,43),(0x4f51a70cae,27,27),(0x7ede2dd911fd,27,28),(0x646f6882c9,27,39),(0x19e9f6091f0,27,43),(0x1535f11a5a7,28,41),(0x20744ab201e,28,42),(0x955ca36d0f9,28,43),(0x101ebbbaa7a,29,32),(0x188aac3a9aaa,31,36),(0xe6e42d4491,31,43),(0x1c2997d8fa1ad,34,42),(0x6fe8406167b7,35,36),(0xb692f30a79,35,39),(0xc32bc3bf7621,36,37),(0x1aee4d590e8,36,43),(0x633bc27c63,37,39),(0x5173e3777f,39,44),(0x4aabaa3ea3f,40,41),(0x334e9fe4d42,40,43),(0x17fc65099cb,41,43),(0x40ec771f0c1,42,43),(0x9c6b97c42,43,44)]
def sqs : List (SquareTerm 13) := [(0x12054954c8a190,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x99ed8e44c9a9,![4,-2,0,1,-3,3,2,2,-1,0,3,-2,-1]),(0x2d57d3b2763,![0,0,0,0,0,0,0,0,0,0,1,0,0]),(0x41ddeccbcca94,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 73
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C21.N0

namespace W22Vega13.C21
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C21

namespace W22Vega13.C22
open QuadraticCertificate FlatCases
def t0 := roots 22 true
end W22Vega13.C22

namespace W22Vega13.C22.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → CachedRows.Data := ![⟨2,0x4c76f9688,0x1110110101120,[.raw 2 0x15d775f 32 0x12a0a210a1f141e0a1c141a14140a135c10140f0a0d640c320b02b11b012902]⟩,⟨2,0x4b8fbc6f8,0x1111011000211,[.raw 2 0x1575ff5 24 0x1270a210a1b0a1a0a150a120a0f340e0a0d019b13012602]⟩]
def pts : List (ProductTerm t0.length) := [(0x6045c468,10,11),(0x5b3bcac38,11,29),(0x4daf382c8,11,32),(0x2a4b17348,12,45),(0x8632524,13,13),(0x3c813e7c,13,23),(0x4c589ac,13,28),(0x2ec2bac2,14,39),(0x65f8cf4a,14,43),(0x6c48fa0,15,43),(0xabc5ada4,15,45),(0x35257e978,20,34),(0x3c0f4b00,23,42),(0xda7704680,27,36),(0xbc0b9c,27,43),(0x5b8a72ac,27,45),(0xe717a90c0,7,12),(0x15e9fa5ec,2,39),(0x2f8218d380,7,22),(0xd9cbbacc0,7,28),(0x3cc03be0,9,43),(0x2d03dc278,10,18),(0x450d87440,10,23),(0xd8c92970,10,27),(0x2bb28f9908,10,31),(0x1210c374,10,42),(0x2d33747b0,11,15),(0x17f8137300,11,28),(0x73580cd4f8,11,36),(0x46e57f18,11,39),(0x200129b500,12,23),(0x547581780,12,24),(0x547581780,12,25),(0xa960bcd0e0,12,34),(0x4280e3e00,13,18),(0xf5cf54e0,13,21),(0xb2166a18,13,32),(0xa1827faca,13,41),(0x1938464a,13,42),(0x3d9760b6,13,45),(0x583676280,14,14),(0x17e52df0a8,14,41),(0x13317168,14,45),(0x748ef188,15,24),(0xf9878f30,15,29),(0x2568130a,15,44),(0xb7e786660,16,36),(0x2e47a378,16,43),(0x3f94a1e4,18,39),(0x5e2b2920,18,42),(0xa081d09e,18,43),(0xf887df2c,18,45),(0x2ee338380,19,36),(0x1e96873c,19,39),(0x1053e35e,19,43),(0x985747eb0,21,34),(0x171fb28,21,39),(0x14aed06c,22,39),(0x11084de40,23,23),(0x242186e8,23,35),(0xf3b61f18,24,36),(0x1668aba8,24,43),(0x183da0a00,25,34),(0x1f17f6000,28,28),(0xbcd831c,28,39),(0x3fe9e8c0,28,42),(0x32715ac,28,43),(0x2aedf33f0,29,36),(0x1582c638,29,43),(0x9d2a1c8,30,45),(0x25ea1ca60,31,34),(0x12c01b08,32,43),(0x76a9b98,32,45),(0xc86e53c,33,45),(0xd29beb96,34,44),(0x3e82768de0,35,36),(0x39cf3e4,35,42),(0x1201d8118,35,45),(0x68cf8ace,36,44),(0x3f17df2,39,39),(0x66a0ffb2,39,40),(0x6396bfb,39,42),(0x1045b2cb,39,45),(0x36c0f7b,42,43),(0x120f8f78,43,45),(0x10d750b,44,45)]
def sqs : List (SquareTerm 13) := [(0xe717a90c0,![0,0,0,0,0,0,0,1,0,0,0,-1,0])]
def scale : ℕ := 1
def width : ℕ := 58
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C22.N0

namespace W22Vega13.C22
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C22

namespace W22Vega13.C23
open QuadraticCertificate FlatCases
def t0 := roots 23 true
end W22Vega13.C23

namespace W22Vega13.C23.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x38c2f500,0x111011030211,[.raw 2 0x1575ff5 28 0x1270a21051c051b0a1a0517051505130a0f3e0e050d019b17012602,.raw 3 0x6924924924 14 0x1290126020b020a02070a020c02]⟩,⟨2,0x6c5ceb00,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨6,0x220e9300,0x1110110431120,[.raw 4 0x8888883d88888 32 0x1c3290c277d2501fa240c2114201c1f14180c170c0e460d018c0c5a19052202,.raw 3 0x12793cf27f 27 0x3271e210f1c0f1b1e1a0f170f150f1301d80f0f0d019b15032902,.raw 4 0x888888d988888 30 0x52202052901270a240a231220081f1019021708150812020e02b6065a19]⟩,⟨16,0x73965000,0x1310110121100,[.raw 5 0x8ba3084611842318 35 0x192a012702f726192532240a190a180a172a0f05ee0c06d20a05bc073c1908290f0b04,.diag 1]⟩,⟨2,0x7a8da840,0x1111011020011,[.raw 2 0x1575ff5 26 0x1270a21051c051b0a1a0517051505130a0f430d019b15012602]⟩]
def pts : List (ProductTerm t0.length) := [(0x1c25d9e040,7,10),(0x245677a40,7,16),(0x7b7af640,7,23),(0xeeff34640,10,11),(0x568577ac0,10,14),(0x7a1bf2e0,10,15),(0x10201ce000,12,35),(0x13411230,13,46),(0x46e70fe0,14,14),(0x60ee4520,14,16),(0xbe2fabc0,14,23),(0x114f88da,14,45),(0x8b9f5c0,15,23),(0x4e3e5f0,15,28),(0x2bc0deda0,15,34),(0x7fbae210,15,36),(0x183cb83e,15,45),(0x1e249230,16,28),(0xe71d550,18,18),(0xfe90d6a8,18,38),(0x4526be198,18,41),(0x2864280,18,46),(0xf26598,20,45),(0x29392e6,21,45),(0xcbd35880,22,23),(0x5be3ed0,22,36),(0x48d49f70,23,34),(0x63412e0,25,39),(0x890ed10,27,43),(0x4ba142d0,28,31),(0x33a6a9f40,28,36),(0x72ace00,29,39),(0x129ec548,29,43),(0x6a7a7410,30,34),(0x122b67c40,33,36),(0x1f6e090,33,39),(0x43f73ddc,35,43),(0x1babc3c0,36,46),(0x1df288d0,39,42),(0x1d7b658,39,46),(0x9e3d63,45,45),(0x651618,46,46),(0x10a4fa8c0,7,14),(0xc949b960,10,13),(0x69a62480,10,23),(0x18b59a010,10,28),(0x37d5697a,10,45),(0x500cddd40,11,18),(0x6b38bd710,12,36),(0xc8391c0,14,39),(0x22a9f2b4,14,43),(0xabd5588,15,43),(0x4677060,18,39),(0x8ba5998,18,45),(0x76072620,19,36),(0x32168a0,19,45),(0x3b577480,20,23),(0x3fd25160,20,36),(0xf5bbb70,21,34),(0x3fd25160,21,36),(0xf6bb20,21,39),(0x2f2d7d80,23,23),(0x79d62f80,24,34),(0x3b577480,28,32),(0x2e6c2f90,28,38),(0xfab36a0,28,39),(0x11acdb48,28,42),(0x1a12d4e,29,45),(0x2f2a7108,34,43),(0x5b46298,36,44),(0xa681a28,36,45),(0x1bdae9c5,38,45),(0x918660,39,39),(0x1e424c2,39,43),(0x1b7aad8,39,44),(0x88245c,39,45),(0x14942d84,42,43),(0x110bcf2,43,43),(0x555c0e,43,44),(0x16ebaa,43,45),(0x2f060ec,43,46)]
def sqs : List (SquareTerm 13) := [(0x9acf60530,![0,0,0,0,0,0,0,0,0,0,1,0,-1])]
def scale : ℕ := 1
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C23.N0

namespace W22Vega13.C23
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C23

namespace W22Vega13.C24
open QuadraticCertificate FlatCases
def t0 := roots 24 true
def l0 : Linear 13 := ![38,-7,-7,-57,-12,-7,38,-7,-7,-7,-7,38,-7]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C24

namespace W22Vega13.C24.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x93395614bc,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022819210a1e051b191a05150a140f11050f018a0d02c019012602]⟩,⟨82,0x14ad1aaae4,0x3000100111200,[.raw 7 0x2dd3a7497d3a4b972fa74e9 27 0x29263c0c040128322564230a200a1e281b340e0a0d640932070515,.diag 60]⟩,⟨18,0x252ee0cc44,0x400100131200,[.raw 6 0x205a0820820820832820 15 0xa0b02012c2d260a14120e3206050b,.raw 5 0x19ce727ce4f939f39 34 0x92602092a0929122801e1215a1e2d1b01e11a2d155a140187112d0f09da0d02c019,.diag 10]⟩,⟨330,0x17a6501870,0x1005410131102,[.raw 7 0x356ad5ab56ad5ab56ad73e7 33 0x6982c03ad2a01da2802ca211ef81f02ca1a1ef81610be120eba1101b913012b02,.raw 9 0x6ed269294d237690ddb8371bae572 30 0x552619253223121801dc0c01dc070c14253c2312202c1d040e1a0d14030e,.raw 9 0xf886432b9de7c431f0f87c3e2190c 20 0x6424041804018224211d211b191821142112020d,.diag 10]⟩,⟨82,0xb0f83147e4,0x3000100121100,[.raw 7 0x2dd3a7497d3a4be92e5f4e9 28 0x29263c0c040128322564230a200a1e1e1d0a1b3e0d640901c8070515,.diag 60]⟩,⟨82,0x65552ea7ec,0x1113011000211,[.raw 7 0x172e5e9e92e5f4e9d3a4b97 26 0x128322501c82464230a100a0f5c0e0a0d6406051329263c0904,.diag 22]⟩,⟨110200,0xac7a500740,0x6101501413002,[.raw 18 0x1ea477a91e17ab7a91dea4785eadea477a91dea477a91e27e189f8798bf 42 0x532812941204039da02c06e32b01dfec2a01ac98211092a01f01ac981a1092a0160aaede1243de112513,.diag 19920,.raw 17 0x91e34126e5f0d23c72987c3c6a09378a4e824dbbabddd5f0f1a824d 56 0x5c02d5c2822972602a5cc2344ae2222ec1d0dd6191bd4182fe8120dd61101b7f40c09d8091801f5d527019bd023069e1406be0d20b60a0a,.raw 17 0x127ce5e1849f395935c36e9c022f0c24f9cbc3093e74e0124f9cbc30 31 0x197d2242b861d24c81b24c8182b86120a0296ea2406be1b06be182b861408,.diag 78660]⟩,⟨2,0x256c159450,0x1111011000211,[.raw 2 0x1575ff5 30 0x22a022819210a1e051b191a05150a140f11050f760e140d02c019012602]⟩,⟨82,0x6a7afc7f8,0x3111011000211,[.raw 7 0x532e5cbe92e5f4e9d3a4b97 27 0x128322564230a200a1e281b340e0a0d64093207051529263c0c04,.diag 22]⟩,⟨8,0x8e410d600,0x1110410300112,[.raw 4 0x4444c49ccc44c 26 0x128192532220a1d0a180a102a0e140f042b042864267d061909,.raw 3 0x49249e4924 24 0x32a37266e2301f62208201e1c081a1e191e105213030602,.raw 5 0x10843108421084210 6 0x82402080902]⟩,⟨510,0x26f14bf7a4,0x7116051040312,[.raw 10 0x20b82e0b82e0b82e0b82e0b82e0b767d7 33 0x12b0209c82c05972a01ec2803fe212fe81f03fe1a2fe81621ae120eba1101b913,.raw 8 0x8080801ce48080808080808080 31 0x12a06f026192501be203c1d3c1b01b41a46183c163c11049e0e0617642402,.raw 10 0x1643d8f659290ae0f6bd2f4bd2f44a128 31 0x1e2578231620441d0c0e2e0d02d40c3c031001af2619253223161802d4070a,.diag 60,.diag 500,.diag 400]⟩,⟨10,0x84ca635480,0x4300100111200,[.raw 4 0x99dd3dd333ddd 25 0x526040c040b060525021b0215060e0a0a0a090a070a060511,.diag 4,.diag 4]⟩,⟨9750,0x27931b1470,0x7610510403112,[.raw 12 0xaa1aa1574aa1aa1574aa1aa1aa1aa12ea2eaaa1 37 0x24c82c029e2b13e72a0f9e2101b6e81f0f9e1a01b6e81653ef1216ac1125130d2802891204,.diag 7125,.raw 14 0x1a6298689967b1e1b54982a7fcd273495dd14ea3c3ad6d 56 0x112b01e12714c12302c01e07981401e11001820e01820d11ca0a124b2d2f2814c12602f72508e52301961d04d819039a120ed30b02f70914,.raw 14 0x1d2197ae5ebc68eeb574865eb7485d217485d218bf62fd 30 0xf2b29822403c218060f2803c21d03c21b03c21402ac1201961105ee090e,.diag 1125,.diag 6375]⟩,⟨13430,0xd4fef89d4,0x1101601514302,[.raw 15 0x3c9879311471e4c3c988a38f261e4c3c987931147228e710e 36 0x3b4120201fbe82c0188b32a0abf2868f62109eb881f68f61a09eb881604f4f41201b911,.raw 12 0x2e4b68b682e4b68b68b68b682e4b68b68b682e4 40 0x14b82c1aaf2a04ebd3250fe8210287d6200fe81a0287d61866981466981102edee0e1e1503b41e02,.diag 1090,.raw 14 0xbbb2eeeae72eeef29ab9cbbbdeb5881cdaeae7ab9d43f 60 0x3a42d032901ca2801c9c82324aa2207a21d07a21908c21318a61101820d0193d40c6faa09051901da2b01da28019bee273fef262aca2308c20d050d,.raw 13 0x128e5055b4251db12b68282a51c5c89475b42da0a0a 29 0x57f2240abf1d078b1b0abf1823140abf12020d08c22401da1b058e1406]⟩,⟨1950,0x31917e48d0,0x7610510403112,[.raw 11 0x50fa1f01a87d0f80d43e87d0fa1e0508c613 42 0x6c2c01bd2a14992502bc21019620049c1f02bc1a019618049c16741101960e08171a2b65280289120507,.diag 1425,.raw 12 0x6798d131d75a7f04df9b2b74b745e38d160b8ae 52 0x3a2b582801e12714c12302c01e07981401e11001820e01820d11ca0a05150f2d048d264b2501e1231e1d7819521102f70b4b0912,.raw 11 0x34ca1d43bb36d0699439a634c698d328750e 18 0x89a245a18045a1d5a1b5a145a120196090a,.diag 225,.diag 1275]⟩,⟨9718,0x11594edc34,0x7110610504312,[.raw 14 0x171d4b1c971a136f673e252c7d5ff241c1fcf8925c7241 63 0x72b7928109b2734de2501abf02437bc2308d61e4bb00e0bd20d3cf80a051501fa2d1fbd2b1fbd280692f5260198ac233cf8184be41229b40e06dbb0091913,.raw 15 0x43e47ad0f5a21f23d687ad0f5a1eb443e47ad18d79eb443e4 43 0x2cc1e024de82c5eb72a11c9fb252ca82107b0a6202ca81a07b0a61803858814038588110ab5ae0e019615,.diag 1280,.raw 15 0x4000800100020004000800197da0004000800100020004000 8 0x4bf622024bf60602,.raw 12 0x8144d6e2cecae2c8144d68144d6814814e2c4d6 26 0x26ca2401a61d03de1b03de1803de120a02b81d03de14019e0906,.diag 6118]⟩]
def pts : List (ProductTerm t1.length) := [(0x91467d021de,3,10),(0x92f58fa3ce,3,29),(0xb3367ec036,3,36),(0x2372658354,3,37),(0x2726a63f7a,3,45),(0x33bf22177540,6,9),(0x6049ad5eb44,6,11),(0x4cca9f1ed3c,6,35),(0x17d89e79a5c,7,10),(0x1a1c4811cc30,7,12),(0x281736d06e0,7,20),(0x4647ffd971,7,40),(0x6953085c534,10,11),(0x37503948704,10,30),(0x8d22c5a7ffb,11,38),(0x1a9699eb3c,11,40),(0xd8065761bf8,12,35),(0x329577593b9,12,37),(0x226ffc6917,13,40),(0x3e074adbe3,13,43),(0x1d72b119d4,14,43),(0x17f52ae1977,16,37),(0x9b2ce8d71,17,43),(0xb45c9dfaf1,18,37),(0x5f808996ed,24,38),(0x4216a0509,27,43),(0xa00dbf59f,28,43),(0x1daf9ff110,29,30),(0x13e752611c,29,40),(0xaea22a41f,30,40),(0x105a3a23c4,30,43),(0x54c3bf7b408,35,36),(0x2a9499528e,35,40),(0x29013310ea,37,40),(0x12e245593,40,40),(0x8e6b4f14,40,45),(0x1077a156170,9,12),(0x9146851fb,3,38),(0x28b476b628,6,29),(0x3b3bdf1f8,6,45),(0x3ef1d09d57,7,38),(0x3817e894,10,43),(0x5a24206114,11,32),(0x31a699e0f8,12,30),(0x30853b9722,12,38),(0xa36e188,12,45),(0x1d84aed0,13,30),(0x411bfafff,18,38),(0x116004e32,20,43),(0x282200ff9,22,43),(0x944b40cf,23,43),(0x771fd9d7,30,37),(0x3d47c1a3d,33,43),(0x3ad3776cd,38,40),(0xe55879d,39,40),(0x1e01137e,40,43),(0x1be49bec,42,43),(0x5b529d2c5,1,43),(0xa0577148,2,43),(0x883e59e9c8,3,12),(0x40112485c,3,13),(0x31795844e,3,14),(0x13de8d272,3,15),(0x9f9f7f8e,3,16),(0x406dd01b58,3,32),(0x20271ac,3,33),(0x3afe35cd1,3,43),(0x79af7b583,3,44),(0x1fd7ca46f,4,43),(0x5b291738,5,43),(0x426004ae5,6,37),(0x1bbaf74b,6,38),(0x9a4bee0d8,6,43),(0x3de2bed0,7,32),(0x1f23b058,7,35),(0x234ee478e,7,43),(0x335b0ad0,9,29),(0x14e504ce5,9,40),(0x6b7e44b6b,9,43),(0x25fd0225f,11,43),(0x239fc50,13,20),(0x19f7918,13,35),(0xb9fad70,14,35),(0x25a833b7,15,43),(0xeaeebde,16,38),(0x5672d53f,16,43),(0x66df26d33d,17,37),(0x2c9b4bfea,17,38),(0x1cc9f3ac,18,40),(0xe6c779fa,18,43),(0xea18ab84,19,43),(0x6eccafc,20,24),(0x1a6786ff9,21,43),(0x4af30de5e,23,38),(0x654edc6a,24,43),(0x4e1d51c0,25,29),(0x18bb9b683,25,40),(0x12b829c77,25,43),(0x3b141b6ea,26,43),(0x11cfab46,27,40),(0x6ccdcb41,28,40),(0xafc5074,29,29),(0x17b2e3b37,29,43),(0x2503f202e,31,43),(0x21e81a4b,32,40),(0xd355d8bf,32,43),(0x2896a11f,34,40),(0x15e5a37b4,35,43),(0xe8e77960,36,38),(0x97506d9e,37,43),(0x36e4a47b,39,43),(0x3342dc8,40,41),(0x452347ec,40,44),(0x18284b64,41,43),(0x2dfe2e2,43,43),(0x89d4b8,43,44),(0x457dd9c,43,45)]
def sqs : List (SquareTerm 13) := [(0x4ca534714,![1,0,0,0,-11,1,-5,16,-3,12,10,-12,8]),(0x6b7e2f78,![13,-20,14,2,-2,-5,-2,-6,0,-16,-20,6,6]),(0xffd91e8,![34,20,35,-26,-101,-114,256,31,-33,-83,160,194,-135]),(0xaaa46960,![8,-30,7,-3,18,6,17,-64,44,-46,-40,26,-42]),(0x1e4fb78,![148,-200,148,-66,-205,154,-81,-20,13,196,-250,-256,171]),(0x719fde88,![8,-10,8,5,2,-8,5,-14,-9,-3,-10,16,6]),(0x51458ac,![9,-50,9,132,76,100,-164,61,-66,5,-210,-256,163]),(0x1cf443d1c,![8,-10,9,-5,-15,-1,5,-1,-3,-7,0,16,1]),(0x82090574,![0,0,1,6,-8,-2,-16,12,4,-4,10,-2,1]),(0x3d8faa38,![35,-40,37,24,-15,1,-14,-2,-38,59,-60,-57,64]),(0x1c24e84834,![1,0,1,-3,-2,0,4,-2,-2,3,0,2,0]),(0x1726bbc,![72,-140,73,12,144,-86,88,-147,-61,-256,-210,157,41]),(0x100e410,![23,-10,23,-12,-243,18,90,85,168,-256,200,198,-236]),(0x39927fc6e8,![1,0,1,-2,-2,0,4,-2,1,1,0,1,-2]),(0x181b58d8,![22,-40,23,32,46,-6,-7,-64,-8,4,-90,-20,29]),(0xf34e96d1dc,![0,0,0,1,-1,1,-2,1,1,0,0,-2,0]),(0xfe84978,![36,-70,47,16,-16,30,-39,-39,30,-64,-100,-14,27]),(0xad05c0,![90,-40,112,39,-276,-12,117,59,46,-22,100,75,-63])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C24.N1

namespace W22Vega13.C24.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x9396246,0x1111011020011,[.raw 2 0x1575ff5 31 0x12a0129022819210a1e051b191a05150a140f11050f018a0d02c019012602]⟩,⟨510,0x48dc46,0x7116051040312,[.raw 10 0x20b82e0b82e0b82e0b82e0b82e0b767d7 33 0x12b0209c82c05972a01ec2803fe212fe81f03fe1a2fe81621ae120eba1101b913,.raw 8 0x8080801ce48080808080808080 25 0x18726232514200e1b141a0e150e110e0f4a0e640914642402,.raw 10 0x1643d8f659290ae0f6bd2f4bd2f44a128 31 0x1e2578231620441d0c0e2e0d02d40c3c031001af2619253223161802d4070a,.diag 60,.diag 500,.diag 400]⟩,⟨342,0xb05f6bf,0x4300100121100,[.raw 9 0x14776eaf5655d5eacabab2a95757ab 28 0x1ab26640c01be0b060a2d092c641d641501f20d03f40703c206050f,.diag 190,.diag 100]⟩,⟨558,0x6a1d55d,0x4300100111200,[.raw 10 0x19baf717c5ce9c5f173a4e93a717c5f17 35 0x2972602fc0c5a0b060a2d092801e12601e12507b62302fc1b02f00e5a0d03c2060513,.diag 90,.diag 380]⟩,⟨558,0x3eee0ac,0x5400100131200,[.raw 11 0x28474d00200400801002004008018ba00400 32 0x2fc0c5a0b040a2d09280cd42601e12507b62302fc1b02f00e5a0d03c2060513,.raw 10 0x317c5f17c5ce9c5f173a7173a4e9c5f17 44 0x297260202972920d9210af31e15e61c15e61a15e6180af3170af3150af31115e61015e60e01bdd10d01cd19,.diag 90,.diag 380]⟩,⟨82,0xe4f9d98,0x1113011000211,[.raw 7 0x172e5e9e92e5f4e9d3a4b97 28 0x128322501c82464230a1e0a0f5c0e0a0d320c3206051529263c0904,.diag 22]⟩,⟨5850,0x350227b,0x60540131102,[.raw 13 0xe7473a39d1ce8e7473a39d1ce8e7473a232aaf9b26 34 0x362c142a02a220028e1f461b02a218028e16461502d412460f02a20e16412b1d2804,.raw 13 0x1e38f1c461bc7075e8c378e0ebde383af1d7a30d186 16 0x412c0cd9270a942606058a1109920d04,.diag 3250,.raw 14 0x1ec17b05ec17b0759b7b05ec17b05ec17b0646b91adec1 27 0x1d28023a2b2dda2404c91d04c91b04c91804c914051204c4110211,.diag 3250]⟩,⟨4860,0x41c4c97,0x1101501410302,[.raw 14 0x1ec07b021e07b01ec08781ec07b01ec07b021e087831bc 34 0x1a012025b902c31ae2a03e62825fc2103c7d01f25fc1a03c7d01601e0b01201b911,.raw 12 0x67b75299b67b99b99b75299b6bcc2599b99b432 36 0x602c272a19ee260aee2504ac1b04ac15018114088c1104ac0f0e8c0e03150d2d01a01e04,.raw 13 0xae25714ed95c52ee9db2b8b57ca1a9774eda76ce02 36 0x492c352a5a2937ee2305da120bfa1104f60d050f102b142a102808ea2703902607e8230c,.raw 12 0x66558ea4d665e35a4d58e6656ecbaba4da4d58e 26 0x1b2a0b962401f31d2b1b01f31801f3120c1b2d07e82401c81b06]⟩,⟨233730000,0x31a8a9a,0x1001650411302,[.raw 28 0x504430daaeccf1aaeccf1504430d3d96643d215d55aaeccf13d9664356b164b7dda6afb796fbfb39ebfbf15c1eb 83 0x1c394a32b3999a52a01cea4f0282ef587bb2609e590b22303f5a0941d05eff09e0e40f4b4c80c2daa93e4091241f5c02c0d8df8287f83e22604ddfbbd2516d589f2230988b7941f06e68f800e13caa0e40710,.raw 25 0x4caebabbc5c25de2e10995d75778b84bbc5c25de2e12ef17084caebabbc5c25de2e12ef17084caeba 51 0x2fe8da2c15fffab1260ec3cca92505e7ebaa1b05e7ebaa1501ef8bc21407d6f6ec1105e7ebaa0f0ad5bcbc0e1201ef8bc21e02,.raw 29 0x100bd1bd816d17bc0b68bde017a37b00bd1bd816d17bc0b68bdfbf4831b0080fd37f31f4ccb7a7075f4507dacf18ac7 73 0x380e22d429fd82b378f8b281b86f212083ff3f52a06a5aae823288ae7ae2208d2d8fa200490bb9a1e1ee1de1c08a0f6b41950c4a41803bff6f61635bdb21403f5b4a8111ee1de0f18,.diag 0x1090b90,.raw 29 0xcac04949d19e3e4e8cf1f19580929a9a7464813d0444e8cf1f19580928c48f340466aba6409e822274678f93a33c7c 35 0x4fa0c42d05c9a4e41805c9a4e412064fa0c42a37dcefe82405c9a4e41d05c9a4e41b08]⟩,⟨138600,0x8107d69,0x1101601514302,[.raw 18 0xb60b712fe4c19712fdc4bf93065c4bf712fdc4bf712fe635798d5fe227 42 0x7728369212049db40c0605b52c0aea2b0fa8280187ad27028eda260187ad25028eda236ca41b6ca40e12,.raw 11 0x44650911a2344688ca1223478c7511a23284 33 0x122c0a2a01b5e12601b2f9255a1e47ca1b47ca1548a41147ca0f49b40e140a2d02,.diag 46550,.raw 18 0x1f2857b5c6fa637b5c5f7999e77ded71c04e4d4956cc2e62a1b8c95ed71 63 0x2e72c04b52801d2df260193a22302841d35b8191a8c121c861105bc0d028b980b14049b2b07832a77291e8a270a9424028eda232a8e1e2c92140281840a12,.raw 18 0x2487650261c7f24fb5b5216921d94098921da5780b7b6a487671fc94098 30 0x6822a0a942436921d36921b02de183692120c06822d0493a02433b41806]⟩]
def pts : List (ProductTerm t2.length) := [(0xf2c32d60,6,11),(0x3796c5a2,6,29),(0xf200a8b1,6,35),(0xf901f2,6,40),(0x3d7bd22,6,43),(0x1b6954d8a,7,12),(0x35ed65e,7,29),(0xd49fefc,7,35),(0x4b659efb,9,12),(0xa9b963f3,9,36),(0xda1c8eb2,10,11),(0x1d101d0c,10,30),(0x3775e8d,11,29),(0x1b496232,11,32),(0x2738776f,11,38),(0xe5a3954,12,25),(0x238d0da3,12,35),(0x4d29d665,12,38),(0x2da4434,12,45),(0x2f2789c,13,40),(0x3311fd0,13,43),(0x134535c,14,30),(0x2e4eb9a,14,43),(0xffee9,14,45),(0xd67e4c,15,43),(0x15df1a46,16,37),(0x17155bab,16,38),(0x34ad09,16,43),(0xa93827,16,45),(0x58ee7bb,17,35),(0x2bf23b,17,43),(0xda377c,18,43),(0x62a180,19,43),(0x76ca084,20,25),(0x72a2c8,21,40),(0x5d07c,21,43),(0x321f94,21,45),(0x6bbbff4,23,35),(0x55daf6,24,45),(0x83f5fc0,25,29),(0x5734add,25,35),(0xb30bfd,25,40),(0xd758f6,25,43),(0x11b1915,25,45),(0xc2fe44a,29,30),(0x795d30,33,40),(0x66e93d16,35,36),(0xb9c7482,36,38),(0x1b0cef2,36,40),(0x13a198d,37,40),(0x2c6fc8,39,40),(0xe0ca4,40,44),(0xadc7b,40,45),(0xed3e0,42,45),(0xa148365,6,9),(0xe5e9eb5,6,14),(0x9c9476,6,42),(0x59d3a,7,45),(0x368da36,12,43),(0x28281e,13,42),(0xa60402f,17,38),(0x13ca387,20,36),(0x18a70c,20,45),(0x190f72,26,43),(0x111cee,27,40),(0x52c6eab,29,36),(0x3724b2,29,40),(0x920191,33,43)]
def sqs : List (SquareTerm 13) := [(11057,![69,42,69,130,-256,29,200,171,-194,61,85,-75,172]),(5849,![15,-67,15,-118,11,101,-256,65,-63,112,-116,-133,196]),(0x31301,![11,-27,11,29,7,27,13,-64,29,-51,-43,22,-35]),(0x1af503,![0,1,1,3,0,-1,4,-3,-2,1,0,1,-1]),(51925,![41,-114,89,-5,71,57,-32,-170,34,12,-256,-82,25]),(0x7f85b,![3,-5,3,10,13,-8,4,-16,-12,-9,-10,13,7]),(0x15c3db,![1,-2,1,8,-7,-4,-10,0,12,-16,10,12,-9]),(28532,![31,-41,31,-207,-217,235,-162,256,-1,7,-34,-156,211]),(0x27d68,![17,-13,17,24,-64,5,-2,11,34,-53,30,43,-33]),(18732,![119,-98,119,-152,-91,-22,256,-71,-157,21,-90,153,108]),(0xa113e1,![2,1,2,0,-16,0,7,11,6,-2,11,1,-6]),(0xe8a2e,![4,10,4,-23,-18,2,5,25,-43,64,5,-23,49]),(0x47e15,![7,-4,7,-30,6,-11,64,-45,6,41,-12,19,-35])]
def scale : ℕ := 0xd3791d56ff5443475c4da08ebec80
def width : ℕ := 168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C24.N2

namespace W22Vega13.C24
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C24

namespace W22Vega13.C25
open QuadraticCertificate FlatCases
def t0 := roots 25 true
end W22Vega13.C25

namespace W22Vega13.C25.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0xee4b6,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0x7bc90,0x1111011020011,[.raw 2 0x1575ff5 31 0x229022819210a1e051b191a05150a140f11050f0a0e01800d02c019012602]⟩,⟨1780650,0x51ecd,0x1710610504312,[.raw 20 0x8edca8edca8edca8edca8edca8edca8edca8edca8edca8edca1e2784b4eebc040 47 0x19ac92c2b9e2b0e8ba92604839e1f04839e1b04839e1604839e150886bc1204839e1005d1aa0e141cf32b48912804,.raw 22 0x1c8f8c723e31c8f8cb05ee1c8f8c723e32c17b8723e31f7c603fd0d37bb36723e32c17b8 45 0x1818c2d0cb6bc100405ecea2a4fc32855b3eb26069b9e1d03efda1b069b9e1903efda15069b9e122294de0e12,.diag 0x16643a,.raw 22 0x17395965b66d3ae5153aae6dfc7f5ce565f51cfc9940eb0faba27085e44ab5f9cb5c7f59 73 0x1cf3292b9e282efbdc230ba4f62202eae81d04ccc21402baa6100bd3aa0e07aad6091236802b2fd6292f862827d6a926099da02406ac8e2304ccc21e02eae81904ccc21209b2ac0614,.raw 21 0xdb37c89f4244fa1374b3521c006d9be44fa11b66f921c006d9be36cdf227d0913e84 33 0x49b5a22403c3b41b02eae81803c3b41403c3b4120a03c3b41d58cc1826939a0906,.diag 0x156c60]⟩,⟨2,0x43fed,0x1110011000211,[.raw 2 0x15f5ff5 25 0x42d012c03902401c8230a1e01820e320c01e10f0126020904]⟩]
def pts : List (ProductTerm t0.length) := [(0x316e16,7,12),(0xa2e63,7,16),(0x20cb1e,7,20),(0x1995c3,10,30),(0x4a7e2c,11,29),(0x4c9064,11,36),(0x1f6c7d,11,38),(0x91c37,11,45),(0x46bde1,12,25),(0x6fd6c2,12,35),(0x79814,12,45),(37599,13,40),(0x1c6e7,13,43),(0xab848,14,14),(0x9410e,14,16),(0xa86d8,14,20),(0x438ab,14,29),(0xaad35,14,30),(0x254f4,14,32),(0xf865e,14,35),(16291,14,43),(39780,15,40),(18033,15,43),(30245,15,45),(0x134613,16,38),(0xcae3b,16,42),(24204,16,45),(0x1b89dc,17,38),(0x9d483,18,42),(0x618c4,20,25),(5881,21,40),(76113,21,43),(27225,24,43),(0x4ff22,25,35),(0xbd67f,25,38),(9624,27,29),(8018,27,43),(0x7b05d,29,30),(0x41bb3,30,32),(37339,30,43),(5903,32,43),(10722,33,40),(0x427e95,35,36),(26701,36,40),(0x20369,36,43),(27596,36,45),(77779,39,40),(0x2a323,40,42),(756,40,44),(4052,41,45),(43900,8,45),(0x639bb,9,36),(0x2a424,10,18),(28882,10,40),(0x166a2a,12,24),(0x258408,12,42),(91288,12,44),(0x26926,16,24),(0x7d952,16,39),(18133,17,43),(78857,18,29),(0x6c1dd,18,36),(1882,18,45),(40833,20,20),(25452,20,30),(0x5d40a,20,36),(4890,24,45),(27483,25,40),(1626,25,43),(13327,29,29),(14113,29,45),(29981,30,40),(0x65b30,30,42),(40404,31,43),(779,32,40),(0x48d8e9,34,36),(35990,34,45),(163,40,41)]
def sqs : List (SquareTerm 13) := [(0x4818b8,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x30d4b9,![0,0,0,0,0,0,1,0,-1,0,0,0,0]),(0x2487fd,![0,0,0,1,0,0,0,-1,0,0,0,0,0]),(0x315abc,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(43,![21,39,21,35,-182,172,256,-25,59,104,-28,-108,-91]),(7088,![13,-16,13,16,-4,-7,-1,-7,4,-7,-16,4,-5]),(22,![15,-39,15,-1,139,54,-32,-93,-189,240,-237,-236,256]),(30,![45,-20,45,-206,119,-177,256,-147,-69,118,-31,223,-44]),(46,![10,-15,10,-110,57,-120,103,-16,-69,-129,50,256,-50])]
def scale : ℕ := 0x1067c32af4
def width : ℕ := 79
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C25.N0

namespace W22Vega13.C25
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C25

namespace W22Vega13.C27
open QuadraticCertificate FlatCases
def t0 := roots 27 true
end W22Vega13.C27

namespace W22Vega13.C27.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 2 → CachedRows.Data := ![⟨227700,5151,0x1110110654302,[.raw 17 0x1143d8a1ec50f6287b143d8a1ec50f6287b143dba75ae0fcaf23143d 36 0x3d72d0e822c12aa2b20ac1f6be81b20ac166be815018c94126be80f1203ef2d07c62804,.raw 19 0x3e55c7cab8ff845f2ae40f417fc22f957207a0c0f4181e83d7b41ff08bfe11 31 0x9f11110e10e0402a8be2602a8be2576cc1b76cc156cdb1176cc0f65eb0e0e,.raw 19 0x40861810c3021860430c289b810c302186144dbde7ce82c2fc74a0430c0861 38 0x5f72e01e72d19e40e020701e72b01e72807de1f19e41e07de1619e41421c21218bcb6030211,.raw 18 0x6ace1ab385219f910820af14867e442082bfe442082bc20aff2e37cb8d 44 0x31b52113e21f1dd31e13e21a1dd31713e2161dd31527c413039f8a0f02a8be091406f9ba2909f1111dd30d06,.raw 19 0x3d67e7acfcf59f9eb3f3d67e7acfcf59fba7f93d67e7acfd24caa49953d67e 49 0x7c6280214be280f8793271ad1c9265aaaf22301b1f21c0682ee1b01b1f2170682ee150c85dc130682ee1001b1f20f0d17]⟩,⟨1650,3041,0x1100100114302,[.raw 10 0x1b36cdb36cdb36cdb36cdb3c47116cdb3 23 0xd2c112b07281e1f641b1e166415018212640f12072d02,.raw 11 0xc718fce79c8c7e73ce4638c718fce79cf39 14 0x6b9260cf20c0cf20b0606b92a02,.raw 12 0x84d84d84d84d84d84d84d84d84dd616ef84d84d 23 0x72d02172e072b07281e1f641e1e166414018212640e12]⟩]
def pts : List (ProductTerm t0.length) := [(4122,10,24),(729,10,40),(11492,11,29),(22397,11,32),(37433,12,24),(6798,12,25),(1270,12,43),(377,13,45),(13218,14,14),(20342,14,16),(1866,14,27),(3924,14,29),(277,14,32),(94871,14,38),(1049,14,40),(9287,15,16),(937,15,40),(192,15,45),(2443,16,21),(474,16,24),(48910,16,38),(24536,17,41),(62,17,43),(46,17,45),(121,19,45),(241,20,20),(1002,20,27),(916,24,32),(4695,24,34),(19935,24,35),(10060,24,38),(1268,27,27),(383,27,40),(13550,29,36),(15104,29,38),(41,29,40),(173,32,40),(43522,34,36),(1268,34,40),(0x20597,34,41),(68212,35,36),(1159,35,43),(99182,36,41),(702,36,46),(0x233eb,38,38),(3440,38,40),(1408,2,40),(8218,8,34),(32352,11,38),(3142,12,16),(33015,12,41),(1517,16,17),(396,16,18),(837,16,25),(501,16,44),(164,16,45),(64,17,20),(222,17,30),(2859,17,39),(20,17,40),(124,18,35),(6259,20,30),(15520,20,34),(8222,20,36),(164,20,40),(81,21,40),(106,21,45),(2451,23,34),(7,24,40),(2213,24,41),(34,24,43),(7269,25,35),(129,26,45),(911,27,29),(12862,27,34),(215,27,45),(7414,28,36),(98,28,45),(2924,30,34),(23745,30,36),(15,30,45),(1717,34,38),(12722,34,39),(418,35,45),(42228,36,38),(831,36,43)]
def sqs : List (SquareTerm 13) := [(20588,![0,0,0,0,0,0,1,0,-1,0,0,0,0]),(17,![5,7,0,7,-16,13,14,-16,10,10,-14,5,6]),(11,![18,-30,38,-30,-18,38,34,47,-20,-20,-16,-64,58])]
def scale : ℕ := 0x4061cf430
def width : ℕ := 71
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C27.N0

namespace W22Vega13.C27
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C27

namespace W22Vega13.C28
open QuadraticCertificate FlatCases
def t0 := roots 28 true
def l0 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,1,1,1,-1,1,-1,1,-1,-1,-1,-1,1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l8 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,-1,-1,1,-1]
def t15 := AffineClosure.positive t8 l8
def t16 := AffineClosure.negative t8 l8
def l16 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,-1,1,1,-1,1]
def t19 := AffineClosure.positive t16 l16
def t20 := AffineClosure.negative t16 l16
def l4 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,-1,-1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![-1,-1,-1,-1,1,1,1,-1,1,-1,-1,-1,-1]
def t17 := AffineClosure.positive t9 l9
def t18 := AffineClosure.negative t9 l9
def l18 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,-1]
def t21 := AffineClosure.positive t18 l18
def t22 := AffineClosure.negative t18 l18
def l22 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t23 := AffineClosure.positive t22 l22
def t24 := AffineClosure.negative t22 l22
def l23 : Linear 13 := ![1,1,1,1,-1,-1,-1,1,-1,1,1,1,-1]
def t25 := AffineClosure.positive t23 l23
def t26 := AffineClosure.negative t23 l23
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l6 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
end W22Vega13.C28

namespace W22Vega13.C28.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x1e214c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,0x1a6194,0x3000100111200,[.raw 4 0x5fff1ff111fff 31 0x7260a0c04052f142528230420041e041c101b1c0e040d320928070a060f19,.diag 10]⟩,⟨770,0x243010,0x1111041030021,[.raw 11 0x3e47c8f91f242a7c8f921542a854f93733e4 37 0xe0e0211e3300e2b12a92505a01e0eb81d07aa1905a014028a1203961107aa1003960d1317,.raw 10 0x9b26c9b26f57b049bd5f57d5f9d26c9b 30 0x372501dc23581d1611080e580d03b80c6e0a6e03120381260e0e04a60706,.diag 220]⟩,⟨14,0x3ad18c,0x4000130121100,[.raw 4 0x5fff15f1f11ff 45 0x6b930082d202c0cf22402c020058a185a175a0f0a0e0a0d02f715052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨2,0x113738,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨4,0xc96f0,0x4300100111200,[.raw 3 0x59b2d925b6 25 0x226010c020b06052e0525021b0214060e0a0a0a070a060a11,.diag 2,.diag 1]⟩,⟨2,0x5be7d8,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,0x217480,0x4001100131200,[.raw 3 0x6d92d925b6 25 0x2260409040a300a2f0a2e14240420041f080e040d140c0f13,.raw 4 0x58888888c8888 21 0x30c020f2605250a230220041d040d0a091e070a11,.diag 3]⟩,⟨200,0x284880,0x1101601514032,[.raw 9 0x9075485d4ea90ba9d4ea7548643b2 42 0xb125a0c0413dd2f04a62e372c0b2b0b2a0da42802932702932602ca1f01dc1b6e1702ca1604a60a321b,.raw 3 0x63b6c71db1 20 0x5300525021e021d0213020d02f201020f011402,.diag 10,.raw 8 0x7f5cb65c5c895ced5ce389b65c 33 0x3c22e0b2a092903c226461b07840b03c2070a0f553005270a23091d121c500a0c,.raw 9 0x10b6cc2da99c9c36616d985ce216d9 18 0xa1d011b01180a12086424091b09180a1408]⟩,⟨60,0x1bd9b0,0x1010510403120,[.raw 7 0x3088c1abf6125fd37ed7649 40 0x4140110020e010d0802cf300129502601be253c240c20401e01a81d2e1914132c122a0d780b161b,.diag 45,.raw 6 0x11d16bf95affaa4515af 33 0x1e30052e052614233c0a020b192e062a092901e12801af2664231e1b04d80b1411,.raw 6 0x2199cea672686185c726 18 0x2824021d011b021802140a011b0212140906]⟩,⟨20,0x23a1e0,0x1001301210001,[.raw 5 0x4ef498c2704c63a9 23 0xa2e0118040530052f0a27021e021d021c0210140b0211,.raw 3 0x6276c76d89 14 0xa24011d011b011401120a011802]⟩,⟨1210,0x165724,0x6050410301120,[.raw 11 0x2f5a734e7a0a874ab76543e7950e6d6e7dd9 46 0x3f930012b372603d624361d361b16140c120a112010144b30502e502501d223202001921d600d04880901d20312,.raw 12 0x7c08608607c07c07c07c0c7a7c07c08608607c0 43 0x20170244e03025c02f60d72e702d502a0290293b97270fd0260f802015a01c08e01401a28e0b1fa009231b,.raw 12 0x75c8c482e75cc1678e8c475c82475c78e82e8c4 22 0x201828140a120609ba24791d791b391829146512020d,.diag 150,.diag 1100]⟩]
def pts : List (ProductTerm t7.length) := [(0xad69d4,3,13),(0xb72fd2,3,15),(0x852bae,3,23),(0x5c9ab21,7,10),(0xaffc21,10,13),(0x5aaa89,10,14),(0xdfd40f,11,32),(0xeaf4d4,11,36),(0x216eba6,11,38),(0x17999f,11,43),(0x35b264e,12,37),(0x22bf40,12,43),(0x4904a3a,12,47),(0x615058a,12,48),(0x376112,13,20),(0x816cc,13,43),(0x83ea67,13,46),(0x1e0e97,13,48),(0x10689e,14,14),(0x1ced0,14,42),(0xa4578b,14,48),(0x1ecd87,16,32),(0xe28169,16,38),(0x248dc,16,45),(0x4aa43,16,46),(0x57f6a7,16,47),(0x9397b,16,48),(0x34a201,17,29),(0x2be78,18,43),(0x77cd9d,18,46),(0x21fbe1,18,48),(99216,20,41),(0x913599,20,48),(0xb2b79,23,23),(0x15605a,23,46),(0x32d62,23,48),(0x1b19ea,24,24),(0x57c6a,24,32),(0x509100,24,38),(0xa08302,24,46),(0x939bbc,24,48),(0x4df93,29,32),(0x3ea256,6,9),(0xaa5550,6,11),(0x1eb3dd,10,11),(0x626920,7,12),(0x4f94f,3,18),(0x28a373,3,28),(0x1b5db4,6,18),(0x231fea,6,24),(0x6f2b1,7,20),(0x573e2e,9,36),(0x1b062,11,45),(0x23c380,12,23),(0x108c339,12,24),(0xca335,12,27),(0x63fab,12,38),(0x74f4aa,12,40),(0x1033df5,12,46),(50322,14,29),(33250,14,47),(0x193fe6,18,36),(85055,20,24),(85530,20,35),(0x1b07d,20,46),(0x2f6b38,3,24),(1218,6,16),(91892,6,20),(0x37e6a,7,48),(0x1f5d6,9,10),(0x6275f,9,12),(43760,9,20),(0xaafaf,9,29),(43495,9,32),(0x129292,9,48),(20615,10,16),(4400,10,20),(0xa06aa,10,27),(0x6eacf,10,31),(3920,11,29),(19310,11,31),(0x19c08,11,46),(0xcb47b,11,48),(13006,12,14),(8198,12,22),(0xc5514,12,25),(0x1a22f,12,35),(15400,12,44),(32927,12,45),(3168,13,22),(0x2f0c4,14,16),(12234,14,20),(2094,14,30),(1924,14,31),(44730,14,36),(36726,14,43),(5623,14,46),(0x22c86,17,36),(0x3aa0c,18,37),(0x13e098,18,38),(4469,20,20),(52909,20,30),(928,20,42),(30782,27,32),(1184,28,29),(76412,28,31),(86822,28,36)]
def sqs : List (SquareTerm 13) := [(0x241b473,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x33c4d5,![1,0,-1,-1,1,-1,1,-3,-1,-1,0,4,0]),(0x3a35a9,![0,3,-4,1,0,1,0,-1,1,3,3,-1,-1]),(0xc93ba8,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x86571d,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t7 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N7

namespace W22Vega13.C28.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x1a9238,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x625b8,0x1011110121100,[.raw 2 0x1d5775f 27 0x530012c0c20021c0c18041702161214040f060e080d3217013102]⟩,⟨2,0x1d3504,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x352dcc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨2,0x2735e0,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨14,0x1ce578,0x400100131200,[.raw 5 0x10442108421087a10 25 0x80b02053019260a250a240418041502140a0e0a0a14060515,.raw 4 0xffff1ff1f11ff 27 0x7260207294621231e231b231a231746164611230f03d50d019b15,.diag 8]⟩,⟨770,0x1b240c,0x5111041030021,[.raw 11 0x3e47c8f91f242a7c8f921542a854f93733e4 37 0xe0e0211e3310e2d12a92505a01e07aa1d07aa190cae14039612028a1107aa1003960d1317,.raw 10 0x2c126c9b26f57b049bd5f57d5f9d26c9b 34 0x372501dc231620581d080e580d6e096e0310232f02de260e1804a60c03e00746060c,.diag 220,.diag 220]⟩,⟨360,0x15c0c0,0x6110510403120,[.raw 10 0x1f87e1f8831f87e20c7e20c7e1f8d820c 34 0x4100205d031242d07842502e81e02e81d02e81905881402e812029c1002e80d1315,.diag 225,.raw 9 0x10a379bf54e22170efbc34e108dfc3 46 0x2d2f73231422161e091d12182e101909100f31193001e62e55280f270f260525021f101d041b021906170a06021b,.raw 9 0x13f72b95fdda893967ee59fc49cae5 20 0x4624121d091b0918086e24091b0918121412120a,.diag 115]⟩,⟨2,0x88e10,0x1000110131120,[.raw 2 0x1d5775f 31 0x321021e011c021b031a011702151a14011302120111030f030d3c1b013102,.raw 3 0x49b4924924 14 0x1310126020c020708020a020904]⟩,⟨40,0x2cec00,0x6501401312001,[.diag 10,.raw 6 0x198f7659b59b4f8edb59 47 0x1af3101962f04bf2e072a0d29058a2601c822641e018219461802ca123c1002ac09641b052f0a23021e02140a0a0a,.raw 6 0x274dd4fb9d39dd9e79d3 16 0x530021b021206053114240218041408,.diag 30,.diag 20]⟩]
def pts : List (ProductTerm t15.length) := [(0x94b375,3,13),(0xa7132c,3,15),(0x81156c,3,18),(0x2348ee,3,20),(0x651ba3,3,23),(0x7364d1,3,24),(0x38683c,3,46),(0x4e7dc,7,10),(0x22342c5,9,46),(0xa4d91e4,10,11),(0x29ee4e3,11,38),(0x5410398,11,49),(0x1bae62c,12,24),(0x2510d6d,12,35),(0x3585da1,12,47),(0x3228f91,12,49),(0x1bc618,13,14),(0x21f5e2,13,20),(0x67938,13,43),(0x50238b,13,46),(0x2edc98,17,20),(0x558ca,17,29),(0x734f33,17,49),(70469,18,43),(0x2c7fc4,18,46),(0x2f66c8,18,48),(0x48d66,20,24),(0x5b12b8,20,35),(0x465cff,23,46),(0x161aaf,24,24),(0x7fcd4d,24,46),(0x4d6b4d,30,48),(0x3fa3e0,35,48),(0x19bd51a,3,12),(0xb340b1,9,12),(0x1b5f1b,3,14),(0x50b6c5,3,16),(0x1041d6,3,48),(6510,6,29),(0xb8740,6,48),(0xa4ef9d,6,49),(0x8090f8,9,13),(0x261da,10,14),(0x413194,10,16),(0xa06b3,11,20),(0x5a1df1,11,37),(0x117cfa,12,14),(0x153189,12,22),(0xea40a,12,31),(0x642224,12,40),(0x26550,12,43),(9865,13,13),(52744,13,22),(0x3928c,13,23),(11492,13,24),(0x455c4,13,48),(0x24799e,14,34),(0x91401,14,47),(43920,16,31),(11180,16,36),(0x34ad5f,16,38),(0x226ec4,18,49),(0x285a0,20,30),(0x8f464,20,32),(39170,23,34),(0x77ad3,23,47),(0x19b856,23,48),(0xf1310,32,48),(0x389aa5,46,48),(0x61a21,3,9),(0x262c8,3,41),(98950,3,42),(14850,6,11),(0x2be3a,6,24),(0x320be0,7,12),(35995,7,46),(0x7a1c0,9,10),(0x4608e3,9,20),(65350,9,32),(0x4b4ab,9,48),(0x483933,11,12),(0x18e9b4,11,29),(66722,11,32),(0xb7323e,11,36),(49205,11,45),(18010,11,46),(18577,12,17),(0xc9155,12,18),(0x3dd2d6,12,23),(23125,12,25),(0x4f31a,12,26),(0x85cba,12,27),(12517,12,28),(76638,12,30),(0x5ee219,12,37),(0x51db5,12,46),(0x1ed3c,13,18),(324,13,28),(2168,13,29),(4646,13,42),(1908,14,15),(10174,14,24),(65358,14,35),(19653,14,43),(43863,14,44),(0x25b70,14,46),(0xffe1a,14,49),(20113,16,20),(0x594f8,16,32),(0x3983c,16,37),(97070,16,45),(42405,16,47),(31334,16,49),(74346,17,24),(2404,18,24),(0xce9c8,18,37),(10411,18,44),(0x1cf7f,20,20),(17260,23,24),(10476,24,32),(54116,24,48),(0xb72fb,28,48),(0x193e8,29,30),(3782,29,32),(0x2a3f6,30,49),(955,32,49),(91762,41,48),(0x9bd43,46,49),(0x2bd09,48,49)]
def sqs : List (SquareTerm 13) := [(0xb0c714,![1,0,-2,0,1,0,1,0,0,0,0,0,0]),(0x183f08,![1,3,-2,0,-2,2,1,0,-2,2,-1,-2,1]),(0x108505b,![1,-2,0,0,1,0,1,-2,0,0,-2,1,0]),(7525,![35,20,25,0,-48,-32,35,-3,-32,-48,20,58,-9]),(0x174265,![2,1,-6,0,4,-2,2,0,0,1,3,1,-4]),(0x25f53,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N15

namespace W22Vega13.C28.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x1cc58,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,45864,0x4000130121100,[.raw 4 0x5fff15f1f11ff 36 0x7260a0c0a07063232012d642502ac231420141e781d0a1c140e018a0d640b01c8095519,.diag 10,.diag 10]⟩,⟨2,5964,0x1110410000312,[.raw 2 0x3577fd7 12 0x12f020904012e0224020306,.raw 3 0x29249249a4 12 0x20c02012f01260209020608,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨2,65980,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,20080,0x3000100121100,[.raw 3 0x3db2d964b6 23 0x226030c04053005250a23021e021d060d0a0914070a11,.diag 3]⟩,⟨2,30120,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨2,67476,0x1000100111200,[.raw 2 0x1fdf57f 12 0x126020c04012f0209020606]⟩,⟨6,76824,0x110110301120,[.raw 4 0x88888888868e8 25 0x20302032d0f25061e1e1d1e19061406121e10060d0a033715,.raw 3 0x72793ff64f 19 0x52f0a22041e021d02180210050d032e020304]⟩,⟨20,0x1a130,0x1501401310021,[.raw 3 0x6d8ec71db1 20 0x102d0b291928281d28190a0d05ee03320f011002,.raw 5 0x2b6cf6b32c7b5b6c 23 0xa2e01180110050b08052f05270a22041e021d0a03020d,.raw 3 0x6276c76d89 14 0xa24011d011b011401120a011802,.diag 5]⟩]
def pts : List (ProductTerm t19.length) := [(0x7ebd0,3,16),(0x135583,3,46),(0xc1417,3,49),(0xabeb4,7,20),(0x13ed2c,7,50),(0x52f0d,9,30),(0x2f7b0,11,29),(0x6e613,11,30),(0x107c1e,11,36),(0xaf019,11,38),(6715,11,45),(0x125782,11,50),(0xb9e9c,12,24),(0x11696c,12,35),(55445,12,43),(0x23be0,12,47),(0x20330,13,20),(14582,13,43),(26430,13,46),(80845,13,50),(0x2cf88,14,35),(11772,14,43),(32990,16,38),(7759,16,45),(0x515db,16,47),(3372,18,18),(53618,18,29),(0x55c62,18,38),(10369,18,43),(99746,23,46),(62950,23,50),(26859,24,24),(6641,24,43),(2283,24,45),(0x2ee9b,24,46),(36530,24,50),(86388,29,30),(91425,29,48),(5585,29,50),(0x3121d,31,50),(0xcb27d,36,47),(0x68669,36,50),(0x1db7d,3,50),(15550,7,35),(0x28857,7,47),(17063,9,43),(0x41c1c,11,16),(60430,11,17),(15900,12,34),(0x7a8be,12,38),(0x58b0b,12,46),(33144,13,13),(0x2344c,13,35),(0x24e1e,13,47),(37492,14,25),(2200,14,41),(709,14,42),(5225,14,47),(34608,16,29),(11177,16,30),(2770,16,32),(820,16,35),(22929,18,46),(25215,20,20),(31015,20,47),(1617,23,43),(3974,29,29),(0x7943c,34,36),(0x8fe58,35,36),(2160,3,20),(2315,3,41),(145,7,46),(340,9,16),(6350,9,36),(3,9,41),(3420,11,32),(2605,11,46),(204,13,41),(2635,14,46),(1824,16,16),(1030,16,50),(50,17,18),(6,18,45),(50280,18,50),(12179,20,30),(4,20,41),(22,20,43),(8990,24,38),(50,29,32),(6,31,42),(320,31,46),(215,31,49)]
def sqs : List (SquareTerm 13) := [(0x3feda,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb65c6,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x1d7d1f,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x7c5bf,![0,1,-1,0,0,0,0,0,0,0,1,0,0]),(58750,![1,0,-3,0,-1,3,1,4,0,0,0,-1,-1]),(20050,![1,4,-1,-4,-3,-1,1,-2,0,2,4,1,-4]),(0x1c64c,![2,0,-2,0,1,-1,2,-1,-2,2,0,2,2])]
def scale : ℕ := 1
def width : ℕ := 41
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N19

namespace W22Vega13.C28.N20
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t20
local instance : NeZero t20.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x181cf05c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨14,0x74594d0,0x4000130121100,[.raw 4 0x5fff15f1f11ff 25 0x7260a0c0a0706052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨2,0x25975bcc,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0x667d154,0x110310000112,[.raw 2 0x3577fd7 12 0x12f020904012e0224020306,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨2,0x5f7d1fb4,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12f020c04012802]⟩,⟨4,0x4267c0b0,0x3000100121100,[.raw 3 0x3db2d964b6 23 0x226030c04053005250a23021e021d060d0a0914070a11,.diag 3]⟩,⟨2,0xa0f9a28,0x1001100111200,[.raw 2 0x1f5f57f 12 0x126020c020906012f020604]⟩,⟨2,0x10c4b080,0x1000100111200,[.raw 2 0x1fdf57f 12 0x126020c04012f0209020606]⟩,⟨14,0x8c2649c,0x111041030211,[.raw 5 0x1e842108421084210 12 0x72f07260e090e06080e0c02,.raw 4 0x1111fb1ffff11 25 0x5251423081d0211020e080d280c0a0a0a03051307260a0704,.diag 4]⟩,⟨6,0x1c7b5594,0x1001001310021,[.raw 3 0x4924924d24 25 0x32d0f25061e1e1d1e19061406121e10060d0a033715020302,.raw 3 0x1fcfe79bf9 19 0x32e020304052f0a22041e021d02180210050d]⟩,⟨140,0x218a5d60,0x1511041030021,[.raw 8 0x7272727295727295729595fe72 30 0x70d021c2d072b01af26461e01d21d01d2194614461201d210089a031415,.raw 8 0x487a4848b1ac48b1d4b1b14848 24 0x192e012d0a1d0b0d320c320a32030e4626070d320b640708,.diag 40,.diag 90]⟩,⟨20040,0x17eff440,0x7101601514032,[.raw 16 0x785878588b7c785878588b7c78587858785878588b7c8b7cc6a0 43 0x7d4120201858a2c46ba2a1fa82105a19c1f0fd41c1fa81a0fd41705a19c1601afc8120fd40f0fd40d4117,.raw 14 0x26a673766a69a99fd09a99cdd7f41cddf4adfd09a99cdd 39 0xfd42d03f52b61ed2627921e75b61d75b61927921275b61032f80d0a1303f51402de0d3adb0306,.diag 885,.raw 15 0x4b4a55bd49ea5a52ad49748ab7b63a2ade974949ea93d2ade 56 0x2bfab3201ecaa2f02bec72e09ed2c04822b5a2a0ce32901a7f2201a961f41a81e5eec1701bd92121419232d2d2741d0230cfc140dd60a0a,.raw 16 0x828878c982884e94c428895e78c9828878c98288895e828878c9 29 0x3f31d01951b01951803f3124ecc090a75ca2402de1b02de1803f31408,.diag 6740]⟩,⟨1120,0x3b376000,0x7650410301120,[.raw 10 0x12396659d4dcd25f5325f5325c97f0753 35 0x1f2d0e2b018c1e02b619018c1804b0100c8e03050f462e052d701d16191c0d01fa030c,.raw 11 0x3398dece5d3b39673377cccdd672ce637cdd 48 0x19b3116100401b9c6320cad2b04b12a07b6291f872605a7d82301b3ec202bea1c1fb41a76861918f6164a9c1201ff19,.raw 11 0x4008010029b72a8010020040080100200400 18 0x2b6240201fa24381d381b3818381438120c,.diag 670,.diag 360,.diag 980]⟩,⟨118,0x2176f2c8,0x300100111200,[.raw 7 0x7b6befd85f7ec2850befdfb 33 0x3b26460b040196311930322e032d032b32253224580e1e0d320a640701fa060519,.diag 70]⟩,⟨20,0x4fce2d0,0x110310201110,[.raw 5 0x1c18f8845f9c42077 21 0xa2f1422081e041d011804101403030f0a2e011804,.raw 6 0x1e8e37b27a379e79e8e3 14 0x118020a24011d011b011401120a]⟩,⟨2,0x70e3518,0x111011000211,[.raw 2 0x3575ff5 12 0x12f02090206060126020c04]⟩,⟨2,0x1036e1c,0x1001001310021,[.raw 3 0x4924924d24 9 0x12d01291905020302,.raw 2 0x1f7dd7d 10 0x12e0203040132020a04]⟩]
def pts : List (ProductTerm t20.length) := [(0x14623606,3,13),(0xa62fe11f,3,15),(0x2777ae7f,3,18),(0x177622f36,3,23),(0x1595d03b,3,28),(0x9f4f555d,3,46),(0x185985fcc,3,49),(0x5b8a6640,6,9),(0x2498f1bb4,6,11),(0x6be22974,6,29),(0x1673954c8,7,10),(0xb43e0c88,7,20),(0x2772d225,7,46),(0x711455d4,9,36),(0x16e2d1c06,10,50),(0xf0421c24,11,32),(0x41fa49548,11,38),(0x18f12b02,11,43),(0x1d1aaff64,12,24),(0x6ab36127e,12,35),(0x2987b58dc,12,37),(0x128ef83e,12,43),(0x37c80870a,12,47),(0x892e1c22,12,50),(0x16946e0,13,20),(0x7cd4f68,13,29),(0x769682a,13,43),(0x2db2b326,13,46),(0x32ca768,14,43),(0x42b75254,16,37),(0x7498212,16,45),(0x2609dc2,18,43),(0x2de7534,20,24),(0x66764083,23,46),(0x2fac2c2,24,43),(0x4f650ca8,24,46),(0x10b9cf64,29,30),(0x1b06758a,31,35),(0xdc4b19be,35,36),(0x957a0fe,45,49),(0xe1439bd0,46,50),(0x4c9960,49,50),(0x78aa300,3,3),(0x1b9a90a0,7,12),(0x571e708,3,14),(0xc970842,3,16),(0xe80d0a1c,3,35),(0x116ed0,9,29),(0xad1225d4,11,36),(0x3e7192e,13,49),(0x15997b30,16,38),(0xcbfcde8,18,37),(0xf658ec,18,38),(0x5bfb53,18,46),(90932,20,45),(0x82a6c2,23,43),(0x5c4f7c,24,36),(0xbfe2fa8,24,38),(0xb454644,3,5),(0x2ade527,3,6),(0x12e393ee,3,7),(0xb6410a8,3,9),(0x38a0609,3,10),(0x2a4f8e3,3,11),(0x46b7384,3,12),(0x19f94f02,3,17),(0x4fe6589,3,20),(0x532930c,3,21),(0x16bb83ae,3,22),(0xc436ce2,3,24),(0x200613f8,3,25),(0x15fc8b0,3,26),(0x7adc05,3,30),(0xc7f379,3,32),(0x44179,3,33),(0x39397c5,3,34),(0x110b405,3,40),(0xfede5ed,3,41),(0x402f33,3,42),(0x4c62ce,3,44),(0x1bf6cc0,3,48),(0x1b1d4,6,18),(0x13dfb2,6,48),(0x3a4c920,7,43),(0x56153e6,7,49),(0x8404180,9,32),(0x27a720c,10,13),(0x1a0c6d8,10,14),(0xc165c4,10,24),(0x3e89ed4,11,29),(0x1a6913f,11,46),(0x2c4d7fc,12,25),(0x4ccd662,13,48),(0x1f2ee7c,14,32),(0x4356b9e,14,35),(0x721e8,16,24),(0x82826c,17,29),(0x41b888,20,50),(0x34a2e34,30,48),(0x84e9c67,37,49),(0xce6d5,38,49),(19000,38,50),(29420,43,50)]
def sqs : List (SquareTerm 13) := [(0x66542674,![1,0,1,0,-1,-1,1,-2,0,0,0,2,-1]),(0x28550,![256,24,-278,0,83,-115,256,28,-131,91,84,2,24]),(0x7e3e462,![2,-2,5,0,1,-4,2,-6,-1,-8,-6,7,-2]),(0x1d682,![244,151,-338,0,-30,-46,244,-186,41,145,189,256,-243]),(0x1a08bcda,![1,2,3,0,-4,-2,1,1,-3,1,2,1,1]),(0x29ac174,![3,10,15,0,-16,-10,3,4,-13,4,6,5,5]),(0x321c2,![121,23,-115,0,102,-27,121,-52,-173,131,-185,-68,256]),(0x18df1250,![1,-4,0,0,0,1,1,2,0,-2,0,0,0]),(0x2b029786,![1,-1,-1,0,2,-2,1,-2,0,-2,1,4,-2]),(0x1cf800e,![6,-3,-9,1,10,-7,6,-8,1,-7,3,16,-6]),(0x21d647c,![0,6,-5,2,-6,-3,0,16,-2,-2,22,0,-9]),(40350,![256,74,-191,-193,-52,-58,256,7,-243,254,16,-61,220]),(0x74cb072,![0,0,0,1,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 54
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t20 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N20

namespace W22Vega13.C28.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x94c9390,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨18,0x15d66c80,0x4003100111200,[.raw 5 0xfce5e7ce4e73e739 15 0x9260a0c0a0906012c0a1e120e0507,.diag 10,.diag 10]⟩,⟨90,0x5a9e82c,0x1050410131120,[.raw 7 0x3b9f16293773ddd976ee7cf 53 0x2c531048d30089a2f242d4c2b022901961f018c1d028e1b029818018c1405f81002d40d461b05300a2514230220020e060d0a0b0e,.raw 7 0x1cb162c583960e583872c58 29 0x1e31142f46254623081e081914180817240f160e0c0d1e0303190c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10]⟩,⟨780,0x7e7caa0,0x7106501413002,[.raw 11 0x3887112d1c4388968e21c43887112d25a694 20 0x3c1202362c182a01962701f01f01f0163c0e050d,.diag 495,.raw 11 0x5666811762eb408bad03263408bb1762eb40 53 0x56dc31742d07cb2c032b3a9a2339842234e81e12ae1c2be01b09881909a61822ba1201a1dc0b01961b692e029d2339142a10370c0a,.raw 11 0x3b27651d5d96be8eaec9d93b27651d63abb2 15 0x271202038624271d271b271827140a,.diag 495,.diag 230]⟩,⟨6960,0x8a97b00,0x1610510403112,[.raw 11 0x4008010017bd09c890020040080100200400 38 0x3962c3a2b01ae2a0baa260ca7240dcc1f04c41c12901612901209880e051502892404c40704,.diag 3975,.raw 13 0x2112209157051963108e9b3a83d416dd11548aba6c 61 0xb2d17a923741807fd106e0f02f30e01e20d140b1020e83163e73017b82e03ff2c01a42b039a2a41d02816d42625f2230ce81c09b01b03e01828160a1b,.raw 12 0x857b2c613e79b2c613b2c857857857613613b2c 30 0x79fa2409c71d05831b09c71809c71401b312040d01911b02851206cd0906,.diag 5675]⟩,⟨80,0xaec9500,0x5141301010021,[.raw 7 0x50517ca3ca0a3228c943228 42 0x1af316430042d0b2b501d6e186e0e280d04a60b02de030a151e310a2508160c10040e040d0f0a280310,.raw 7 0x44611226cb0c22308962230 16 0x1424041d0412061424041b0418041408,.diag 5,.diag 20]⟩]
def pts : List (ProductTerm t17.length) := [(0x28f690aa,3,15),(0x30734dc8,3,27),(0x2fea4e5a,3,29),(0x13fc4d421,7,10),(0x19cef31,7,14),(0x195191fa,9,20),(0x154d403,9,43),(0x11513a3d3,10,11),(0xd9d650c7,11,12),(0x1f4f67b5,11,14),(0xcfb97f0,11,20),(0x1d1092c2,11,29),(0x1cbce0758,11,36),(0x464302c4,11,38),(0x4b96bea,12,37),(0x4c7f5d4,12,43),(0x97c4a36e,12,48),(0x46a86c0,13,18),(0x42bf22c,13,22),(0x11c2c1a4,13,24),(0x16ac447,13,43),(0x60387ee,14,14),(0x1575633,14,43),(0x1d924d08,16,37),(0x372c02b8,18,35),(0x1759ff8a,18,37),(0x5f397d3,18,49),(0xf19767f,20,49),(0xcf562e5,24,24),(0xbab6c87,24,37),(0xc5d6b1,24,43),(0x248ce0f,24,46),(0x12cc8d6,24,47),(0x2870a773,24,49),(0x22265f9f,27,49),(0x2c1a26,28,31),(0x6bc3760,29,38),(0x21f6b71a,29,49),(0xd56461a,36,37),(0x431910d9,7,12),(0x3ddca8e2,9,12),(0x3ddc2c,3,13),(0x2781afc,3,14),(0x234c69a,3,16),(0x172da2be,3,24),(0x5651851e,3,36),(0x74ec328,7,20),(0x211b848,7,22),(0x6e62b71,7,28),(0x1a6e6dbb,9,49),(0xdf06bf0,10,31),(0x2e2f8870,11,16),(0x4cda29,11,18),(0x28699cec,11,31),(0x1dc30864,12,24),(0x18c5624,13,14),(0x314df72,13,38),(0x349791,13,48),(0x74ba09,14,18),(0x176ac48,14,49),(0x6afdc90,16,38),(0x14ca8e9e,16,49),(14382,18,43),(0x2a0791,18,44),(0x9399c80,20,34),(0x36e811e,22,24),(0x12cac2,23,49),(0x158b40a6,24,35),(0x192b7d6,28,29),(0x148487e4,31,36),(0x28b67b,36,44),(0xaee264,3,7),(0x9e4666,3,8),(0x63e3090,3,11),(0x2fa99f3,7,18),(0x97ea300,8,49),(0x5b0a3a,9,13),(0x414830,9,16),(0x33ec3,11,28),(0x3b70756,11,32),(0x11e081,11,42),(0x127b842,11,47),(0x1c55474c,11,49),(0x1738fb5,12,49),(0x1da05e,13,49),(0x45fc51,14,23),(0x11938cb,16,48),(3916,20,24),(0xaf18c,20,43),(0x5914f8,20,48),(0x2526dc,24,34),(0x1c6aac,24,48),(0x214832,27,31),(0x11a612,29,31),(0x17013a0,36,49)]
def sqs : List (SquareTerm 13) := [(0x3da5acfc,![1,0,-1,0,0,0,1,0,0,0,0,-1,0]),(0x20c69781,![1,-1,0,0,0,0,1,0,0,0,-1,0,0]),(0x47d4f89,![3,-1,1,0,-3,0,3,1,2,-2,-1,2,-4]),(0x870ee89,![1,-1,1,0,-1,0,1,1,-1,4,-1,-1,2]),(0x23b95,![6,-147,-116,1,256,1,6,-140,75,54,-147,-25,-74]),(0x8270765,![4,1,-2,-3,0,-3,4,-2,-2,4,1,3,-2]),(0x33e7418,![0,0,-1,1,0,1,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 52
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t17 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N17

namespace W22Vega13.C28.N21
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t21
local instance : NeZero t21.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0xc606a51cc88,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x21e731a457d8,0x1111011000211,[.raw 2 0x1575ff5 28 0x12a05210a1f051b051a0a1605150f11050f2a0e140d019b17012602]⟩,⟨2,0x4006110cab0,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨18,0x118221328aac,0x4300100111200,[.raw 5 0xf7e727ce4e73e739 17 0x9260a0c0a0b061930012c19271c0e0509,.diag 10,.diag 10]⟩,⟨50,0xba20df7a160,0x7060510431120,[.raw 7 0x3b952a531772914f44ef1ca 32 0x53214300a2f0a2e012b1423061f06180e10020e0215012d0526061d0c0d0209,.raw 5 0x18c131826318c1098 21 0x12d012c1e271e260a200a18020e200d0311041202,.raw 7 0x3c82f1e4179079c682f1e41 44 0x114010e04292b6f2a14da2629b42310822203cc20039a1e08d61c321a0bf019039a1205bc10039a0f039a1b,.raw 6 0x1c9a6aff72671c71c9a6 19 0xf240218041424051d051b011805140512020d,.diag 25,.diag 30]⟩,⟨90,0x118c52c1b868,0x1650410131120,[.raw 7 0x3b8b16293773ddd976ee7cf 42 0x2f73002ac2f0d2d1b2b01c824281d781b5a1802c010140e01820d191705300a2514230220020e060d0c,.raw 7 0x1cb162c583960e583872c58 22 0xf260f251e230618060f060d1e0c1e071e06120c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10,.diag 10]⟩,⟨4,0x4a8a387a2d0,0x4000130121100,[.raw 3 0x3db27964b6 25 0x226030c030706053005250a23041d020e040d0a0b0a0a0a11,.diag 3,.diag 3]⟩,⟨2,0x56b7a31d9a0,0x1110510403112,[.raw 3 0x4916924924 10 0x132012e020906022402,.raw 3 0x2924924d24 8 0x20c020132013004,.raw 2 0x35d7f57 8 0x127020b04012e02,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨4,0x19f6f1fbe800,0x4003100111200,[.raw 3 0x5d9ad925b6 27 0x226010c03090605320525282414230220100e020d0a070a061413,.diag 3,.diag 1]⟩,⟨24,0xc3ba6264240,0x1001401312001,[.raw 4 0x4cc44c444cccc 8 0x8320c2f04043202,.raw 6 0x18a2866fa18c18a28a10 31 0x4320c2e0124062d30012d50220e1e061d081b1810060f140b140a32070a17,.raw 2 0x2a7aaaa 17 0x3724061d061b061806140612050d012402]⟩,⟨2,0x14308fff660c,0x1000100111200,[.raw 2 0x1fdf57f 21 0x126020c040532053005260a23041b040e020d0f0f]⟩,⟨250,0xf0504abdc28,0x7651401310021,[.raw 8 0x2f61a72593d939d939d9d9d939 50 0x2932f092d0b2b461d1418140e5a0d02ac0c02de0b051364326430042d012b01af271926322401c8230a1e281001fa070517,.raw 7 0x641593264c82b20ac99320a 32 0x7cf2e2b2c182a2c2908cc261ac82304f61e01f0120f9e0b07e8002315121402,.raw 8 0x8080803ac68080808080808080 16 0x71d071b0718071407126e080c462402,.diag 50,.diag 210,.diag 170]⟩,⟨45880,0x410fa516300,0x6110510403120,[.raw 17 0xde18800040001349100008000400020001000080004000366710000 37 0x43e80c01cbb8090448d43002f42d02f42b21f4250187d02443e8230dc81e1d88102ad00d12,.raw 17 0x104977db4beda6092f04977db4c125e092f0497d750beda5f6d2fb69 12 0x997320209972f02d48a0304,.raw 16 0x6159280b280bcab3a1ff29e1d215d3ebdd1929e129e1280bdb43 60 0x37bc3240d330018e2d0181a62302fa1439d2100aae0f0ee20e0b8c0d12b80b03d60a1604b3d630029ec32e18b12c16c62a09972649ea2412ae07050f,.raw 16 0x811a82f082f0f00ab306811a82f0811a77ec811a811a82f082f0 30 0x1f09e2403d61d04b4180608931d0be91b07b5180be9140be9127a84090c,.diag 38010]⟩,⟨19150,0x30c120442c0,0x6101501413002,[.raw 16 0x676276e08db076e076e08db076e076e076e076e08db08db0c1ae 40 0x990121efe0c040383a73202caa33036a32c1fbb2a39842701b6c01f16e81b01b6c01616e8151913,.raw 15 0x79768af115e1d443a888af0ea21d443a88a2b115e22bc4578 17 0x33ff323ef7300416e8320bf02f7dee0c06,.raw 15 0x3d0b4e573f0682bb3298acec86f8c0b21bb563159e7e0a72b 55 0x1dd32e702c6d2a0aad2626cc24028e2304b01e51960b14da071229e6327fac306b2d019e2b02b7dc233cbc140cac1008ae0d67c20a0513,.raw 16 0x827e7716827e58dac0d68cd87716827e7716827e8cd8827e7716 27 0x4c81d361b361804c8123aae090a67fe2404921b04921804c81408,.diag 1286]⟩,⟨2160,0x5bf372eb700,0x1110610504132,[.raw 7 0x64c99320ac990564142b264 39 0x46962c25ea2a0ca72864992604f62102f5ae1f04f61a02f5ae1602f5ae1204f60f02c015120d02,.raw 13 0xa068004002001000800400200100080040030e1000 37 0xbfa0c020dbd3219e43001842d3f2b5a290ca727048d2501d21e04f60d18ce0b089a090517,.raw 12 0x8e171f71f8e18e171f8e18e18e1f8f71f71f71f 11 0x1e1320201e12f0dae0304,.raw 12 0x7854a14a1ab480c4a1b4fa55c173a74fb4a1d11 54 0x39f3207fc300d2d0b8c2302b62205de10018e0e240d058a0b058a0a058a0702170ca730158c2e6c2c3f2a01e12606872402d41b050f,.raw 11 0x5387c8f923ff817c8f929c31ca70f91f23e4 20 0x5b7246c1d441b6c1808038124281b6c146c1208]⟩,⟨7310,0x24cc10ed9724,0x6101501413002,[.raw 14 0x1d98766239c7661d988e71d987661d98766239c8e73a26 32 0x2b4120277f72c3ee92a04f49a1f398e1a04bb8c1601f39a12029dc60a01a00f,.raw 11 0x149d6fadca4949d6e524a4949d6fadf5beb7 11 0x1790321cc72f0405b73202,.raw 14 0x1b46537a65e9659d3090e1a4cc741a4cb18a43899794de 58 0x1fa303ab32e0f2d01a42c01cc2a07e8266b842422e22301962001af800b1bac07051704f1320aa8300b2d04882714d02304c2146e0d04a60a10,.raw 14 0x21967232196450b6368ef1c8c8659c8c865a3bc8659c8c 27 0x2821d01941b01941802821210e6090a24fa246e1b6e1802821408,.diag 5770]⟩,⟨4620,0x874c6a5d190,0x1110610504132,[.raw 6 0x2cb2cb0eb2c3ac38eb2c 48 0x55c63167842c34962a43fc2855c6240a8a2103eec41f118e1e0a8a1a03eec416118e1503ffd2120a8a0f01d71b060d02,.raw 14 0xf3e80020008002000800200080020008002000c832000 37 0x21c20c0202c08f3202cd81300da92d422b0db4290f852506821e05941005940d1e8a091415,.raw 14 0x20877de5f79821e0877de6087821e087c615f797de5f79 11 0x187320210ff3212862f04,.raw 13 0x1591415a0af00ea79406e4a6df38072fda0ad057a37 49 0x4bf3206d730172d0b8c2201e21e03d41008fe0b08fe0a099c071206b9304ec22e3c2c032b212a0a94241e2004b01b0511,.raw 13 0x11987a53d2a0d9e187b43d2a33106c8cc3da1e94f4a 25 0x4b0243c1d701b36180804b024341d3a187014701212cc080c]⟩,⟨4,0x29325951130,0x1111031020011,[.raw 3 0x2496ab6d92 25 0x52f05250a23041d020e040d140c0a0b0a0a0a130226030704,.diag 1]⟩]
def pts : List (ProductTerm t21.length) := [(0x2d51275835450,7,10),(0x15d35d99411ba,7,12),(0x18dce5ed5b590,10,11),(0x78cf2bb43868,10,13),(0x2785b52c8b68,10,36),(0x341f4c60d1600,11,36),(0xc4b39eb40138,11,37),(0x18eb161095fa4,11,38),(0x386f4896d2b0,12,13),(0x16253106b9038,12,35),(0x16fb2e5ec0dc,12,43),(0x1310ac054e3c,12,44),(0x11d82769bbf74,12,50),(0x25aa05a02790,13,34),(0x14c1a61d928,13,42),(0x551046a879c,13,43),(0xf3ed156010c,13,46),(0x50079f9d272d,13,50),(0xd5e881cf9c8,14,18),(0x2d8ee3f2478,14,43),(0x7438d015af18,15,36),(0x899dd3dda78e,15,48),(0x93c5112e23df,15,50),(0x3a9d2f999510,16,38),(0x14423f0dc8a8,18,35),(0x3d4ad6367398,18,37),(0x634adc6870ec,18,46),(0x352d7394f8fc,18,48),(0x3e9676ebed4d,18,50),(0x26bb1d109f0,20,43),(0x1ed53436030f,20,48),(0xeafc0ebe488,23,46),(0x32c72cea238,24,43),(0xad5af06b120c,24,46),(0x327f11698b45,24,47),(0x19a0a2980d30,28,36),(0x189959524080,29,35),(0xabd9a8a15d5b,29,48),(0x3cf2c1ccaac9,36,50),(0x705007ba33c,12,24),(0x170fd22e15848,12,34),(0x192c71eb0bc,12,45),(0x183a71beab7c0,12,48),(0x3d414e794,16,43),(0x280708fa0,18,45),(0xb0bc6bb524,29,50),(0x8490efbe118,34,36),(0x24b7d3f3c6cc,3,11),(0xc68fbabf44d,8,48),(0x547f1ce7d884,11,47),(0x14aa93c1501b,14,48),(0x922454c9f08,24,35),(0x9c829d4f51d,24,50),(0xc0eaed461fb,28,48),(0x2c38c476757a,3,24),(0x6f825320b8,7,20),(0x5151388f5b8,7,34),(0x21d52ad48c,7,42),(0x1d5268568bf,7,50),(0x1f002fa84f5,8,50),(0x265d03b56398,9,48),(0x2604f8ad1e1b,10,48),(0xbcc627fa5,10,50),(0x27ac0f6fd374,11,12),(0x3dc02ce90c0,11,48),(0x8a05d13eec5,11,50),(0x1b5824c79eb,14,50),(0xae199d3c,16,45),(0x5f9d1af9660,16,48),(0x1bca1ad144e,16,50),(0x5ee9c2438,20,45),(0xe87fdddb,20,50),(0x1f7f9e5cb0c,23,50),(0x41df07bf8ab,24,48),(0x7989f286cd0,27,48),(0x807e0783e,27,50),(0x2bbd7e802c,29,46),(0x6d398f6a740,36,48)]
def sqs : List (SquareTerm 13) := [(0x19ff961018,![64,-21,-38,-35,30,-35,64,-20,-37,48,-21,12,54]),(0x3621d8961a74,![2,1,-2,-1,0,-1,2,-3,1,-3,1,4,-3]),(0x19b2e2d30,![31,11,-23,-21,2,-21,31,-48,10,-40,11,64,-44]),(0x25345d3c6c,![64,21,-13,-20,-52,-20,64,-14,-15,22,21,25,-51]),(0x8a6724c2450,![8,0,-2,-4,-2,-4,8,-2,-2,1,0,5,-3]),(0x8bd64c1514,![3,-6,-15,2,16,2,3,-7,10,-9,-6,-4,-7]),(0x3495690ca5c,![2,2,0,3,-7,3,2,8,-8,16,2,-13,3]),(0x90628decd8,![16,-13,-14,-3,14,-3,16,-2,-4,4,-13,-4,-2]),(0x16b26986aec,![11,5,3,-3,-16,-3,11,-1,-2,-1,5,10,-14]),(0x33d844c7a2a4,![0,1,1,-1,-1,-1,0,-1,0,-1,1,2,0]),(0xff7836c5e0,![9,0,5,-6,-8,-6,9,2,-14,16,0,2,10])]
def scale : ℕ := 1
def width : ℕ := 69
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t21 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N21

namespace W22Vega13.C28.N25
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t25
local instance : NeZero t25.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x1e81a054,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x294cf77c,0x1111011000211,[.raw 2 0x1575ff5 28 0x12905210a1f051c0a1a051505140a11050f3e0e050d019b17012602]⟩,⟨2,0x18404ff0,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xce23348,0x1001001210001,[.raw 2 0x1f7ddfd 19 0x12e02053405260a22041e021d04100a07140f]⟩,⟨330,0x1b5a5418,0x7651401030021,[.raw 9 0xfa5fd650f59c0a1f024bc0e07a287 47 0x187324b30032b018725101d1e0e360d02b40b02113233642f042d082b01eb2764233c1e3c144c105f0c01c8070517,.raw 10 0x20c7e1f87e1f8831f8833428320c7e1f8 39 0x41d0241e93002d12d02d12c01952911a22111a22011a21a05d01911a2181ffa0f2bcc0d01b417,.raw 8 0x985c5c5cd4985c989898985c5c 20 0x1d224211d211b091821142112020d3c240c1804,.diag 120,.diag 274,.diag 135]⟩,⟨80,0x18381900,0x5004110131200,[.raw 8 0x4b8c8c826e788c787878c88c8c 43 0xa2404182d0c060fb73407b63008812e4f2d512c19b2260eec2306962003ae1e06aa1b46180cfc0e01b419,.raw 7 0x61b9730aa41710704082e5c 37 0x372605250a230220018207020b193205310a2f1e2514230c1d040e0c0d3c0c3c0b3c0a0217,.diag 5,.diag 60]⟩,⟨2,0x128f7e00,0x4110110301120,[.raw 2 0x15f7f5d 11 0x133021930012d01291907,.raw 2 0x35d7f57 19 0x53405260a22041e021d04100a07140f012e02,.raw 2 0x3f5d5ff 6 0x13202013302]⟩,⟨170,0x1df49ff8,0x8760510431120,[.raw 8 0x6d9595953b6d9513bd3b6defbd 45 0x8b33004bf2f4b2e0e2d342b152a642303c21e018c1902841801be1601be1206be10321b012d1425081d120d08,.raw 6 0x34d02d340b4d34d020b4 33 0x5bc30442d572c048d2703902001be1e03901801be1402980f08b80d28150a1202,.raw 9 0xf08c461e0f07846334f0783c23118 33 0x8180201a42b01ef2a0adf2655c6230eb02012d61c01c81a12d61912d61001cd13,.raw 9 0x100804025182804020100804020100 17 0x2824025a24111d111b111811141112020d,.diag 90,.diag 40,.raw 8 0xe46c6c94946c9494946c6c6c6c 10 0x1433320c041432500c04]⟩,⟨8710,0x1fa728fc,0x6101501413002,[.raw 14 0x1ba86ea26846ea1ba89a11ba86ea1ba86ea26849a13dae 43 0x4ac12022cbf2c17842a43290abc2101e18a1f059e1c0abc1a059e1701e18a1607f212059e0f059e0e3219,.raw 13 0x7863c31e1b0f587a3c361eb0f587ac3d1e18f0c786 11 0x10fa332292030410fa3002,.raw 14 0x28135c568d1917580f91c5701d29d80f8f1e471a345715 61 0x37a33021e52e02992c028a2a15f02649b8243c94230c841f01b1ac0b2be0070515129532112d442b05a325018efc231adc1407b61003b80d2be00a0513,.raw 14 0x20aa712a1b83bbbd429861c4a82a9b3c82aa61886e1c4a 25 0x2961d361802961218ce09082eaa2402961b01e01802961408,.raw 14 0x3518a1c28705e41790a1c17905e41790a1c2870a1c2870 14 0x10f03208fe0c0410f03319a80c04]⟩,⟨80,0x1acca500,0x6541301010021,[.raw 7 0x458b749bbe24e793e3c78b5 42 0x6e324b30022d032b1925141d0a0e1e0d780b05135533012d012b3c2732230a1e0a181010320732030515,.raw 6 0x2852853ca14a14a28a14 16 0x1424041d041b041804120a1424041404,.diag 20,.diag 64,.raw 6 0x3b3cfc713f1c713cf3cf 10 0x1133240c0411320a0c04]⟩,⟨2,0x2ff109c,0x1110510403112,[.raw 3 0x4916924924 8 0x134012e04022402,.raw 2 0x15f7fd5 6 0x13302013002,.raw 2 0x35d7f57 8 0x127020b04012e02,.raw 2 0x1fdd5ff 8 0x132022404013402]⟩,⟨16,0x277e6f00,0x4003100111200,[.raw 5 0x15bdda9be5293def7 27 0x434053202310826080525282414230220100e020d0a070a060511,.raw 4 0x2eee2e222eeee 8 0x632040904063402,.raw 5 0x195aeb55d6b55ad6b 10 0x533020c040532040c04]⟩,⟨2,0x1d8dc588,0x1110010403112,[.raw 2 0x1f7d5ff 8 0x12e020134022404,.raw 2 0x15f7fd5 6 0x13302013002,.raw 2 0x35d7f57 19 0x53405260a22041e021d04100a07140f012e02]⟩,⟨1260,0xd57b450,0x1760510141320,[.raw 11 0x389943285fb9db71343dddd5f712e266ecdd 41 0x5f3202b130192f062d122b301f301d681801c010480e3c0d163730032b5f2501f0233820160e5e0d0e,.raw 12 0x7e08308307e07e07e08307e07e07e0ccc830830 25 0x101802582b082a03902301a02106f02007c00e04d79c02410f,.raw 11 0x221ad35a69bd374434dcf7d37442886b4d69 31 0x1823202bb2503a42354187e0f2a0d01a00c03a40703a40612193301a81d04,.raw 11 0x400801002b47848010020040080100200400 18 0x2e82402241d241b241824142412049c080c,.diag 60,.diag 60]⟩,⟨8710,0x242cc120,0x6101501413002,[.raw 14 0x1ba86ea26846ea1ba89a11ba86ea1ba86ea26849a13dae 35 0x4ac1202018ef32c4aed2a05ecc21f35c21c44861a05a8bc16028bca0c48d40a01a011,.raw 13 0x7863c31e1b0f587a3c361eb0f587ac3d1e18f0c786 11 0x2283331189300410fa3002,.raw 14 0x28135c568d1917580f91c5701d29d80f8f1e471a345715 61 0x37a33021e52e02992c028a2a15f02649b8243c94230c841f01b1ac0b2be0070515129532112d442b05a325018efc231adc1407b61003b80d2be00a0513,.raw 15 0x46d16c46ee45a8ae3697fe309c6368c1637506ffc5dc8b623 28 0xca73402961d3618029612080ca7322eaa2402961b01e0180296140a,.raw 13 0x1ef1f4bfa5c2d2169f4b85a42d2169f4bfa5fd2fe97 13 0x1d973208fe0c041d97335a0c04]⟩,⟨26,0x5ef89080,0x3000100111200,[.raw 5 0x9ef7a3ef4631f7bd 36 0xd26140c0401e134019630022d082c02ac2332203c1e01961b1e19141802980e280d4b19,.diag 20]⟩]
def pts : List (ProductTerm t25.length) := [(0x41a591e6,6,18),(0x63242a4e0,7,10),(0x68840a112,10,11),(0x31bc5274,10,13),(0x44f8ffa68,10,36),(0xe775d76f6,11,36),(0x124369424,11,37),(0x1c5595012,11,38),(0x2257611e1,11,48),(0x17de9632,13,34),(0x4e9b4d2,13,42),(0x75f75c7,13,43),(0x117f81d,13,44),(0x71c2ffa,14,43),(0x13e827d01,15,48),(0x3f1545c,16,43),(0x6bf5f162,16,48),(0x12c2e847a,18,35),(0x9f66f013,18,37),(0x165b12f9,18,46),(0x1f50994,20,43),(0x8abdfc1a,24,35),(0x5fcf66f,24,43),(0xd63e09aa,24,46),(0x26db92cc,24,48),(0x42da4699,27,48),(0x1d2a306,28,31),(0x5759e3d4,28,36),(0xd530ef6c,29,48),(0x17116860a,34,51),(0x10246b55e,35,50),(0x14dd76a27,37,50),(0x91b3b04,43,50),(0x49e83b9,45,51),(0x193485f2a,48,50),(0x16d401577,51,52),(0x32dfdacc,7,20),(0xaf954c,7,50),(0x163bda1,11,43),(0x2ba1e9de,14,48),(0x2e42eb0,16,37),(0x12b7d704,18,48),(0xb5558c0,44,51),(0x381b7aa2,3,24),(0x58ab06,6,52),(0xc07220,10,23),(0x1cbafff6,10,31),(0x64ff0536,11,51),(0xd5920,14,16),(0x24e4d28,16,31),(0x47660,18,32),(0x285dfa4,27,51),(0x3620040,29,36),(0x6f8f2dc,29,51),(0x1aa54ef1,31,50),(0xa7ffe0e,35,49),(0x39c2169f,36,48),(0x4f501a,36,52),(0x1a866cb,41,51),(0x3ca8a37,43,51),(0x8b3cb55,46,52),(0x1012f5486,3,11),(0xd205ae,3,14),(0x868674,3,15),(0x163388,3,16),(0xa0f73fc,3,27),(0x3afd480e,3,29),(0x9e4d01,3,50),(0x17484fd4,3,52),(0x26aad4a,7,12),(0x2ed01edd,7,51),(0x55c5c60d,8,48),(0x39c2ebe,9,35),(0x192245f,9,37),(0x154a1d9,9,43),(20650,9,46),(0x16e18b9,9,48),(0xa7c7af8,9,51),(0x4dee66,10,18),(0x37cd28,10,29),(0x57e28e,11,31),(0x144e70,11,47),(0x23fe0528,12,35),(0x2c9cdc4,12,37),(0x9c9122,12,38),(0xedb3d94,12,43),(0x2c5031,12,44),(0x3451a440,12,48),(0x2c64da,12,52),(0xb56c78,13,20),(0x37f17e,13,22),(0x2e5762,13,28),(0x4de8006,13,51),(0x28b84c,14,34),(0x1435d4,14,36),(0x537618,14,38),(0x74f5e,20,35),(0x114930,20,37),(0x5415beb,20,48),(0x266119,20,51),(20515,23,44),(0x1a4df2,23,46),(0x15b549,24,37),(0x5784a91,24,51),(0x21f79c,25,51),(0x545d57,28,48),(0x49dac,29,31),(0x665b8,29,32),(0x67ac6,30,51),(0xcc07a89,35,51),(0x6424f9,35,52),(0x4b4c05,37,49),(0x7856dd,37,51),(0x1001b7,37,52),(0x391250,38,50),(0x194c5315,38,51),(0x832944,39,51),(0x5f209,42,51),(0x2bd1f7f,43,49),(0x25f8b1,43,52),(0x1e7a47,44,50),(0x541145,47,52),(0x914455,48,49),(0x4737aad,48,51),(0x1b2ee7,50,52)]
def sqs : List (SquareTerm 13) := [(0x1566ad9a,![6,-2,-4,0,3,-2,4,-1,-7,8,-2,-1,6]),(0x5337f098,![2,0,0,-2,-3,0,4,-2,1,0,0,4,-3]),(0x2e6ef716,![2,-1,0,0,-1,0,2,2,-1,2,-1,-2,1]),(0x1ca98,![197,-195,-160,20,300,-88,89,-115,8,-129,-195,81,47]),(0x4906272,![8,2,2,-6,-12,-2,12,4,-11,16,2,-2,1]),(0x525d186,![13,5,-11,-2,4,-8,7,-8,1,-6,5,10,-16]),(0x30b5ef2,![2,-16,-9,-8,13,4,14,-11,5,5,-16,-2,8]),(0x41ae42,![12,2,-15,34,-9,18,-4,36,-21,41,2,-64,9]),(0x3ac0d2,![62,-4,-34,-24,-6,-20,66,-20,-20,32,-4,11,-18]),(0x38b9ae,![8,43,24,6,-60,-8,-6,17,-12,-1,43,17,-34])]
def scale : ℕ := 1
def width : ℕ := 55
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t25 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N25

namespace W22Vega13.C28.N26
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t26
local instance : NeZero t26.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨14,0xfc6c48,0x3000100111200,[.raw 4 0x5fff1ff111fff 25 0x7260a0c0405310530052514230220081b080e020d0a070513,.diag 10]⟩,⟨2,0x591550,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨130,0x40b9ec,0x7601501413002,[.raw 8 0x6c6c9e6c6c9e6c6c6c6c9e9eee 17 0xa1202092c042a1927281f28160a0e050d,.raw 8 0x999999676799676767e9999999 8 0x1930021933500304,.raw 7 0x4b83bd199a267e99a3477bd 62 0x10ff340191f33006ad2c07c82a339623129a2010aa1e129a191cb81811a2120a9e11019efe0b33960706b91b0f33032b0f2701fa230a14221001960a050f,.raw 8 0x8668865eeaa468866886a48668 16 0x61d06120a09064624061b0618061408,.diag 126,.raw 7 0x6b2a575eb2baf5eb2a54a95 8 0x2b332c0c042b3202]⟩,⟨8,0x9eb980,0x4111031020011,[.raw 4 0x77719d199ff77 27 0xf32053005250a23041d020e040d0a0b0a0a051303330426060706,.diag 2,.raw 4 0xd55bb5bbb5555 8 0x333020332020c04]⟩,⟨2,0x918f60,0x1110012000111,[.raw 2 0x15f7fd5 21 0x19341e33012c0a2402200a1e0219180e3c11013002]⟩,⟨3100,0x92a310,0x5040310101120,[.raw 12 0x487e878abb0d329487b0d10dd29487487e87e87 59 0x198034099730362d6a2b05e41e048818049c1607c01406dc1002c00e158c070f9e03051902b130072b04bf2502842301d41d7a0e01e60d0bdc0b10,.raw 13 0xf288a245122899287944511e50f287943ca2289144 21 0x49c246c1804049c246c1d6c1b6c146c1207ac080c,.diag 1500,.raw 13 0x1a5f721b90e37b1bd721c6f637b1bd721b90dc86e43 11 0x3bd330203bd3211a20c04]⟩]
def pts : List (ProductTerm t26.length) := [(0xad87e,7,42),(0x3b4e73,9,43),(0x2b678e4,11,32),(0x214e7fc,11,37),(0x5b42fdf,11,52),(0x3a9bd,13,43),(5607,13,44),(0xb16ab5,14,14),(0x721822,14,16),(0x51e1f4,14,24),(0x6b9ee,14,43),(0x317abe,14,51),(0x263f357,18,35),(0x48917,18,48),(0x1dd5738,20,35),(0x12faec3,20,48),(0x4d9fd7,22,24),(0x777ba1,24,24),(0x18979f,24,51),(0x30f7af9,24,52),(0xe6c870,25,51),(0x40e4de,28,31),(0x34a1b8,28,48),(0x4dc39a,29,35),(0x113eab8,29,48),(0x5076af1,35,52),(0x1b07b00,37,52),(0x4ab11,43,52),(0x1569b44,7,10),(0x3b194f0,7,12),(0x9f17c,3,18),(0xa137ba,3,52),(0x45ebbb,7,22),(0x722ea,7,24),(0x69fe3f,7,28),(0x5730f5,7,34),(0x8c34b7,7,46),(0x27a487e,7,51),(0x8c67e1,7,52),(72882,10,16),(0x898c9e,10,29),(0x7a5bb3,11,14),(0x11bf8a4,11,38),(0x149bf1,11,43),(0x1b2bfb,11,45),(0x2c0fb00,11,51),(0x26f9f,13,35),(0x4527b,13,37),(0x41e4b,13,38),(0x163792a,13,52),(0x1b50cf,14,48),(0x69400,16,22),(60435,16,28),(0x2161b,16,32),(0x1b7a5c1,16,38),(57545,16,42),(17643,16,43),(0xab2ec2,16,51),(0x4ce464,18,31),(0xc15ee0,18,38),(19353,20,30),(30651,20,31),(0x1e40c,20,39),(0x1158d6c,23,34),(0x792567,24,35),(21531,24,43),(0x4e3d26,24,48),(0x805e0,34,51),(0x150838f,35,50),(0x1659f2,35,51),(0x230280,43,49),(84301,45,51),(0x28da17,48,49),(0x10065e1,51,51),(0x6e6cbb,51,52),(0x3c2df,52,52),(60599,3,9),(96264,3,12),(0x162f6b,3,14),(0x981847,3,24),(0x9e8e7,3,49),(0x28be2a,3,50),(0x3b48f,3,51),(0x4c4d0,6,24),(71432,6,51),(0x4938f9,7,9),(0xb661b,7,15),(0x54794c,7,18),(0x1b1bec,7,20),(0x10e000,7,38),(0x99c8a,7,44),(0x30b5c49,7,49),(0x9cf386,7,50),(39388,9,14),(0x1a0bf,9,20),(18099,9,21),(0x19fae,9,22),(0x9295b,9,30),(0x1b72c,9,31),(0xfc909,9,39),(0x32eea,9,45),(0x35a3c28,9,48),(0x95c5a,9,52),(0x431af,10,13),(30121,10,23),(0x2bb8021,10,48),(0x1e1cb,11,21),(65263,11,22),(0x3eac9,11,27),(0x42722a,11,31),(12793,11,33),(0x22f925,11,36),(0x1a21d7,11,42),(0x14826c,11,44),(0x84701,11,46),(96245,12,13),(68118,12,14),(63791,12,25),(0x62004f,12,35),(0x7568d,12,37),(0x8e1de,12,43),(31266,12,45),(0x28ef9,12,48),(0x78cae,12,51),(88233,13,14),(0x45cda4,13,22),(0x12eefa,13,34),(0xa73bad,13,46),(0x3cedf,13,50),(0x90143,13,51),(0x26426,14,20),(1222,14,31),(16755,14,47),(0x2c4933,14,49),(81598,14,50),(50575,14,52),(34291,15,16),(0x2f3eb,15,36),(0x122bfe,15,51),(0x300c7,15,52),(96239,16,16),(0x20ebe4,16,34),(0xa8772,16,35),(61261,16,37),(0x24df5,16,44),(6884,16,45),(22341,16,46),(52612,16,49),(33196,16,52),(0x3a67d3,17,51),(79925,17,52),(0x5be03,18,37),(2352,18,43),(62671,18,44),(0x1f629d,18,51),(7670,18,52),(0x87622,19,51),(0x2408ad,20,20),(0x15d392,20,22),(4143,20,24),(9611,20,43),(3206,20,45),(39175,21,24),(71442,22,52),(0x4e41e,23,24),(16114,23,28),(0xf0077,23,38),(27054,23,44),(0xd64c5,23,51),(0xff009,24,25),(41371,24,30),(287,24,31),(0x6ef82,24,37),(33030,24,45),(0x5d408,24,46),(0x1863f7,24,47),(0xa478a,25,49),(63683,25,52),(0x38434,26,51),(0x5e8f5,26,52),(0x1f617,27,27),(3335,27,28),(9329,27,29),(47648,27,31),(926,27,42),(40527,27,48),(0x44ed4,28,29),(0x523f6e,28,36),(2569,29,29),(0x24c92,29,30),(75046,29,31),(0x745e0,29,32),(58279,29,38),(0x6b4a8,29,39),(25482,29,43),(1435,29,44),(0x62974,30,49),(0xa6fad,30,51),(0xcd70d,31,49),(0x97d27,31,51),(0x18ed7c,34,36),(0x5f4c7c,34,52),(0x252a9b,35,49),(4675,36,38),(4763,36,42),(17648,36,44),(0x73e81,36,51),(0xe446c8,37,50),(0x7f178,37,51),(2342,41,51),(48393,42,51),(0x7ca792,43,50),(42198,43,51),(12090,44,51),(0x28af9,44,52),(0x6d7e6,45,49),(17502,45,50),(9179,45,52),(0x3199ce9,48,50),(0x8c2a4,48,52),(0x6fdfd5,49,52),(0xaf1a6,50,51)]
def sqs : List (SquareTerm 13) := [(0x1fe73,![1,1,-1,2,0,0,-1,0,0,0,1,0,0]),(0x23e1aaa,![0,1,-1,0,0,0,0,0,0,0,1,0,-1]),(16485,![52,-5,-36,12,-14,6,46,-12,1,-40,-5,43,-64]),(14750,![13,-19,27,8,-68,34,39,33,-26,64,-19,-14,7]),(0x1b08b9,![5,-6,-2,6,9,-2,-3,-2,-4,3,-6,3,5]),(50470,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x225457,![0,1,-1,0,0,0,0,0,0,0,1,0,0]),(0x44c4b,![1,0,0,2,0,0,-1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 47
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t26 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N26

namespace W22Vega13.C28.N24
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t24
local instance : NeZero t24.length := ⟨by decide +kernel⟩
def p : Fin 21 → CachedRows.Data := ![⟨2,0xe506df4ad840a1c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x20712f34e1c0403c,0x1111011000211,[.raw 2 0x1575ff5 28 0x12a05210a1f051c0a1a051505140a11050f340e0f0d019b17012602]⟩,⟨1550,0x14ec7691f9361480,0x8761501410032,[.raw 12 0x7ae7ae87b7ae7ae87b7ae7ae7ae7ae87b87bdbc 32 0x291202048f2c02972a7c2114ea1f3e1c7c1a3e1714ea160cc0123e0f3e0d1a17,.raw 11 0x3cc798f31d49d39f0ea6e2ba9b8b3e27c3a9 43 0x2d3302b63202d92f162d1c2b018e1f02861d018e18028a1001dc0d0215062d03f923071002ac0703f9030a,.raw 10 0x32811328ca328ca044ca044ca328ca044 37 0xac6330fe92e01942c292b362a058a242fa2230ac61e049c12039a0f24dc0b0a1701941402,.raw 12 0x86c75e86c47ac5e86c75e86c75e86c86c86c75e 21 0x1eb3301eb31361d361b361836120c07f224361404,.diag 300,.diag 1515,.diag 505]⟩,⟨4,0xde2b08292cc0b50,0x4300100111200,[.raw 3 0x3bb2d925b6 23 0x226030c010b06053005250a23041b060e0a0a0a070a0f,.diag 1,.diag 3]⟩,⟨90,0x8b1bc708bca46f4,0x1650410131120,[.raw 7 0x3b8b16293773ddd976ee7cf 46 0x19633029330048d2f122d262b0129461f461d018c1b018c1803c21001aa0d231905300a2514230220020e060d0c,.raw 7 0x1cb162c583960e583872c58 23 0xf322d253c230c18120f060d1e0c3c073c0602130c1d02,.raw 8 0x7c868690c27c867c7c7c7c8686 19 0x14240218043224091d091b051809140912020d,.diag 10,.diag 10]⟩,⟨4,0x2da51f60eb7fe70,0x4000130121100,[.raw 3 0x3db27964b6 25 0x226030c030706053005250a23041d020e040d0a0b0a0a0a11,.diag 3,.diag 3]⟩,⟨80,0xf1ff65d59c0900,0x5004110131200,[.raw 8 0x4b8c8c826e788c787878c88c8c 27 0xa2404182d0c060f330f312326192532230a20101b100e0a070213,.raw 7 0x61b9730aa41710704082e5c 37 0x372605250a230220018207020b193205310a2f1e2514230c1d040e0c0d3c0c3c0b3c0a0217,.diag 5,.diag 60]⟩,⟨4620,0x71ef3389b0fa9f0,0x6101501413002,[.raw 14 0x1ec27b0a3ea7479d1e8fa9d1e7479d1e7b0a3ea8fab0ce 31 0x1d2330288120402a62c2a2b7e2a0d901f0d901602e81203a40f03a40e0511,.diag 1045,.raw 13 0x13ff57cd52656aaf99ffa6bf4e2af9bd34ffea92af9 52 0xda93308cc2e372c2c2a02ca2615be240ece2302f61f421226d60b059407021701a5250fbc2303ce144210420d02ca0a07a7030e,.raw 14 0x1e8974fdfd35c9f0ef847602d85ddee37a2611d7f4dd3f 30 0x4e73307de3101841d42180184120a02f73319e42401841b42180184140a,.diag 1980]⟩,⟨110,0x6d65dba43dfe78c,0x1650410301120,[.raw 7 0x1196975a523ac8ff22475eb 38 0x322f022d022b2d27141548105a0c6407640305132d331930012b2d25081d0a0e120d4c0b0211,.raw 8 0x788c8c7878788ce67878788c8c 44 0x41802582c762b019e2a019e2926d62601bcd6230386200d861e139c1c0696170d86150d8613139c1004831b,.raw 8 0x80808094da8080808080808080 10 0x1424020a330a315a0806,.diag 70,.diag 32]⟩,⟨6,0x542f4fd4c7525c0,0x4300100111200,[.raw 3 0x37f9fc93ff 23 0x326040c040b060a330525021f0216060e0a0a0a07050f,.diag 4,.diag 4]⟩,⟨16,0x1329c3283ca16d00,0x4003100111200,[.raw 5 0x15bdda9be5293def7 27 0x433013206310826080525282414230220100e020d0a070a060511,.raw 5 0x118c76f8bdef8c631 10 0x3330231040533063104,.diag 2]⟩,⟨20020,0x7a6edece1381750,0x6101501413002,[.raw 16 0x7a9e7a9e90f67382738290f67382738273827a9e90f690f6c8d2 33 0x78e3308f8120409fa2c01b62b04a22a38f01f38f0160c98120e9c0f0e9c0e0511,.diag 8580,.raw 15 0x589f546f5b9e5ddaa37a2a2928769faa37a2a34546b73aa37 61 0x196b233209d2e04f32c02e02a1bf72601abf02401db92232bea1f1bc01202b5b00b37ee07051705cb254384230fd214029e10029e0d0ece0c0b960a0e,.raw 16 0x79a774117f3d59a9c96184d380c386597b2d79a784d37f3d7411 32 0x14e93321c23104bc1d029e1804bc120a0cd9336fdc2404bc1b029e1804bc140a,.diag 6710]⟩,⟨3340,0x8a8bfab09646c50,0x1110610504132,[.raw 8 0xacac3eacac3eacacacac3e3eac 29 0x1bb32c0ead2a018fc21f0d861a0182bc160181e212419e0a500f161202,.raw 13 0xe11800400200100080040020010008004003a19000 39 0x3ef0c0219cb3164fd3004852d03822b4490272ac52511821e1ba0131e941039b40d21f4091617,.diag 1980,.raw 12 0x1351f8266a90a90135f04c52f95496135266f04 60 0x553155300a2d16ca237a1802ac1406fc10640f02980e640d0db80b021746da3330ea2e01df2c752b0af8260da42313c41f09921c04b01701dc160a15,.raw 11 0x6086acd5be57ca90ed5b042c5c1121dab356 22 0xd862401a71d4d1b6a18085a1b3d1801a71401a71208]⟩,⟨160,0x92e247a7a0ce400,0x1004110131200,[.raw 9 0xf08c46208dc78461e0f0786423118 26 0x1424081804022a0a266425282014152c0e640b640902fc020513,.raw 8 0x59d1d1a93b599f27c75959d1d1 35 0x1932372605250a230220500c0182070e05310a301e2514230c1d040e0c0d3c0b3c0a12,.raw 7 0x274e9f1d94f66cd94e9d3a7 10 0x32334b31041e33053104]⟩,⟨150480,0xeec226d18b11500,0x6110510403112,[.raw 14 0x1a8d0bac2ebe16f85b6a3785be16f85b6a342eb0bada8d 43 0x50e32c04dd2b20882a76952602fc9e1f2fa21c02fc9e1602fc9e126af010019a920e05151de73309ba1704,.diag 87120,.raw 18 0xbbf74e095382595c1657052efdf4e85a539727d95798cd3994e0976c53 72 0xeab330fbc3001b02d048df82331d61831aa1401a2cc100de00f2ffa0e179a0d01f6d20b160af5ed3309d5c02e23ca2c1aa62b019ad82602b5b02303ef801f0286fc1c0ece170513,.raw 17 0x178a85f842fc236d11b68891ca2fc22f150e5b4bc5448e517e10bf08 27 0x4cbe8243ae41d22841b12c8180818e01b289c183ae4143ae41208,.diag 0x1f6bc]⟩,⟨4,0x15ae7929f48a77b0,0x5403100111200,[.raw 3 0x4de9f497ff 27 0x1320226010c010b08053105250a23021f021b060e0a0a0a070a11,.raw 2 0x15f7f55 8 0x133023104013302,.diag 1,.diag 3]⟩,⟨54720,0x3291d3f524a8000,0x1110510403120,[.raw 17 0xf57b6ba4b1f1d8f8f07417abdc5b0e69eb16c37abdbd5ef3b0ed749 52 0x3fbd3112a41d069a140601e4a93301ffbc32018bba2f05ca2d0c9e2b038af625019dfc1e5bb41901b6de107aac0d019b8a0b0517,.diag 43020,.raw 17 0x9fa55eebb3566420b0ff34fd2d50766bd7541d66aca7e959ab39397 62 0x15a5332a98306c2d01afe42312a41802941444da1008b80f1adc0e08b80d29e60b1653d63355f82e02d52c01ea2b03902326d62222b01f12a41c069a1612,.raw 17 0x10000800040003042953ac8000400020001000080004000200010000 14 0x2849424020284940901a7ac0804]⟩,⟨5850,0x68e011095c910cc,0x6001501413002,[.raw 14 0x1c7c71f254671f1c7c9519c7c71f1c7c71f2546951b356 20 0x3c21202512c242a01e12702e81f02e8165a0e0c,.diag 2340,.raw 13 0x156fec7d1ad99ac4bab79ad7d26c4bab7d5be8d66b5 48 0x428233309f2e682c1a2b2dda24058a2313a61f10a0160a940a051304c92612a423341805be1001ea0d12a40b0a94090e,.raw 14 0x205e858a1bc6d2b2a682e21628179bcc817a0b886f2162 27 0x1ea1d029e1812120182090817ae24341d029e1b029e14028c120a,.diag 2340]⟩,⟨4,0xb233c337f84d10,0x1111031020011,[.raw 3 0x2496ab6d92 25 0x52f05250a23041d020e040d140c0a0b0a0a0a130226030704,.diag 1]⟩,⟨2,0x653846f21cba098,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020b04012702]⟩,⟨2,0xe2385ccebaa255c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩]
def pts : List (ProductTerm t24.length) := [(0x26356df1758c33e0c,3,11),(0x47a70d2ad277aafe,3,14),(0xd726187b1baf10a4,3,15),(0xca6cc351df2e09a6,3,29),(0x542ea5c4a6f2cfd10,7,10),(0x16e34ed105e2e34b6,7,12),(0xcdedc7573601d4,7,42),(0x2bbfbbdc1153d17a8,10,11),(0x2c386c1672d198c8,10,13),(0x48354cbf095b1ad3e,11,12),(0x554f6e9851a887a0,11,36),(0xa408381eb89df24,11,37),(0xf78ebbfd508af5bc,11,38),(0xe05f5f2b5e635c94,12,37),(0x1272766352464902,12,43),(0xf7942c76c48af2e8,12,51),(0x303de2b220608740,13,34),(0x10341333a0a3cac,13,42),(0x64865a30d8df93c,13,43),(0x504bd4306a85df8,14,18),(0x4d715b607d24ed0,14,43),(0x37b73b43446e2bd,14,49),(0x544a5f615676218,15,36),(0x43f170f92822d5b8,16,37),(0x813d1bf173373928,18,35),(0x6936ee9c7a1cd144,18,37),(0x26bc30e624e99dbc,18,51),(0x400275da9367540,20,35),(0x1597deec857a474,20,43),(0x4bd901015c9d2a0,24,43),(0x38fe699f126c5e4c,24,46),(0x67fae3c49efa5718,28,36),(0x1e0a3b27b7397500,29,35),(0x49c46e46edc6e831,29,48),(0x18a2b7b89d018628,35,36),(0x3668773b5b65449,44,50),(0x13a1188a26a7c10,16,38),(0xc7e072f9e204bd,49,50),(0xf73411f2ad39f52,49,51),(0x602e9dd567aa4c,3,24),(0x4019bab93398dbdb,11,47),(0xcd090c795eb58,12,24),(0x180c63df0e070548,13,51),(0x3d8c5083ec95026,14,51),(0x2811074641fd69f,44,51),(0x21ed8d7047f1befd,47,51),(0x5ee120a85f9ef9b5,50,51),(0xcf8dc1458027a8,3,16),(0x20f7ddb859d3ce0,3,36),(0x6c7c1304d81c402,3,51),(0x1edce4a200b61ac,7,50),(0x19facb86b47608,9,12),(0x1f7c656cab0014e,9,14),(0x10789c5a0e56c2,9,50),(0x10f72bd07be501e8,9,51),(0x143207df45661e4,10,51),(0x16abb2c3a9344cb,11,48),(0x35790be68c0d106,11,50),(0x56bce93a13c8fd8,12,34),(0x918ca9386fb49a,12,44),(0x1c8bcbec7a42da,12,48),(0x1b78a8fb7ebca0,13,28),(0x1f9d75abe33b4cf9,14,48),(0x4c4509c4e9430e,15,48),(0xc98952bd3f8,16,43),(0x1b49bb56980780,20,51),(0x2383a537a3d8a4,22,51),(0x8d774038017076c,23,51),(0x985f63950d680a,24,48),(0xa225e00308d646,24,51),(0x2a6d9af487c75d7,29,51),(0xe16e9e560bbdd,43,50),(0x17db6f9fdd292fe,46,51),(0xf51f0a18b5355,48,50),(0x200a4816820e1b6,48,51),(0xe58330abf14611b,51,51)]
def sqs : List (SquareTerm 13) := [(0xbbcdde9dac3e3c,![7,2,-5,-4,3,-6,5,-5,1,-8,2,8,-4]),(0x85c52680b916c,![8,16,-14,-20,-2,-12,16,-13,-14,14,16,15,1]),(0x4d05aff0ea7b38,![1,-6,-6,14,15,2,-11,5,-3,0,-6,-13,14]),(0x265773b6fb229b8,![10,-3,-4,0,3,-4,6,-4,1,-6,-3,7,-7]),(0x1a82d9ec266564c,![16,4,-3,-6,-11,-6,16,1,-7,8,4,1,-5]),(0x42ae61e4c928f4,![0,0,2,-4,-1,-2,2,-4,5,-8,0,8,-7]),(0x3111d683e26cf0,![64,-11,-13,-36,-4,-36,64,-33,-15,9,-11,54,-25]),(0x35d1f0c61b9f4,![56,6,6,24,-116,40,72,113,-134,256,6,-152,101]),(0xa17bded44196c,![10,51,-6,-46,-57,-14,42,-24,-8,14,51,43,-45]),(0x2544a694c19b93ec,![0,1,-1,0,0,0,0,-1,1,-2,1,1,-2]),(0x6444c1e62e34a88,![3,-3,0,2,1,0,1,4,-5,8,-3,-6,8]),(0x4b92a04806a77c,![20,5,-18,0,5,-8,12,-5,-7,2,5,2,-6]),(0x11aa4907a72e14,![10,-3,9,4,-17,2,8,5,1,-1,-3,4,-5]),(0x36d8c2a77add984,![1,0,-2,-2,3,-2,1,-2,0,-1,0,2,-1]),(0x438d8a0ce69ddc,![42,34,13,-6,-50,-28,20,9,-34,7,34,36,5]),(0xc8cabee117c6c,![90,-19,-55,2,63,-52,36,2,-64,50,-19,-21,53]),(0x109caae1b64444,![18,-24,4,42,-1,16,-8,42,-19,38,-24,-64,32]),(0xc313386409d44,![74,-3,-30,2,-13,-18,54,-2,-15,9,-3,7,-28])]
def scale : ℕ := 1
def width : ℕ := 85
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t24 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N24

namespace W22Vega13.C28.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨14,0x1ba570,0x3000100111200,[.raw 4 0x5fff1ff111fff 27 0x530052f072606052514230220021f061b080e020d14090a070513,.diag 10]⟩,⟨14,0x81c60,0x4000130121100,[.raw 4 0x5fff15f1f11ff 27 0x530052f07260a0708052514230220081d020e080d0a090a030511,.diag 10,.diag 10]⟩,⟨14,0x2f8be8,0x3000100121100,[.raw 4 0x5fff1ff1f11ff 25 0x530052f072606052514230220021f061d0a0d140928070511,.diag 10]⟩,⟨2,0x24ce4c,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12e020127020b04]⟩,⟨4,0x242a80,0x1111031020011,[.raw 3 0x2496ab6d92 25 0xa300f2f05250a23041d020e040d0a0b0a0a0a130226030704,.diag 1]⟩,⟨170,0x128568,0x7601501413002,[.raw 9 0xe874491d0e8923a1d0e8744924992 32 0xc1202072d02fd2c01b32a092914210f9e1f5a1b141a0f9e165a155a0f01aa17,.diag 85,.raw 8 0x9664aa9b559655eb559696aa55 36 0x3a92e012c042b01c82603c224321e281c281b05bc0b0390070a155523041d0e14031008,.raw 9 0x1027741d51988dbba04ee8146e0eee 18 0x41d05124609067824011d051b051805140a,.diag 155,.diag 85]⟩,⟨2,0x423190,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13002012802]⟩,⟨640,0x12c000,0x7650410301120,[.raw 10 0x1b39c62ba1527566852bedf2bd59dff2f 52 0x3db2f062d182b02ac2301dc1e019618461401d210140e02ac0702ac03051701e12e112d082b01e12501d21d02840d02de0b050f,.raw 11 0x3bc869059f73bc77919b1e40c778ef20b466 42 0x121806140a10062a982e182c242b192a142923ad2713c42301c82003b81e01fa1c28165a134ace0b191b,.raw 11 0x4008010023c6088010020040080100200400 9 0x782402780904880804,.diag 340,.diag 240,.raw 10 0x3d16adab956556ae5595655955ab6adab 13 0x182302d2f0401be3002932f04]⟩]
def pts : List (ProductTerm t10.length) := [(0x9bd7b9,3,12),(0x18ccca,3,13),(0x5d8816,3,15),(0x24a4ec,3,16),(0x38cc6a,3,29),(0xd749c,3,36),(0x91d9da,3,48),(0x33d8440,7,10),(0x779aa2,7,20),(0x32bab8,7,34),(0x14370be,7,47),(0xf0a732,9,16),(0x158b41,9,43),(0x174cd76,9,47),(0x3143aea,10,11),(0x1db92e0,11,38),(0xd1779,11,43),(0x5eee60,12,37),(0x1a93ae,12,43),(75342,13,28),(0x36edb,13,43),(0x187c0,14,24),(0x1e712,14,43),(0x278cdd,14,47),(0xf8d56,16,24),(0x1d7fe5,16,37),(0xafcae4,16,38),(0x43ee50,18,35),(92250,18,43),(0x1ac3a4,20,35),(0x1e1ae,24,43),(0x1d9ce6,24,46),(0x986ea8,24,47),(0x2a8f28,25,47),(0xbb43a,28,29),(0x326978,29,35),(0xc5416c,35,47),(0xadb92a,35,48),(0xde4316,37,47),(0x64b14,43,47),(0x101d94,45,48),(0x156968,3,11),(0x43c7c1,3,18),(0x21a6d,3,28),(0x3bb28,7,16),(0x9022cf,7,48),(0x108536,9,30),(0xad5c64,9,36),(0x72736,11,16),(29030,11,29),(0x84a9b8,11,36),(0x38cac0,12,24),(22610,13,16),(97806,13,20),(0x8d608,13,34),(0xb7b76,14,20),(150,14,45),(0x2daba4,16,35),(14155,16,45),(59740,18,38),(17814,20,25),(0x9a84a,20,30),(1184,20,43),(0x68d26,28,36),(0x1a488,29,32),(0xb1886,38,48),(0x2d90a,45,47),(0x174a85,46,47),(63620,3,8),(0x66f03,3,10),(0x13d7ec,3,14),(22426,3,27),(0x4a2fe,3,47),(0xfbd24,6,9),(0xbb0bd4,7,12),(82500,7,46),(0x1271e0,9,12),(38086,9,14),(18904,9,31),(5055,9,48),(0x4f5ba,10,29),(0x1d43e,10,31),(0x2d8e44,11,32),(0x56c93,11,37),(0xbe663,11,39),(13,11,44),(0x378f7,11,47),(0x1f4af8c,12,35),(93427,12,38),(0x99a57,12,45),(536,13,22),(33580,13,35),(2865,13,47),(54145,14,37),(760,16,34),(415,16,43),(17981,17,47),(0xbea14,18,37),(43195,18,47),(1460,20,20),(28616,20,45),(74241,22,47),(40810,23,35),(0x216f6,23,46),(0x4891c,23,47),(8,24,25),(0xc779a,24,35),(172,24,45),(0x58d09,24,48),(28742,26,47),(0x61d77,27,47),(11256,28,31),(4750,30,48),(0x3011dc,35,36),(0xa331e,37,48),(97409,38,47),(0x37a5f,40,47),(0x47c21,43,48),(3778,44,47)]
def sqs : List (SquareTerm 13) := [(0xc51ee4,![0,1,-1,0,0,0,0,0,0,1,1,0,0]),(0xd541c,![0,1,-2,0,1,0,0,0,0,0,1,0,0]),(0x1426197,![1,0,-2,0,1,0,1,0,0,0,0,0,0]),(42250,![12,-8,5,-2,-2,-2,2,16,-10,5,-8,-16,9]),(87875,![2,-1,-1,-1,1,-1,2,-1,0,-1,-1,2,-2]),(650,![6,-101,183,2,33,2,-240,169,-144,-2,-101,-187,256]),(0x4783d,![1,4,1,-1,-7,-1,5,3,-6,8,4,1,4]),(24325,![17,-8,-22,0,16,0,11,-1,-3,16,-8,-14,7]),(2650,![31,-39,18,-3,14,-3,-11,25,-36,1,-39,-19,64]),(250,![193,88,-216,48,-2,48,-29,157,-82,76,88,-256,-113]),(200,![72,-256,-64,32,159,32,186,-196,193,24,-256,-115,-187]),(0x4c82d1,![0,0,-1,1,0,1,0,0,0,0,0,0,0]),(0x3b92c8,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 46
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t10 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N10

namespace W22Vega13.C28.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x14fc21132e58,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x12fbaae2bab0,0x110110101120,[.raw 2 0x35d775f 28 0x1962e012d012901fa22461e141c0a1b141a14100a0f02de15012f02]⟩,⟨2,0x88ac7c7bc04,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨22,0x7bfc7e6151c,0x3111011000211,[.raw 5 0x15294bb2977bdeca5 29 0x52e0a251e230220021c0a1b0e0e020d140914070a0605170b26100c04,.diag 6]⟩,⟨22,0x17e8b5cc80ec,0x3000100111200,[.raw 5 0xbdef65deca52ef7b 29 0xb26100c04052e0a251e230220021c0a1b0e0e020d140914070a060517,.diag 16]⟩,⟨2,0x22d72a015770,0x1101001010021,[.raw 2 0x177ddfd 10 0x130012f012e06012702]⟩,⟨2,0xae48885312c,0x1401301210001,[.raw 3 0x4932934924 8 0x224020223020904,.raw 3 0x4916924924 6 0x20902022402,.raw 2 0x1f7d5fd 6 0x13002012e02]⟩,⟨6270,0x11b87ca661fc,0x7610510403112,[.raw 11 0x65483420b2a6545799532a654ca820841654 37 0x38f2c392b01ab2a0b91260dae1f04ba1c0dae1606961204ba1008f40e0515721701b81204,.diag 2760,.raw 12 0x1b1053053bcff671b1bcff67f67f673eb053bcf 36 0x652d01c12a672973d0230dd62202de200f8a1005940f07840d05130a8f2803cc26461706,.raw 12 0x5208b8c508b8fe88b88b85205205208b8c508b8 33 0x22ce2402831d02831b04f31802831404f312020d07982401b81d01b81b01b81408,.raw 14 0x2564cc69a9c9591a9c6a7256495925646a71a9c6a72564 11 0xae42e020ae4301bb60b04,.diag 3510]⟩,⟨6,0x103311d7d150,0x400100131200,[.raw 4 0x9379779997d79 19 0x230032e04052f142602170215060e0a0a050d,.raw 3 0x7ff9fcf27f 33 0x3260203294b210f1e2d1c2d1b4b1a2d172d150f143c113c101e0f04de0d03c71b,.raw 4 0x7d97997779997 8 0x130020230032e04]⟩,⟨28,0x80495efef80,0x6504100131200,[.raw 6 0x33a697cda735d7369a73 21 0x52e0e26140906012c322432231c0e320c3206050d,.raw 6 0xb82082082083c820820 22 0x150c026926232546230e201c1d1c0d460901d2070a11,.diag 20,.raw 4 0x3dd3dd333ddd3 8 0x530120b04052e02,.diag 21]⟩,⟨6,0x1d9bde128dec,0x300100111200,[.raw 4 0xc6ac4ac664aac 21 0x12e0326040b06052f052602170215060e0a0a050d,.raw 4 0x7d97997779997 8 0x130020230032e04]⟩,⟨60,0xf670530edc0,0x7601501413002,[.raw 7 0x3f790de3c8cf1e3c791a378 38 0x31c0712050507843005d92c242b02f72a208e1f01d21a02e8181bd4160eba1216a20c07b615,.diag 15,.raw 6 0x1653a59ec8ce4ccb2dcc 39 0x1be30012b022a01290f284b2632240a1e041c0a1732070a17052f0d2e142728230414100a020d,.raw 7 0x456d1566894da2b68b2a2b6 18 0x31d021b02180312081e24011b0118031408,.raw 7 0x44f0f223c791224478f1e44 8 0x42e020430340b04,.diag 32]⟩,⟨39330,0x93e35ebdfa8,0x8710610504132,[.raw 15 0x5008a010851aeb25d64428d7592eb25d64bac84fa89f55d64 43 0x42e62e12da2c02d62b08822a42e6260185cc2442e62342e61f5dc21642e60e051505ac1c05ac1712da1206,.raw 17 0xfb707db83edc1f6e106d87db83edc20db106d8836c3edc32a24fb70 44 0x4c80e0201e9bd2f01cda82e06ec2d229c261c95250ba21e0ba21d52901c5db2190ba2145db21038aa0b0319,.diag 10710,.raw 15 0x184815d82bb2ca95d083091654bed87054c5f09690c245952 47 0x4ff2d13c52a04ae2908b49623028b982235b82001d29e1031f60f719a0d0a13132a4185281adc2613a62305ac190a,.raw 14 0x356cc7331ccc7331c970331c0d590b20d5a5c0cc7331c 28 0x2b3a22414851d03991b1edd181edd141edd12020d05ac1d0de21b04,.raw 16 0x878fe3517871878f78717871878f878f878f787178717871878f 15 0xf8f2e5dc20b040f8f3001b7c20b04,.diag 32300]⟩,⟨4160,0x208ba2d4000,0x1870610543120,[.raw 13 0x17fd40b9ecd0e27b33d9e186ffb8613d99ecefe7861 35 0x10a52e14141f8c090601fa304fbf2f012c092b019bbc24019bbc235a205a1932060513,.diag 2600,.raw 12 0x1a1d27d277b9d2770f7b97b97b9d2770f70f7b9 52 0x5c4cc2f1ff72d1cac2c17ae2101fbb42002b2e61902a9841809e21509e21102c9880f02a9840d6faa0601871905b72e02b81c04,.raw 12 0x1a86085b8b1cfe05b8b6cbd0b6c5b85b85b8b6c 36 0x14a823101402941008900c0801c830082c122a01822919b22819b22608e01b0390060511,.raw 14 0x20008002000c1020008002000800200080020008002000 8 0x20c0240220c00902,.diag 2600,.raw 13 0xc9ae6d4d999353669b33269934c9a9b34d9a6ccc9a 11 0x6e6300206e62e12f40b04]⟩,⟨7150,0x193c381cbe60,0x7610510403112,[.raw 12 0xa4ea4e346cd8cd8346cd8cd8cd8cd80bc0bccd8 34 0x5b2c0d2b272a02c52603861f0386161e1201821002840e1201821c01821702e81206,.diag 2560,.raw 13 0x94935f9afde3791b5dfc6972376a5c8db9252931a5 55 0x18ce3001932d03972a01b42901e5a62332e4220a94201fe61001d20f11de0d319c0a32e4090a190d2b05e92807c5267e1e02801714060c,.raw 12 0x304a7ad04d04d04804a7a30457a304804d04a7a 30 0x37ee2401cb1d01cb1b05cb1803c71405cb12020d02801d02801b01821406,.raw 14 0x2500c9c1b009401b006c0250094025006c01b006c02500 14 0xa802e08fe0b040a80301af00b04,.diag 4700]⟩,⟨14,0x63118b9fab0,0x4113011000211,[.raw 4 0x611bf11ffff11 21 0x192e012c322432231c0e32060a0d0726050c0a0906,.diag 4,.diag 9]⟩,⟨14,0xd25c466ff80,0x4111013000211,[.raw 4 0x6111f1bffff11 19 0x192e012c32221c0e32090a0b0726050c0a0606,.diag 4,.diag 9]⟩]
def pts : List (ProductTerm t11.length) := [(0x3811eb1270458,3,7),(0x3705a769ab48,3,13),(0x359ea5917c50,3,14),(0x5b1079bb3c00,3,15),(0x678161f71c88,3,24),(0x9390ba226f62,3,46),(0x12346f622090,6,9),(0x2070436e1c88,6,28),(0x1458b2a9db560,6,34),(0x5f997caea90,6,42),(0x64e318090c06c,7,10),(0xb5743c8a9b0,7,43),(0x315b0d5d42982,10,11),(0x107753e306068,10,35),(0x1e6de9235a325,10,46),(0x51179d91f9280,12,35),(0x4b3b498c148,12,43),(0xa6560133ed4,12,44),(0x16fbd9398c17a,12,46),(0x159bea1a11c,13,43),(0x9ee899ea7e0,14,28),(0x5cd7f8acae8,14,43),(0x2d63371569c,15,43),(0x2dc59e39918,16,43),(0x1187fac03f8,16,44),(0x11babe297914,18,37),(0x299b462657c,18,44),(0x380d56c9b5a8,20,35),(0x2420e958b14,28,47),(0x2c6f67b603c,32,42),(0x486ca04ce460,32,46),(0x25f248ac983f2,36,46),(0x7ca10ebcabfc,37,46),(0xc0b75a8ce3c6,38,48),(0x9c08cc2e7ee,43,48),(0x31a2eed6fa9,44,46),(0xe30c1e29b87c,47,48),(0x200f970f048,7,22),(0x8dad24af5e4,10,23),(0x1af4f5872f8,10,43),(0xa320eecb300,18,35),(0xe84c12ebc78,18,38),(0x4dfd8a12d0,20,23),(0x1983a647db0,22,23),(0x748b7337fd4,23,38),(0x1eb659ccc274,35,48),(0x218f29e522a0,3,12),(0x55428fff46d8,6,46),(0xa5d9cce578,12,34),(0xdd7894a920,13,35),(0xf34925ebf8,14,18),(0x9e8f3df21dc,16,38),(0x48c6987186,23,47),(0x2d6864c798,24,35),(0x77287c8dc68,28,36),(0x505c4a33054c,46,47),(0x5c03d746a28,7,38),(0x22311e3c912,7,47),(0x2ab05771430,9,35),(0x1066a8c192c,10,18),(0x11b3b43a645ad,10,48),(0x499eafdd74c,11,38),(0x1c04d7a0e,11,44),(0xd6df561c15a2,11,47),(0x116bdf5418,14,34),(0x2447a6cd818,14,35),(0x9d6547fc92,14,46),(0x1cf3782750,14,48),(0x2fa1d08d202,18,47),(0x2b1bdba7608,23,35),(0xb3c0fbcec,23,37),(0x6ecc2b72758,28,35),(0xd822c9a0,30,42),(0x499944948da,31,46),(0x28a09455,44,48)]
def sqs : List (SquareTerm 13) := [(0x12c29916670,![6,2,-1,0,-9,4,-8,16,0,9,2,-16,12]),(0x1e2dd2a7c88,![6,-4,-1,2,-4,4,12,-2,2,-4,8,6,-16]),(0xe417e1e64,![17,41,0,-6,-64,18,9,24,-6,60,19,-41,1]),(0x3fab739390,![17,8,-16,-10,10,-28,10,-4,-10,14,12,16,8]),(0x2165eaee4,![41,-74,-9,58,50,-74,93,-143,58,-75,39,256,-128]),(0x89544d8fe0,![5,6,-8,-8,2,-2,3,-2,-8,5,5,2,1]),(0x2219c2b38,![69,-7,-123,24,69,-40,88,-118,24,-180,159,256,-184]),(0x1f28753ba8,![32,64,-9,-26,-42,-64,27,6,-26,7,44,57,-9]),(0x16c83b58ec,![43,25,-20,-8,-41,-6,7,64,-8,34,9,-35,21]),(0x31d1ff890,![36,34,-22,-32,17,-98,51,-47,-32,40,6,64,11]),(0x8d9937a3404,![2,0,1,0,-3,0,4,-2,0,1,1,1,-4]),(0xe825ebbdc,![22,9,18,-2,-44,-8,-3,64,-2,44,12,-58,21]),(0x23479c8a3c,![23,29,34,-22,-64,-22,4,21,-22,34,24,3,29]),(0x60ed7692a8,![1,10,4,-2,-16,4,-4,9,-2,12,-7,-15,14]),(0x1911208580,![62,35,-44,-24,-24,-34,64,4,-24,51,40,5,-45]),(0x1debaf650,![42,-48,-216,-58,256,-10,-55,47,-58,77,-25,-101,140])]
def scale : ℕ := 1
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t11 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N11

namespace W22Vega13.C28.N12
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t12
local instance : NeZero t12.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x2b749fd14c,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x12d08e3f3c,0x110110101120,[.raw 2 0x35d775f 28 0x1962e012d012901fa22461e141c0a1b141a14100a0f02de15012f02]⟩,⟨14,0x14139fcd10,0x4003100111200,[.raw 4 0xaff51ff111fff 21 0x726050c0a0906192e012c322432231c0e32060a0d,.diag 10,.diag 5]⟩,⟨2,0xa6e520d48,0x1101001010021,[.raw 2 0x177ddfd 8 0x12f020b04012702]⟩,⟨32580,0x1501c1d750,0x7601501413002,[.raw 16 0x7a787a78884c7a787a78884c7a787a787a787a78884c884cf9bc 50 0x5c4120208b9e12c04affc2a0cdd2901fec4212ae0b61f7fa21c01fec41a7fa2172ae0b6161cdae2127fa20f7fa20e02c519,.diag 11540,.raw 16 0x686c8577a4586b326b329d0052b9c582660f986e9d00a45852b9 74 0x1d8ff2f08d72c16922a02e529018f952637bc24038da22356e6207496177bc2120a1514a83001e6ee2e752d04a3290bdc2749ea2605cf922314a8220488200ad01d30f914058a0f0519,.raw 16 0x7fa8732d92fe5ab4d9f89a56732d7fa85fd77fa89a5692fe732d 52 0xcdd1d02871b09e5180cdd12080995f43040842a18f69e2401aae02101cae21d02c39a1801aae017549f1420821201aae0102915,.diag 19590,.diag 23830]⟩,⟨66550,0x527ea71f4,0x1101401312001,[.diag 11000,.raw 17 0x830b4185cf325355a9aad9e64a0c2f0e02f54dac10cf3267992e193 58 0xb2c04d42a02f62909ba2009ba1923d0121d9c112fa20c2fa20b1201b9df3002d82c142b17b82602faf4232ef02209ba1c07f2190a1801be1714,.raw 17 0xfafa7d7d514c9c6b1e74ea2993ebe9f5f488b87f71514ca8a649c72 35 0x3e42c142a09ba1d09ba181dd8120a01d4d93004c92a03e4292fa22411ca1225e8110c]⟩,⟨101200,0x1c9d3fac00,0x1601501413002,[.raw 18 0x1ef987be62189c7be61ef9886271ef987be61ef987be62189c862737ae8 30 0x10b4120229c12c15df2a13e22101c5d41f01d9b6160197e61262ea07040f,.diag 29600,.raw 18 0x182bb7eb65fad96cfce5f6f7562d8ea5e808d86718e88681077eb65a809 58 0x21cc2f3d2c4ace230db8201cae1735d60d62b80c07b6061001b4d53052e82e0a882a01ee2901d9fc2604d48c2332e4220ef61d48a21217ea0914,.raw 17 0xc8055e0dec8cd2d9b76a1ebc0af06c6bdac44f9427cb0176466a2b7 49 0x1822c09d92a01abbe261dec1d0ef61862b81232e40c0e028fbe3001952962b82404e2180a941101be0e38fa0d32e40710,.diag 73500]⟩,⟨519600,0x3edc4f5900,0x7610510403112,[.raw 19 0x4f41a9e83484bfaf8e85f1d0425fd7c742f8e85f1d0be3a0455208aa45f1d0 44 0xbf2a23047852c0a932b1eb92a01fddb260bf2a22302ba881265be1003fbb60e1265be1c65be1702a6ec1206,.diag 39525,.raw 19 0x1c5d638bac7175a2ce65d4b45badb752d2ea5a5d4b4a749ef6c8d5d3bcb408 68 0xe862a0cd3290db1bd2305beac221980200dfe1d01ca9d1004af970c02eca10b02eca10a01b4bc0916079c2b07f3912808aacd267bc21b7bc21903f4e4070bebd006020f,.raw 18 0x118bd8c1523054eacf23054462f630548c15230548c15118bd8e5a75100 50 0xa9383301cef2a178c291fedac2407a22002a0d61d0487ce1802a7f81201dfd61101e6f80e02150bc62b6feb1c05f5e80906,.diag 0x50c94,.diag 0x6242b]⟩,⟨14,0x11a8552fb0,0x1411013000211,[.raw 4 0x1611f1bffff11 21 0x1930012c32221c0e320c32090a0d0726050b0a0606,.diag 4,.diag 9]⟩,⟨22,0xa13107744,0x4100100131200,[.raw 6 0x202a0820820820836820 20 0x160b023730372f01dc2616171615420e6e0a0f0f,.raw 5 0xbdef65decbb2977b 29 0xb26100c04052e0a251e230220081d021c021b100d14093c070a060517,.diag 16]⟩,⟨14,0x36c891bfa8,0x4300100111200,[.raw 4 0x5aff1ff111fff 23 0x7260a0c050b061930012c32230a1b120e320932060a0f,.diag 5,.diag 10]⟩,⟨22,0x5760da07c,0x3111011000211,[.raw 5 0x15294bb2977bdeca5 29 0x52e0a251e230220021c0a1b0e0e020d140914070a0605170b26100c04,.diag 6]⟩,⟨14,0x18404688f8,0x4113011000211,[.raw 4 0x311bf11ffff11 25 0x5251e241423021f020f0e0e020d0a0605110726020c0a0906,.diag 4,.diag 12]⟩,⟨2,0x3fee27008,0x1101011020011,[.raw 2 0x1775ff5 12 0x12f020b0207060126020a04]⟩,⟨2,0x18cb57a718,0x10110101120,[.raw 2 0x3dd775f 8 0x12702012f020b04]⟩,⟨2,0x3149d3f7c,0x110100121100,[.raw 2 0x35df75f 12 0x126020b020a06012f020704]⟩,⟨2,0x22cfa770,0x100100111200,[.raw 2 0x37df57f 21 0x126020b040530052f052602170215060e0a0a0f0f]⟩,⟨2,0x81abfafd4,0x110110121100,[.raw 2 0x35d775f 36 0x4f12e122c082906d22301a020141e5a1c5a1b01b41801b40f0a0d02de0708b319012f02]⟩]
def pts : List (ProductTerm t12.length) := [(0x6a8faebd44,3,13),(0x137853dd89,6,42),(0x963a654d824,7,10),(0x453fbde0a0,7,35),(0x368c26d241d,7,48),(0x742fc3dff4,9,36),(0x645cba72d,9,42),(0x126e171f95c,11,32),(0x13805d336b2,11,48),(0x1eabf5237b6,12,35),(0x2130636f78,12,44),(0x3bccb7f6a12,12,46),(0x19613bedd,13,43),(0x4a1aa8d293,13,47),(0xb4186e6e0,13,48),(0x27f65cdfaa,14,14),(0xd11b972ffa,14,35),(0x8faa258fc,14,43),(0x72ffc20907,14,48),(0x7254869d6f,15,38),(0x29caf6df7,15,43),(0x44e995878,16,43),(0x311703530,16,44),(0x3c46cbb84,18,44),(0xa8e4a9ff31,20,35),(0x102eba67ff2,23,35),(0xaa36ed71cf,24,35),(0x1b371e9130,24,36),(0xad8db0b7,24,43),(0x9feaa3a926,28,48),(0x9724d8588a,30,48),(0x25e309a2519,11,12),(0x603e41bc90,7,28),(0x82444f85a,7,43),(0xcdfee86ea9,7,47),(0x697257fe9a,13,35),(0x96f035f4,15,18),(0x375ed563ad,15,48),(0x3b6b3c496,16,34),(0x45ccc44e,28,36),(0x24e9e95dcee,3,12),(0x989574bfe8,10,11),(0x2ae5df9c14,3,15),(0x81d1ebfc,11,38),(0x958ceba90,11,43),(0xb7a5f91eda,12,24),(0x76e367cd6,12,43),(0x647b9fc0e,14,18),(0xf8f1cee6,14,47),(0x39e18cb235,15,35),(0x160f45392,16,22),(0xaf8234749d,16,35),(0x5ef1cd5960,16,48),(0x24fa9835c,20,42),(0x1fb3c1c2,22,23),(0x2b475e28c0,23,34),(0x2dc5a2d84,24,48),(0xf2164eeb,28,42),(0x3f6cc93c6,32,36),(0x823a15aec,3,11),(0xa55d8bae4,3,14),(0x2e5b6ec6,3,18),(0x1a97ab25a,6,29),(0x7aa6f6bc3,7,12),(0x6f8849f0,7,38),(0xf5b7f69c,9,23),(0xdd6e27df7,9,48),(0xea1f2d6e,10,14),(0xdea0d7cdd,10,23),(0x6285f44bf,10,35),(0x13458af4c4e,10,46),(0x22d2bff4a1,10,48),(0xbd27c61bc,11,36),(0x622aaf46,11,37),(0x3cc244082,11,44),(0x421587965d,11,47),(0x5c81e2d4e,12,14),(0x26b486a3f,12,18),(0xc7dc7ad9e,12,22),(0x53da0870e,12,34),(0x2b82725292,12,37),(0x23f3a048,13,18),(0x8900898,14,16),(0x864c6b6,14,22),(0x472cf1c8,14,28),(0x26e8575f,14,42),(0x1921c89262,17,36),(0x1f4e2f,17,43),(0x805755,17,44),(0x8464592c,17,48),(0xcfafce5,18,23),(0x9c03a37c,18,35),(0x1b1ac62a,18,36),(0x337275f,18,42),(0x94881bc2b,18,48),(0x1caf6a28,20,23),(0x96d245d62,20,48),(0x67de17fa3,23,28),(0x2b612a,23,42),(0x11db59ad11,23,48),(0x187d3de1,24,38),(0x455debe,28,31),(0x797d7951,30,42),(0x60418b,30,43),(0xdb14419,32,42),(0x136100d,32,44),(0x2f003b4641,32,46)]
def sqs : List (SquareTerm 13) := [(0xee6f5fbed8,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x6522916059,![0,1,-1,0,0,0,0,0,0,0,0,0,0]),(0x4ebbedeeeb,![1,-1,0,0,0,0,1,0,0,0,0,0,0]),(0x2264f7a7c0,![1,0,1,0,-2,0,2,0,0,1,-1,-2,-1]),(0xd85b96760,![4,-2,-1,0,-1,0,2,2,0,1,4,-1,-2]),(0x1af5b5cb0fa,![0,0,0,0,0,0,1,-2,0,-1,1,2,-2]),(0x13e2127c2b,![2,0,0,0,-2,0,1,1,0,1,0,-1,-2]),(0xf2074813,![3,2,-1,0,-4,0,-2,5,0,1,-2,-3,8]),(0x4ae2884258,![4,1,-3,-2,0,-2,3,1,-2,0,3,4,-1])]
def scale : ℕ := 1
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t12 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N12

namespace W22Vega13.C28.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x19feb3,0x1111011020011,[.raw 2 0x1575ff5 26 0x12905210a1f051c0a1a051505140a11050f430d019b15012602]⟩,⟨2,0x19984b,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013002]⟩,⟨18,0x4136d5,0x300100111200,[.raw 5 0x197e727ce4e73e739 15 0x9260a0b04012d0a17120e320a0509,.diag 10]⟩,⟨36,0x1fd521,0x1110010300112,[.raw 5 0x52977b2ef7bd94bb 21 0x2932f022d092c092b5a0e140d04a60c190f0b2802,.raw 4 0x111ff1ffff11f 33 0x5e2d01cf2a01cf290bc326018cd023049c20049c1a10961007ac0f08b313072802]⟩,⟨3360,0x260b33,0x110610504312,[.raw 12 0xabe389389abec94389abebf4d9db54389389d9d 49 0x35a92f12e02e01fc2c02912b1980231f960e0a0d552c3e2b202a35db2812ae2602c01d07ac1704ec1277f60c189c0a0a15,.raw 13 0x118673d39ea30cfb073d461a0a118673d6e69cf5186 46 0x3862e02b6230402c72d09b02c01d92a018c9e2608ae2119c62019c61f21f4182ad41519c614449a1162cc0e2319,.diag 630,.raw 11 0x40080100200400801b7e0040080100200400 36 0xca72a01e1cb2603c3962303d6ee2220e8207b861c20e81a7b86197b8610521305df0602,.raw 11 0x64c6dadb72664c6dadb72636dc98db5b6b6d 24 0xd902401a81d01a81b01a818151415120c01931401931204]⟩,⟨18,0xcc093,0x300100121100,[.raw 5 0x197e727ce4f939f39 15 0x9260a0b04012d0a17120d320a0509,.diag 10]⟩,⟨2,0x313612,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x75b34,0x310100121100,[.raw 2 0x1ddf75f 12 0x126020c020a060130020704,.raw 3 0x6924924924 8 0x130012f04020c02]⟩]
def pts : List (ProductTerm t13.length) := [(0x461a74,3,7),(0x1097d9,3,20),(0x4c518,3,41),(0x185fb92,3,47),(0x2b61c90,6,47),(0xe2856a,6,48),(0x1eb7060,7,12),(0xa33ae9,10,14),(0x4f9a73,10,18),(0x81b199,10,23),(0x25f610a,10,46),(0x2cf54a2,10,47),(0x14a850,12,22),(0x9d86bc,12,23),(0x9f101d,12,39),(0x6e17b,13,43),(0x20a2fb,14,20),(0x323525,14,30),(0x1e0def,14,35),(0x4bfe8,14,43),(0x3f3e0e,14,46),(0xbb49fd,16,38),(0x405b1,16,43),(0x609614,18,36),(0x5591be,18,37),(0x319e17,18,38),(0x9e944,20,23),(0x24c62,20,43),(0x1af6d5,32,47),(0x54456d,32,48),(0x55eec,35,36),(0x1d17c1a,36,47),(0xe22a7f,36,48),(44480,37,41),(0x1669c8,38,38),(0x89637b,38,47),(0x38d97,43,46),(0x86e65,43,47),(0x2811f,44,48),(0x2d04578,10,11),(0x137359,3,13),(0x25a43b,3,14),(0x34accd,3,25),(0x696660,3,39),(0x8b5878,3,46),(0x4305e7,6,20),(0xc9e190,6,35),(0xa00c6,6,43),(0x4cbf02,6,46),(0x3c923d,9,36),(22777,10,43),(0x1d76ba,11,38),(0xc574dc,12,20),(0x5a4588,12,24),(0xd5d45,12,43),(0x365a8,12,44),(46904,14,16),(0x49cec,16,22),(0x2ba34,18,25),(0x1ac282,18,39),(6958,20,42),(0x2ad626,20,47),(0xe4007,23,35),(0x349314,28,36),(0x100daf,28,46),(0x1c0614,31,35),(0x2d4817,34,36),(0x4839b,35,44),(0x419ad1,36,37),(0x36a35,36,38),(0x40d3b,36,43),(0x20dfa8,39,47),(0x66e9a,40,46),(6573,42,43),(4363,43,43),(0x19a46,45,47),(0x84b6d,46,47)]
def sqs : List (SquareTerm 13) := [(0x315a4f8,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(885,![4,-47,93,-24,137,-154,-76,-162,-99,-103,-71,256,44]),(0xd8cf8,![1,-1,-3,0,1,-1,4,-1,1,0,4,3,-2]),(0x4b65d,![1,-1,-2,-4,2,2,0,-2,2,-2,-2,-1,-2]),(4805,![16,-2,29,22,-64,38,-22,64,-9,23,-1,-64,7]),(85567,![9,-10,-13,3,16,1,0,6,-7,6,-8,-8,1])]
def scale : ℕ := 0x1361400
def width : ℕ := 70
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t13 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N13

namespace W22Vega13.C28.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨18,0x1b0b69,0x1311011000211,[.raw 5 0x789cf939f39ce4e7 31 0x2d30012d2d250a20121d0418181712150e14560e0e0d2806191909260a0b04,.diag 8]⟩,⟨18,0x1cdf23,0x300100111200,[.raw 5 0x197e727ce4e73e739 31 0x9260a0b042d30012d2d250a20121d0418181712150e14560e0e0d28061919,.diag 10]⟩,⟨4,0x37fdc3,0x4000100131200,[.raw 4 0x5888888888c88 21 0x30c020f2605250a230220041b040e0a090a070a11,.raw 3 0x6db2d964b6 27 0x2260202290a21141f0a1c141a0a150a1414110a0f01860d019b15,.diag 3]⟩,⟨36,0x361ccb,0x1110010300112,[.raw 5 0x52977b2ef7bd94bb 21 0x29330022d092c092b5a0e140d04a60b190f0b2802,.raw 4 0x111ff1ffff11f 33 0x5e2d01cf2a01cf290bc326018cd023049c20049c1a10961007ac0f08b313072802]⟩,⟨495500,0x128392,0x110140301120,[.raw 20 0xa8e9d6808768087ae8115bef96c6d7a268390b81a268344ae750379cb533a8f01 64 0x6869c2e0aa82d03c82b01c1c7264db61e1c901d3ff41006f4e203100cf52d0bf62b06869c2302e6fe1d03838e194db6144db6110dc2100c8cb80c0294c80314,.raw 19 0x5392936f666dece6fdaa79419bf6b6850f5e22da1437daa6cd3058949d38c5 71 0x2b3b62f05942b108d2a0282cc260abc9e23029ff22243ac2001ffee1d57981457981201dc8a101603c82c02fd872605e89223018ae01901b8ba176ed00e01b2f40c03838e0610,.diag 0x4213a]⟩,⟨136,0x1fa637,0x1010410301200,[.raw 9 0xf983be60ef97cc1df3077ce060f07 24 0x73002072d072c69264620461b461a4611700e10dc021913,.raw 8 0x54ac54ac5454acdcac5454acac 36 0x2c3002022d102b082a01fa280390260da423501e02841d02841950110e880b0390091919,.raw 8 0x6f916f91f76f916f916f6f9191 27 0x11300203a92e112d112a06d22402d41d01aa1801aa1701aa121911]⟩,⟨21000,0x120ec5,0x1101601510432,[.raw 16 0x689080008000800080008000800080008000800080008000d208 42 0x2ef00c025ae92f07c02c03d12b29822813f61f01961c13f61b01961a12e01613f61526d61210b40e0419,.raw 15 0x367472610591b3a30fcbd60d9d27882e4082c9059378c3ea8 44 0x642e7e2d089a2610b41d04d81903a41103a41041d00c319c031220842e542b20e82303a41e0bdc1903a4140c,.raw 10 0x3133b7133b713c4cedc4cedc4f133b4ed 34 0xb2d0b2c1a872618e2256e200ae21b6e1a09f4150ae21109f40f0ba40e1602933002,.raw 15 0x360940534d5598de3bd6c128b96c02bd75a6ab4d55d11ad0d 60 0xcf22f1f2b432a192802de2640ba23018c1d0ce8190594124cc80b20b606161df1300e2d342b02de281ac82609b02308b81d059e1410b40a06a00914,.raw 14 0x20dc7adb3383a03338cce1eb68370c5acce33388370c5a 31 0x5e2b5e2a2da8240fc61d6e1b0fc618089a120e12ae3012ae2e6e1424dc0608]⟩,⟨14130,0x15c258,0x6510410301120,[.raw 14 0x2c4471f16b4b111b645262c44873320c5261498f87a67c 55 0x59ba2e362d02a82b2ef0230bc81e049c190bc814158c0305114e2d05e42608c2230ac21d09d61902a81103ae1001860d23e40c1ebc0314,.raw 14 0x1e01ab6c88580767bb7806a27ec6eadb7805e01613630b 48 0x12bd30282b34982306c61d04a6140a9e0a01b4060e08d12f0f2b272a15be266c1b08cc1904a612340e2f980b148a0614,.raw 14 0x1eb294ba52ebce387a473a52e7ac9eb247391ce94bb212 33 0xcf22e21862407e01819e406080cf230422b422a0aa81d02c81805941207a2090e,.diag 3860,.diag 4770]⟩]
def pts : List (ProductTerm t14.length) := [(0x5b72c81,3,7),(0xdfa5f3,3,14),(0x30b2b9,3,24),(0x43e19c,3,47),(0x195e04e,6,35),(0x765a65,7,20),(0x2250349,7,48),(0x4860a1,9,30),(0x511e6,9,43),(0x11414dd,9,48),(0xaa878,11,43),(0x1022ff,12,35),(0x55cda6,12,37),(0x8a7d52,12,46),(0x345afa,13,35),(52477,13,43),(0xdf9a5,14,20),(0x3d95f,14,30),(0x3a08e,14,43),(0x7c0ada,16,37),(99637,17,43),(0xc5bbb,18,37),(32270,24,43),(0x6ee93,24,48),(0x3c1f4,25,43),(0xfb0c3,25,48),(0x39a11,29,32),(0x1c595f,29,47),(0xb524cd,32,46),(0x1a091f3,35,36),(0x166e070,35,48),(0x118e0dd,38,38),(0x55dd3,43,46),(0x7b049,45,47),(0x26917,45,48),(0x1970096,46,48),(0x156dd0e,3,11),(0x1067458,7,12),(0x5f1aeb,3,9),(0xa9d9cd,6,6),(0x116ba60,6,9),(0x591ae,3,27),(0xa3620,3,43),(0x1b569,3,44),(0x24420,6,20),(0xbc187,6,25),(0x2537b,6,43),(0x43c4a4,6,48),(88015,9,18),(0xa3afd9,9,36),(0x143ac89,11,35),(0x1db02,11,45),(0x545d92,12,24),(0x72208,13,38),(0x8c5ee,14,16),(0x13320a,14,25),(0x33d9e,14,45),(0x1f19a,16,35),(0x7c33a8,17,35),(67876,18,45),(0x19e4d,18,46),(19365,20,38),(0x98f52,24,35),(25258,25,25),(0x95c90,29,29),(90449,29,38),(0xb770f5,29,46),(0x266619,34,46),(0x85268,35,41),(96915,35,42),(0x166342b,35,46),(20671,37,41),(29459,37,43),(69415,38,46),(0x85911e,38,48)]
def sqs : List (SquareTerm 13) := [(0x263efbb,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(26714,![2,-5,6,7,11,-5,-4,-8,-7,-16,-10,10,7]),(0x16e530,![3,-2,-2,1,-1,-1,1,-1,1,-1,4,2,-2]),(257,![78,4,-168,104,155,26,-90,230,-256,-39,91,-216,101]),(0x1012f8,![0,0,0,4,-1,-2,0,1,1,3,0,1,2]),(8145,![24,-14,-4,-1,-29,0,7,46,0,15,37,-64,6]),(0xfc646,![2,-2,0,0,-2,0,4,-1,1,-2,3,3,-4]),(245,![30,-101,-199,100,161,18,256,6,-36,69,-87,-13,171])]
def scale : ℕ := 0x5e13d8354b7fc729c40
def width : ℕ := 120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t14 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C28.N14

namespace W22Vega13.C28
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := N20.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve19 solve20
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve15 solve16
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := N25.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := N26.conclusion
theorem solve23 : AffineWireTree.Solves t23 goal := AffineWireTree.combine t23 l23 goal solve25 solve26
theorem solve24 : AffineWireTree.Solves t24 goal := N24.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve23 solve24
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve21 solve22
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve17 solve18
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := N12.conclusion
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C28

namespace W22Vega13.C29
open QuadraticCertificate FlatCases
def t0 := roots 29 true
def l0 : Linear 13 := ![0,0,0,0,0,0,-1,0,0,0,0,0,6]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C29

namespace W22Vega13.C29.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x117df2706a8,0x1111011020011,[.raw 2 0x1575ff5 28 0x1290a21051e051c0a1a051705140511050f0a0e3e0d019b17012602]⟩,⟨2,0x95f4bec0f0,0x1111001020011,[.raw 2 0x157dff5 29 0xf2f012e28230120011e121d0119011501120a0e05062d170126020704]⟩,⟨24960,0x16648758000,0x8701601543021,[.raw 13 0x1600b005800e01600b001c02c00700b005802c00700 46 0x13802e1dc02d10c02b01a5801e19801d41801c19801941801701a5801401a5801319800e01cd800d0f1906801002,.diag 9680,.raw 16 0x76c676c68dd776c676c68dd776c676c6d84676c68dd78dd776c6 46 0x99d120273a92e39ba2d1de32c48c6290192e62003abde1b0192e61803abde150196f81103abde0f0192e60d1e17,.raw 15 0x2a7a50bd4ca553d577aa652a9eb51d301a88d54ca6994b01a 50 0x68290ed8264ee0230e831202a01108900e049c0b0e0ba02a019729388c271dbf2616c024059e2332c62205ce1e07a6150213,.raw 14 0x29c045829c05c03c80a701160a701160a7029c0a701160 23 0x3c802409e01d09e01b09e01809e0120a25c02409e01404,.diag 23100,.raw 15 0x7fc0800100020004000800116820004000800100020004000 11 0xba02f0215a02f20c00604]⟩,⟨17000,0x1575ef691c0,0x7610510401320,[.raw 15 0x2b485690ad230343890569181a1c4853203c00ad236d86068 31 0x1882e15a01005a80e0601882d442b0da4280ad01d0ad0191ac8091ac8060e,.raw 16 0x8273827382738273827382738273827377517751c4db82738273 44 0x392e020efe2d0efe2c04c42b05e795264af61f01c3941b4af61601c39415028e8a1101c3940f02a9a20e1b17,.raw 14 0x1bb1711da2118d6e0d662ded1f8469c1856d98b68861f1 68 0xcdd290ce5f22301bed02234c01e04ce1c0189de1b04ce1907de18698016559e141e80120183f01105c2a009211b102b2b290af826319c2428d02301a01c0182176e1210,.raw 14 0x282071a16f0e0938245e19c68a082d02a0817865bc1c68 25 0x42b4241e1d06d21b0298140806b41d06d21804ba1406d21208,.diag 15050,.raw 15 0x6fa880010002000400080010c820004000800100020004000 12 0x6a02f022fd42f42b4060305]⟩,⟨18,0x563899959c,0x1411013000211,[.raw 5 0x789cf93c739ce4e7 15 0x12c0a14120e050709260a0b0a0606,.diag 8,.diag 8]⟩,⟨54,0x1546cd2d25c,0x1111013000211,[.raw 6 0x514517b168efbefb145 18 0x192f032e0196221e1b360e050b1b26230604,.diag 19]⟩,⟨8880,0xdf5d46d600,0x7101601543021,[.raw 13 0x13186f0cc6166931898c17f6630fc1e6e4c626305fd 47 0x1f62e09fe2d05ae2b35cc1e189c1d17901c189c1917901716a71435cc13189c0e34c00d0f19322e028b1403941006,.diag 780,.raw 15 0x3ec87d910751f643ec883a8fb21f6461787d9107520ea3ec8 40 0x19c120253822e1db62d16dc2c35cc2907a22102adbe1b07a21a02adbe1501eaba1102adbe0f3715,.raw 13 0xd30339e0d166f07dc1a2cdfa4067382860d3068e57 42 0x65290dbd2630862301ca1b07f21202c01113880b020f02a72a13dd270cc0240be6230cc02205b215020d,.raw 13 0x12585c650e12ebefba1c2e324b09ac92c50e2870b8c 25 0xd952403bc1d02dc1b03bc1803bc120a15c324601b03bc1406,.raw 13 0x1ff080040020010008004c820010008004002001000 11 0x6a02f0205a82f0bc80604]⟩,⟨570,0x5e384fd4978,0x1100100131200,[.raw 10 0xd836312c48d8c4b123610a42b12c4b12 25 0x502f01f0265a2428230a2212110a0e03e00b10012e029d2a04,.raw 11 0x40b81702e05c0b81702e05e137b302e05c0b 35 0x12e0204bc2e01be2d01be2c03b529029d2111891b029d1a11891511891111890f3715]⟩,⟨359100,0x186506c72d0,0x7610510403120,[.raw 20 0x6b52171d4f71d4facf996bbd96b521acf996bbd9876b345c3b71d4fc980bacf99 64 0x18a72e29d61703a4981002d80e0801c5fd2d01adee2b0380fb280891e6231285a61d02c9c41b0ee4ca1902c9c41502c9c41102cfbc0e3785a8093785a8060a19,.diag 0x56edc,.raw 19 0x3c9bc86050ca13d19b1e4723583c70c0a36b9c590cb78ff4966d59427c9694 59 0x68972609d6fe234d981e1cad1b28fc18249c1645a91476940e059ef8091228fc2b01b6dd291bc6af264fbfb2243380c2230399d81c089fb2120a0f,.raw 18 0x32a4d55cc4fd04ee98bba6272e795731ca936b5e0ca935cb9e3f4115731 30 0xafade2452d21d018ca31b2489140839d11d018ca318689a14018ca31208,.diag 0x418b6,.raw 19 0x71434800010000200004000080001199b20000400008000100002000040000 14 0x1ccec2f020286de2f03d3ca0604]⟩,⟨54,0xb7f52aa03c,0x3110011000211,[.raw 6 0xb145efb144efbefb145 26 0xc2e032c09b02404d8231e1e03860e1906190f012f1b26360906,.raw 7 0x70810204081060408102040 8 0x12f02082f090604]⟩,⟨9260,0xccead83580,0x7601501413021,[.raw 13 0x12c09604b00a012c09601402581180fa04b02580500 49 0x15a22d17ca2b48ac1f018ca81e02aec01d02aec01948ac16018ca8142cec1301a7e8113eac0e4dfc0d3719402e05c01004,.diag 200,.raw 14 0x18e1638684a6386147a1298e1c3756fc8e5684aa129ae9 44 0x181291591262996230ada1201d01106f80e020d04290cde2764260488240ea62305ad22211e681b01891512,.raw 13 0xe79700dc32013e0fb863805cf256e73cdc32e18e01 25 0x16932403cf1d181b03cf1803cf120a0e832403b71b03cf1406,.diag 6260,.raw 14 0x37fc800200080020008002208800200080020008002000 12 0x4882f0217fe2f2496060305]⟩]
def pts : List (ProductTerm t1.length) := [(0x69dc409ca,3,14),(0x4fd73c25212,6,34),(0x5a8627c4bf,6,43),(0x1aba701844f9,7,10),(0x28dd6e64857,10,23),(0x3b49cbb381c,10,30),(0xf51c2bf4,10,41),(0x24f26cf804fc,11,29),(0x712f72c54af0,11,36),(0x3c2217d984e,11,46),(0x2c3e60e5432,14,14),(0x19fa917001f,14,18),(0x1b83bb05172,14,28),(0x158f5563174,14,35),(0x7e68c1dcd9,14,43),(0x3e3d3739b54,15,36),(0x4ddb31cfb98,16,38),(0x59d60591296,16,42),(0x262fe16ac,16,44),(0x3f6acf584,16,46),(0x8af285682,17,46),(0x1724958a02c,18,24),(0x460e1a14834,18,38),(0x4579c4799ae,18,42),(0x3ceefe1f8e,18,44),(0x3db434a2c2,18,46),(0x20a7359bd3c,20,35),(0x6ec9ba826,22,41),(0x1b98f34fcc0,23,35),(0x1854312daa,23,41),(0x29e6464e664,24,35),(0x1d236baa284,24,38),(0x1962cd1060,24,43),(0x211c11b2cc0,24,47),(0x24104a1a2e2,25,47),(0x103cd9b0b28,28,30),(0xe937325944,28,36),(0xd3aa0f3a9,32,43),(0x2efb7421ac,32,46),(0x1acb0965c54,34,46),(0x19efbf39da,35,46),(0x1479b60c5f89,35,47),(0x1be1125cb16,36,46),(0xbadba07f1c,38,41),(0x2146312f22c,38,47),(0x7957ccbb6f,41,42),(0x7ebeddc29,41,43),(0x130ff08a9,41,44),(0x3b168a8bf2,43,47),(0x148f9688b,44,47),(0x795fc9ad3c,46,47),(0x293bacc1741,6,35),(0x26946286886,9,14),(0x8726e09c79,10,18),(0x1428e6a8dcc,11,27),(0xb83496f8b5a,11,42),(0x56c099d2b,14,23),(0x10aa31c357,14,46),(0x3006d44a7,15,43),(0x61537fc254,16,27),(0xcfb390977c,16,36),(0x3d1f7be470,18,29),(0x3e4bd37082,23,47),(0x447f9c055e,24,24),(0x298c27bba8,24,46),(0x7fc596,28,41),(0x56fda8f3,30,43),(0xdea19f6d,41,46),(0x7206c4eaf,7,14),(0x516cef84,7,28),(0x3287dd6fd,7,43),(0x3b966f8cd1b,10,11),(0x6be58e22d,11,14),(0x6ca2bec8,11,31),(0xa00e9d990,12,34),(0x343f48bd0a2,12,35),(0x707e8ea80c,12,43),(0x5e89f162,13,14),(0x3180abff4,15,46),(0x11f42c794,16,29),(0x115baadb,16,43),(0x4b5bc23c,18,36),(0x31612854,21,23),(0xd877fc8,23,24),(0x2666fe840,34,47),(0x201b43cc,36,41)]
def sqs : List (SquareTerm 13) := [(0x1ef036c4a,![-17,18,18,-2,-17,-2,-15,23,-2,-17,18,-7,-14]),(0x3a9c4231d8,![1,3,2,10,2,-10,0,0,-10,0,0,0,0]),(0x896ec53616,![2,3,-3,0,-2,0,2,4,0,6,3,-8,0]),(0xf097058e3e0,![0,0,0,0,0,0,1,-1,0,0,0,1,-2]),(0x7b06ca716,![3,5,3,0,-2,-10,3,-1,-10,2,1,3,3]),(0xb777ca650,![22,0,-3,20,-12,-10,-2,14,-10,-2,16,14,-9]),(0x136aa1ef0,![25,43,-48,-30,-8,-10,5,47,-10,43,34,-64,28]),(0x6ea75ea4,![13,3,-62,0,55,-10,23,-37,-10,-19,17,13,-19]),(0x1a4e63e8,![56,15,-246,-20,222,-50,92,-147,-50,-75,68,50,-77]),(0x2b0264a9e2,![2,-4,-1,0,3,0,-2,1,0,2,-4,0,4])]
def scale : ℕ := 1
def width : ℕ := 65
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C29.N1

namespace W22Vega13.C29.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x48c897571f0,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0x44a2019a5f0,0x111001020011,[.raw 2 0x357dff5 40 0x42e012d01c823501d0a1c280e0a0d01e10f012e0a265a2428230219121802170210020f0c0e3715]⟩,⟨2,0x3611c1934c8,0x1111011000211,[.raw 2 0x1575ff5 28 0x1290a21051e051b051a05170a160a11050f3e0e050d019b17012602]⟩,⟨2,0x549a6cbafac,0x100100111200,[.raw 2 0x37df57f 10 0x126020b04012a020c04]⟩,⟨11700,0xb6905ad60,0x1176501430021,[.raw 15 0x1aba87b90f712f3486e87b90d6a4372f0a90dd0f72c16435a 51 0x4882e04fd2d03fb2901821d01821909920d039baa0c02a6c409051129d22f04882b5bb4242dda2320a61e09ac102dda03050f,.raw 15 0x3e2c7b550af9f163e2c857cf8b1f166be07c590afa15f3e2c 49 0x1ea1201820b045a8b2e20cd2d18b02c39d82909922102842002c3fe1b0b961802cd901501f1dc1102c3fe0f02840d2d19,.raw 13 0x171c2ab6316e3971cb8e155ae38e39b8e5c71c72556 40 0x7842f26ef2438d2230aad225519551503c713049c125511551003c70e1603c71803c714158c0a06,.raw 13 0x192412536df249924c92092b248db7c926491b6e24a 20 0x2dda2404c91d04c91b04c9120804c91804c91404,.diag 8840,.diag 2500]⟩,⟨6,0x230c34ff858,0x1001100131200,[.raw 3 0x3fc9fc93ff 26 0x326040c060906322f042e012b03902401c8230a0f01820e4b0f,.raw 4 0x68888888e8888 35 0x20c02642f752e382d362c752908fe20141c04f61b04f61a049c18140f049c0d0ed319]⟩,⟨11520,0xd1f5830000,0x1610510403120,[.raw 15 0x1e9b7b98c65e816b197632f71898cbd0144a92c65ef4bdc62 56 0x3f2e04f1140c9e1025fc0c0804efea2f11882e10872d0ae12c2ecc2b3e8e240cb62003c5c21d03d1f81902a4fc1102b1b20e05cce6063c19,.diag 10620,.raw 15 0x4c579d9ae56dcadcecd72b6d8c732dc603925ae56dcadb631 37 0x1fd22f01902e512c2af215050951290cd42614b22306aa2206aa1201a21107cc1004f60b10,.raw 14 0x1e8e8fb5e8eb3e361c7a3a3ed7a3a0697a39e8e7a3a3ed 32 0x23ee2401b41d01b41802931408099224038c1d04c01b038c1802ad1404c0120c,.diag 1530]⟩,⟨2900,0x2846fa36d80,0x1710610543120,[.raw 13 0xec08004002001000800400200100080040036a9000 43 0x2c00c0201b42f04fe2e04fe2d04a72b572931c81e06e61c06e61b06e61a2b86142b861324102b860d1e1b,.diag 1360,.raw 10 0x2febf883bfafe20efebfafebf88320efe 41 0x28f52e13c62d0acf2c19e2292bfe200197be1b2bfe180197be153e98110197be0f2bfe0d5a177f1202,.raw 12 0x24e7125969ba9ba596b9ac62a82712596596b9a 51 0x1c2d262929b42303f4226420641802fc1406f01001b40f640e20e80c05170da42f222c36290ac62605bc2406b41509b012050f,.raw 11 0x44aa248f7796f247b44a2562a8948f51ed12 23 0xbaa24311d691b31180191140a601d281b601801911208,.diag 1160]⟩,⟨27580,0x1bb1d504860,0x6101501432001,[.diag 10320,.raw 16 0x730e730e936b730e730e936b730e730edeca730e936b936b730e 49 0xcf9120202e5c32e01cefa2d5ab92c01dffe2905de92200ab7b21b05de92180ab7b21501aaa8110ab7b20f05de920d5a17,.raw 16 0x8d0f5c9f8d0f778e778e8d0f5c9fc7f7772a9fa78d0f8d0f5c9f 60 0x19ad82f682c0fb1290380c92603f2862403d19e2372882201b9d0120284800e28d00b0a1507b82e0397294fbf2603ae8a2407fb922301c1e0140a0d,.raw 16 0x7ad97a7595645f86cb4295647a757ad95fea7ad9956495647a75 22 0xae31d141b0ae3180ae312086bde240acf1b0ae31406,.diag 15080]⟩,⟨20310,0x1273b7711c8,0x1710610543120,[.raw 15 0x2ddf5de4bbcaccaaef25de5665577959955de4bbcbf245995 60 0x11871002930c0448d42f01c9bd2e01b2ec2d0194cb2b05d4a61e0fdee21d0488da1c0fd6c8190490f417089a1505e2ea1405eb841109f3de0e01961b,.diag 12135,.raw 9 0x16eb716edd6e2ddbadd6eb716cb76e 46 0x8a5b52e02cad52d02bcbe2c05dae02903a281211d8cd31b03a2811a1d8cd3151bfeed111d8cd30f02ca15371202,.raw 15 0x271e957c9c7938f66cf4e3d2afbab0d9508bf49c7938f4abe 51 0x172e03a12d0587d42320ca186df6145cd40e20ca0d01a2f20a0a110bf02f632913ab2647a0242ca1230bf0220ea01201f40e10,.raw 15 0x42ea85d50bab345517c85d50baa175345885d50baa17542ea 23 0x64b22405ea1d05ea180605ea1b05ea1405ea122a8e0908,.diag 10915]⟩,⟨27580,0x146c1d14d50,0x6101501432001,[.diag 10320,.raw 16 0x730e730e936b730e730e936b730e730edeca730e936b936b730e 57 0xcf912020a9f9c2e0a9f9c2d02a0c52c01c7deff2a05aafc211bf0ae206be3941d05aafc1a6be394191bf0ae1801bbd5fa0f1bf0ae0d069619,.raw 16 0x8d0f5c9f8d0f5ea790758d0f5c9fc7f7772a9fa78d0f8d0f5c9f 56 0x19ad82f682c0fb1290380c92603d19e2372882201b9d0120284800e28d00b0a1307b82e0397294fbf2607a0902407fb922301c1e0140a0d,.raw 15 0x3ad974eb5591c36f25baac8e9d5d6c9fea75b35592ab23a75 25 0x31e7240ae31d141b0ae3180ae3120a39f7240acf1b0ae31406,.diag 15080]⟩,⟨202350,0x3f28997a228,0x7610510403120,[.raw 19 0x363696c6d2d8da68e4fb63696c6d34727db1b4cc231611f6d8da73cebd1c9f 54 0x3cf2e01b0be100430ba2e38d02d22f62b01f7ed2a049eca2802dd9c1e04b6a01d04b6a01963921301d9840e0dd28c0c0dd28c090519,.diag 0x2563e,.raw 18 0x12ecaa30092eca4bb2bb2264bb2a8c02ec89ae6706d9592eca4bb2a8c02 58 0x9812e01e72d0cacee231286180285aa1401b4bc0e12860d5a9e0a021174b42f0c952902b08d2605bab82402a3822374b422018bd81255bc0e10,.raw 18 0x275a878a59e296cff3a75a878a59e2969d6a1e2969d6a1e29678a59e296 25 0x7e0ca243aea1d3aea1b3aea18083aea143aea120394a60906,.diag 0x1b936,.diag 0x2835c]⟩]
def pts : List (ProductTerm t2.length) := [(0x1dbcf3fd701e,10,16),(0xbc9e950b98c,10,18),(0xa7e7fa64a16,10,23),(0x10ed422e8ac,10,41),(0x1ed0278d5502,10,47),(0x23b13a915a0,11,29),(0x15ff59c24a5ac,11,36),(0x3985b222896a,11,38),(0x4c1341f57b7,11,46),(0xdb918f08bb8,12,23),(0xca7a55b41f0,12,25),(0x394cac12f09,12,43),(0x2846d7aeadb,12,46),(0x396dd1cc01a0,12,47),(0x3f6f00b7267,14,14),(0xc6ff7b4b208,14,16),(0x82499a03aa9,14,18),(0x3295ce092ba,14,28),(0x84a8c35d30,14,43),(0x6a08f73deb8,15,36),(0x1f95b87dfb,15,43),(0x8ca0753a84,15,46),(0x28569d578c6,16,29),(0xd829e934350,16,36),(0x11be0bb0f452,16,38),(0x3ed4f2a782c,16,42),(0xb3e44d463,16,44),(0x7528ceb7e7,16,46),(0x140405794be,18,29),(0x96b422747df,18,38),(0x1b2f36d7345,18,42),(0x1da710ed0,18,44),(0x77382d033c,18,46),(0x14ff8a92d0,20,25),(0xf2a28fffe4a,20,35),(0x11b3a069994,20,47),(0x847b45669dc,23,34),(0x50062ecd364,24,35),(0xc31161707,24,43),(0x2aef142560,24,46),(0x1cc3bc7abe2,28,36),(0xe33819c2a6,29,30),(0x27b3b980cc,29,32),(0x45ed51ebc4,29,46),(0xb35acfda6e6,29,47),(0x3128e5882e0,32,36),(0x281aa40ed76,34,46),(0xe40745afbf,36,46),(0x560922a056,38,41),(0xcbcfd7acd,41,43),(0x24f1c891c,41,46),(0x2a8254ef1e,6,12),(0xb79693cbc,7,43),(0x3432d18362,10,36),(0x47b43335,10,43),(0x3b7285b3e0b,11,14),(0x3534138594,12,38),(0x32318f408a,14,20),(0x7715980424,18,24),(0x21ad34bc34,24,25),(0x1e457fbcbf,7,14),(0x37cd6f76bf,8,46),(0x98d2ba18da,9,14),(0x3f94997e,11,44),(0x9a2113f3b0,12,18),(0x19748e17e,12,24),(0x2b1e9bb2dc9,12,40),(0x2217387b3,12,41),(0x2558a78f6,12,44),(0x13a2b6ce4,12,45),(0x1775546a,13,20),(0x36105b8c7,14,23),(0x1088edeca,14,24),(0xd8d05970,14,27),(0x634afc9ba0,14,34),(0x6ff7dad74,14,46),(0x4698ff07e,15,47),(0x13c561baee,16,47),(0xaaf63680c,18,36),(0x2989f4152,20,23),(0xf359637c,22,41),(0x92ec0cda,24,47),(0xb070a558,27,46)]
def sqs : List (SquareTerm 13) := [(0x1cc81d67,![11,84,16,40,74,-210,11,-58,-210,-81,122,215,-256]),(0x56d4264,![255,-182,-163,-140,95,10,255,-131,10,246,-171,154,-59]),(0xcd60f8b,![186,-46,-56,-70,130,-230,186,-109,-230,189,-94,256,-170]),(0x621be5650a,![2,8,7,-10,-16,0,2,9,0,4,7,1,0]),(0x6877130d,![49,217,15,-60,-113,-180,49,-58,-180,-54,256,180,-135]),(0x6c039a90fb,![3,1,0,0,-4,0,3,3,0,0,3,-2,-3]),(0x11de5ccde,![44,25,2,50,-58,-20,44,40,-20,-4,49,-31,-46]),(0x4031401c,![181,115,-91,-180,-16,-190,181,-97,-190,151,120,180,256]),(0x369541e8,![145,-60,73,90,-113,-60,145,156,-60,-96,43,36,-256]),(0x3416a2635,![19,-71,-15,0,40,30,19,-25,30,7,-64,25,-25]),(0x28ec3f24,![159,39,-37,-130,14,-180,159,-84,-180,256,-5,175,61]),(0xfddd8d0,![258,-28,5,80,-225,-20,258,72,-20,-174,178,78,-112]),(0x7508041,![147,-166,-69,70,-99,200,147,10,200,172,-168,-161,256]),(0x101cc6f8,![55,-224,-119,80,244,40,55,-150,40,-161,-135,138,-107])]
def scale : ℕ := 1
def width : ℕ := 66
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t2 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C29.N2

namespace W22Vega13.C29
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C29

namespace W22Vega13.C30
open QuadraticCertificate FlatCases
def t0 := roots 30 true
end W22Vega13.C30

namespace W22Vega13.C30.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨2,0x2212b91d40,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨2,0x2fde7d0c40,0x1111011000211,[.raw 2 0x1575ff5 27 0x121041f031b011a0416031502130511030f120e060d3c17012602]⟩,⟨2,0x4014ef8fe0,0x1110110101120,[.raw 2 0x15d775f 27 0x321011e011a02170215031401130e10020f010d140b2817012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x14a58c97f40,7,22),(0x115843d640,7,43),(0x1a8d40cd40,10,23),(0x74b5934d40,11,29),(0x136e1841700,11,32),(0x5f275d8b180,11,36),(0x1ba0375da00,11,41),(0x1c0a746640,11,43),(0x30c18cf40,11,44),(0x2019df46b40,12,24),(0x31e9d0913c0,12,35),(0x3f767c12c0,12,43),(0x53e6034a0,12,44),(0x47a6a88e80,13,14),(0x19c2e9ca60,13,41),(0x7d8463400,13,46),(0x1882263a00,14,18),(0x2fcc28e8c0,14,23),(0xf1c82a5c0,14,28),(0xfb22878ca0,14,41),(0x2e53607d00,16,16),(0x1a5beabf80,16,23),(0x2920b62580,16,28),(0x29284eec0,16,39),(0xebf53f35e,16,46),(0xdcf1d4c0,17,46),(0x22b087ac80,20,23),(0x6aff39c0,20,42),(0x1541bf9f40,23,23),(0x5e81ea9400,23,35),(0xaa1b3140,28,28),(0x25cd910800,28,31),(0x3d4293d80,30,42),(0x62041fc0,42,43),(0xa671a1cbc0,7,10),(0xf0354940,3,42),(0x467c703880,7,15),(0x204206b00,7,16),(0x191a8d6340,7,32),(0x12fa3d86ac0,7,35),(0x110dd212c0,9,42),(0x928f4a5ac0,10,27),(0x1313e3c1c00,10,31),(0x32882b2e00,11,28),(0x1e99fb0600,11,31),(0x230ba0fa36,11,46),(0x60f3f2400,12,22),(0x2777d527640,12,34),(0x22c40d480,14,42),(0xea7edd5e0,15,41),(0x60bd0bb80,16,42),(0x39c22d540,18,23),(0x16460bbb00,18,28),(0x2f9b9220,18,42),(0x31d095b80,20,28),(0x29c7e9e9e,21,46),(0x4eeb55840,23,28),(0x1623699e0,23,42),(0x42b20b6fe,23,46),(0x29c7e9e9e,29,46),(0x11861232b,37,46),(0x4e244540,42,42),(0xf97c8180,42,46),(0xae118fd,43,46),(0xe21070,45,46),(0xe7c87a40,46,46)]
def sqs : List (SquareTerm 13) := [(0x81f2a28b80,![0,1,0,0,-1,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 62
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C30.N0

namespace W22Vega13.C30
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C30

namespace W22Vega13.C31
open QuadraticCertificate FlatCases
def t0 := roots 31 true
end W22Vega13.C31

namespace W22Vega13.C31.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0xbd8e9f1a8b23,0x1100100111200,[.raw 2 0x17df57f 10 0x126020c020b06012a02]⟩,⟨2,0xa6c2e0a979b,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨2,0x125d9785d7d7f,0x1110110101120,[.raw 2 0x15d775f 21 0x527021f0216021302110810020f020d1911012902]⟩,⟨2,0xf8ca26e70da8,0x1111011000211,[.raw 2 0x1575ff5 23 0x5280121011e011a01140113020f0c0e010d1913012602]⟩,⟨2,0x5322acdcd837,0x1111001020011,[.raw 2 0x157dff5 29 0x92e012d03c2230a2001be1d0a160a126e0d07b60c03f4130126020704]⟩,⟨40,0x10ffdfb7907c0,0x8701601514032,[.raw 7 0x38711dc3d8ee1ebd7b1e3e0 37 0x312010e04052e052c052b2d2a01dc2401dc22141c061b141706152e0e01960a019607121b,.raw 3 0x6d8ec71db1 30 0xd2f0d2d0d2b01a529242101a61e241a01a61401a61301a60d4215011002,.diag 20,.raw 5 0xb86aabac3e65d750 30 0xa240a23052201200119011802120e0a230522011e011d011b011501140e,.raw 6 0x265e14ba99799c9a6857 16 0x21d021b011802120814240118021406,.diag 35,.diag 25]⟩,⟨2,0x2c70f3435c84,0x1110110121100,[.raw 2 0x15d775f 31 0x321021e011c021b031a0117021502140113021201111b0f030d3c1b012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x37a52e8bc6e94,3,14),(0x1fb6d35b6c8298,7,10),(0x8d5b593be8116,7,12),(0x50e756f71820,7,16),(0x117b201284a6c,7,23),(0x12c324e19f0e3a,7,34),(0x52cbec88e9eb,7,46),(0xdbbf9279cb0a,9,29),(0x1ddefb478377c,10,16),(0xe3c833fc7b48,10,18),(0x2770b957ec2fe,10,23),(0x12506c09e3bc0,11,28),(0x4be107117f5f4,11,29),(0x36547b003a6a0a,11,36),(0x8e455094dcce0,11,38),(0xdf3baaf5e9497,11,41),(0xc26d6d9c9201,11,46),(0x470ea21f8847,11,47),(0x4cf52e05a891a,12,23),(0x3a967a31ea57a,12,24),(0x3076f4977bb460,12,34),(0x19c8f5fd6a394a,12,41),(0x6f7a146ff29f,12,43),(0x7e19049e88d3,12,46),(0x516f1e55bdea,12,47),(0x145b37cc3c11,13,43),(0x10491b356396,13,46),(0x215dbaa3ffa,13,47),(0x18132efa315de,14,14),(0xa53fa9b26234,14,23),(0xf737c9df68a,14,28),(0x38bd770a32ec,14,30),(0x602bc986d986,14,41),(0xebbed549a68,14,43),(0x51bc332b2456,15,16),(0xa34cf496c3f2,15,36),(0x18bd6940f982,15,46),(0x13b38a026302,15,47),(0x13ed2e01687b,16,16),(0x910cdc9b48ce,16,28),(0x198bc9be2f5d0,16,34),(0x23ffd3d1453a8,16,35),(0x5e04478289608,16,36),(0x24efbfbc3440,16,46),(0x1c71ca08df358,18,35),(0xdd2abd3b209,18,46),(0x3e4a30594f6,18,47),(0x66584cb60746,20,30),(0x57bc08f9c66e,23,23),(0x1c501075329b4,23,34),(0x1146ed5e44810,23,35),(0x3587c65b6dd6,24,24),(0x61c711c1dede,24,25),(0x71038cfbe004,24,34),(0x2f60f0397ec66,24,35),(0x21a4f711e215c,24,36),(0x8bc28770d49e,27,28),(0xc2183e7096d,28,28),(0xe82b56a016de,28,31),(0x7c407f4a51be,29,32),(0x2e2b36ce98e0a,32,36),(0xd666f9e49184,7,18),(0x10d358833e4d,11,43),(0x31266c8850f2c,12,35),(0x7f04a91be4d7,13,13),(0x855ed8deabe,13,23),(0x38729de30718,13,34),(0x1c394ef1838c,14,35),(0x180291560864,15,18),(0x18cc35233f06,16,30)]
def sqs : List (SquareTerm 13) := [(0x26205e93f4690,![0,0,0,0,0,0,0,0,0,1,0,0,-1]),(0x20c6eaf85f0a3,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(0x2c71a7897e558,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xd532d910e7cb,![1,-1,-2,-1,3,-1,1,-2,-1,-2,2,4,-3])]
def scale : ℕ := 20
def width : ℕ := 77
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem pos : ∀ k, 0 < mix scale (p k) := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem caps : capOK f p = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem bound : boundOK width scale f p pts sqs = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 3200000 in
theorem energy : maskOK graph width scale f p pts sqs = true := by decide +kernel
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C31.N0

namespace W22Vega13.C31
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C31

namespace W22Vega13.Dispatch1
theorem solve (c : Fin 32) (hi : 16 ≤ c.val) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits c.val) w) : SparseHalf w := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (16 ≤ 0)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 1)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 2)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 3)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 4)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 5)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 6)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 7)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 8)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 9)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 10)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 11)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 12)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 13)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 14)) hi)
  · exact False.elim ((by decide : ¬ (16 ≤ 15)) hi)
  · exact CrownDispatch.eight 3 w hw hc
  · exact CrownDispatch.eight 4 w hw hc
  · exact CrownDispatch.eight 5 w hw hc
  · exact CrownDispatch.eight 6 w hw hc
  · exact CanonicalCaseTable.transfer 20 true C20.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 21 true C21.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 22 true C22.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 23 true C23.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 24 true C24.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 25 true C25.solve0 w hw hc
  · exact CrownDispatch.eight 7 w hw hc
  · exact CanonicalCaseTable.transfer 27 true C27.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 28 true C28.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 29 true C29.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 30 true C30.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 31 true C31.solve0 w hw hc
end W22Vega13.Dispatch1

namespace W22Vega13.FiveBitIndex
def flag (c : Fin 32) (i : Fin 5) := c.val.testBit (4-i.val)
def code (b : Fin 5 → Bool) : Fin 32 :=
  ⟨(if b 0 then 16 else 0) + (if b 1 then 8 else 0) +
    (if b 2 then 4 else 0) + (if b 3 then 2 else 0) + (if b 4 then 1 else 0), by
    split <;> split <;> split <;> split <;> split <;> decide⟩
set_option maxRecDepth 100000 in
theorem reconstruct : ∀ (b : Fin 5 → Bool) (i : Fin 5), flag (code b) i = b i := by
  have ht : ∀ a b c d e : Bool, ∀ i : Fin 5,
      flag (code ![a,b,c,d,e]) i = ![a,b,c,d,e] i := by decide +kernel
  intro f i
  have he : f = ![f 0,f 1,f 2,f 3,f 4] := by funext j; fin_cases j <;> rfl
  simpa only [← he] using ht (f 0) (f 1) (f 2) (f 3) (f 4) i
set_option maxRecDepth 100000 in
theorem stratum1 : ∀ (c : Fin 32), flag c 0 = true → 16 ≤ c.val := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum2 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = false → c.val < 8 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum3 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = false →
    8 ≤ c.val ∧ c.val < 12 := by decide +kernel
set_option maxRecDepth 100000 in
theorem stratum4 : ∀ (c : Fin 32), flag c 0 = false → flag c 1 = true → flag c 2 = true →
    12 ≤ c.val ∧ c.val < 16 := by decide +kernel
end W22Vega13.FiveBitIndex

namespace W22Vega13.ChildRouter
open scoped BigOperators
open CanonicalCaseTable FiveBitIndex
abbrev SolvesCell (c : Fin 32) : Prop :=
  ∀ w : Vertex → ℝ, Admissible w → InStrongCell (OuterForms.bits c.val) w → SparseHalf w
theorem route {P : Fin 32 → Prop} (solve : ∀ c, P c → SolvesCell c)
    (w : Vertex → ℝ) (hw : Admissible w) (hp : P (code (chosen w))) : SparseHalf w := by
  apply chosen_case w hw
  intro hc
  apply solve (code (chosen w)) hp w hw
  have he : OuterForms.bits (code (chosen w)).val = chosen w :=
    funext (reconstruct (chosen w))
  rw [he]
  exact hc
theorem pair0 (w : Vertex → ℝ) : pairMass w 0 = w (p 0) + w (p 1) := by
  change (∑ z ∈ ({p 0, p 1} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 0 ∉ ({p 1} : Finset Vertex)), Finset.sum_singleton]
theorem child1 (solve : ∀ c : Fin 32, 16 ≤ c.val → SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 := by
  intro w h0 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => 16 ≤ c.val) solve w hw
    apply stratum1
    · rw [reconstruct]
      simp only [chosen, pair0, decide_eq_true h0]
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13.ChildRouter

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H1 :=
  W22Vega13.ChildRouter.child1 W22Vega13.Dispatch1.solve

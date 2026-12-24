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

namespace W22Vega13.C00
open QuadraticCertificate FlatCases
def t0 := roots 0 false
def l0 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,-1,1]
def t2787 := AffineClosure.positive t2 l2
def t2788 := AffineClosure.negative t2 l2
def l2788 : Linear 13 := ![1,1,-1,-1,-1,-1,1,1,-1,1,1,-1,1]
def t2833 := AffineClosure.positive t2788 l2788
def t2834 := AffineClosure.negative t2788 l2788
end W22Vega13.C00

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

namespace W22Vega13.C00.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨190,0x30acfe,0x110510403200,[.raw 9 0x1087c3e210f87c421f1087c6da1108 35 0x82b0201ed2a0285262d942509b02402aa2101f01d049a1a01f01501f01101f00e4b15,.raw 9 0x1266d36a4cda6d499b526cc36a4d26 25 0x262b021328132704ba25261d261902fc0c01be0901be060511,.raw 9 0x11e7138a3ce27147b411e7138a3d1e 26 0x1e2b0201270f251424142346220a20061d10190a150a120a0c16,.raw 9 0x11376bb627ab76c4ddb1376bb62713 29 0x132b02262a1328262707b6250eec2404ba1d02fc1801be1707b60c1913]⟩,⟨350,0x3d2b49,0x6115041030211,[.raw 9 0x1212a1517b85909535badd6eb4a854 30 0x72a0428042701cd253c232a20281d6e0e02112325642446230e2037180a,.raw 7 0x427af4d6a84f61428509ebd 23 0x1260f251e23081d041a0318060d029804102824011804,.diag 140,.diag 280,.diag 140]⟩,⟨26250,0xa03e5f,0x1760510141132,[.raw 11 0x4e79cf39e73ce79cf39e73ce79ce33466ce7 17 0x152a03a4252a212a1a01c4f0000a152802,.raw 12 0x9ce9ce9ce9ce9ce9ce9ce9ce19a5b49ce9ce5b4 21 0x38291528232715260f852501bfb4010c152a152704,.raw 15 0xd3acf519ea2bf7a90f1a75af0869d7bf822a845537ee6fdc 52 0x48d2b01a8261cdb254bcb2441d02317861849ea0c41d0071025282527378a255de0230cca203be21d02f20e1cb80d10b4060213,.raw 16 0x7ccc84ce84ce98a1c7817ccc84ce7ccc7ccc7ccc7ccc84ce84ce 27 0x37d524039a18045de02414c11d14c11b0e8d1814c11414c112020d,.diag 1050,.diag 1050]⟩,⟨1900,0x1e982f,0x110100651432,[.raw 9 0x16a8341a7138b55aad4d4381c1a96a 41 0x1962b0b2a0b28058a250f1d3c1c1e1b0f180f160f122d0e02f70c21e500031b032a03283224141908,.raw 8 0xa1a1a1a1a1a1a1a10ba1a1a10b 15 0x3293c250621061a0dd6010a032702,.raw 12 0x89676a76a89676a76a89676a89676aed6896896 42 0x1962b02038b2a688d250da42408a4211c862008901d05bc1926fe180dcc150dcc1105bc0f29d20e1d19,.raw 12 0x90062b62b9325f9c847ed789adb6c16c1996996 41 0xe2602c52503c22201a52001aa1d0a1807840c0e072903a925141d01b41901821801960d0e8807020f,.raw 12 0x99568e68e99568e73daa8c388e668e68e995995 38 0x2ac2b03c222232006052a052701962501c82403c22341203c1d01a019321532146412640c18]⟩,⟨5148,0x45e934,0x1010610504132,[.raw 8 0x4040404040404040c0c0c0c0c0 21 0x148e2a148e280385d825289c21289c1a190b402502,.raw 12 0xb00b00b00b00b00b00b00b0f50f50f50f50f50 24 0x1ea2901ea270afc1e0afc140afc130afc0d050d0ed02502,.raw 14 0x1c6f8e45c6f8e45c6f71be39171be391c22dc6f8e46391 44 0x7912c0212a72816cd2702bf2604f3ac251cae1d15be1c15be1b31ec1915be1203b80e12860d01f99c0b1919,.raw 14 0x1ed79d65ed79d65ed77b5e759cbce129629d8a784a6129 40 0x8c12c069825042ac52b632a632764c623038c2011821d118219038c1807de1307de1201c6110517,.raw 14 0x223c9ad223c9ad365888f26b488f1dc4653194c7711dc4 40 0x4bc2c08f8250406da2a06da2808f82703bef0246fdc1d16ac1b16ac1959b01816ac126fdc0b1915]⟩,⟨2183200,0x11a56a,0x8710610504132,[.raw 22 0x2566ca959b2a55b44c05f9b017e6956d12566caaba238de72a4d75a255b447f6601ac134 58 0xbc32c01809e2a0389a62857f5db252acb96241fe0ba2304ce1f06a8a40e04b8c20d1201f18b2a6d83270492f81d04b3f41c08c6ec1804ce120c,.raw 23 0x36ee476ddc8edbb91dc3c67c23dc96ddc8edbb91e1e428e2dc5f72c9e2b22b9e6ed83d60255 62 0x3a8cf2714e3b025069588240aa4820e0815ecc42905ccf12802d0e2270488e9d02501ecf0da2401f08ff82307fdd2202885c61d0ffba41c3ffebc180715,.raw 23 0x3c48b778916ed1589621da4bc48b768ac4b10ed25e245bc43b49c0134afae61621da4c43b49 49 0xff2c92c0ff2c92b18ff2906adea0d080283df2802d590274d81e8250299fa1d0299fa1906adea1214e3b00914e3b00610,.raw 21 0x1000008000040000200001000008000070ee920000100000800004000020000100000 30 0x5b8be222049bd320049bd31e049bd319049bd315049bd3120c30f7a40602,.raw 20 0xbdc12bdc126b840bdc12a09aa6b840bdc12dae7a3a93ebdc126b8406b8403a93e 47 0x41a62a53fa2810b2ea2549f4f8240ad5ee1d048eaa1b0ad5ee18048eaa1401bac80e1253fa2707a4e823048eaa1206,.diag 0x142e36,.diag 0x142e36]⟩,⟨495000,0x12f2ad,0x9800706511432,[.raw 18 0x23e3cbd752f5d4bd752e4a4bd752f5d48b4322d0c8b430057c015f2f5d4 62 0x6ffe02a0294a0942510cbb82403fbe82310cbb82219b0b8150b83f0130eacc8120b83f0100b83f00f07f7d00c06d2f288002f191e8c2849b81b06f00e06,.raw 18 0x9d82276089d82276089d82276089d822760b627ed89fb627ed89fb627e 27 0x26d6276790210382dc1d67901a0382dc190382dc100c05c4fe2502,.raw 19 0x41985492eb7a6560cc2d018dbd32b0661598be85d130ba27c878f90f1f21e3 50 0x8842a3ae42609859d2503d0882301b9d01107a0900b0c07a0902c29bc2a0688af2501b9d01d01b9d01b01b9d0195ce80e0e,.raw 20 0x81ae57c13f927d7cdb4d476dd927d781ae5e8c1d70df370df381ae581ae570df3 56 0x28cf9251380e82404b8e0236bca1201b3a60b0a028cf92c028cf92b07962a0ae12715c8c62301d7941d6bca196bca1823ee150ee6f60914,.diag 0x4c068,.raw 20 0x73ea473ea49220a73ea4ecc3c9220a73ea473ea473ea473ea49220a9220a73ea4 26 0x1c1ae12020f8dcc2401c1ae1d01c1ae1b01c1ae1801c1ae140a,.diag 0x6ea1e,.diag 0x57800]⟩,⟨30492000,0xf26ef,0x110710605432,[.raw 25 0xae93dc5749ee2ba4f715d27b9ac5c9c5749ee4b5e0f25af079fa9ca4fd4e520a55d1052ae89fa9ca4 43 0x10f5d02a028abccc2503fbc8e02201cb83c00e0810f5d028039aa4b42503fbc8e02465c1e01c65c1e0170a,.raw 26 0x1df396361d8dcd87637377ce58daf922b61d8dcddf39636be48af1af4896be48ad876373ec1fb0ef2c5d1 67 0x1afd5f82b1685cf272092d80e06039bbc2804f7bb932501a0ddb82401cde4212092d820019ac5821d01bca5be1941f3941441f3941376838e1041f3940d15ec8c0c18,.raw 26 0x34c5620a13bd0284ef40d31588284ef40a13bd034c5620a13bd017b10c02cea78284ef405ec43017b10c0 54 0x38ee6f02b07a2c5b025041acb902a1acb90266aacc01d3596a0193596a0183596a0153596a0113596a00e0493dec00c0289efa00614,.raw 26 0x1663aa14cc59c533167170d2205375141444ffc5663aa16517c864a410bd9692072ea7f1c020dc64a410b 79 0x66a4982b20e9a828129efd2702f49be0244de9f00d0187ad80070c43d6c02c019dc02817898b27039db82608d9c9c02501a1bff0231f88f01d04ced01c08cec01828f4f01543fdf01202c993a00918,.raw 23 0x1e4190aeb7115d6e20f20c84670483c83215d6e23423645501f8aa7c415d6e20f20c81e0568 62 0x3c942c3c942506fcf8f0222d82fc205999d41e18881c4dc5e4190dacb81701a8b81657d994150dacb8134bed9c121815d42a02b42743d6c0232dd7982008,.raw 26 0x2ca032084813221204c89b3d502ca03209b3d5021204c8b280c80f8bdc083f9d826cf5406d3dba157e908 51 0x7b8f02802f49be02505e8b7c02401dfaaa01d4c91a81802f49be0070c01ba8df02c0ef1e02a0ef1e02748e098184ab8e0120a]⟩,⟨1606500,0x47ea7e,0x8710610504132,[.raw 21 0x12ad4f9e987b76bbf397ef9ae4765a97ebc6de55a9f006fd2acb2965a1e0883faf1b7 66 0xbf8902c0bf8902b1fcf2a018dd6282cb78e2504cd882409b5bc230998c82275c01908b48c0e0bc80d166fe52a04cbc02406cec81d01f6f01903e2981704e3a0120c,.raw 22 0x22a0ea8a83aa2a0ea8a83aa2de0c8a83aa2a0ea8b7832043a46cbc39af1eccdd54200682 58 0x3483270faeff2518ba0e060be9b7290993f9270194d5882515f1f2210192dc1e49ae1c15f1f21a49ae170192dc140192dc1149ae1049ae0d0619,.raw 22 0x17257a5c95e92d20e6de399b78e64b4839b78e66de39b3fc4acff129b78e66de39b3fc4a 37 0x8d3b62c08d3b62b01fb822706f5f80d087690283183b22503bafc1c03bafc1703bafc120a,.raw 19 0x314e2cebd8ec0a18a71675ec09e3d9d7b33af6675eccebd99d7b0278f04f1e 67 0x1dba1b72c0896d72b0acfa32a75852901ecd428019095f42503b6c2ee230685cbc4226a98de1e57da961c019dfeca1915e19e1633e5ec131a1b02da8220029bf41104,.raw 21 0x1547098601fc300fea8e131c68daa384c300ff18f0a584dbaa384d51c261807e0fe11 41 0x7dc12a01a1af281fc297253f84ae240ccdd61d08fe941802e6cc0e0e01a1af270e80fc2303cfc21806,.diag 0xb7214,.diag 0xb7214]⟩,⟨151500,0x11be72,0xa908107615432,[.raw 18 0x1accf6b33daccf6b33ceb736b33daccf3adce30a58c296e8a1ba286f201 42 0x60d72c60d72b0e972a07de2909f82801ded42526d61c26d61726d61257f20014302802c599254dac0e06,.raw 17 0x6c0d36069b034d81a6c0d36069b034d81b93f3c9f9e4fcf27e793f3 38 0x13dd27019de81e01c5a21d01c5a219019de814019de81301c5a210019de80d031102a7f32502,.raw 18 0x2f1dab5622f1dab5622f1dabc76ad588bc76816fe5fef1a56e62471891c 36 0x16952a0c952924fc2609e8d2250baa1d0baa1938d20b0e1ca92c0ee72a0da6280da62708,.raw 18 0x161bb586ee26ff586ed61bb89bfd61bb586eeca79ec61e26ff89bfeca79 26 0xeb7274ef412040fe428099f2704cfe625038ac40a038ac4070a,.raw 19 0x42d0585a0b3d8c61682c2d059ec630b4173e68b320b66416f7b95fd9bb4e5d 49 0x1fafd254592120baa110601c9962c01c9962b06f52a03902906f52701ff260392ac2301bdba2225f22050bc1d76ae1916,.diag 0x1aac2,.diag 0x1aac2,.diag 0x1aac2,.diag 0x18e70]⟩]
def pts : List (ProductTerm t3.length) := [(0x432fdf,6,34),(0x224b824,6,37),(0x3eecc,6,42),(0x590ed9,6,43),(0x5a7a376,7,35),(0x5cdf778,7,44),(0x2ebd5,10,40),(0x9a31c3,11,44),(6442,12,40),(0x14bb348,12,43),(0x7b53d,13,40),(0x5c06e,14,25),(0x1b14ffb,14,35),(0xbeeba4,14,36),(0x342a61b,14,37),(0x1838bc,14,39),(0x1447fb,14,40),(0x58e7c,14,42),(0x195ed2,16,35),(0x122466,17,36),(0x28f4f4,17,43),(0x522af,21,39),(0x669b3,24,32),(0x2c5503e,24,35),(0xaf42a2,24,44),(0xb9d20,25,34),(0x9334ac,25,35),(0x1b71f,25,39),(0x267ff,25,42),(0xb5515,25,44),(0xba210c,27,44),(0x3031c8,29,29),(0x1b977,29,39),(34105,29,40),(0x69366,29,42),(0x1d9251,29,43),(0x148fd8,32,37),(0x99ae8,32,39),(0xd996b,32,40),(0x32c150,32,43),(0x1ef00f,34,39),(0xab41d27,35,36),(0x30aa771,35,37),(0x1672ae,35,40),(0x18fcb7,35,42),(0xb5136,36,42),(0x3c96b60,37,37),(0x2c04b5,37,38),(0x32f6dbd,37,44),(0x2f92c,38,39),(0x60fda,38,43),(981,39,40),(0x1b386,39,42),(20841,40,40),(6684,42,42),(0x2a239ff,43,44),(0x255900,6,11),(0x5b6fe0,12,37),(0x59085a,13,35),(0x18fd82a,15,37),(13148,15,39),(0xc8e86,18,36),(0x44ba3,18,39),(16210,24,39),(0x2b95f,29,32),(0xedc2d,31,37),(0xd82e3,36,37),(0x2d7aee,37,39),(0xaa9ff,37,40)]
def sqs : List (SquareTerm 13) := [(0x1173181,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(0x4d772,![0,3,-3,1,0,-2,0,3,-4,-2,2,1,3]),(3414,![28,9,-15,9,-26,-17,12,-10,8,7,62,7,-64]),(16375,![14,6,-21,18,-12,23,12,-64,35,18,-10,49,-57]),(0x26a93,![12,7,-1,-5,-10,-6,-1,4,-11,-2,16,8,-6]),(1323,![71,0,11,8,-56,56,-46,256,-141,121,-105,-188,82]),(0x6e8c1,![2,0,1,0,-1,-1,3,1,-4,-4,0,3,4]),(1716,![17,-6,64,-61,-19,25,-10,-15,30,0,-43,5,3]),(48009,![10,-11,11,3,-8,-16,-2,10,7,2,13,1,-9]),(0x5ee28,![1,10,-12,1,-2,-2,2,-9,10,0,10,2,-16]),(5700,![23,56,-64,13,-19,24,38,35,-62,8,-9,-45,19]),(84123,![12,9,9,-16,-10,-6,4,-3,-4,2,1,9,1])]
def scale : ℕ := 0x35f7cf6b9ac96e06aea0d06574c400
def width : ℕ := 164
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
end W22Vega13.C00.N3

namespace W22Vega13.C00.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨16,0xf4cf4,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x927092603ae2508fe233a21039a1d5a1c081a5a0e03e00d01fa15012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨350,0x98a4db,0x6115041030211,[.raw 9 0x1212a1517b85909535badd6eb4a854 30 0x72a0428042701cd253c232a20281d6e0e02112325642446230e2037180a,.raw 7 0x427af4d6a84f61428509ebd 23 0x1260f251e23081d041a0318060d029804102824011804,.diag 140,.diag 280,.diag 140]⟩,⟨26250,0x93ac66,0x1760510141132,[.raw 11 0x4e79cf39e73ce79cf39e73ce79ce33466ce7 17 0x152a03a4252a212a1a01c4f0000a152802,.raw 12 0x9ce9ce9ce9ce9ce9ce9ce9ce19a5b49ce9ce5b4 21 0x38291528232715260f852501bfb4010c152a152704,.raw 15 0xd3acf519ea2bf7a90f1a75af0869d7bf822a845537ee6fdc 52 0x48d2b01a8261cdb254bcb2441d02317861849ea0c41d0071025282527378a255de0230cca203be21d02f20e1cb80d10b4060213,.raw 16 0x7ccc84ce84ce98a1c7817ccc84ce7ccc7ccc7ccc7ccc84ce84ce 27 0x37d524039a18045de02414c11d14c11b0e8d1814c11414c112020d,.diag 1050,.diag 1050]⟩,⟨50,0x25405d,0x1651014030211,[.raw 6 0x17857375357d75d7534d 24 0x525021b02180215060e0a05250a240a220420021802110c,.raw 4 0x2cc2c2ccccc22 23 0x32250a210c201e1d0a1a1e191e181e0f1e0d0913022002,.diag 30,.diag 30,.raw 6 0x16d20820820820820820 12 0xa0c1e0b04052c052b0a0b06]⟩,⟨90000,0x97057b,0x7160101514302,[.raw 18 0x1a7293dd85a72969ca4f76169ca4f76169ca60b5baec8f06b9c1ae706b9 29 0x1afe42c0b852a0e882807842602dfc8240a03832a02dfc82546a81606,.raw 15 0x561cac395872b0e1ed6ac395870f6b1ed63dad5872b0e561c 33 0x3f42a01afe4252788201fa01b2788181fa0151fa0111fa00f10fa0e12168e0e02,.raw 17 0x18933c499e24cf53a36895c499e24cf1266b8cd960498d04c682b8cd 57 0x6842809ba2703bcdd25419e240814862a37a32902869828019ab72750c92601fcfc1e02e0a21c02e0a21a01fcfc1401fcfc1304dd9e0e1b17,.raw 17 0x10a645cc4554029165116cb4a82e623412cad3a74e34beca5f64da26 54 0x3cc62c502a0cc02501f5da2402cba0230ea620069618229c1203e011125ef62b2da823419e2218f61d1786190a80181bfc15229c1410,.diag 5200,.diag 24300]⟩,⟨120,0x64111c,0x4101001030021,[.raw 8 0xb848b848b8b848b848b8b8c048 30 0x382c020427642502e82401a02308194814081001a00c01c80a01a0070515,.raw 8 0x2d7c847c84847c84f484847c7c 31 0x42c570c0410ff2b1d29742616d42501c82406be1d06e619281803900a3213,.diag 87]⟩,⟨30,0x1ab407,0x310110121100,[.raw 5 0x2f0bc21785e10bde 26 0x12619255a24282302191218020f280c018c0a280705150e2c02,.raw 6 0x3d85f85f7e17e17df861 10 0xe2c0f2b04012c1e0c04]⟩,⟨2,0x28c7de,0x210110101100,[.raw 2 0x3dd775f 8 0x12b02012c020c04]⟩,⟨20250,0x13da03,0x160105411302,[.raw 14 0x267b924667b99ee49199ee67b99ee2a79244e6b39ae491 38 0xc922a02c58f250eaa210bbe1b0eaa1a0bbe130bbe0f0daccc000f1104e828312703ea150507,.raw 15 0x5edb4fa307a6f6da7d1bdb6b6b5e0693954fa3dbaf062e0c5 55 0x17952c02f72b01e8261795252eaa2405ee220bca20019611100a9c2a01ed2801b7cc2506e619338c181ce01604f61512c21445ce0e0513,.raw 15 0x4237582308de11bac11846f6177282c237582308dec2ec237 42 0x16932b2ca62208ee120601f32904b7274f8d253fa4243fa4233fa4222ca6200cd41d38fa192ca6150515,.diag 6920,.diag 7410]⟩,⟨58000,0x2d94bb,0x8710610504132,[.raw 17 0x92d654102a0815041089c496b24b5a11398ab0cffd465a2083d7566 41 0x59a2a04c4282aca2408c2192f8e0e0a01c3286d2701c7ce2560be2460be221be81c08c2180ae41710,.raw 17 0xfd8a7ec53f629fb1503b17ec53f62a076303b181d8bf62bc034fd8a 48 0x2bb0e025895271effb12504e8dc1e08fbb61d08fbb61904e8dc140490901358cc1108fbb6100490900d03bafc032417,.raw 17 0x14d6b9c10ce0869ad77b6aa6b5d8ad6f6d4caa8c152238d48f02b8c9 46 0x3d72701f0d0252aca2208c21d08c21007930e13e20d0e049d2a14b0280edc27788f2524e62013e218228817020f,.raw 15 0x1e04ad515aa0f0256a83c095aa2b5456a8ad515aa0f021e04 21 0x1e2c82216d41e16d41916d41516d4120a16d42002,.raw 16 0xb98c80e880e8b98cb98cb98c80e8b98c1af41af4b98c80e880e8 34 0x1e82906ac2806ac2701e82601cbf42501e2c8242da81d16d4181006ac2a16d41804,.raw 16 0xe6a3fbed195de6a3195d195de6a3195de6a3195d195de6a3e6a3 17 0x1cda32b0201cda32c039ac60c2aca0b06,.diag 5450]⟩,⟨138550,0x6bc929,0x7160101514302,[.raw 17 0x17f8b6043f7c36ff166105bfc5c80264012263b42dedfe2eff177f8b 45 0x1bf822c5fc12b0bd42a11ea2803bdda2502fe8424269a18269a121002ad2a269a16269a15269a0e01bf820a0a,.raw 15 0xc25dbffc79d2c4f1e7b1068686c41a1a1b107620d2c4a1a1 58 0x12e52a0788bf250282cc2401f8fe203da01d46bc1902a3aa1809b01767b81570e81102e9e60e02e0ac0c19cbe402061b4caf2b0a941d01c81406,.raw 18 0x1ac8e6b239ac8e8af992d366b239ac8e6b23ad3def2712008a8022ad3de 38 0x3ae280be82701fed824067fac2c08ba28058c26029f982503a02103a01a32f81603ebe60310,.raw 18 0x27da155946339b9f6863143b27fd432dca60515ab69a5e7603aa3f5d991 57 0x190f62c07882840d32502a1ec2403b5f2233c94200cac12129a1126a406124caf2b07df2a36f12501bf822237c61904ce1805c61552fc1410,.diag 7550,.diag 39100]⟩,⟨30,0x6469af,0x1310110101120,[.raw 5 0x2f0bc21785e10bde 25 0x12719255a242823021912140210280c320a280705150e2c02,.raw 2 0x1dd775f 10 0x12b020c1c0b06012c02]⟩,⟨2593500,0x1d6da0,0x8710615004312,[.raw 22 0x19160848be8122fa088a451d6f5048be8191608773f324b634773f329c908c2bdc3c4f9c 62 0xde6b42b029e982808d9a42524a68c2411b2c8230ce3e40e0c01d7c42a3cffe82512f3c42207a19c1d01ded41805c2c81703e3f41501ded41405c2c81212,.raw 22 0x24895e521d49487529ba7d9ad1de521d4a4895e74c9dad348274c9dbc1a2e92257a4895e 58 0x2082862b09c1982406f7d40e0601e3da2a0285ea2648bdde2503e9882408c4e81d04a2b41904a2b41806f7d41506f7d4111dade80c0881e40616,.raw 22 0x295ddca577726119fb07bc32358898467e95ddcbdd1d234744bdd1d0e7837092c1d45900 67 0x1eefe2902b1d12805a3b22701cae681251684a8241684a82305a3b21f05a3b2160dab840e67f40d021502b080280198f22704efb820029a841d0789bc1802d1d9120c,.diag 0xe34b8,.raw 20 0xbf516bf5162105fbf516bf5162105fbf516bf516bf516bf5162105f2105fbf516 26 0x4f92ee2407f58b1d07f58b1b07f58b1807f58b140a07f58b1202,.raw 22 0x27d352fefe2a55da26a897a55da2957689aa25e957689aa25e95768a55da26a8979aa25e 22 0x1ab0fa2c04f5d82b0415bba22b34e1f40c69c3e80b06,.diag 66500]⟩,⟨44,0x317fbc,0x5101401030021,[.raw 6 0x24334334d0cd0cd34e0c 23 0x142c100c04282b022732256424141914140410640a0511,.raw 7 0x427d09fc184fa16a8509f3e 31 0x22c01240405260191250820321d2a191017101510144a0f080d099c042817,.raw 2 0x2a7aaaa 18 0x11d011b01180114011203a4080a0d012402,.diag 16]⟩]
def pts : List (ProductTerm t4.length) := [(0x3019b2,10,39),(0x19f9369,13,37),(0x2310bf,14,32),(0x1fb0fc5,14,35),(0x1415555,14,36),(0x7958c5,15,37),(0xb1a6d,15,39),(0x1b8daf,15,40),(0x2f2be93,16,37),(0x6fa62,21,39),(0x21f47c,21,43),(0x220c6fc,24,35),(0xb5ac4,24,39),(0x3b9fe,24,40),(0x91e9eb,25,37),(0xacdcf,28,36),(0x1d7e7d7,29,36),(0x109d21,29,40),(0x4b507,29,42),(0xfd3925,29,44),(0x4fad0e1,32,36),(0x39dce64,32,44),(0x11f603aa,34,36),(0xcc8a6,34,39),(0x2c3f5bb,35,37),(0x743e97e,35,43),(0xb4e9d7b,36,37),(0x5dceb8,36,38),(0x81a258,36,39),(0x37f792,36,40),(0x80cfc9,36,42),(0xaaed8be,36,43),(0x56abe08,37,37),(0x12f04b,37,40),(94603,38,39),(5865,38,40),(0x3739b6,38,43),(0x195c1,39,42),(0x2e9de4,39,43),(13271,40,40),(0x208f4,40,41),(0x1ef8b9,40,43),(0x329aef,43,43),(0x273c8b,7,35),(0x6af2440,11,37),(0x4bf9c3,12,37),(0xe0a40,13,35),(0x289b2,13,42),(0x168244,18,36),(0xa0021,23,43),(0x5399d,24,43),(0x3b40a,29,32),(0x2e8b46,30,37),(0x45ba5,30,40),(0x86a46e,32,37),(0x4d95d,32,40),(0x2e6f58,32,43),(0x86555,37,38),(2047,39,40),(60819,39,41),(0x555fb,40,44),(0x1d210,42,43),(0xabe47,42,44)]
def sqs : List (SquareTerm 13) := [(0x1002a49,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(43146,![3,-2,6,1,0,-8,7,5,-7,-7,0,2,16]),(0x21658,![4,10,-9,0,-3,-9,12,-5,-5,-5,3,16,-3]),(0x108e58,![1,-3,4,1,-1,1,-2,4,-3,-2,-1,2,2]),(2019,![256,103,-47,-10,-174,-223,204,-6,-144,-28,197,210,-84]),(0x4941d,![4,0,0,1,-5,-7,7,-6,11,9,6,-2,-16]),(8629,![46,17,-22,-19,-35,31,-33,64,-17,9,0,-33,-30]),(0x54a4a,![11,9,-10,-16,6,-6,11,-6,-10,0,-2,7,0]),(0xc7672,![2,1,-1,1,-2,3,-2,3,-4,-2,-2,1,2]),(0x2337f1,![1,0,0,0,-2,0,0,3,-1,1,4,-1,-4]),(20504,![48,64,-60,-20,-23,-21,59,-36,-19,13,-13,36,-13]),(727,![22,47,-66,-23,-24,135,-246,256,-74,-69,-123,-134,213]),(86185,![3,-3,5,-2,-2,-12,14,3,-1,-1,13,3,-16]),(0x36b58,![1,-12,16,-2,-1,6,-5,16,-11,-11,1,-1,4])]
def scale : ℕ := 0xb767aafbe2fc7a889dedcb00
def width : ℕ := 143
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
end W22Vega13.C00.N4

namespace W22Vega13.C00.N2787
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2787
local instance : NeZero t2787.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨198,44566,0x1401001030021,[.raw 9 0xf552c2deb0b85bd616f585c2f76f5 31 0xb2b660b041c2939270da42507e8246e1e01c81d03901902b61407e80a1913,.raw 8 0x28d8d828d8d828d8eed8d82828 24 0x582b020b2601a52504a62242202c1f421d420f0594070511,.diag 102]⟩,⟨4830,75126,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨310,37767,0x6115041000312,[.raw 10 0x1f67d9f67da0f7d9f683e0f83df67db2c 25 0x50e02052a052801c8250196240196221e1c1e1718e2000c11,.raw 9 0x117379bd778c8b9bf198cc6694de6f 44 0x392a1e2826270eec2507b62302fc2002fc1d501c09d30e1913052a02e32507982403cc23018e2003de180a0d,.diag 142,.diag 234,.diag 142]⟩,⟨200,0x198ed,0x1001600115432,[.raw 9 0x10080400d596804020100804020100 20 0x4b2c012a042864250196231e1b1e0e0e01962402,.raw 7 0xe1c3870e1c38772e5cb972 20 0x1429142701fa25781e78147813780d0b0f322502,.raw 8 0x96969696969696969696323296 21 0x52a02290227042601af250a200a180a0e10022802,.raw 8 0x35cbcb3535cbcb3535fdcbcbcb 14 0x4b2c020428012764251e1e1e0e0a,.raw 9 0x1039acd733359acd6069f4fcd66ad1 25 0x192c0228322501962408012a02273223141d0a1b14180a0e0e]⟩]
def pts : List (ProductTerm t2787.length) := [(6979,7,39),(31562,7,42),(29978,9,42),(0x2aee1,10,11),(13979,10,39),(7713,10,40),(13095,10,42),(0x550a9,10,43),(64204,11,21),(0x221b2,11,36),(0x2136e,13,36),(30915,13,37),(3656,13,39),(5154,13,40),(55751,13,43),(30814,14,25),(0x4c731,14,35),(0xa9136,14,36),(0x8b94a,14,37),(14678,14,40),(96099,15,35),(0x2daf7,15,36),(13984,19,44),(6199,24,38),(43826,24,44),(0x19fa4,25,44),(49320,29,32),(7964,29,39),(0x1e014,29,43),(19830,34,38),(10036,34,40),(0x3e079,34,43),(9347,35,38),(56014,35,39),(42406,35,40),(0xbe154,36,37),(9526,36,38),(14119,37,38),(0x156746,37,44),(1196,38,39),(819,38,40),(605,38,42),(351,40,40),(69261,44,44),(0x56b2b,7,36),(11655,7,38),(21472,9,39),(2825,9,40),(34911,10,18),(52347,10,29),(70260,10,37),(0x5f3ee,13,35),(30605,13,44),(2462,14,21),(31643,14,29),(40117,14,30),(5506,14,39),(48709,14,43),(6454,15,44),(0x36577,17,35),(0x2a838,20,35),(92753,21,35),(27447,22,44),(9261,24,24),(5125,24,39),(0x59f49,26,35),(0x35d4b,27,35),(0x344be,28,35),(21484,29,29),(6606,29,40),(0x22cb8,29,44),(4748,34,42),(7893,34,44),(0x18bf0c,36,44),(7199,37,40),(12013,37,41),(61079,37,43),(445,39,40),(9758,39,43),(2288,39,44),(158,40,43),(10861,40,44)]
def sqs : List (SquareTerm 13) := [(0x1f872,![0,0,0,0,0,0,0,1,0,0,-1,0,0]),(0x83c70,![0,0,0,0,0,0,1,0,0,0,0,0,-1]),(0x16c447,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(238,![2,29,-42,-8,-4,30,28,-64,30,-8,-4,28,-63]),(2471,![8,13,-8,-4,-10,-1,5,2,-1,11,-5,-16,3])]
def scale : ℕ := 0x6f06115f3a940
def width : ℕ := 91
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
theorem conclusion : AffineWireTree.Solves t2787 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2787

namespace W22Vega13.C00.N2833
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2833
local instance : NeZero t2833.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨198,0x83fa14,0x1401001030021,[.raw 8 0x338bcd33cdcd33cd33cdcdf933 30 0x4d2b420b040b2701dc2501dc2403b822421e2c1d161401dc0a03b8070513,.raw 9 0xea5b459d5168b3aa2db08b459d4ea 35 0x162b600b0426292a260cc025058a2401dc2001821d02841902de1812e00a08cc071915,.diag 162]⟩,⟨18,0x2a5010,0x110110131120,[.raw 5 0x18423084611842318 23 0x1270f253222041f061e061d0210040f1e070513082b02,.raw 2 0x35d775f 31 0x3264b250196221620081e161d081c081b260f02840714da0401aa17012b02]⟩,⟨4830,0x329071,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨62,0x34707e,0x1011011000032,[.raw 7 0x2ea4b97525cba952a54976c 28 0x122d02052a052801aa253c241e233c2212200c1b12180c12780b0517,.raw 7 0x339acd9cd66ce6cd9b378b3 35 0xd2d024a29332711ca25058a2202841e01a01d1e1901821802841101a010058a0b4b17]⟩,⟨8500,0x3c583d,0x110651043211,[.raw 14 0x2ce584b612db3974b584b612db3964e3938eaf13e643e1 44 0xbdc2c772a3c281e2623942507e82301c80e0e01fa2b1f2a3c27322603f42203f42003f41d07e81813c40c12,.raw 13 0x144ca26513289944ca26513289944ca26031018944c 18 0x64270fd02501c82101c81a1bac030a642802,.raw 13 0x11771e58f2e2ef1778bb8f2e2ef979cbce5e579abcd 35 0x782904f12504ec2110b42007841d04ec1a07841907840f10b40d031308812505bc1804,.diag 5000,.raw 14 0x1df2588962277c9622588962277c9df277cab6cccf2b6c 35 0x6b2843272a26298224059e1d02fc1b058a1864071007e82b452a282715a5250fd0220a]⟩,⟨892500,0x2608d1,0x1071010654312,[.raw 21 0xc647f8b4d3c5a69da2c77169a78b4d3c5a69da2c777b3a7af1679cf0e537d9b9847f 58 0x8d3b62b01beee2a28eb283ef2274680261caaaa2511a6ec2202e3bc0c1003d0ec2c01a8cf2811ccca2507a1d824478c1e0281841d0a8594070e,.raw 22 0x1e12ef784bbde12ef784bbde12ef784bbde12ef784bbde12ef784bbf472799b5095e12ef 44 0x59d328020bd6922c0bd6922b01a9ab2a59d32701c79c262cdfc5250bd6922417aca42202aaea1d02aaea1814,.raw 20 0x7cb3a9014e9014e7197ead6863d66acd0ee7b8a28fb4a65d5e7b8a28eeb667456 66 0x1b1de2d01bfd02801a6a02725c99c250f9fa022478c1b01c3901802b7dc0e02e3bc0b0d8694071407cfd02b0df22a19b02707aab824038dd8200183bc1d4ab00c0e,.raw 20 0x9ff549ff549ff549ff549ff549ff549ff549ff549ff549ff540eb1c0eb1c9ff54 43 0x12949c2c12949c2b5cfc295cfc2701b9f82624a8b82512949c2424a8b82203d0ec1d03d0ec18145cfc2802,.raw 21 0xceedaa28f94ccb599ddb527cba5ef4142094b3dc14e0df693e5d49f2e9d8824ec412 84 0x29f8e2d06fcc02203c5f41901bbd81804a0d8070a6aaab42a3d80c0270cd3f0f6250fb59e9c2420a885a42312d78acc220791f3ec20208b841e06afeaf01c12bcd81623d6b41301f7bd981203a598841002a71b,.diag 73500]⟩,⟨9500,0x32f1d1,0x1761015040312,[.raw 14 0x19f798259f767de60967dda7e960a609982660967dff13 58 0xc892d0187220404e0e52c02ae9b2a01b7d8283ef086250dcb882405f1c22306e18a1c04a0f61802c0941701f3c2120485a20f1ffdae0b01dc19,.raw 13 0xf088e44701e19fa2855017503e14f0a7850a140f0 52 0x4872a01c12858276286251d8d2206f01d1f821830e00e29820c06d209051506be2502b12408cb2001d21e3d1d0195190389180e,.raw 11 0x68bd169c745e8b4e3a2f45a714e29c538e8b 44 0x5f32d02dc2647962503d21e19f41d018a1a17c61901a41601a41419f40f01a40d06b4070319152a01d21204,.diag 4480,.diag 6410,.diag 2270]⟩,⟨108300,0x55620f,0x1801760514302,[.raw 17 0xbf25b0d2d86957e4ae21b9f57d8695c4368ee74773cf60e351ba8bd 62 0xa942d01eac92b34a62a0d95294aee2811aaf92561f21d01c3e41861f21601a1aa140287a41240921021e00f071b7fc52c07c92a05d8286a87250dfe200a,.raw 16 0x4cbbb345e25730ff01ede257e25755211da91da9b345e257e257 50 0x10932a059b28059b270d942603faa0255e922212ea20348e1d46f81812ea1101cd8a0c162f892d0195ce2c37bc246ef82308,.raw 18 0x20000800020000800020000800021bbc791120000e9c320000800020000 30 0x37bc22021bde2b10f62810f627018e2602ddc4251db4210b8c1f1db41a10,.raw 18 0x1f9f28183a060e7e7ca060e81839f9f2eb469f9f28183a060e7e7c9f9f2 37 0xc8e2b0201ba2a7c2848d4230191a8220ec42009d81f0ec41e09d81804ec171f94a4050515,.diag 8950,.raw 18 0x1a6a870992097c709936970825f1f9dc62bb205f87e7725cb0972c1ce80 47 0x29c2a03aa283e276ef8221cb81237bc0c0c37bc2d0588276ef82503c2e4240b8c203ddc1d27c41b48e81806a01412,.diag 30250]⟩]
def pts : List (ProductTerm t2833.length) := [(0x7931df3,7,37),(0x6c3fa4,7,40),(0x15e344,7,42),(0x169ca2,9,35),(0x7b5240,9,36),(0x2fd68db,9,43),(0x12b4316,11,32),(0x70603b5,11,34),(0x3cf475d,11,45),(0x13165dd,12,34),(0x29d49b5,14,34),(0x17d3c05,14,36),(0x816ab4,15,37),(0x11ebe31,16,37),(0x6238f,16,39),(0x1350fe8,17,37),(0x1564452,18,34),(0x37add87,24,34),(0xd2b38,24,39),(0x92576,24,40),(0xcf783,24,42),(0x6456d7,24,43),(0xd77fc7,25,37),(0x2c670,25,38),(0x252ad,25,42),(0x7eb79,25,45),(0x2ab56f,27,43),(0x879798,29,35),(0x964486,29,36),(0x6c0fd,29,40),(0x5ddaea,29,43),(0x6f85e,30,39),(0x8327e,31,37),(0x2a7d7,31,39),(0x61935b,32,35),(0x2df86d2,34,35),(0xef055de,34,36),(0x1f6fc1,34,39),(0x118d14,34,40),(0x2733720,34,43),(0x13450e,35,38),(0x19253c,35,42),(0x200b3c7,35,45),(0x1d08b12,36,37),(0x25a59f,36,38),(0x33a914,36,39),(14412,36,40),(0xb8782,37,42),(0xd2e8d,39,44),(58795,40,40),(0x22138,40,45),(0x1a7447,42,44),(0x5265f,42,45),(0x5b20c7,43,45),(0x8e28f,7,39),(0x3417a6,11,29),(0x18c967,11,39),(0x500795,11,43),(0x10edabb,12,37),(12511,15,40),(0x4d0a6,16,40),(0x166bf9,21,37),(0x7c946b,23,37),(0x6e096,24,24),(0x7f8a81,24,35),(70529,24,38),(0x118715,24,45),(0x2cd05,26,39),(0x6f70a,27,39),(0x625e5,34,38),(0x67b998,34,44),(0x223a3d,35,39),(0x2494720,37,44),(18333,39,42),(0xdce5c,43,43)]
def sqs : List (SquareTerm 13) := [(0x3a2c0d,![2,1,-1,0,-2,-1,0,0,3,-4,3,2,-2]),(7681,![62,50,-42,2,-54,47,-46,35,-64,17,34,-26,21]),(7117,![27,23,-20,-2,-21,-9,15,19,-64,59,6,-32,13]),(0x4acf0,![1,-6,7,-2,2,-7,-8,14,-6,2,-4,-6,16]),(846,![256,-21,-34,243,185,-103,-140,-91,-118,-148,-73,-85,-120]),(6190,![10,-19,18,-6,-13,22,31,-9,36,36,-32,-64,-30]),(0x18bb4f,![1,1,0,-1,-1,0,2,-3,3,-2,1,4,-4]),(4294,![16,9,-1,-11,-12,-1,33,-50,54,-40,15,56,-64])]
def scale : ℕ := 0x1e6c9388ac4c507cd1c10
def width : ℕ := 128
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
theorem conclusion : AffineWireTree.Solves t2833 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2833

namespace W22Vega13.C00.N2834
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2834
local instance : NeZero t2834.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨198,0x1911b0,0x1401001030021,[.raw 8 0x338bcd33cdcd33cd33cdcdf933 30 0x4d2b420b040b2701dc2501dc2403b822421e2c1d161401dc0a03b8070513,.raw 9 0xea5b459d5168b3aa2db08b459d4ea 35 0x162b600b0426292a260cc025058a2401dc2001821d02841902de1812e00a08cc071915,.diag 162]⟩,⟨198,0x2ab36b,0x1401001030021,[.raw 9 0xf552c2deb0b85bd616f585c2f76f5 31 0xb2b660b041c2939270da42507e8246e1e01c81d03901902b61407e80a1913,.raw 8 0x28d8d828d8d828d8eed8d82828 24 0x582b020b2601a52504a62242202c1f421d420f0594070511,.diag 102]⟩,⟨18,0x7fea1,0x110110131120,[.raw 5 0x18423084611842318 23 0x1270f253222041f061e061d0210040f1e070513082b02,.raw 2 0x35d775f 31 0x3264b250196221620081e161d081c081b260f02840714da0401aa17012b02]⟩,⟨4830,0x1c9dc5,0x1006510141132,[.raw 10 0x2799e6799e6799e6799e6799e45314e79 20 0x3e32a03ac284bbc2507c62107c61a050b0b2802,.raw 10 0x2799e6799e6799e6799e45314e799e679 39 0x32942b059e29059e27019abf2514881e0ace1d09ba1c0ace1a09ba1814881009ba0d0b170b2a02,.raw 13 0x657bb4dda66eeb9332bdda4cafb5b43ea1f731f769 43 0xb28182604d82510f0240dd62304fa186e0e09b00c09b007120b27068c2507f22301ca2005a01d03940d0c,.raw 13 0xf4888a4452909cea7a44451e90f487a43d22229114 26 0xabc245c180410e62403e31d03e31b02ab1803e31403e312020d,.diag 130]⟩,⟨2,0xd5b91,0x1011011020011,[.raw 2 0x1d75ff5 10 0x12b020a020706012d02]⟩,⟨6600,0x365ecc,0x1601500114302,[.raw 12 0x4afed7ed74af4afed7ed74af4af4af6d56d5ed7 43 0xaf82b04842a202902ef2875fc250af82415f02202981d0988180988140ff81222b00a05190a942c292804,.raw 13 0xdd4b685b41950ca8b6863120583482535b42da1572 50 0x6d22d04d82b512a2a2801277a261bac2501b41d01b41802d41408cc0c03f4091808fe2c2f2a072702ac2404d82303f4060c,.raw 14 0x200080020008002000800238471f2000e7220008002000 23 0x784220203c22b24282427122607842501b41f25c0030e,.raw 14 0x18996715f3d671738d7cf59c56716325871e73f9cfe09b 37 0x5bc2d05bc2b292a4528232702ac0c0c08812518ce243c1e039a1d02981b039a180298140e,.diag 1400]⟩,⟨22000,0xcb832,0x110651040312,[.raw 16 0x83847da87da883847da883847da87da87da87da87da88384d974 40 0x2ac20020bdc2b04e22a0580286bb62504d81f04d81d09b01a02ac1804d81002ac0e02a188000317,.raw 16 0x9cf3819b819b9cf3ba3f819b819ba2cf96e596e5a2cf4cdf25cf 48 0x1bac2c02dd2a01c8285be62517b82307840e0c1bac2d1bac2b3d2a3c2702fc2617b82402ac2004d81d0784180af81414,.raw 14 0x2c47a94ea53b11ea53a94ea53b11c27b5fdd7f767af511 44 0x5a72901862705bb260198f72501fa24321e321d320d01fa071201fa2b02832a0283287827209d2503f4220c,.diag 13000,.raw 15 0x3e3a16e42dc9f1d28be517c2dc9f1d73f0bce94a2a55d56a4 39 0x1a52a01d6280293276e266bb6240cf21d08cc1b0196181015be2b3d2835db252afc220bdc180a]⟩,⟨90,0x1bcea9,0x1011011040321,[.raw 8 0x7888887888887888788888d278 21 0x82b02042b01271925081e121d081a0a1912100211,.raw 6 0x5ec517b145efbefb145 30 0x1e12b092a09281b2605a32503c2245a1b01b4155a1401b40e19151b2d02,.raw 6 0x16a865aa196abaaaa596 28 0x5267d250821201f321d5a192818320f280d02e80a0a15122d082b04]⟩,⟨13600,0x2b5d48,0x160101514302,[.raw 14 0x2f0d48961c58715225bc361c57db418b1377d4ffe9fc55 47 0xfd02d332a02d428332724c32505a81d0c01a12a11271689251ac82403902303901902981803901603901506f00e14,.raw 11 0x4bb9772ee5dcbb9772ee5dcbb9765a4b4cbb 42 0x1df12c06f42a019927028cf925398e200bfa1d1ac81b45881826c21526c21126c20f398e0e0919112802,.raw 15 0x4424790d034a8b62f3e88490349e433c86e34cf21a2124424 50 0x4a62d1ac82401aa200655ab285cf62704ef2611cf8a251fa0234bee1c3cd01a43841943841664bc0e64bc0d0590d2092719,.raw 14 0x26a4582960a9a923529a9021ef78a6a48d4a352657195c 53 0x49862c0188912b01ee2a552802902701c79c2402a4982312cc202bea1e29961c12cc1512cc1201aa10091b2ebe2201aa1905a81806,.diag 8500]⟩]
def pts : List (ProductTerm t2834.length) := [(0x420d3f,9,36),(0x6248a9,10,25),(0x1853a6,12,25),(0x5147e7,13,37),(0x740b5,14,35),(0x2f08d,15,40),(0xe28bd9,16,37),(0x8ee1b,17,37),(0x1810e9,20,43),(0x14f97c,24,24),(0x14e5155,24,34),(0x2741a,24,39),(0x6f1ed,24,40),(0xa0b226,24,43),(0xc67f2b,25,37),(0x6203f,25,42),(0x247de6,25,43),(0x9a0ca,27,32),(0x19e72e,27,36),(0x7e08f,29,32),(0x3f69b2,29,35),(0x696b81,29,36),(0x4ef1e,29,40),(0x1065d08,29,43),(0x22ad05,29,45),(0x1a36bb,30,43),(0xb9ce25,32,37),(0x3b4b0,32,39),(0x36f2e,32,40),(0x433ce,32,42),(0x56eb56,32,45),(0x2ac5ac,34,39),(0x18895b,34,40),(0xd8c870,34,43),(0x54e068,35,37),(0xed945,35,42),(0x297beb5,35,43),(0xa7e48,36,39),(0xb198a,36,42),(0x1212d66,36,45),(0x17ee4f,37,39),(0x48b9db,37,40),(0x1d5fac5,37,43),(0x2012d58,37,45),(43516,38,39),(51543,39,39),(0x1b5df,39,40),(0x19021,39,41),(51168,40,40),(0x24d5d,40,41),(16810,40,43),(0x52311,40,45),(0x381b0,42,44),(86430,7,42),(0x590b9a,7,43),(0x43b6b4,10,35),(0x56ca7,10,42),(0xc14f3,12,29),(0xd0276a,12,35),(9581,13,42),(0x1263db,14,36),(0x36f9e,20,34),(0x7c863d,20,37),(0x28fda0,24,37),(0x2011fc,29,34),(0x345089,29,37),(52059,29,39),(0xbf666,32,44),(0x1b28f5,34,34),(0xc647b7,35,36),(0xd3778,35,40),(78834,38,40),(0x2c396,39,43),(0x1d157,41,43)]
def sqs : List (SquareTerm 13) := [(579,![58,-7,21,3,-43,85,-234,102,-117,-23,-49,12,256]),(97704,![2,-7,8,-1,0,-4,-6,16,-14,1,0,-3,12]),(42,![45,41,-41,-56,13,-78,-91,2,-88,-64,122,256,-56]),(3787,![54,41,-13,17,-64,-40,63,10,-22,7,45,-29,0]),(10030,![5,1,0,-1,-4,5,-7,9,0,6,4,-16,0]),(4853,![3,-7,4,-5,-2,21,44,-28,14,20,7,-18,-64]),(0x31308,![16,10,-7,-2,-12,-7,3,1,-1,-7,14,7,-4]),(3866,![61,-64,-30,4,62,3,-26,2,4,-26,-2,6,-21])]
def scale : ℕ := 0x16ae9afe859b80
def width : ℕ := 98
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
theorem conclusion : AffineWireTree.Solves t2834 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C00.N2834

namespace W22Vega13.C00
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve2787 : AffineWireTree.Solves t2787 goal := N2787.conclusion
theorem solve2833 : AffineWireTree.Solves t2833 goal := N2833.conclusion
theorem solve2834 : AffineWireTree.Solves t2834 goal := N2834.conclusion
theorem solve2788 : AffineWireTree.Solves t2788 goal := AffineWireTree.combine t2788 l2788 goal solve2833 solve2834
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve2787 solve2788
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C00

namespace W22Vega13.C01
open QuadraticCertificate FlatCases
def t0 := roots 1 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
end W22Vega13.C01

namespace W22Vega13.C01.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨96,31925,0x7116541030211,[.raw 7 0x3162c48d162c58cf9f3e7cf 22 0x502a052501a022202020182011400e050f0f25202404,.raw 7 0x613e7f0c3c27ffe1c384081 24 0x4b2501d224782318212a1d360d050d032601962342180507,.diag 30,.raw 6 0x2082013c820820820820 17 0x6424181d181b181818141812050d1c2402,.diag 90,.diag 30]⟩,⟨2,0x25142,0x1102100111000,[.raw 2 0x17df57f 6 0x12c02012a02]⟩,⟨8800,57281,0x9870610541320,[.raw 13 0x12eb0a5852c29614097585025d74043421a3a9d740 51 0x1962b05be27382601a2f2250af8230df41e0df41a6df61912a4170df4150df411018e8e10108c0e111b1f27079d2508ae1d06,.raw 15 0x4000800100020004000800104b1f6a4000800189820004000 27 0x2ac220202ac2502ac2478203c1b78183c153c1101b40e39840212,.raw 12 0xbd120d0e1bd120daa5bd1bd1e5b36b0e1bd1bd1 38 0x4629762612c72501f0210a2003f41d3c1b01f01a0a183c1504b00f0a0e180d2b03f4193c1306,.raw 15 0x3f717ee2fdc5fb8bf717ee2fdc70e8bf717ee307ee0fdbf71 45 0xd280201b62716ed2523c62423c62302fa902228ad201c951e078e1b28ad1923a3150284131f9b120284110b1b,.raw 14 0x1b8c9ab9e169f6b19e6e326ae6e324246e31b8c785a6ae 26 0x18ce2401821803b8140609e22403b81d03b81b02b61803b8120a,.diag 5300,.diag 2800,.diag 8500]⟩,⟨2,33975,0x111001020011,[.raw 2 0x357dff5 54 0x42b01c3230220011e511d011c021a01160113290e020d01cd17072b0226322506d2240390230a1901aa180a170a100a0f500e03db17]⟩,⟨240,50997,0x8716015004321,[.raw 10 0x1f57d5f57d5f57d5f57d5f57d627c5df5 41 0x1280202cd2902cd2742be2501e22102ac2001961b01e21a02ac1801961501961301961002ac0e3c19,.raw 9 0x10180ac5c76f58b8edf6fb7dbcfe7f 24 0x282a192532243222200e0a0f251e241e221020101810110c,.raw 6 0x34d02d340b4d34d020b4 29 0x4c02b182802b82701f02116c01f01f01a16c01608861201b9110a1202,.diag 140,.diag 140,.diag 110,.diag 110]⟩,⟨2100,18013,0x1101501413021,[.raw 13 0xf127895229e2548aa455229e246de789522a914c56 24 0x5bc2c1c29089a2505bc23018c0d0a05bc2a2a270af82406,.raw 12 0x695695695695695695311a19d07d07695695695 28 0x32b03c22a18282a2704d82507842401b41201b40e10212b07842204,.raw 12 0x79d79d79d79d79d79d2edc4d95f95f79d79d79d 28 0x92703c22403c2235a205a1b5a195a155a1202ac0612092b09b02204,.raw 10 0xa228b5e28b5ed7b5e288a228b5ed7b5e 14 0x2de2c0af8080402de2a05bc2404]⟩,⟨30,0x22999,0x1106504311200,[.raw 4 0x33dd3d3d33ddd 18 0x5250a24022002180211040e0c052a0a2204,.raw 6 0x208208a8820d20820820 23 0x2240a230432220620041e021b06170415021406130511,.diag 10,.raw 6 0x1b6e58f19656db6e5965 20 0x52c082404052a0c24011d011b0118011401120e,.raw 4 0x33dd3dd333ddd 8 0xf2c0a2a04052a02]⟩,⟨115500,38502,0x7016510403120,[.raw 17 0x1069399d88e9e5fbf7159d5405c703e0d27fda554058e9e720279013 50 0x5ec42a04b1290db42701db92250682150c841422b01001db920a105ec42c4d2b74822501f99c242eb41d5a9e1902b5b00b0e,.raw 18 0x214538514e14538514e14538514e14538514db7f1dec7614538514e1453 37 0x3d92b0202a8b32b12862801eace2701b4bc2110f5d01f01b4bc1a10f5d01610f5d0122511,.raw 17 0xe7e573f2b9f965b3ee91173f2d6fa7e04ee7e573f2d55deaaeee7e5 53 0x4b128018bba24018de62301e884220805ca2759d32561a2236ad2222fe8201bf21b1bf21907fc180bfa171bf2151bf21355c60518,.raw 17 0xa858c1be457aae6f1a064542c60df150b115ea542c2a1622bd5837c 30 0x396a0242bea182bea14062cf6242d8f1d2d8f1b01a51801a5142d8f120c,.raw 15 0x6e31dc62473f718ee31239e473f718ee31dc62473c8e791cf 13 0x2e6e52c03c3962a045cb12c02,.diag 67650]⟩]
def pts : List (ProductTerm t1.length) := [(0x466dfe,11,36),(7727,11,40),(0x26279,11,43),(0x419ab,12,34),(0x24e1a9,12,35),(0x1a1809,12,37),(13,12,39),(16573,14,43),(0x21d6b,18,34),(680,18,39),(11945,18,43),(0x450fd,20,35),(7603,24,24),(0x61656,24,34),(0x18f20,24,35),(5571,24,39),(4223,24,43),(81671,24,44),(0xb27c0,27,36),(1895,29,29),(55738,29,37),(0x8747d,32,36),(1514,32,39),(0x396382,34,36),(0x2eaa40,34,37),(55873,34,39),(0x19901,34,40),(74741,34,44),(0xcf3d8,35,42),(4081,35,43),(0x10fbb7,36,36),(0x165ad3,36,37),(0x186ee,36,39),(76101,36,40),(0x25784,36,43),(0x139ee0,36,44),(22870,37,39),(2784,37,40),(28557,37,41),(77511,37,43),(0x6efea,37,44),(2233,38,43),(632,39,40),(49761,39,44),(720,40,41),(1073,40,43),(42925,40,44),(21134,43,44),(6209,7,44),(0x1cd9a,10,25),(9741,12,25),(15068,12,43),(1075,15,39),(122,15,40),(341,16,40),(18928,20,37),(627,23,32),(2194,23,34),(0x1b11f,23,35),(1984,23,38),(9917,25,32),(35671,25,37),(1336,25,39),(0x20609,25,44),(26852,27,44),(21395,29,32),(29508,29,42),(11095,30,36),(46906,32,42),(15777,35,39),(9692,37,37),(5094,38,42),(199,39,43),(85,43,43)]
def sqs : List (SquareTerm 13) := [(76555,![0,0,0,0,0,0,0,0,0,0,1,-1,0]),(0x37cb3,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0xcb042,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x44c65,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(41778,![0,2,-2,-1,0,0,0,1,0,0,1,-4,2]),(8666,![2,7,-7,-4,1,0,1,6,-2,-2,3,-16,7]),(3080,![1,-6,2,-14,12,7,1,-3,10,10,-16,-8,-6]),(755,![15,-22,17,7,-3,18,4,28,-4,-4,-27,-64,55]),(1816,![14,-2,-3,-9,6,-5,10,6,-13,-13,16,-10,-9])]
def scale : ℕ := 0xc6c903e400
def width : ℕ := 81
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
end W22Vega13.C01.N1

namespace W22Vega13.C01.N2
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t2
local instance : NeZero t2.length := ⟨by decide +kernel⟩
def p : Fin 19 → CachedRows.Data := ![⟨18,0x1338018,0x1400310121100,[.raw 5 0x7be4f93e4f939f39 51 0x362b0926158c235a1a08b818049c0e058a0b02c50f732c082b282508902403e023102001fe1d10121010320e200d01960c4b19,.raw 6 0x20820ca0820820820820 6 0x122402120902,.diag 2]⟩,⟨2,0x1c00394,0x111001020011,[.raw 2 0x357dff5 55 0x42b01c3230220011e511d011c021a01160113290e020d01cd170f2c032b052502ac24018c2304194218041202110410060f1c0e01af19]⟩,⟨26,0x7d1d5e8,0x1000310121100,[.raw 5 0x3ef7651f47d18fbd 46 0x1c32c272b41251bde240e9c23341906da1834121a1134104e0f02ec0e01af19012b3c230221181d0a0e020d050d,.raw 6 0x208208b8820820820820 17 0x224026e240d1d0d1b0d180d140d120a0d]⟩,⟨26,0x41d0244,0x1706504111320,[.raw 4 0x11f11ff111fff 33 0x92b112905281b2704a62501fa22321d321828145a1301fa0c03c20b3219072c02,.raw 4 0x24e86ec222eee 30 0x142514242822082008180a110e0e0a0c0511142c021d041b02180216050b,.diag 2,.raw 6 0x20820936820820820820 17 0x424025a240d1d0d1b0d180d140d120a0d,.diag 16,.diag 24]⟩,⟨240,0xcb94987,0x8716015004321,[.raw 10 0x1f57d5f57d5f57d5f57d5f57d627c5df5 32 0x128021427048325061e01c81d01c21906180615061301c810060d02c0020717,.raw 9 0x10180ac6676f58b8edf6fb7dbcfe7f 32 0x282c192532243222200e0a0f251e220d20031d031c031b131803141311050914,.raw 6 0x34d02d340b4d34d020b4 27 0x1c02b6027302107c01f301e301807f016038e12300d3d130a1202,.diag 140,.diag 60,.diag 110,.diag 110]⟩,⟨30,0x43f9ff8,0x7615043000211,[.raw 5 0x13785bf2a7ffffc21 30 0x142c052a0a251422041b100e140a050f0f251e241e2206200a180e11050d,.diag 22,.diag 26,.diag 18,.diag 16,.diag 12]⟩,⟨426200,0x1f67d00,0x7610510403120,[.raw 20 0x70da8a67dc6b4349e7bc9e7bc5b3f480de870da8c52e04f8744f874a790ca790c 57 0x7b3d42c12fa2b12fa2855c6270795ca250280a02409b3f42266c01909b3f40c1220a22904eb922502a4841d01bdc418018aa41309b3f40b0c,.raw 20 0x82ca582ca582ca582ca582ca582ca582ca582ca56a637d270f8e8258e82582ca5 41 0xfcf2b07c0280401d6812b01f4e427089ec42501fd98210dece81f01fd981a0dece8160dece8120911,.raw 19 0x40ddf81bbea709606efc0ddf6d84fc1f27798ac0ddf81bbedb09e4e52c9ca5 58 0x1a1dc2c0c97260eb7a22203a0820a08029edc2c1aa1270280a0250480c0240480c023028a8222018ce42013a61d539a1b01f3a4190286ca1216,.raw 18 0x3130a7f8594296c78b31e2c5cb51fe16c4c2a3976c4c2972d450a59fe16 34 0xd80ec2401a2841d01a6be1b018ede184b80140a04ba1d17e0185bbe1401a6be1208,.diag 40950,.diag 0x2e536]⟩,⟨2,0x59c3073,0x1000310121100,[.raw 2 0x1f7775f 43 0x62b012602ac230a1a78183c0e02c50d01962c062b012904d82402ac230a2101b41d02ac0c02ac0b03db13,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨240,0x1727e45,0x6115041030211,[.raw 8 0xa0505050f0a050a0a0a0a05050 18 0x282a2825502210201011200e0c5024101804,.raw 8 0x8d383847888d38d8d8d8d83838 39 0x3f2903c72503c02103fe2006c81d02c81a03c2180b820d3c1103264b25018c240196232218020b,.diag 75,.diag 225,.diag 75]⟩,⟨550,0x1095107,0x1101101413021,[.raw 10 0x2799e6799e6799e566e30539e6799e453 29 0x72b02932502de242821461d6e19460e280d01c80802130b2702932204,.raw 10 0x181605e560581794d2a52dfb7de5795e5 35 0x2de2c052b2128372706b92504a6246e1d6e1801dc1201dc0e0415322c072b02932206,.raw 10 0xf33ceb53ccf3ad6b53cdbb6eeb5ad6b5 26 0x4280527322303c2220a200a1832130a121e111201e12c042b04]⟩,⟨550,0xd0edacf,0x1101101312001,[.raw 10 0x1c370e2770dc389df57d5f5c862789cfb 41 0x47280fe92503ea1f02841b03ea1602841409f61201a010640f01a00e640d1a17322c072b0627322208,.raw 10 0x12a4aaec4a92abb0f8c78f87caecbb1f2 22 0x4290a200a19321228110a01e12c042b052703f42208]⟩,⟨427800,0x1272ae6,0x7610510403120,[.raw 20 0x6951f936f36294f9207d9685d5a28b5fdc17b341c71835ea6b5ea6bbeabfa48f9 70 0x68dd22c09952b168d28489e2704e7b72501e0ce2402c3b82301b6b62235f41908b6900c142eae2910db2709ceee2547f02404bca2220292f61d01dd821861841308b6900b12,.raw 20 0x87c7b87c7b87c7b87c7b87c7b87c7b87c7b87c7b646a9ccdc187c7b87c7b87c7b 37 0x16d12b0205feeb2b42ec2806e4fc27059cb8213ed5a01f059cb81a3ed5a0163ed5a0122511,.raw 20 0x82c248b798711548ff788b79879818c2234a6cb47e4447e444750387d6fc7d6fc 57 0x2e7b02c08ba2b02c22613a3fc221ce02003a6d40c7de40a0e01e2962c19f8273ef2257de4247de42301cdbc206dd81b0283b0190283b01212,.raw 17 0x1a71cd38e0155b4e39a71c02ab69c734e39a71cd38e015580aada71c 26 0xd878c2401a78e1d01a78e1b01a78e1801a78e140a01a78e1202,.diag 12650,.diag 0x35eb2]⟩,⟨523600,0x13421bd,0x7610510431120,[.raw 20 0x806d5c50afa8937c45f14cbaf806d5c45f170d9d8f5b307ded3ce2bc45f1c45f1 60 0x12d12b0fa6284ef2270dbb862510fe9c2403f2b82267fe190198fc1801b698141218ff2909c4a82303b2ec1d01b1f21902d3a60e04ba0d078ef80b0e,.raw 18 0x64931924c64931924c64931924c64931924f9b6de6db79b6de6db79b6d 34 0x4bfc32957be260bc4b4212690b2200bc4b41a2690b2182690b20d0d0f06b6ed2502,.raw 20 0xaed34a6a264ac9eaed34a6a2652facaed34c26e090744782666317c7b65a7b65a 60 0xbbdc42c1de02b0fc7280fc7270aa8261981962234b6200e01cbf42c03f12915d12702f3f0230191da2215fa204ab01802cd861301d8aa1278801114,.raw 20 0xa6598666f0666f0666f0e644086644666f0a659886644a659886644666f0666f0 26 0x1ccc41d01ccc41b040ffda82401ccc41801ccc41401ccc41208,.diag 30800,.diag 16500]⟩,⟨16000,0x196c080,0x710610543120,[.raw 15 0x41b1a4fb134707894c5836383c599ed6fb2ab67d47078e0f1 45 0x332802ad272cab254c96241cf42202de1d03fe1805bc14104d2b21cc230cc01d0ba0190a800e02c00d1bac0b0e,.raw 15 0x43e987d30fa61f4c3e987d30fa61f4b223e1470fa61f4c3e9 32 0x5b2b0221d92b02c02820c02719802102ac801f19801a02ac801602ac80122511,.raw 13 0x5102881440a205102881440a21af0d786bc35e1af0 27 0x3e0290390250a802125c0200a801a25c01825c00d030f15f02502,.raw 15 0x56d6adac9fdab6b64824fed295b2a54d128124d1d9a3b3476 55 0x2ef02c722b402840271bac2344e0220c04d82c01e02903822749b8240190c4220cd41d02841b0cd4180284151980131e94122ac0110519,.raw 15 0x4dc07600ec017406d007c40ec026e03e209b80f881d803b00 23 0x6a01d06a01b058018063ec02401a01806a01406a01208,.diag 500]⟩,⟨69300,0xde5333,0x510410301120,[.raw 17 0xf827880a4405277a8240b854e539259bef2c1b28adb70836dc1b6e0 72 0x6d92b0998290fc1283ac92706a3a92508d8f22403e594220192aa1d019b8a1802c0100193d40c041724f52c06ac2901d1972502dee42336921d31e21960a00e07d40d49ea0b0213,.raw 17 0x16698b09020e92cd316fad448e5508f219132a47f582de61d718eb8c 52 0x1ddbe2c03f82b028a28028a2701ee261d8d2303a0ff220298201002ec27148f2319fd2207d42009ec18319c131cb8120af81110,.raw 17 0x1289b7277393b9c9ddf3a27277393ba5137289b944db93b9c9dce4ee 21 0x1b891b02028eda241b891d1b89181b89141b89120a,.diag 12600]⟩,⟨1120,0x57989e,0x7110160541320,[.raw 8 0xd40202d4d4d402d4d4d4d40202 42 0x10b42c402b142801ef2728b72510b42302c01f11f21d0baa1902c01609881311f21003a40d141b2a1802,.raw 12 0x8008008008f0710800800800800800c60800800 23 0x1f02402782a782501f022302030183011600e03900210,.raw 11 0x45b51ea3e37aad8b71462de4f3de6f718e31 42 0x2b282b27019a2614f32511ca2411ca221e2003ae1d03e00e05130e2901280127028925041d5a1906180e,.raw 11 0x47d77eefe3ebbf8fb976c0b8d71aefe3ec7d 45 0x12b059e222620062fbb2c162901b22709d320148f1e19cb1903ae17148f1503ae131ed512058a1103ae0d4119,.diag 260,.diag 260]⟩,⟨8800,0x279a0a8,0x1101101312001,[.raw 14 0x19e967a602967a59e980a53459b36763e88e02980a4d69 38 0x6d22c4d282f270f85250cf22402ca1b02ca1407de1205940e1206a02c01a52b602719e42208,.raw 14 0x14e7539f107539d4e7c41db8ba98c76d5c37107c41e167 37 0x352b402806a0230da42201a02001a01806a01301a01203e011121c902c0b2b50272afc2208]⟩,⟨172000,0xb566f1,0x610510403120,[.raw 19 0x48531a0462fc496efefbbcff7134346fe5842acbca93f78ec7bf6abacd5759 59 0x291862c118e2b05bb2820ab2702dad725058ab22406a4d82229b4192afc0c1205fb2b76e022018ad61d2ad41936ce1864d01301b08c0e2afc0b10,.raw 19 0x3e3997c732f8e65f1ccbe3997c732f8e65f1ccbe399d06f3192ce3259be399 37 0x59528020182a22b6fce2706b4fd250188b021058baa1f0188b01a058baa16058baa120911,.raw 18 0x21d969782961b284b6195d8484fad6bee69ca8e1681c810ac8869129b5e 65 0x1b0962c1e2802ad2708a4261ca9250182ee2404d1e0221ebc1b19e4181ebc1402ac0e160f9e2c05c52751872502e5b62405f5e823642043981d2a98196b841212,.raw 19 0x4c9906f340de681bcd06198084330de68264c8421989932108661bcd0379a0 21 0x43981d43981b04059ff02443981843981443981208,.diag 37500]⟩,⟨900,0xb0628f,0x6110100541320,[.raw 10 0x200802008009880200da2008020080200 34 0x51291b28752716ed250ac624028e1d01b41b028e185a0e5a0d07840c051702e82302,.raw 11 0x4008010022d3a6801141d8400801e1200400 23 0x5a245022042d2a2d250a22122012181211240e04f60210,.raw 11 0x49352aa5649c579dab0a426af656a5676ced 49 0x152b09280927122603c22501e12203fe205a1d03c20e03c20c051501cc29212821271c90255a1907a2181e0e0784070a11,.raw 11 0x4d5752ea66aba99abac213313626ea66acd5 36 0x32b0687223c200603c22c022b0128112701c824281d0182191e1801a0121411460e0217,.diag 90]⟩]
def pts : List (ProductTerm t2.length) := [(0x18938df6,11,32),(0x87dcb49d,11,36),(0x56616d9b,11,37),(0x566d0e3,11,40),(0x20d77cc63,12,34),(0x10f6e58c,12,43),(0x86845ef1,12,44),(0xa5765bb,13,37),(0x15b4f22b,14,35),(0x22364e2e,14,36),(0xb7bb80,14,43),(0xeb74303,14,44),(0x3d35e2da,24,35),(0xe3d0da,24,43),(0x11081d38,24,44),(0x22f95df,25,37),(0x1c134,25,40),(0x5d925770,29,35),(0x2a674b,29,40),(0xab2307,32,39),(0x667c4a70,34,35),(0x896021e2,34,36),(0xe1e463c,34,43),(0x6d41aa55,34,44),(0x1e8c9fa9,35,37),(0x35426bd,35,39),(0x44f23af,35,40),(0x2005bb0,36,39),(0x2edf141,36,43),(0x159d47a,37,38),(0x281f067,37,39),(0xbf6acf,37,41),(0x325f2b0,37,43),(0x5662313a,37,44),(0x10ed9c,39,43),(0x200782b,39,44),(0x16b461,40,43),(0x4c4337a,40,44),(0x3c00d19,11,12),(0x476054,8,43),(0x4eb8466,11,35),(0x67d7b,18,43),(0x738ba,20,43),(0x73bc95,27,36),(0xfba44,29,36),(0x135254,34,38),(0x12d09bd,36,37),(0x4546a81,37,37),(0x2f7fe,39,40),(76332,40,41)]
def sqs : List (SquareTerm 13) := [(5611,![17,6,2,3,-8,5,4,5,-64,58,-22,-20,54]),(82110,![39,-39,-16,-2,27,-43,62,-3,-22,64,-44,-26,24]),(0xbd67caf,![4,1,-2,-1,0,-2,2,-1,-3,0,1,2,1]),(38875,![16,-35,-44,-10,54,3,13,-46,64,-2,-13,19,-52]),(1589,![51,49,31,0,-123,117,-234,229,-139,57,164,-256,49]),(0x4cbad,![8,0,9,-10,-3,-9,12,4,-12,12,-13,-2,16]),(11994,![194,-141,-77,-156,-16,72,18,217,-201,256,-26,-143,252]),(29838,![37,-64,-53,14,54,-55,51,7,11,-25,12,37,-6]),(13380,![47,139,-256,-65,73,-129,150,-247,87,-19,202,151,-251]),(17782,![233,132,26,-234,-83,-111,130,-8,-129,256,-54,-168,61]),(0x1b7e7,![35,-64,-29,-2,45,-11,44,-35,57,-19,-41,64,-11]),(16857,![192,-33,-53,-85,-9,-91,256,-104,-83,146,-163,126,148]),(37953,![161,256,46,-227,-165,39,-101,39,-177,69,128,-120,26]),(44408,![184,-10,-226,-73,138,-123,215,-256,110,-19,-10,197,-118]),(4930,![98,-211,-128,110,189,-35,145,-163,71,-66,-164,256,14]),(0xb694a1,![8,0,3,-2,-8,0,0,12,-16,3,2,-2,14]),(45986,![214,105,-192,-151,55,-256,232,-111,-77,92,136,12,-115]),(1905,![232,184,-166,-256,-100,0,120,-125,-74,221,96,-1,-19]),(6229,![28,256,214,2,-117,-64,-82,-61,-134,-159,-24,0,-21]),(24907,![195,-27,-93,102,256,-236,99,-219,13,-166,-89,79,-187]),(0x7fea5,![50,-12,16,-22,-13,23,7,0,-53,52,-53,9,64]),(15697,![256,104,-218,-183,15,-201,184,-57,-72,102,191,-37,-114])]
def scale : ℕ := 0x4efbae2bfdedf4c4d58933bee400
def width : ℕ := 162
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
end W22Vega13.C01.N2

namespace W22Vega13.C01
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := N2.conclusion
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C01

namespace W22Vega13.C04
open QuadraticCertificate FlatCases
def t0 := roots 4 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,1,1,1,-1,-1,-1,1,-1,-1,1,1,1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l4 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,1,-1,1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,-1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l11 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,-1,-1,-1,-1,-1]
def t15 := AffineClosure.positive t11 l11
def t16 := AffineClosure.negative t11 l11
def l16 : Linear 13 := ![-1,-1,1,1,-1,1,-1,-1,-1,1,1,-1,1]
def t19 := AffineClosure.positive t16 l16
def t20 := AffineClosure.negative t16 l16
def l12 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t17 := AffineClosure.positive t12 l12
def t18 := AffineClosure.negative t12 l12
def l6 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
end W22Vega13.C04

namespace W22Vega13.C04.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0xfe0deec,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨2,0xbe4c047,0x1110010002110,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨6000,0xeaaf7b,0x1000510141320,[.raw 9 0x858dc6e371b42c6d0b1b42c6f631b 33 0x7f72e4b2807bb2502fe1e02f81d03961902fe1402fe131e10060d14032b1e1d04,.raw 14 0x13c48e5a3967d2964e66824c26b31acc68db110af2ac60 46 0x4b2e4b2c2a2608fe2403fe180bdc0c0c172b2c2a01962802260dbd250af8230298201e1d01c81c02ac1b03cc0e16,.raw 14 0x2357920e483baae03775ee357713f3297395ce56ee5bb9 47 0x7cf2516d4240e88233c190bdc070a382605ad2507982302ac2205a01d03dc182c1601d01104800d03cc0c06b40a16,.raw 14 0x1da88e1238476a351876a238476a1da876a1da88e12384 20 0x2ac180217b82402ac1d02ac1b02ac1402ac120a]⟩,⟨693000,0x527450,0x190807651432,[.raw 19 0x6a37dd46fba8df4ae4195c83d46fa5720cae4195c832b907a8df751beea37d 14 0xacc872c15938428040ac6fd2c02,.raw 17 0xca8c654632a319518ca8c654632a319518ca8c65466f6137b08ca8c 48 0x11ad8c2e10fcc02513b82106f8b81e099c801d13b81a099c801906f8b81406f8b81302a3c8100bb1e803031709dc2b02,.raw 21 0xdc2d03c5372d5ac9c7064ae1506e1682d5ac9c7065239c8957955c2102bdcd554546 53 0x3f6de2d0dac2b41ea2a65da2603d5c4242efa1d2efa0e0f98c40b1015e52a75b12813eeca2543d41901b4b2180292a61572ce140e,.raw 20 0xc349fc349fc349fc349fc349fc349fc349fc349ff45313160d3160d3160d4b229 57 0x10be27129ec9250403ac2a05fccc2902cfbb261699962005e5e61c05d58a1b1699961805e5e61705d58a1505d58a110bbaf00f1bfefc0d0919,.raw 20 0x8e40c489667ca36b249c90a868e40c65304db5a46a37c7ca367ca368e40c8e40c 46 0x98190240e81e02301e6d02075f2190d81d00b01a0f8060c0ce82a04c0c8280aa2882270de1966c01501e6d0140c,.diag 0xa4420,.raw 21 0x100000800004000025221180200800004000020000100000800004000020000100000 30 0xaa28824020af0fc24028eda1d028eda1b028eda18028eda14028eda120c,.diag 0x385f4]⟩,⟨205650,0x1b90e0d,0x1000510431120,[.raw 18 0x15306df3ba3082cd2aa308254c1b5f0c54c1afe5e13b784edecd2aafe5e 60 0x9c5d72e608627178eb32521cbce24138bae2302d1c01901a59e1875b6172fe81675b61505fdc614071702962701c0d41d6888190598ec0b54e2060a,.raw 18 0x170ab6cddf362f334c692b55c2add1597456674d39d34e74d38c81e3207 50 0x7ba2913872602fbd82541b21d018ede1968881826d60d0685b80b1001992b1df12801a3bd250382dc241adc200685b80a0c,.raw 19 0x4000080001000020000460ae80001000036152400008000100002000040000 56 0x1c1ae230203e1ff2a06a3a9280cc6d2244ef7f42302ec80ca2246a598202392cc1e2392cc192392cc1720d1a21602c1aa142392cc135919,.raw 18 0x1aaa6985122af8e3f3a6dc46aa9a61446aa9a1e786aa99aaa68abe26144 34 0x8c5ae2418ce1b33aa182eaa1418ce120a33aa1d1adc1b0580141adc1204c48a090a]⟩,⟨160,0x1442ef6,0x5114001030211,[.raw 8 0x86777722ea8677868686867777 27 0x32b132a1d2605d52503f4231e1c01820e06d2090a116424031804,.raw 8 0x9839399866ca39cacacaca3939 44 0x7d2e14f32d662b7029058a2506a02302842005bc1d3215321303a40d19b20c4619012619253223131832070a,.diag 150,.diag 50]⟩]
def pts : List (ProductTerm t7.length) := [(0x3fa4a8e61,7,10),(0x2794f133,7,12),(0x1334cbd1,7,21),(0x2a3db,7,39),(0xeb44b46,10,27),(0x9163064,10,30),(0x99b7de3,11,21),(0x580ef15,12,35),(0x7fb1dc,12,40),(0x799ee0,13,43),(0x1485aa6,14,43),(0xe31819,15,43),(0x8cefe3,16,43),(0xdbd949e,20,35),(0x109364d,21,25),(0x13eafa8,24,24),(0x2be5605,24,25),(0x4b5b83,24,39),(0x898144,24,43),(0x1c53802,29,32),(0x5f06abe,29,36),(0x3d4f292,29,40),(0x51b83d,29,43),(0x32d6b5b,29,45),(0xafd2ed8,32,34),(0x4b4f7a,32,36),(0x6d1343d,32,37),(0x44c946,32,42),(0x1ed3ef,34,39),(0x112dec7b,34,40),(0x2ba3bd4d,34,45),(0x19386e0a,35,37),(0xf4a19a,35,42),(0x647e529,35,45),(0x11d04885,36,37),(0xef0b42,36,38),(0x54c353,36,39),(0x18d9bf7,37,38),(0x6e633f,37,41),(0x1063f1cd,37,44),(0x11b95eeb,37,46),(0x82dbf,38,39),(0xb02815,39,44),(0x6c54d7,39,46),(0x3434da,40,41),(0xc72a531,40,44),(0x42ca7f25,40,46),(0x134c7b,43,43),(0x32d78ba,43,44),(0x47032cd,43,46),(0xc7dc1f7,10,37),(0x2bc6cd,10,39),(0x4278a46,11,40),(0x20d9b0c,11,43),(0x1d96c03,12,27),(0x12cb65b,12,43),(0x77c3632,13,40),(0x1c11cd8,14,37),(0x1dfe04,20,43),(0x134caa6,21,35),(0x14b6ed,21,38),(0x26bd6f,24,40),(0x8a9a5,27,32),(0x2a3859,27,39),(0x1082766,27,45),(0x1ab418,29,39),(0x90856,29,42),(0x1792b80,30,36),(0x8c0c84,30,37),(0x6dbd22,32,39),(0x5b6505f,34,36),(0x3714099,35,36),(2073,37,42),(26382,38,42),(0x248027,41,43)]
def sqs : List (SquareTerm 13) := [(0x4faca3,![1,-2,2,0,-1,2,-2,-2,-2,1,2,4,-3]),(0xc327fd,![0,1,-1,0,-1,4,-3,-4,0,0,3,4,-4]),(62147,![59,43,-33,17,-47,10,-46,193,63,19,-188,-256,212]),(6886,![2,-90,67,-47,59,17,-143,-256,90,186,79,158,-226]),(97464,![3,26,-22,-45,-13,13,16,6,-23,64,-5,-10,9]),(0x492d56,![4,3,-2,0,-4,-3,-7,-4,1,2,16,9,-12]),(0x20e24,![16,10,-8,1,-16,-11,-28,-18,4,7,64,34,-48]),(8808,![27,-105,106,25,-38,33,-164,130,-51,60,-197,-76,256]),(0x4a299,![19,22,-21,-5,-15,9,14,-64,6,17,12,40,-28]),(1547,![14,-24,23,254,-59,-157,-137,70,-104,-154,256,145,-132])]
def scale : ℕ := 0x10327306e26a600
def width : ℕ := 107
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
end W22Vega13.C04.N7

namespace W22Vega13.C04.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x5f062fe,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨432080,0x1477026,0x7601501410032,[.raw 20 0x7fd217fd217fd21802df802df7fd21802df802df802df802df7fd217fd21e94f1 13 0x5df2c020d92892c0d97e82804,.raw 19 0x3f1f357a8f086bda8ccad179cc65eb0c16d684a129dcbae398cbf3197a185b 68 0x17f02917e52705fdb22502a8d22401e9a61d02a6180189fc1302a61243b40d04a5920c0bbe0b161feb2704f19e2502c0da2406f6962302a6157996145fbc0a09e2bc0710,.raw 19 0x44fa071121a448227d044fa089f40b60a280043889089f4113e8227d038890 56 0x1697ec2e26c02a70a4270f8580252cafd82449dab0230381801903818018038180122dd0d00b0f858007051702e0e8224fd0140983800a06,.raw 20 0x89bf87160c89bf851000c27f089bf87160c89bf87160c89bf889bf889bf87160c 30 0x19bfc1d019bfc1b019bfc18019bfc120280a0090a0e97f824019bfc1404,.diag 0x5f2e4,.diag 0x2713c]⟩,⟨640,0xa2d204,0x1006540131200,[.raw 10 0x88c23085554b5430854150543d0c2308 34 0x524581801c80c0609972d302b2b2a07e8251198230390200a1c03901b03c20e0a13,.raw 10 0x2388e2388e3008e2385c3f05c1708e238 32 0x426642501c82306058a2d1a2b2429018c21281d2819039018280f01c80d0513,.diag 440,.raw 10 0x20080200e2ef580200802008020080200 19 0x38b2402311d311b31183114311202ac09020d,.diag 40]⟩,⟨50050,0x18516cd,0x5110100431120,[.raw 15 0x47e88fd11fa2b7956f28fd15bcab7910d48fd11fa23f410d4 41 0x2ae2905feb4256e9e1e0182d01d0182d0196e9e146e9e1301acde100198ac0d07130f852e02e72704,.raw 16 0xee16399e399eee162a94fd2093da84d0ee16399e399ea2e493da 39 0xf852e01c3c12d07e92b049b2601d2c6221e8a0c0c4d270f8525248c19248c182a8e0d1e8a070c,.raw 16 0x5cb95cb95cb95cb95cb95cb9b6f5c5ffa2d75cb95cb9b6f5fd13 48 0x2e72703ce2601b4bc220629b42d02e22a1cdb283cc6255fda2401999023049c1f07d41d189c1903ea163215049c1318,.diag 3850]⟩,⟨12950,0x254c7e6,0x1000650141320,[.raw 12 0x750750750750750750750750336750e8ae8a336 39 0x3d92702c599253fcc1e76c21d76c2193fcc143fcc1376c2103fcc0d028494031215252b152704,.raw 15 0x3fce8001000200040008001000200040008001ca5a0004000 28 0x320c0203832a37e92507f4211ebc201e1b08921a1e9e181e9e0e0311,.raw 14 0x797e7ef9fbba9d2b91e5f9fb1d97e151d9402bcb07e15 50 0x79d2c3a276f2615d72531ce241cf42302f2190eba180e880c0e8807140baa2d1526089a252788230fd01d01d20e06a00d0e,.diag 12900,.raw 15 0x4000800100025aa6742800100020004000800100020004000 24 0x16d4240237ee240a8f1d0a8f1b0a8f180a8f140a8f12020d]⟩,⟨4440,0x1e4699a,0xa910810765432,[.raw 8 0x67676767676735999999999999 26 0x322e192d10e12c10af280a1f0a170a160a120a0e121925322204,.raw 14 0x1f947e51f94817205c7e5205c81720c080a9f62c2e9ff8 46 0x642c032719250604ba290483270197872512bc1e01dc1d01dc1c01dc1901dc1712bc140f841303b81110e00d0b19,.raw 13 0x132e9974cba65d32e9974cba65ccd266978a99a4cd2 24 0x6ae250201de2a04d02111ac2004d01a11ac1811ac0e050d,.diag 4220,.raw 11 0xd21a4348690d21a43486972ee5dcbb9772e 24 0x1de2604d02111ac1d04d01a11ac1911ac0f050d06ae2502,.raw 13 0x80d406a036fe778f406dfcf0af7f3406a03501b7f3 30 0x79d2c25272526079d2521902309ea1002f20d0eba0302110ff32e642304,.raw 9 0xe0d4332edda666a1c0e07033199a8 26 0x10fa2401de1d01b61b01de1801de1401b2120c3224281b2c1206,.diag 4220,.diag 4420]⟩,⟨241100,0xa8140d,0x5001041310021,[.raw 19 0x2f9db958132b025913dcf9615f3b6c89ee5c8f9ac119e1f798b9f51949ac11 52 0xed22902f6b52519da190193fc1710a01001b2f40d0c35db2e05e3ec2d3b982b4a9f27028ab42501c9fa240d91d22233b41d0211,.raw 18 0x146e1cab772add41a7edd85baa6d069fc771e7d09b97ad73ff4cef67d09 55 0x3e3fe2e0ee62b11de2744f92506ada42319da1906c7ba0c0e03b4c32d42cd2c02be2702d52615be2307c3a42212861e781d05ed9c0712,.diag 0x1f270,.diag 0x3962a]⟩,⟨642200,0x5bd169,0x6110100541320,[.raw 20 0x7c42f7c42f7c42f8de374dd377c42f8de37cdf37606ad8ddd38ddd38ddd3606ad 55 0x689ac2c3bac295b892711b2fa250c92d82403fd881d02b6f81801c6901701d3f00d04b4880314029a842e28af270299d2251082802308,.raw 21 0xfd21c6c79a363cd242a08fd21c7e90e3f487242a08fd21c7e90e667ad214568e5fcc 54 0x4c2f42d04c2f42c08ac260603fdb82b06a2e02a31dffc2807c5d8266fc7d82501e7c81b13f3981a01e7c81501e7c81101e7c80f0b15,.raw 20 0x9e1b35b4f35b4f39e1b34161bd3ea360d3b46e63ddab179f2f79f2fb5467a0639 56 0x2ce972e2c922407898a2204cbe82001dbc41d0c841917b8180db9f00c1011ec290daf270ac7962523a8190388981804ae900d0db9f0070e,.raw 20 0x8115e8115e8115e8115ea54468115ee28be983ae932d22ca962ca968115ee799a 43 0x41ce273684260ac6e4250985e82318aee0220a02a1ba2e0ac6e42d36842a04c2f42401a1dc22049ca8190c,.diag 0x35cf0]⟩,⟨5200,0x1632d15,0x6115401030021,[.raw 14 0x1ff57fd5ff57fd5ff57fd5ff57fd60277fd5ff5d116027 27 0x1270204882903fd2701a2c02518b01e18b01418b01318b00d0b0f,.raw 13 0x13da2f1978d9a5489d19978f467a01d19e8ccbc65b1 46 0xdef2d452b022664251da6230ada1d140e05da0d19b20c0213022741260cd9251c902419b2230b961819b207020f,.raw 12 0x800800800256daa800800800800800800800800 23 0x8fe2402841d02841b0284180284140284120c0baa2402,.diag 4875,.diag 1625]⟩]
def pts : List (ProductTerm t8.length) := [(0x2823b81a,7,10),(0x9097c3eb,7,12),(0xa6dca,7,21),(0x8aa7dfb,7,22),(0x11c165f1,7,35),(0x10b2679f,7,45),(0x6d66ea4f,10,11),(0x18255ec,10,37),(0x1f5ddcf,11,12),(0x12d7366,11,22),(0x2298c8d0,11,35),(0xd652276,11,36),(0x28b6c4e,11,37),(0xd4d58c7,11,45),(0x54c1c4c,13,37),(0x181bdb,13,39),(0x82af045,13,46),(0x4f2c59f,14,34),(0x1b2fc7,15,39),(0x349e162,16,46),(0xd87e16,18,34),(0x362b5c,21,44),(0x16ab674,22,44),(0x1ae9f16,24,35),(0x1bd4161,27,35),(0x7049fa,27,39),(0x19eedee,27,44),(0xdbd64c,27,45),(0x68bea7,29,35),(0x655da4,29,37),(47264,29,39),(0x4641149,29,45),(0x1c4de9e,32,37),(0x412137,32,39),(0x4986285,34,45),(0x903c563,34,46),(0xef00cc,35,39),(0x7abb8d8,35,44),(0x90e044a,35,45),(0x662c7c,36,38),(0x997d7d,37,38),(0x1efbefe3,37,44),(0x101c10,38,39),(0x12a4f45,38,44),(0xeb927,39,43),(0x11de2d0,39,44),(0x1ff9a2d,43,44),(0xb8d4e,43,45),(0x17c18e7,44,44),(0x613929,2,39),(0xd23ac8,7,32),(0x820135,7,36),(0x7d8bbf,10,39),(0x37548b5,10,44),(0x3215144,16,37),(0x3f3c74d,17,37),(0x4b027e4,18,37),(0x14430d,26,39),(0x9261b7,28,37),(0x2fde08,28,39),(0xa03cde,32,44),(0x11c5d1,35,36),(0xc231a,37,41),(0x55422,38,45),(0xac23f,42,44)]
def sqs : List (SquareTerm 13) := [(0xfd44e38,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x1e8c60d6,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x2e2dd0,![1,-1,0,2,-1,3,-4,2,1,0,-1,-1,1]),(7090,![1,-1,-4,10,2,-8,2,12,-11,16,-2,-16,15]),(26,![87,-219,15,205,-54,195,-79,256,-9,-215,46,-28,-50]),(0x8ea39,![4,2,-3,3,-3,0,2,-2,1,-1,-3,2,3]),(1658,![36,256,8,-198,-43,-233,-51,68,8,143,-61,-146,181]),(0xa25d97,![0,2,-3,1,0,0,1,-3,-2,4,-1,1,0]),(5536,![30,132,-176,94,9,-6,45,-161,-101,256,-55,82,28]),(0x2b4ab34,![2,1,-1,0,-1,0,2,2,-1,0,-3,-3,4]),(2911,![65,-256,192,94,-42,-43,-124,178,42,-23,191,-42,-124]),(0x38735c,![3,2,-3,2,-2,1,0,2,-1,3,1,-4,0]),(0x4acf1b,![7,8,-4,-1,-5,-7,1,-7,-2,-4,16,13,-7]),(2185,![76,121,127,-256,-83,-45,-164,166,-185,-4,12,14,190]),(0x22249,![5,-16,1,17,0,-11,-9,38,-1,-25,64,0,-38]),(86864,![23,50,-64,23,-13,-2,15,30,-33,46,13,-54,10]),(3174,![116,-149,168,6,-79,37,-65,256,-187,-19,-93,-29,208])]
def scale : ℕ := 0x85399bd6eabee5901e01165a1000
def width : ℕ := 161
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
theorem conclusion : AffineWireTree.Solves t8 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N8

namespace W22Vega13.C04.N9
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t9
local instance : NeZero t9.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x35f50d7,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨5680,0x1bb1b66,0x1000510141320,[.raw 9 0x92ee773b9dc49771244c4924bb84c 34 0x1d42763ec2511e01e11c61d16981911e01411e01316981011e00d09130827421d04,.raw 14 0x23398ce63398ce63398ce63398ce5cc7731f2f7731dcc7 27 0x6b9250206d42a19ad2511e02142c82011e01a42c81842c80e0f0f,.raw 13 0x2ddaf1d78e4e66e316ed78c5bbfc54a7a53f8abde5 48 0x1c82d292612a4240aa823421904b418420f0aa80c0aa807039003140bb9250a802301b02005ce1d501c500e03b00d0e,.raw 14 0x1f40848212092430207d021207d01f407d01f408482120 25 0xad0246018040bc824029c1d029c1b01bc18029c14029c120c]⟩,⟨1590,0x2062f8,0x7161051040321,[.raw 12 0x7df7df7df7df7df7df7df7df8757df7dfe15875 25 0x32702019f297e2731d82507ba1e07ba1407ba1307ba0d0b0f,.raw 10 0x24b6d64b2e6b1eedb592db592e4b92db5 48 0x15a52e03a92d05e82a05f92601a9f62505ee1d09ec1c05ee1208c21109ec0e2aca0919174b2e01fc2402f00701960308,.raw 11 0x45d2a2f1d26e8b8ba54778ef1de3bc45d8bb 41 0x7ed25782304901d02fa1905ac0d18ce0b09ec06050f02bb2e0f2602bb2504902406207e1c01a2180e,.diag 292,.diag 810,.diag 660]⟩,⟨1670,0x62a9ee,0x110100541320,[.raw 11 0x42b3f67ee15bef8570adf7d89b12e55cadc5 51 0x184cf2e69ee2d07ab290ffe2702e1a92508f42021b81e5fb21d15961c21b8133fc21036ce0d62860b5f1b01cd2570170c0e06,.raw 12 0x8006d4800800800800800800800800e86800800 33 0x2ac0b0202812a02812636c42505942101de1b05941806f21501de1101de0f0b13,.raw 12 0xc278357d1a8d443c278996ff8992a9637c27899 36 0x142604dd25058a2464223e201e1d01b61c4818640a1203c72d039a24281902880d640b0a,.raw 12 0x6f17b96f188b88b6f1a7fc5592188b6f17878e5 51 0x642e692c0327032603f4220a2f2a14a32808b8241da62305c32004e61e01cb1c01cb1a05c31901861603911301d512290f0c1b]⟩,⟨910,0x3ec902,0x1651011040321,[.raw 12 0x7648ea8ea7647647647647647647648eac78764 38 0x4e1702058a2e0d2b0d2941270cd925058a2201821e03861d01821301821002840d058a0b0519,.raw 10 0x200802001eb868007ae1a008020080200 24 0x272b0d2a07cf285b260a9425068c0e050d03862403862204,.raw 11 0x2d57b320e2dcdd5ab16e6ee63cc7374a7ad5 42 0x1cd2d072901c325039a24041d04190412680d01960b14071441280d2601c3251a20341c1a1801aa0a0e,.diag 90,.diag 260]⟩,⟨10650,0x4e0162,0x1000410131120,[.raw 12 0x2234e94e93864e93864e9223becbecbecd4fd4f 50 0x31f62d11992703a5c32513fc2061d01e01abfa1d01bff61975cc1475cc1301bff61075cc0d63ec03241908b325471f471d06,.raw 14 0x1276d72f5cbbc9db36444f5cb49db24722b48adb596d65 45 0x472616a22520b62418fb2309921818fb0c1bde070e092713c92302d4200baa1d131c47125a0e06820d02e30a12,.raw 14 0x1e9a8866219a883cae7a6a2197a69e9a7a69e9a8866219 27 0x17862401b31804258e2408a91d08a91b05c31808a91408a912020d]⟩,⟨909200,0x64f6c8,0x8701601543021,[.raw 20 0x695e3651ebb26a3ae2abae2ab695e3a9eb3ae2ab1f2f9f736bb26a3b26a31f2f9 53 0x8cce42d59f02903e727128aec2512a1c0241b981d36b01903b8a80d13a9b80b1208cce4280187c5270990e0251b981412a1c00a0a,.diag 0x42748,.raw 21 0xd83c16c1e0c88d65b0782d83c1911acb60f05b0783e475b6c1e0c88d66446b3067cb 40 0x1dcd2703d9b81204099fcc2e05e4852c7ca92905e4852801abd52621c3cd2503d9b81d12bf980710,.raw 20 0x8ef4c6e3149d36c678d474d54d800c11b64eb6fc6e3145fef48ef4c9d36c6e314 62 0x3a0b42e04a02b17b02a05b2d02817b02703de90250cb9e02301e9e020018ec01d03d3c0120caa90061605f0ac2e01d4c024178fb0225ba01d12a1c0070a,.raw 20 0x7d2607d2607d260230f8f3c088b6807d2607d2607d2607d2608b6807d2607d260 36 0x1d4c02402e3941d0287f41b0287f41802e3941402e394120c1a8b88245ba01b5ba01806,.diag 0xc64a8,.diag 0xa1478]⟩,⟨9520,0xa2ef19,0x7101601514032,[.raw 15 0x3f977f2efe5e034c0697f2f01a6034c06980d2fe5dfcbe4c7 10 0x692c0224af2c25982804,.raw 11 0x4dc9b93726e4dc9b93726e0f49b93726e0f4 27 0x8e82701ccc4251de0216fc81d1de01a6fc8196fc8100f0f142702,.diag 9320,.raw 14 0x2e13382ee1347cd243b84cd39da351df4896e13b84d1f3 34 0x12a1c902850230e200e1940880b08f4060e1fe12e03ea28322409a62204160a140c,.raw 14 0x1ac67baa41268c3f109049eea6b19e2c6b1a4129049eea 29 0x2824261d261801d41403dc120a24f02403b61d03dc1b03b6180288140a,.diag 2380]⟩,⟨139600,0x61559e,0x6101001543021,[.raw 18 0x1b68a5d539e75e6c06379e872aa1c9aed9b11c4367b741dec68d919c436 62 0x23942d10d32703a5d72513922406b41d03ea1908861201acf20d01bbf20b1272882e63832d01f89f2805fc270498dc2402c7de220886202b861d08861b12,.diag 0x1a036,.raw 18 0x16677599deff73599dd6677bfdcd6677599df73a954966eb55bad555259 31 0x148f2501a3cc12040398fe2e05ba2915e826048d992501a3cc1d06b1fc070c,.raw 16 0x6f0d9393a9d758c9b049c68d3f33c36d58c9b049c68d6f0d58c9 65 0xee3e62e09fe902d42cb2a42cb29208fc32813fca024619cc4230599ee2004a3c01c02f1881a07f780130599ee101d1916a22e02ad2601a8e02223801f0bbe180a,.diag 0x2049a]⟩,⟨196650,0x6c80fa,0x1001016540321,[.raw 19 0x3de7c8648d0c919ef3e3de7c7bcf8f79f1ef3e3de7c7bcf90c91b99383de7c 32 0x21c2170203ad2b1edd291edd270598e72529ac2129ac1a01a7ca0b01a7ca0a10,.raw 18 0x25bbeb95c25f747cf5b8c0a96ef9b8dac096260a096efa5bbe2efb05c9c 53 0x3db2d12c72a67f42819270e8c260680952535cc156c9a0e7db2061203e82710e42603989a2402cd9a22288a1d26cc18028bfc0b0e,.raw 18 0x1a9b8d6aebba7368d6422b06a6e35ab908af6d95de856c6fb57c16121f 54 0x1b38d2d01b02923c62503f8d82418a61d35cc1901a8a41801dcd00d028bfc0b12402a02c4b525018ffe204cd21c05801401f2fc0a0c,.raw 17 0x12b16995a4cad1a6c8d364958b10852ba2cd36465e34ac5a656932b4 63 0x20fe892e11efc02d4db12a17f5aa280ef9a42317c8e6220d98ea200d98ea1e0a9a961c03d0a61a0ccfda194990170d98ea12181b5fa82c02a2d02203861d06,.diag 0x27100]⟩]
def pts : List (ProductTerm t9.length) := [(0xb61cf9a,7,10),(0x234cf4ce,7,12),(0xb011ce,7,22),(0x950dd5,7,39),(0x187954fd,7,46),(0x274fac3,9,46),(0x750b58a,10,11),(0x1942c2,10,35),(0x232b9c2,10,45),(0x97fbaba,11,37),(0xd7e2d14,11,40),(0x15d0bb13,12,37),(0x1c4ca353,12,45),(0x286f384,13,37),(0x4dadacc,13,40),(0xa1ae0,13,42),(0x6c79b5,14,44),(0x2616570,16,37),(0x9f65b4,20,35),(0xf28ea,24,39),(0x4c06711,24,46),(0x22ad9c,27,39),(0x919754,27,46),(0xa53916,29,35),(0x12c7c2a,29,37),(0x403a99,29,46),(0x251784,32,39),(0x2c0a64b,32,44),(0x7c6c495,35,36),(0xa8342,35,39),(0x274c65,36,38),(0x10812dc,36,45),(0x348169a,37,37),(0x4c1ea1,37,38),(0x6633b7,37,39),(0x3e6123f,37,44),(0x4a4711,37,46),(0x54ef5,38,39),(0x24cc70,38,44),(0x4758d,39,42),(0x14e29f,39,44),(0x21d12e,39,45),(0x10c6d0,39,46),(0x931c4e,43,44),(0x11d153d,44,45),(0x7ab512,44,46),(0x12357a6,11,12),(0x4a7a1b,3,31),(0x2b6b70d,3,35),(0x8d7e39,3,36),(0x428d759,7,36),(0x1017f70,11,36),(0xeface,11,42),(0x1ef9af8,11,46),(0x276567c,12,35),(0x192f94,20,45),(0xa8f89,21,44),(0x2cf4f,29,42),(0xc103c,29,45),(0x294fa,31,39),(0x13235de,34,37),(18128,34,46),(0x155c77,42,44),(0xb92e3e,45,46)]
def sqs : List (SquareTerm 13) := [(0xfe2864,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x1fd71,![3,-1,-11,13,-1,12,4,0,7,2,-16,-11,5]),(13217,![25,21,-64,-3,28,-4,37,-22,-47,48,34,-7,-32]),(1497,![132,126,82,-256,-63,-235,-1,145,-184,-85,125,93,169]),(87542,![3,-26,6,29,6,-3,-17,64,-6,17,-14,-53,37]),(19395,![13,53,-64,25,-9,27,45,-41,-47,61,-38,-34,24]),(0x7c6fa,![5,-2,-2,0,-5,10,-11,16,-6,6,6,-13,-1]),(0x54244,![3,4,-4,7,2,1,-4,-9,-2,0,13,2,-16]),(2096,![147,160,-176,-38,-74,-12,27,179,0,74,-51,-256,56]),(0x12cf893,![1,2,-4,0,1,0,2,-4,2,0,1,1,-2]),(882,![55,102,-256,25,65,12,148,-237,107,-32,87,41,-135]),(3930,![125,105,23,-136,-80,-140,6,36,-255,35,256,146,-46]),(1474,![131,-115,103,21,-91,-6,-19,256,85,-251,-102,-20,190]),(2048,![61,220,-111,-115,-78,11,93,33,-161,189,-253,-223,256]),(778,![6,134,231,-148,-41,-171,-66,-74,-256,-98,72,173,79]),(33455,![22,31,-38,-7,-17,23,1,-64,19,-3,13,38,-36]),(4215,![25,40,-50,-4,-18,33,-20,36,-31,29,22,-64,-8])]
def scale : ℕ := 0x5a1e999c0db5be93900e5f68a14c55e1b00
def width : ℕ := 187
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
theorem conclusion : AffineWireTree.Solves t9 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N9

namespace W22Vega13.C04.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0xa913938,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12c02012802]⟩,⟨122400,0x3f8f89,0x6110100541320,[.raw 16 0x89cc89cc89cc89cc89cc89ccd97c89cc5d4489cc89cc89cc5d44 35 0x184e82d702701928c2515a0216fc81d4fd8196fc8100289d0031001e427019fb00604,.raw 18 0x2000080002000086c35e4f380002000080002000080003de20800020000 37 0x368d24021cd82b06a5250cca23029cae2020bb1c1bb71a02a1b21802bfab0e09f889000313,.raw 17 0x1361f43e721f3a6c3e7a86f807a1f3a9e0d9eb6121921f3be01f8c73 58 0x63ce2e0bfa2601c79c251ac82440b52027ec1d02f3f00c01c79c0a1001c79c2d179f290398b32501e1e4222d94190ece18199e0d05e7e0070211,.raw 18 0x1f5355fd597f56a5061a7ab7d4d70dc6a58fa731678bc97f567d4d68559 52 0x63ce2c05e22776c72404d5d4222f93200a59882e02932d01c9af28028d2619992501f1b4230af81d68b01923d01503eb82060215,.diag 47600]⟩,⟨3640,0x29da4da,0x7106501413021,[.raw 12 0x7743147ac9c8a98774559aa7314fa8ceccec314 49 0x1bac2d15295427278d25018fae2444f42313ae1d09a6191aca0d5bf00b0a1502de282a2705bc256824772201e014380a0e,.diag 420,.raw 12 0x800800d40800800bd86239dd800800800800800 50 0x23942e639c2d02c82b01a42a40882801a4270286c0240386d02322fb220ce8200ce81d26b812191903dd220ac00a07d80706,.raw 12 0x80080080014ceb49a0798868800800800800800 40 0x63832e342b03fb2a0a94280a942508902027ce1d1fbe1827ce1451a00c19150db424682203a00706,.raw 13 0x12306e848c3810dd09183742460dd06e848c2460dd0 14 0x4b02e0204b02d08e00a13d80906,.diag 1400]⟩,⟨10410,0x1e44cc3,0x5110100431120,[.raw 12 0x53725d25dd11d11537d11d11d11d1125d25dd11 49 0x5ce32d07fe2909902702b9ef2502e82105da2005da1e28801d05da1505da1347b4102ae80d72ba060a1b07ed2801921704,.raw 14 0x32c45c49712a798844d76a10860aacd42111712e2d29e6 52 0xee72e34260b87250df42413f62207f22001d21d03921806960c1dce0a140ee72d08ef2511de2403fe190196180ad20d0696070e,.raw 14 0x214468f1a3c9579e568512e3cdc6a2707959a3c851255e 52 0x48d2c15271fe62202e8200801d72a01c4ff2829ff2404b5da232ba52057f91e458d194ea0174fc61508b31457f91309d90f2519,.diag 790]⟩,⟨2550,0x3971aa,0x6151001040321,[.raw 13 0x107d7c1c1f5f06f8383ebe0e0faf837c1c1f74e6f83 37 0x7d2e02372b028e29028e274be425099c1e04a619099c14099c1304a610099c0d15be0a0b17,.raw 12 0x804804804200dfe83670a8f48048048047fa7fa 49 0x60f02d472b02972a09fb2807c72601b3d82528a81c02a21b03ea1503ea1133e60e07e80914190bfa2401f022020f320708,.raw 12 0x98237e37e98277ac48478b8ad74d74c7a28e388 42 0x7d2c052701fa2508862407de233420038e1d01a20d05c60c12192603f925048823028218321705c6070c,.diag 2300,.diag 760]⟩,⟨600,0xc02cf7,0x104301011021,[.raw 8 0x272727efef27efefbdbd2727ef 30 0x212b5d295d270b2614f3251e1e1e141e1303b81003d60d0b15012a642804,.raw 10 0x272902725e3d09c9786a9aa6aa729c978 21 0x192e012a642806642c042702ac24321d32180a140c,.raw 10 0x3133b713d14edc4cedc4ced3b713c4ced 13 0x2932e0202932d04a60a320906]⟩,⟨34100,0xee6185,0x1001876540321,[.raw 16 0x38d89760976056ec9bac56ec976056ec6d44b204b204b6506d44 44 0x3c942d04e82925e82508cc2201dc1901dc0d3c940c78a8031002f6273d822508cc240c84200c841f0de01d0c,.raw 13 0x129494a4a5252929494a4a525286dc94a4a525286dc 36 0x2dda2c01a02a3c290bdc2801dc264cfa250dcc200dcc1b0dcc180dcc150dcc11163c2702,.raw 17 0xf33d8727c393de67b0693799ec1a4de67b8bc78349bebe5f5f30693 44 0x13ab2d038c170423a92906dc9e250194aa2102e19a2045ce1c098e1a179a1902f8b41845ce0f03a6e80d0f15,.raw 16 0x84158faf8faf712d87f38415145deb35787b7cc788618415787b 46 0x7a72d12f42816ac2301dc1901c89e060a3a812c792901d12726d62408a1842212862005941d06f01005940f0513,.diag 33550,.diag 26400,.raw 15 0x4aa895512aa1fbe55d495512aa25541a3895512aa25541a38 31 0xc8e2e24aa2c3e2a24aa287afc24189c1d189c1804ec161001f82716ac2404]⟩,⟨560,0x2d5648f,0x160105431200,[.raw 10 0x23160ae08c5828c6408898260bb28c631 49 0x1af2e01af2d072601af2502de241e2202de0b020f01912a4b280327019d261e8a2502ac241e1d05da155a0e1a960a1415,.raw 10 0x2e759966b9d66b9d6659b9659966b9ee7 39 0x4d200218ab2e18f12c02e52945dd251c1f1c1b541a09c2191bf21838170a961438131cc60d401b,.raw 10 0x2008020080200802a0e42008020080200 20 0x1a0220250231020101e10171015101301a0050e,.diag 210,.diag 210]⟩,⟨45150,0x15d6e26,0x7106501413021,[.raw 16 0x7ba144817f21474bf4df7ba166f59e153f77ddf3bb7fbb7f3f77 63 0x6ddaa2d13ca2911f1270b9ab025018bba2410e7fa2304a7a01d01f1dc190686f60d16f3a00b191501aca22814d62702bfab2506e3f2246ea01423800a050d,.diag 4578,.raw 15 0x40008001fa7a0004000e1808a5aeb54000800100020004000 52 0x45ab2e01e7eb2d06c02b03a02a01a2c02803a02704f2962407b796231eee2220c02020c01d61c01205193aea227d9e0a61c00706,.raw 14 0x1d7b75edd7b75edd7bc68d8718a162858a162858a16285 48 0x7d6cf2e04842b27a72a64e42819fde42450d0200389861d02b8b6180389861406a6a00c14150585250a8a2228a80706,.raw 17 0x11a2b72eac73d726d2e5d58d15b97563456e5d572eac68ae3456e5d5 19 0x37902e02e52d04799f2e01adca2d02e0de0a06,.diag 17640]⟩,⟨81900,0x1758162,0x8107601514321,[.raw 18 0x228ed719f6327f719f706698a3b60403999cd7123999ce28ed8a3b57123 48 0x3dc32d01c42902fe2701ddbe250196b22327b01d12cc1936d80d01d8820b123dc32805f02702bff62427b01413920a0a,.raw 15 0x10ee21dc43b887710ee21dc43b88776f12de25bc4b7896f12 26 0x6ad22c0cc0252ad4202ad41b2ad4182ad4152ad4110e5e922502,.diag 9450,.raw 16 0x80008000f17a80008000d87a50eeaf1280008000800080008000 51 0x19802e53fe2d02ae2b01972a3afe2801972701e2fa2402d8f62317ea220be6200be61d23b212185e922201e2fa0a01b0fa0706,.raw 14 0x19d7675d9d7675d9d7f1a4b63a12d10ddaff6bfdafd10d 51 0x2c5cb2e0fab2a39e82809e984240988200199ae1d0190a6185d86140294c80c01b9f80a041501c1271cf4251cf42245920708,.raw 18 0x2313873b223138c3ad1cec88c4e1cec88c4e1cec873b2231388c4e1cec8 17 0x62b82e0201ddbe2e02bff62d04ffec0a06,.diag 31500]⟩,⟨312000,0x863a0d,0x8107601514321,[.raw 17 0x55a17841bc20cab4218b17841bc20e5ae6f083c5b2e2d9716cb8b65 53 0x2dd2b239f2927ea2706c8e9256bb62428bc2130e01d3dfa181ba2173dfa143dfa131ba21056aa0d1a019af12503afd2233dfa1f06,.raw 17 0x1367c9b3e4d9f26cf9367c9b3e4d9f26cf83ed49b3e4d9f26cf83ed4 45 0x15a49c2c0392a02a6cfc2915a49c2803ff9c2670f7bc25059e801b059e8015059e8011059e800f0b1509f42702,.diag 77350,.raw 19 0x49c426f59d7b7d0efbd71c1a93884edefa4e2135db4802c1005824e2135db4 62 0xed9b92e079de42d5a852c22d02a079a2902ee822534ddce2301b9c6226fbe207cb01d028ee418031703e12903cd270af9c82418b0195bb414069da20a0c,.raw 18 0x2aba41d5b9d3d2aae926eb4c9610387eba2518a30ba2532584a2a88ef4e 50 0x2deb22e0e822a3cf82807a82609ffd824018c941d058a1801f3e00c103cf82d79f02579f0223dfa18018c941401f3e0070c,.raw 20 0x8789b787658789bc4a25787658789b787658789b78765787658789b8789b78765 18 0x1f19b2e0207d1c52e09c2e02d1385c00a06,.diag 70850]⟩,⟨3900,0x1815bab,0x8176051040321,[.raw 13 0x10e9874c3a61d30e9874c3a61d2f597acbb0fbfef59 32 0x32b01c8250403a72903862768d82512a41e12a4140fda1302ca1212a40d0b11,.raw 12 0x800800800800350800800cb0800800800800800 36 0x10ff2e04f32a0588267ec82543fc240aa82106e61d118e1806e61412e00e0a1509b02302,.raw 13 0x11ba3e21f10f89bb08dd1f12375890c4862412a8954 37 0x642e042b0c2613f623282103d61d2816500e03ae0d039003141b2606eb2513f62403fe1808,.diag 1200,.raw 13 0x104b7dac12fde2fb5825bed6096fb57dac12e096fb5 12 0x4b2e024b2d01960a1da60906,.diag 3750,.diag 1200]⟩,⟨5610,0x1cb91a3,0x1000410131120,[.raw 11 0x53506a0c29a830a6a0d41f3de7bcf686d0d 40 0x78a82d1ffd291b952705aa9d2530901f398e1e699e14699e13699e0d01f0d003371504dd25702004,.raw 13 0x9f7d8eec77572ac94fbec74f8f6d10738c37573893 41 0x38260dbd2514b2240d9a23049e186e176e0f08ea0c08ea07120b270de023142006da1d6e0e02f60d0c,.raw 14 0x1ec185561558fa71a97b061557b060e7839dec17cbe155 49 0x2932d0aa82416180602ace42e28e92c0ab32a28e92801d12604aaa6241ad22178a81d44e0181ad21778a8141ad20f3219]⟩,⟨74500,0xf6c0e0,0x1065410131120,[.raw 17 0xd8ae9f4c453324a7314cc6c57453313ceb582e22cbaf79fc1d72539 66 0x12a92d12a92c0bce27019bbc25028dc424028dc42328e21721b81602deda03021378a82d04912902d9270190260186e22501a28e240991203f851d20b60d53cc0b14,.raw 11 0x5bcdd9b82de6e0b79bb3766ecdd9b82d85b 42 0x2c7ad2630e4b5250799c4211adba61d0799c41a1adba6190191e4181adba60f0191e40d3c1302b72002,.raw 16 0x45e4a40d60abc37fcdd945e4cdd97a0a8a777a0a5a9860abc37f 43 0x1fb92c6c2702a3822418d71d23b2181afa1404921008a40d1043b12e352b02d92a29e62804922006c91d0c,.raw 15 0x1391d8de4e47637ec6f2723b1bc9c8ec6fd8de4e449c8ec6f 17 0x1ca932e02a3822d04c6840a0658ef2e02,.diag 50700]⟩,⟨1200,0x162b7b5,0x6110100541320,[.raw 9 0x100804020100807220100804020100 42 0x8cc2e11982d03d02902f8277ad42509b01e03b81d03b81c0ce81409b0130aa8100ce80d211901c80602,.raw 12 0x7c97c97c97c97c97c97c97c98c37c9c797c98c3 34 0x5270205d52c412a05ee280fd02506962001961d01961906961801a00f06a00e0615,.raw 11 0x60956eaded29bdd3ef8dbfd7337aadf36d73 43 0x7d2e0e2601fa2501fa2402ac226420321d01960c01fa0a1202932d062901c82564243c1701820d0196070e,.raw 11 0x3f0650ca2754227e179388422844ca211422 45 0x7d2c012603c2222820081a2a0fb728292705bc2414da2303812002f71e0789197d1501fa1401821301f5120d19,.diag 150]⟩,⟨1520,0x2f05175,0x1000410131120,[.raw 8 0x15d874d8d815d815d8791574d8 39 0x62b1c2707de251e211e20741e01fd1d02f2191e16019214741302f21001920d031b322e131d04,.raw 11 0x1a3cb1af2be234347960d1ed027e68f5e658 48 0x642e132603db2509c42405f823261902cc18260f05f80c05f8070215022701a02503a4232c2001c51d140e6c0d640a10,.raw 12 0x7d0848848924c6c7d08487d07d07d07d0848848 31 0x2d42418180428e92e01d12a4c2943982405f8210ab21d0bd21810aa141911]⟩]
def pts : List (ProductTerm t10.length) := [(0x43a40fe6,7,12),(0x7a309e,7,32),(0x3ee93dc,10,35),(0xca58f02,10,46),(0x5be422b2,11,37),(0x602a492,12,31),(0x4ae1a18,12,36),(0x3287d89e,12,37),(0x848b95a3,12,45),(0x5703a2aa,12,46),(0x3e291f,13,40),(0x2701936,16,40),(0x349e14,18,37),(0x23d09b,21,39),(0x7a15ee,23,37),(0x3f3a6df,24,35),(0x2181795,25,37),(0x6b1799d,29,35),(0x41a0bf,31,32),(0x16eff1,31,39),(0x66dee4,32,39),(0x139ca912,32,44),(0x41a8bc1,32,46),(0x2697565a,35,36),(0x12da459b,35,37),(0xdf29a8,35,38),(0x1a7b2f5f,36,37),(0x1e8040c,36,38),(0x9bb4ab,36,39),(0x1cb52d05,36,46),(0xaa40b4,37,38),(0x2609089,37,39),(0x3544a9d5,37,44),(0x5b61fc3,37,45),(0xc8a1c48,37,46),(0x53ce9,38,39),(25021,39,39),(0xbfe9a,39,40),(0x1f71f3,39,42),(0x187b05,39,45),(0xaa561cf,40,44),(0x1156824,42,44),(0x10fc92,43,44),(0x8e71f0,3,45),(0x5f996f,10,31),(0x804105,10,45),(0xe7501b,12,35),(0x3e2388,13,35),(0x16fc916,18,36),(0x9db53c,20,35),(0x574bbf,23,35),(56153,23,39),(11074,38,42),(0x245d8,38,45)]
def sqs : List (SquareTerm 13) := [(28309,![17,-13,41,-47,-6,-14,-4,17,-33,-24,-40,25,64]),(0x75075,![1,9,-16,8,0,6,10,-6,-5,11,-4,-4,-5]),(68178,![35,3,-42,-64,50,-27,43,-48,4,-11,-26,36,11]),(0x13a9ea,![4,-1,-14,16,0,0,4,-8,6,14,2,1,-13]),(0x148dcc9,![2,0,-4,-1,2,0,1,-1,1,1,1,0,-2]),(0x27c9ca,![9,0,-16,-6,9,-2,4,-6,3,6,5,0,-9]),(7329,![256,218,-2,-159,30,-190,-114,37,-50,-135,-198,-142,151]),(498,![91,69,-256,143,25,-92,143,-20,108,173,-156,-96,12]),(0x3b9754,![3,-4,-3,-1,3,14,-7,13,-10,1,-7,-16,11]),(11431,![200,34,-256,-34,82,-57,216,-252,53,50,-163,206,-28]),(65574,![24,32,-41,-1,-10,14,16,38,-1,9,-29,-64,21]),(191,![83,-23,104,-185,-1,-80,-44,46,-172,-6,-115,92,256]),(0x46c9d,![6,-5,-64,16,42,28,33,-48,3,32,-45,7,-15]),(0x24d4aaf,![1,1,-1,0,0,0,0,3,-1,1,-4,-4,4]),(0x3689d,![2,2,-4,1,-1,1,-1,14,-3,4,-14,-15,16]),(0x2e1c2,![10,9,-15,6,-5,4,-2,54,-12,14,-56,-61,64]),(2310,![80,113,-88,61,-112,9,-54,-49,-119,210,256,12,-222]),(0x3b166,![30,14,-64,-17,31,18,31,-33,17,-9,-18,-5,-14]),(0x10ff8f,![8,2,-3,-15,5,-5,-3,-15,10,-12,1,16,-2]),(13591,![192,160,-256,-58,-34,-41,59,-33,-96,213,69,-25,-80]),(2694,![13,237,179,-192,-256,-96,-130,146,-93,-71,135,-16,119])]
def scale : ℕ := 0x1efc243117af13ca21cb1ef37279000
def width : ℕ := 171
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
end W22Vega13.C04.N10

namespace W22Vega13.C04.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,94076,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x255b4,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x2a444,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨16,0x24e00,0x111401030211,[.raw 3 0x6276c76d89 21 0x12b01210a2001150a0e050b470232000b11011802,.raw 5 0x165acf5b2ed6b596b 47 0x12619253223161d0a0d28090a0d02982f502d082602e82504b524201e20193518019017201101d00f05d00c019b19,.raw 2 0x2a7aaaa 8 0x1090f0804012402]⟩,⟨450,0x31704,0x1650410131120,[.raw 9 0x55acd66b2912ae2d0fef43957178b 41 0x732f03274b256424141f0617321404131e12180d01a00c500b14081a192c322564230a202a1d1e0d0c,.raw 8 0x5eb8b8b8865eb82c862c5eb8b8 22 0x732e192c5a241a20241a08180a0f480d10121d0a0e04,.raw 10 0x1ec87a1e9434a7b21e7b1ec7b1ec87a1e 17 0x64240a18040a1d0a1b0a140a1201fa080a,.diag 50,.diag 50]⟩]
def pts : List (ProductTerm t15.length) := [(0x62a96,0,13),(0x50501e,3,12),(0x2c09c,3,15),(0x55e62,3,24),(0x6f57b6,9,12),(0x19e8da,9,35),(0x44cd7f,9,47),(0x283d4,10,11),(0x22882,11,32),(0x6ba3a,11,37),(0x7ee6e,11,45),(0x66434,12,13),(0x16533f,12,18),(0x4d990,12,37),(22440,12,39),(0x2710be,12,47),(35198,13,22),(0x2b75e,14,29),(0x41148,15,36),(0x4d8ee,16,34),(0x7b641,16,46),(34969,18,24),(0x19864,18,29),(0x2d08d,18,34),(539,18,38),(0x50515,18,46),(34248,20,34),(0x1b1ae,24,28),(0x11a72a,24,35),(0x31dc3,24,37),(22439,24,44),(0x22349,27,46),(74660,29,32),(51969,29,46),(0x45a65,29,47),(0x367e3,31,36),(0x3d833,36,37),(0x136a1e,9,10),(0x26762,3,13),(0x3196a,3,23),(0xfb5fe,3,36),(25272,9,18),(0x1cb48,9,32),(6111,9,39),(0x5c0e2,9,46),(47712,10,24),(12134,10,27),(0x574a2,11,14),(202,11,39),(0x78b9a,11,46),(94569,12,22),(1139,12,29),(17435,12,34),(31515,14,14),(0x55aa6,14,34),(6613,16,16),(50811,18,20),(491,18,39),(68838,18,44),(7994,20,28),(0x580cc,23,34),(0x2c24a,24,45),(80140,28,29),(0x1aa8e,29,35),(86299,29,37),(151,29,39),(0x18b08,29,45),(0x1923f,34,36),(300,3,10),(2294,3,16),(712,3,18),(91010,7,12),(2647,8,46),(6155,9,28),(4030,9,44),(771,10,16),(3802,10,18),(1135,10,20),(2294,10,29),(0x92cd9,11,12),(2149,11,28),(22535,11,36),(1638,11,42),(5175,11,47),(98308,12,14),(4623,12,16),(59692,12,23),(0x2fb0d,12,24),(16139,12,27),(37697,12,31),(604,13,18),(4487,14,37),(2787,14,47),(2623,15,18),(8912,15,31),(660,16,18),(2016,16,22),(220,16,28),(2174,16,36),(4050,18,18),(59,18,21),(525,18,22),(773,18,28),(1132,18,35),(1743,18,36),(1722,18,37),(171,18,41),(10,18,42),(656,18,47),(87830,20,46),(179,22,36),(314,24,32),(14450,24,36),(7406,24,46),(88981,24,47),(166,27,28),(2146,27,34),(3114,28,36),(197,29,38),(2835,36,36),(16178,36,46)]
def sqs : List (SquareTerm 13) := [(14765,![1,-3,4,-3,1,-3,1,4,0,-2,-3,2,0]),(51390,![1,0,-4,4,-1,4,1,-4,1,3,0,-3,-1]),(12820,![7,8,-7,-9,1,-9,7,-7,0,7,8,7,-16]),(7340,![2,1,10,1,-14,1,2,10,9,-15,1,-3,-16]),(17155,![2,7,10,-16,-3,-16,2,10,-9,1,7,0,9]),(10400,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(1410,![0,0,0,1,-1,1,0,0,0,0,0,0,0]),(0x92356,![0,1,0,0,-1,0,0,0,0,0,1,0,0])]
def scale : ℕ := 1
def width : ℕ := 42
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
end W22Vega13.C04.N15

namespace W22Vega13.C04.N19
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t19
local instance : NeZero t19.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x8056b4c,0x1000100111200,[.raw 2 0x1fdf57f 27 0x12e020c040530052d052c05250a23061b020e020d140b0a071415]⟩,⟨2,0x21386c8,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x1e7a9d8,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x4ef4b60,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨2,0xd96058,0x1101100111200,[.raw 2 0x175f57f 31 0x5f30082b2a1d041c041a50185012041104102a0f040e02fc0b02b119012d02]⟩,⟨240,0xa0d7000,0x5410110301120,[.raw 8 0x86220eae1372ae8bc73b72feae 33 0x41f141d04141c10010e3c030c232c042b23251423021d2a190812040e0c0d0213,.raw 8 0xcaca7aca7516caedb14d167aca 60 0x3c3005802e03f42d692c13273c25142402d4230890221c1f041726100bdc070e1b1930052d012905251e2446230220081d0a1312120210050e040d1a,.diag 140,.diag 40]⟩,⟨4180,0x42a6e40,0x6111501040321,[.raw 14 0x20337f79fde7f79fde80cdfde80cdfde80ce033c0c9fde 27 0x111d0212e62913992702ff9f2526d42126d41a03fe1903fe101e0f,.raw 9 0x1841d0eb0984c20eb0984c2610743a 26 0x3812a02e0263bdd2506982102ca2006981a02ca0e050f421802,.raw 12 0xe600be0be31bc21f730bef73fc8f73f730be0be 65 0x209d300b2b029e2701bd882503cbe22310aa2135a4200284941d0aa81c0cf21216ac0e019efe0d3c1916842e112603a92506d22301f218220d2d8a0c31b0070211,.raw 11 0x4008010002cfa78010020040080100200400 23 0x9832401d11d01d11b01d11801d11401d1120c07a72402,.diag 275]⟩,⟨3710,0x276120c,0x1650410301120,[.raw 12 0x279a03a03cab4b3279cab279ed1279279ed1cab 57 0x64306f2a04a0274b99254088243e8e2208fe190a1808ae1728120fc6103e8e0c419e070a1b02d42c0b2b02d42505a82303821d1a0e01f60d0e,.raw 13 0xe5083b41da0c4e507284a2399d06272839420ed288 53 0x6e186a10046bcf3004b69b2e6bcf2d2ed82a119c2903cdf5251088a02362d620568c1e03a7ea1c02fce419568c1201f5e41001d71b,.raw 13 0xff88063fe2465c3c7fc4031ff100c7fc3fe1ff100c 26 0x4ba24041404148a2402f31d02f31b02f31802eb1402f312020d,.diag 1230,.diag 1210]⟩]
def pts : List (ProductTerm t19.length) := [(0x1089d5e2,3,15),(0x6afd434,3,18),(0x144b1934,3,23),(0x109e9fe96,3,36),(0x21d64f0,3,38),(0xda50a11,3,44),(0x213a0595,3,46),(0x7880d081,3,48),(0xa45fd378,7,12),(0xae8a6f2,7,13),(0xc6a88ec,7,23),(0x7a601c4,7,31),(0xa8ab84e,11,18),(0x22293c,11,23),(0x1039779c,11,29),(0x89c0de07,11,36),(0x587f3255,11,37),(0x379ca9b,11,39),(0xdd1d3ed,11,44),(0x3a005791,11,47),(0x4b152aa7,12,37),(0x639f80e,13,24),(0x74fee25,13,37),(0xa35cb6,14,37),(0x642ad7,14,39),(0x1e0e2,15,24),(0x21cbae8e,15,36),(0x18fab3c,16,34),(0x2dd70ec,16,37),(0xaf58895,16,46),(0x7bf5676,16,48),(0x1c5f43a,18,18),(0x182f8ae,18,24),(0x16f49fdc,18,34),(0xa674d1e,18,44),(0x6923102,18,48),(0xd1578d8,20,35),(0x53732be,23,48),(0x3a61d00c,24,35),(0x3a5468a,24,37),(0x148bdc4c,24,46),(0xcf65b59,24,48),(0x930a0b2,28,36),(0x5515142,29,31),(0x3596836,29,36),(0x258bd3,29,39),(0x108e31e4,29,46),(0x10a53321,29,48),(0x5aaa47e,31,31),(0x19896f84,31,34),(0x253524e,31,45),(0x963c17b,31,48),(0x4730ecf4,36,44),(0x252281ba,36,46),(0x27bd9ecc,36,47),(0x397c3d8a,3,7),(0xe9ba40c,3,35),(0xa9e7a,7,20),(0x9558cd8,7,37),(0x3e3f004,11,16),(0x12a6c874,11,48),(0x72a8cfb,12,44),(0x205549,12,46),(0x2e0e4,13,18),(0x1b0760,13,23),(33288,13,48),(0x9991ca,16,28),(0x320d992,18,36),(0x73c16,23,24),(0x610f02e,24,36),(0xa07246,27,48),(0x1aa2ece,36,36),(0xb74ac6a,3,11),(0x40478e6,3,28),(0x5589d6e,3,34),(0xb8b5276,7,14),(0x1d7b49,7,16),(0x249cec,7,36),(0x19d1a1aa,7,48),(0xe9a89,8,11),(0xc548ca0,8,48),(0x78ae5a5,9,48),(0x14665d,11,11),(0x3f3b2f6,11,12),(0x10e392,11,13),(0x248ab9,11,20),(0x23b496c,11,24),(0x30eb7a,11,46),(0x21debe,12,23),(88420,12,24),(0x2716fe0,12,25),(0x245fc,14,25),(41195,14,45),(0xc42cc,15,18),(0x4a3d01,16,18),(0x27eeb,16,23),(0x3d2fde,16,35),(0x76dea,16,45),(0x15e78ef,18,37),(0x7d8b15,18,46),(0xb761f,20,45),(0x2ee5399,20,48),(0x1c3c8a,23,23),(0x133cacb,23,37),(0x56111,27,37),(0x1c84f73,27,45),(0x189296,29,45),(0xaa71b6,34,36),(0x3ef88ab,36,37),(0x14586a,36,38),(0x1154f48,36,48)]
def sqs : List (SquareTerm 13) := [(0xa64be15e,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0xba5acfc,![0,0,0,0,1,-1,0,0,0,0,0,0,0]),(0x322c91c4,![0,0,1,-1,-1,0,0,0,0,0,0,0,0]),(0x17a7172,![0,0,1,0,-1,0,0,0,0,0,0,0,-1]),(0x20b255dc,![0,1,-1,0,0,0,0,0,0,0,1,0,-1]),(0x141bbde,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t19 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N19

namespace W22Vega13.C04.N20
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t20
local instance : NeZero t20.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x15665a64,0x1100100111200,[.raw 2 0x17df57f 12 0x12e020c020b06012d020904]⟩,⟨2,0x72ce550,0x1001103111200,[.raw 2 0x175f57f 12 0x12e020c020b020908012d02,.raw 3 0x4d24924924 10 0x12d012c020c06020b02]⟩,⟨2,0x239585b8,0x1000100111200,[.raw 2 0x1fdf57f 12 0x12e020c04012d020b020906]⟩,⟨2,0x1a613ca0,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0x27fd8e0c,0x1102111000,[.raw 2 0x3f5f57f 10 0x12c02012d020c020b06]⟩,⟨2,0x20b95344,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨1590,0x2eb67b18,0x1540310101120,[.raw 11 0x18583b1ceeab6b30b8acc2ef330a61779e2b 62 0x142a64270ed32506b42403f42309e22201c8197217561204ce100dd60c118407051901d72d05cb2c142b05cb2505942307881d019a1902cc0d03ae0c0513,.raw 11 0x3609e10a2a37b06c13c1b04286c0d82144f0 26 0x3e624281828140604ea24019f1d019f1b4f184f14019f12020d,.diag 640,.diag 526]⟩,⟨7640,0xa6ff2c0,0x6510410301120,[.raw 14 0x1fd54d414408d292d383165937f5659351020c5c862593 54 0x191f0a9b1d191801ea1479120cfd1008950b2dad03021112a42d12c72c04b82b12c72503f42303d21d2bda1904a8120e0e088c0d0815,.raw 13 0x194dca6b323754e4902be537e3f96166e015d99194d 50 0x18f12e19852d682705da2328d02201f21031e207020f642e17d12c792a0429028d92232fa22231e21d328a1201f8ea0c0a13,.raw 14 0x1ff8803200c7fe3dd07fe200c7fe1ff87fe1ff8803200c 22 0x418021dec2402fe1d02fe1b02fa1802fe1402fe120c,.diag 4675,.diag 1490]⟩,⟨700,0x8f76130,0x8761501430021,[.raw 9 0xcc66330a854ca30b64c2d965328c2 53 0x2c530032a6c297c27189c2507981d01a0181e1702ac14018213281201820e15f00c0f1b042764256e2401e623021001c8071e030e,.raw 11 0x3f47e9049fa3f4824fd1fa6b07e904a093f4 35 0x6120201962d032b01cf2901d22621f42502ce211e1e3c1d038a1a1e143c0f1e0d0f19,.raw 9 0x1722adcae572b9156e455b95cae455 40 0x8b33019802e189c2d2f2a018029642553cc230dd622038620281c0d8612280f219a0b1e1b391402,.raw 10 0x24665e463a3a4919979199791a4691997 15 0x231d231b231823120802de24231404,.diag 200,.diag 690,.diag 230]⟩,⟨12140,0x1191ab20,0x7610510403120,[.raw 15 0x3bd677acef5a31fbbd677ad18fddeb463f77acef5b5a1463f 28 0x49510021ff6292cb52706e3bb256194217cf61d61941a7cf6191e0f,.diag 6645,.raw 14 0x12d55fe12c69b2f134368ebeeeb9307b83bcda34b1abee 60 0x19fd2d7b2b01852701a2d92333fa220aa3181ea81009ce0f12cc0e09ce0d0515688d2e01c7ce2d01949f2c252a04952902a8be2214c61d64d0120a11,.raw 13 0x10fcac4a6bb559aac768d6261f90fc87e3b4535d589 25 0x2fb62404df1d6f1b02d81804df140a03f01b02871804df1206,.diag 7775,.diag 10255]⟩,⟨4180,0x2edd5850,0x6111501040321,[.raw 14 0x20337f79fde7f79fde80cdfde80cdfde80ce033c0c9fde 27 0x111d0212e62913992702ff9f2526d42126d41a03fe1903fe101e0f,.raw 9 0x1841d0eb0984c20eb0984c2610743a 26 0x3812a02e0263bdd2506982102ca2006981a02ca0e050f421802,.raw 12 0xe600be0be31bc21f730bef73fc8f73f730be0be 48 0x2932f0b2706f02512862301f22009821d6e0e04d20d021116842e112603a92506d22301f218220d2d8a0c31b0070211,.raw 11 0x4008010002cfa78010020040080100200400 23 0x9832401d11d01d11b01d11801d11401d1120c07a72402,.diag 275]⟩]
def pts : List (ProductTerm t20.length) := [(0x9b2cd5da,3,12),(0x37e820b73,3,34),(0x2f5b1feac,3,36),(0x13c70de3,3,38),(0x3eebeb0,3,39),(0xfeeb50bf,3,46),(0x7b153f652,7,12),(0x1f17e4ea9,7,36),(0x10c3f43c,11,12),(0x3f571018,11,37),(0x294e96e25,11,46),(0x9fdf6ef8,11,47),(0x189a76072,12,37),(0x32de8ade,13,37),(0x20586518,14,14),(0x19746f05,15,36),(0x316fafb8,16,37),(0x2a0c7bd0,16,45),(0x42be8b4f,16,46),(0xce1e2e0c,18,35),(0xc21ae6c,18,37),(0x1b102ab3,18,44),(0x7dd36a6b,18,46),(0xc91e12a4,20,35),(0x4ee761be,23,34),(0x16b672efc,24,35),(0xde3068a,24,37),(0x66cad7f1,24,46),(0x35eaa2bc,28,36),(0x8ceff410,29,35),(0x26dbf1d,29,39),(0x22902a32,29,45),(0x3d7fe056,29,46),(0x1e6b8fb0,31,36),(0x6dfc5e6e,34,48),(0x8410272b,36,37),(0x1315e659,36,38),(0x13b044d9a,36,46),(0x36fe2f37,37,47),(0x68f050d3,47,48),(0x24af9a8c,0,7),(0x7adeeb6,7,47),(0xb81ef62,11,29),(0x862c6f,11,38),(0x7e993b6b,12,34),(0x45b5d48,12,39),(0x2f514a0,14,34),(0x9f1d614,14,37),(0xa9f8430,16,35),(0xbfb154,16,39),(0x3456f24,23,24),(0x44109e,3,16),(0x3c0f9a,3,24),(0x5027286,10,36),(0x2158fa9c,11,14),(0x2314af0,11,45),(0x23e71,16,44),(0x25b50,18,38),(0x34d253,18,39),(0x140996,24,45),(0x2306beb,27,37),(0xc7e48,29,36),(0x14c2e4,3,15),(0x886d28,3,35),(0x67ba5,3,41),(0xfe2e9,3,42),(0x272cb6,7,18),(0x5b2a56,7,22),(0x90835c,7,24),(0x3243d4f1,7,34),(0x595fa0b,7,37),(0x132fc575,8,37),(0x58d8998,10,11),(0x2532a6a,10,16),(0x23c0d2a,11,11),(0xa3c444,11,15),(0x1c00f4,11,18),(0xef428,11,20),(0x157898,11,22),(0xd83f8a,11,32),(0xc05df0,11,34),(0x1a06bfc,11,36),(0x73f6b,11,42),(0x56567d,11,43),(0x25a6b1,12,48),(0xda950,13,18),(0x104c94c5,13,34),(0x114cdf,13,48),(0x110a46,15,31),(0x11b7957,16,16),(95674,16,22),(0x303fc,16,31),(0xdb9366,16,34),(0x5df4cb,16,36),(0x1024a6c,18,24),(0x4900f7,18,34),(0x1055f9,20,34),(0x8ab4ef,20,37),(0x2403c,20,39),(0x170dd64,23,37),(0xdef8929,24,34),(0x23ad92,24,44),(0x1f836,27,45),(0x6aac0b,29,37),(0x70aef3,30,36),(0xe34a27b,31,34),(0xc18e4,31,45),(0x271545,32,36),(0x6d7171f,34,36),(0x6e95894,35,36),(0xf20b1fb,36,44),(0x2dd6f35d,36,45)]
def sqs : List (SquareTerm 13) := [(0xd7e7923,![0,1,-1,0,0,0,0,-1,0,0,1,0,0]),(0x6b310c93,![0,1,1,-2,0,-2,0,1,0,-2,1,1,-1]),(0xd45e04a,![0,0,0,1,-1,0,0,-1,2,-1,2,2,-4]),(0x58057a,![1,5,-11,12,-9,-1,1,-13,32,-18,35,28,-64]),(0xdaab42,![3,-1,-13,8,4,5,3,0,-3,0,3,-4,1]),(0x14fcb20,![5,8,-7,-11,5,-10,5,-8,-13,3,6,16,3]),(0xb76bf,![16,25,27,34,-64,-14,16,42,-36,-9,45,-4,12]),(0x2f53663,![1,-9,-3,16,3,5,1,4,-1,-2,-3,-4,8]),(0xc00a26,![2,-1,2,-6,-2,0,2,7,-2,0,-3,-8,3]),(86365,![45,-16,-100,-37,52,28,45,-64,22,36,-34,-50,2]),(0x4f0538,![3,16,-12,4,-16,15,3,-12,3,5,4,-10,-1]),(0x3a3ee786,![1,1,2,-2,-3,-1,1,2,0,0,1,0,-4]),(76085,![83,6,-113,55,71,-99,83,-194,203,-180,110,256,-99]),(0x8ed4704,![1,-3,-2,4,1,2,1,2,3,-3,-1,-4,-2]),(0x1948c4f,![0,0,0,0,0,0,0,0,0,0,0,1,0]),(0x14430323,![0,0,-1,0,1,0,0,0,0,0,0,0,0])]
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
end W22Vega13.C04.N20

namespace W22Vega13.C04.N17
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t17
local instance : NeZero t17.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0xfdd784,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨2,0xbe174c,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩,⟨1134,0xc438a8,0x1760510431120,[.raw 11 0x2bcac1092125c25796c1675b03ec7dad84fc 58 0x4f62e01aa2d01aa2c31270bcd2509922301901901d818019016681402e81002d40c051903c22c122b0fbc2404c01d01d81901a20d0cac0b050f,.raw 8 0x1d1d1d1d1d1d1d1de3e3e3e3e3 20 0x4b72904b72645a12508ee2108ee1a190b632502,.raw 12 0x800800800800800800812c5c800800800800800 35 0x12220201bd2a07b1280ee2237fa2221aca200be81e1aca190be8160be81202fa102815,.raw 11 0x3709b10933b4d86e1361b84246e0dc2124d8 18 0x686242418241406241d241b2412039e0908,.diag 594,.diag 98]⟩,⟨80,0x898000,0x111401030021,[.raw 8 0x8d888888888d888d747979c474 22 0xa25011d042a292d2704d3255c215c1a1e191e101e0f,.raw 7 0x5b204124cb642df4dfbd224 44 0xa2e142304200b1d040d0a12e02f062713260dbd2503902301aa1903b8183c1701e60f3c0e640c26a4076e19,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402]⟩,⟨2,0xba7a48,0x1100100111200,[.raw 2 0x17df57f 10 0x12f020b04012d020904]⟩,⟨2880,0x7e9000,0x6101501430021,[.raw 11 0x1b93731d46738af9847be611ef99f33e611e 64 0x42e62e36bf2c02972b03952901bd275bb4250c8e241fd21d04f61804f61301daae0c54e20b141905bc2d05bc2c1f2706d72503d62309d82202f6100dae070211,.raw 13 0x10007b2c0020010008004002001b408004002001000 39 0x19b0b0206872f06872d06872c02812626ea2504c62116c01d06fc1a148a1916c00f02b60d0a17,.raw 12 0x8b46f2c0b8b48b48b46f28b46f28b48b48b46f2 42 0x2d2f03ef2d07b12c242a0395250e882415e62308b82201b41901a21801b412158c0b02195a1406d70a04,.raw 12 0x9206509204ded62920650920650920920920650 23 0x2de2401901d01901b0190180190120a08c22401901404,.diag 1555]⟩,⟨2,0x8b84c8,0x2111011000011,[.raw 2 0x3575ff5 6 0x12e02012f02]⟩,⟨2,0x645a64,0x1000100111200,[.raw 2 0x1fdf57f 10 0x12f02012d020b020906]⟩]
def pts : List (ProductTerm t17.length) := [(0x347aff,0,39),(0x2a1d59,3,34),(0x1a0833d,7,22),(0xe6fdb85,7,47),(0x133b502,10,11),(0x20cb07,13,37),(0x19ca17,14,37),(0x2d1bfd5,15,36),(0x1e20e03,15,37),(0x42a9a72,18,35),(0x25e154b,18,37),(0x4cfe488,20,35),(0xb4b6f,22,39),(0x397f3f9,23,34),(0x253c65f,28,44),(0x18dd85f,29,35),(0x48aab4,29,37),(0x9125e4,29,46),(0x1971412,34,37),(0x84d5392,45,46),(0x484646d,3,36),(0x1442d09,7,20),(0x46e364,7,29),(0x6e40ec,10,36),(0x270ba0,10,44),(0x1661cf5,11,29),(0x38906f,11,46),(0x2f7e92,13,18),(91165,18,45),(0x135835,22,34),(0xdffb3,24,34),(0xc2e51,24,36),(0x66b96,24,37),(0xc8df4c,24,45),(0x8818e9,27,45),(0x32974a5,29,36),(0x124512,34,35),(0x4e1082,34,44),(0xaaaa82,34,46),(0x1ef1043,35,47),(0x5750468,36,44),(0xdb4bf84,7,12),(0x118bb3,3,35),(0x224e1,7,24),(0x10bd50,7,36),(0x3f858,10,25),(0xb4d527,10,46),(0x5689d,11,13),(0x1fcb7,11,20),(0x7e86e1f,12,34),(0x1b24565,12,35),(0x1227360,13,34),(0x326e8,14,39),(0x1bac9,16,18),(0x1fc6d,16,23),(208,16,25),(0x73623f,18,34),(950,18,39),(0xef139,20,37),(0x848803,22,37),(0x142cd5,22,46),(0xf61fa8,25,47),(0x10ebc7f,28,46),(19561,29,39),(0xc808c,30,46),(0x19577,31,45),(0x2eee08,34,38),(40698,34,39),(0xf30346,36,37),(0x14f851,37,41),(0x186701a,37,46),(0xe50166,37,47),(0x1550c7,38,46),(25500,39,46),(0x3d1f2,39,47),(78540,0,7),(0x2178c5,0,11),(0x18f4f,0,24),(0x51147,0,34),(0x2d7861e,0,37),(0x466b95,0,46),(55390,1,34),(0x69eca,1,37),(0x239e6,1,46),(0x11a30e,2,46),(63444,3,16),(22086,3,29),(0x1736e9,3,37),(0xeced2,4,34),(0x119a77,4,37),(0x8e5576,4,46),(0x44737b,5,46),(0x464e11,6,34),(0x1023bd,7,8),(0x1cb74f,7,10),(0x2225b0,7,14),(0x15c6c05,7,18),(0x6e57f,7,28),(21741,7,31),(0x2770ea4,7,46),(5185,8,35),(0x5b0f9c,8,37),(0x12f0d9,9,34),(0x118a6fe,9,35),(0xf5605,9,37),(0x93ff03,9,45),(0xd9321,9,46),(0x1f9b7c,10,34),(0x1ee731,10,37),(0xbd05c,10,39),(0x96666,11,12),(0x178486,11,14),(0x10336b,11,15),(0xd961c,11,18),(75301,11,21),(0x4927a,11,22),(65189,11,23),(0x233a128,11,28),(0x15a606,11,31),(0x244279,11,32),(0xfb3a1,11,33),(0x3a9ff49,11,36),(0x36406b,11,37),(1518,11,41),(83179,11,42),(0x58bb91f,11,45),(0x3b9ebd,11,47),(0x6558af,12,24),(0x136efb4,12,25),(0x4f50d77,12,37),(0x50af42,13,36),(0x27bbc6,13,46),(0x1b6fa,14,14),(37503,14,24),(0x59e6af,14,34),(0x73716e,14,35),(16801,14,42),(0x58211,14,43),(0xf152e,14,45),(83751,14,46),(0xe40c6,15,18),(0x2a4ec,15,24),(90668,15,34),(0xf8fe85,15,46),(5734,16,24),(0x456516,16,36),(0x94f51a,16,37),(70151,16,44),(31257,16,45),(0x4f9fd9,17,34),(27918,18,25),(0x75fa2,18,36),(37886,18,38),(0x56114,18,44),(0x3dcde,19,34),(0x424ba2,19,37),(2734,20,23),(0xbcc51,20,34),(0x26453,20,44),(0x27d1b,20,45),(0x1f729,20,46),(0x1aa33c,21,34),(0x5d3ecd,21,46),(0x2fb964,22,24),(44533,23,24),(0x1a7e9,23,37),(0x39c54,23,46),(0x69a0a,24,24),(4920,24,25),(0xb9822,24,35),(314,24,38),(17144,24,39),(3165,24,42),(0x8283f,24,46),(0xb37067,24,47),(0x25a94,25,29),(0x7a554,25,34),(0x45ad3,25,46),(0x6aa22,26,34),(0x9b5fa,26,37),(0x59e1c1,26,46),(12529,27,35),(7316,27,37),(19169,27,39),(0x1439b96,27,46),(0x27e36,28,34),(0x2020c5,28,36),(0x1016ea,28,37),(75883,28,39),(0x1db6bb,29,34),(3579,29,41),(0x120af91,29,44),(0x4d53d,30,36),(0x29e5a4,31,31),(0x1016c7,31,36),(0x1f440,31,37),(20407,31,39),(0x1be080,31,46),(0x3297a,32,34),(0x74537b,32,46),(0x2a2279,33,34),(0x12a4e7,33,37),(0x2d7a60,33,46),(0x162287,34,40),(5627,34,41),(86102,34,43),(0xa578a,34,45),(0x5232616,34,47),(70599,35,37),(0xdefcab,35,46),(0x2d6d58,36,38),(0x1a0fe,36,39),(0x8ba1bb,37,37),(6626,37,38),(0x51478,37,42),(7546,37,43),(0x7f1d8,40,46),(0x3786ba,41,46),(0x34795,42,46),(0x23d98,43,46),(0x88687,44,46)]
def sqs : List (SquareTerm 13) := [(0x10dbb09,![0,0,0,1,0,0,0,0,0,0,0,0,-1]),(0x4824d7c,![0,0,0,1,0,0,0,0,-1,1,-1,-1,2]),(0x622d6b,![1,-2,-2,3,1,1,1,0,-3,3,-4,-3,8]),(37030,![11,24,-14,-24,-12,4,4,-26,-34,64,-3,3,-25]),(0xcef54,![8,1,-6,1,-8,6,0,8,4,5,1,-16,-8]),(0x183a5d,![1,0,-4,6,-1,2,3,-4,-1,-2,8,5,-7]),(0x116e2e2,![2,-1,-2,0,2,0,-1,2,-1,-1,1,0,2]),(12120,![47,18,106,-60,-56,-37,-37,118,-59,-62,64,53,-47])]
def scale : ℕ := 1
def width : ℕ := 48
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
end W22Vega13.C04.N17

namespace W22Vega13.C04.N18
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t18
local instance : NeZero t18.length := ⟨by decide +kernel⟩
def p : Fin 8 → CachedRows.Data := ![⟨2,0x49f639290,0x1110012000111,[.raw 2 0x15f7fd5 10 0x12d020c020b06012c02]⟩,⟨80,0x586c33300,0x5111401030021,[.raw 8 0x837e7e7e7e837e837e8383ce7e 20 0x11d022a292d2706ff255c215c1a1e191e101e0f,.raw 7 0x513469756ca6b2eacb94d1a 33 0xa2e0a25142304200b1d040d140c0e012619253c24282302191418020f28070211,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402,.diag 20]⟩,⟨640,0x42534c000,0x6510410301120,[.raw 10 0x23096190a0280501f971f2050140c8280 60 0x372f552e01b92d01822c082701c325018c2312190e1806146a10040d6e03021b642c042b20290c2705bc254b2201c81d7818501306a00c04d80b0517,.raw 10 0x1a6801108020080287fe6008020080200 50 0x187225a0c01f00a0621fe2f079d2d2dc12c672b01fd2a19802574e62401a5d02304ba1e04ba191286180cc01240ba0b3c1b,.raw 9 0x80e048381c04070101204020241c0 15 0x2c0242018201406201d201b201206,.diag 40,.diag 490]⟩,⟨60600,0xdae3c440,0x8171601540321,[.raw 16 0xb3245a32bb3f8c3c5a32b324334ab324334ab324b324b3248c3c 51 0x7ac9e2e14ce8b2c69c32b53ed2934dd271181ac251d87f62420b61920b61805a7920d1eaa840b141723ca160fc810109b0a06,.raw 14 0x41c107041c107041c107041c1073be4ef93be4ef93be4 21 0x9bc2a09bc260185cc2512f82112f81a0a37e42502,.raw 17 0xf5ec7af643c79ebd8f5ec878f3edb9e0d5e2a47af643c7a1e3cf5ec 44 0xb82220a8a120419992d19992c01812b38c32504b82118ec2020dc1d0a8e1a18ec191b86182ae60f25900d18,.raw 16 0xa0a69c6e9c6e6a649c6ea0a6bdd4bf5a5060821068dea40c329c 64 0x4b7982d16ed2c05fa2a0cd7260296f42503f4b2230bea882263b01d5af81801e2f01205150191f32c662b15f2270f2606c2b02404bada2308b8196f8c0d0511,.raw 17 0x12f585c7e3d0a971f9a5b497ac2e3f25eb0f42a97ac4bd61e854b8fc 21 0x17d61d17d61b17d6120601ecdc2417d61817d61406,.diag 14155,.diag 6450]⟩,⟨50,0x30e5d56e0,0x7654103111200,[.raw 6 0x268e9ed4b2051452cb2c 41 0x4b2c1d2a292608812509b02404d8231e203c1132110f2f0f251e220c1d061b12180c162a0e5a090a13,.raw 6 0x71ed4d3b794d34edb6d 14 0xd2c260c260b0c0608132d062c04,.diag 11,.diag 3,.diag 47,.diag 44]⟩,⟨1230,0x14134d928,0x8761051040321,[.raw 11 0x5ef42284508def422846f7defbdf7bf6fa11 40 0x3ef2f020ac62c362b18290dbd2505ee2401962001961902ac1402ac1303861002ac0f1afa0c0519,.raw 9 0xf0783c0f168781e2d168b46414078 37 0x12a55251220181b12181815081210112a0e05da0214042b182602ac2504d82404d822050b,.raw 6 0x30c08c30230c30c08230 40 0x4d82d04d82c182b02d929349d250688211afa2001f01d07f81a1afa1803e00f1cea0d1e19081202,.diag 1150,.diag 1150,.diag 1110,.diag 120]⟩,⟨60,0x986dca20,0x7651041030211,[.raw 7 0x4b972e5cb96b74cb9754c8f 34 0x1962d012b032a032701e1250196241e1d1e183c123c0e0a15012b06260196220507,.raw 7 0x356aacbd356d5ad3a7264d3 40 0x2c52f0d2b13296826058a25642308cc2202841d281a01dc1901821601f00d41190f251e24021206,.diag 40,.diag 40,.diag 30,.diag 30]⟩,⟨2,0x301777e58,0x1001102111000,[.raw 2 0x1f5f57f 10 0x12c020c04012d020b04]⟩]
def pts : List (ProductTerm t18.length) := [(0x3639242b1e,9,35),(0x7a5041aee,10,11),(0x7eb34cd0ec,10,36),(0x8a1d33b100,10,47),(0xdeaa6fbb,11,42),(0x10a7cda610,11,45),(0x1b756520a6,12,24),(0x714bc7c688,12,34),(0x3513774aa,13,14),(0x1cbe532e,14,43),(0xb81ff514a,15,36),(0x9a916ca9d,15,37),(0x3977e52ce,16,37),(0x2a884541,16,42),(0x30126575d,18,34),(0x439f4c07a,18,37),(0x855eb70eb,18,44),(0x56509992c,20,35),(0x36edc307a,23,34),(0x9c1815ef2,24,35),(0x2ea1f9f4a,24,45),(0xd116d87a,28,37),(0x48a7e0b,28,39),(0x444f896,28,44),(0x21450bcb8,29,32),(0xa72b3cae8,29,35),(0x44024543e,29,36),(0x43303d588,29,37),(0x668b3a538,29,45),(0x27bde6f0a,34,36),(0x13320f496,34,38),(0xe15bc866,36,38),(0x1ea1d3b688,36,47),(0x147686075,42,47),(0x2c6f708249,12,12),(0x2cfafe1bbd,12,46),(0x1a9ceb8,13,18),(0x252f8c580,13,37),(0x9410178,18,39),(0x43e366ae,22,24),(0x192a9f785,22,37),(0x248535add,24,46),(0x15f9b3d0b,28,47),(0x5c9f1c20,34,35),(0x232dae382,0,37),(0xf207c132,8,37),(0x4c22eb64f,10,16),(0x203dcf69f,10,37),(0x192265be,11,28),(0x418ba376,11,32),(0x2cbf4be3bc,11,36),(0x1c35f0a83,12,18),(0x1aa3aefd4,12,23),(0x2cf97147fd,12,35),(0x5455a6,12,39),(0x1b133816,13,36),(0x135803f5,14,34),(0x2d2876024,14,35),(0x4caa4ade3,14,37),(0x3f524086,14,39),(0x204c7078,16,32),(0xfb6d36af,16,34),(0xbee99a99,16,45),(0x61aba23b,24,34),(0x238fec7b7,25,34),(0x2f981d6,29,39),(0x5ebedd9ab,29,47),(0x2134ac21,34,39),(0x47e20f,34,42),(0x517ff273,36,46),(0x6e29e97b,37,42),(0x1c9e9eac6b,37,46),(0x29573bb,42,46),(0x5df301e4,0,12),(0xff1a5dba,0,16),(0x351088c8,0,39),(0x5b656b58,1,37),(0x8a62ca18,2,37),(0x13a188e,3,18),(0x10eb01428,3,34),(0x1646c42bb,3,37),(0x29326293,4,34),(0xc09f696,4,37),(0x277dc919,5,34),(0x478ec85,6,34),(0xb4c6583b,7,12),(0x26c770c,7,34),(0x109e4129,8,47),(0x131757577,9,37),(0x916b6c0,10,15),(0x6108ea25,10,34),(0x2b0cc3,10,39),(0xf2de8599,11,12),(0x5db030d1,11,34),(0x4f93d20a4,11,37),(0x481500f,12,13),(0x3e5c4282f,12,14),(0x13a430ae9,12,15),(0x3f3181f8,12,16),(0x16d41c11e,12,22),(0x4be253dca,12,25),(0x72657353,12,26),(0x2976b750c,12,37),(0xf7d031,12,38),(0x1bf4d2735,12,47),(0x11ffbe468,13,34),(0x3b90556e,14,16),(0x9e0d75be,14,25),(0xfa8133e,14,36),(0x9bf69254,15,34),(0x117fec9,16,18),(0x2f3b247f,16,28),(0x11065ad8,16,36),(0x70088218,17,34),(0x4ee6554c,17,37),(0x87fcfec,18,18),(0x2ca354e52,18,35),(0x164a891,18,46),(0x8c59e87,18,47),(0x5b9b19a,19,34),(0xb18bfd9f,19,37),(0x16c2e31b,20,34),(0x74e169a4,20,37),(0x2209928,22,34),(0x53c0495,23,37),(0x261660c0,24,37),(70878,24,39),(0x4e8a4c,24,42),(0x13911651,24,47),(0x112cc48a,26,34),(0x2da26a6c,26,37),(0x1765e82,27,35),(0x6872359a,27,37),(0x163f106c,28,36),(0x197751e,29,29),(0x6f26c5d,29,43),(0x135265850,29,44),(0x2bc2c3bd,30,34),(0x3d8117f,31,34),(0xa0112d29,31,37),(0x10ff35c4,32,34),(0x5dc6ffb8,32,36),(0xc5112d,33,34),(0x19f2f61cb,33,37),(0x8ad1a7c,34,34),(0x2f74d386,34,37),(0xa585221,34,41),(0x15c3f77,34,43),(0x182d746e2,34,44),(0x901ad02,34,45),(0x1ee5501f,34,46),(0x12f0a255,35,37),(0x20bb0fef,36,37),(0xf5cbbb,36,39),(0x3862fb68,37,37),(0x3b0cbf8,37,38),(0x1217753,37,39),(0x29fc24a9,37,41),(0x1b9962c,37,43),(0x2a90e205,37,47),(0x8381800,38,47)]
def sqs : List (SquareTerm 13) := [(0xcc25c15ce,![0,1,0,0,0,0,0,-2,0,0,0,1,0]),(0x2aad8ff2,![4,5,-12,4,-5,5,1,0,2,12,-11,-16,6]),(0x1c7f5cd46,![3,-1,2,1,0,0,-2,4,-2,-2,-2,1,4]),(0x9dbd7840,![1,-4,-4,8,1,4,1,0,-1,-2,2,2,-3]),(0x84a84d80,![4,0,2,-7,-2,-1,-2,8,-1,4,-8,-6,3]),(0x1f5d362,![17,6,-20,-64,25,-27,11,-10,28,1,27,-14,-49]),(0x2db8dc272,![2,1,-4,1,1,2,-1,-2,-2,4,-1,-1,0]),(0x57c7e,![218,-155,-120,109,119,51,-91,272,-134,-247,97,-32,256]),(0xb3d44aa,![16,5,-28,3,8,0,12,-22,14,-10,7,8,-7]),(0xcb24b6d6,![3,3,-2,-4,0,-4,2,0,-3,4,1,-2,2]),(0x5bd29975ab,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 59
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
theorem conclusion : AffineWireTree.Solves t18 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C04.N18

namespace W22Vega13.C04.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨16,0x64c8b2,0x5114031020011,[.raw 5 0x13421389a318c6108 43 0x6f27182624c32549862306e6201ffa1d08d61c02de1a08d60e29dc0d14a815012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0xf9d28c,0x1001102111000,[.raw 2 0x1f5f57f 8 0x12c020c04012e02]⟩,⟨110,0x76e086,0x1760510431120,[.raw 7 0x40810201481036408102040 31 0x2932d0b2b16292c2708cc2508cc246e1d6e1b6e176e1401dc0d19172c2302,.raw 8 0x43a7a79b854fa72db1434fbdbd 34 0x1e2c0526642501b42402b62330180c0f02840c01c80705131e2e3725581d160d0509,.raw 8 0x80808080808096d88080808080 29 0x1622020f2d022a23281e2464230c2214200e1e14190e160813080f0419,.raw 8 0x80808096d88080808080808080 17 0x16240242240b1d0b1b0b180b140b12020d,.diag 22,.raw 6 0x26c1a9a669a9a699a69a 10 0x322e2c2d04052e0b2d04]⟩,⟨1980,0x4bc595,0x7650104131200,[.raw 12 0x934934934a42826934b5a70e4e84e8ca4934934 42 0x162604a625028e2404a622086e2b01bf2a0ac6285e2604f12504b021039a20039a1804b01710820e0a15,.raw 12 0x87f50f73f9973f7aaf73f50fef173573faafaaf 42 0x2982d0b2a02982401b0200805d52e05bc2c362915261ae12502981906fa1809880d15f00a0ac6070515,.raw 9 0x5b2d96f4ba52de974ba5d296cb65b 14 0x1a52e02ca0c0cf2060601a52c02,.diag 880,.raw 12 0x760e408a07607608a08a07607607608a08a08a0 13 0x6e2e028e2d0401a02e0ba00b04,.diag 880]⟩,⟨1300,0x5c7613,0x7601501430021,[.raw 11 0x3766ecdd9e3452a347eb4b312c6546a8d1fa 45 0x1822e0a2701fa2501c824142301a01d4c19040e180d05a80c14018c2c0c2701d2253c2303cc22281003a4070e,.raw 12 0x7ea7ea7ea7ea7ea7ea7ea7ead6284e7ea7ea7ea 22 0x22a02642c01297d250a200a18280f320d11fc040211,.raw 10 0x24665fea91a46919979199791a4691997 39 0x4d32e03ea2d03ae2c142a01f52506dc240ada2302f222461946181c172a120219231403a40a04,.raw 11 0x48267b2091f6c6904cf64133d90520a4133d 17 0x4624411d411b411841120a04c424411404,.raw 12 0x742c568be7427428be8be7427427428be8be8be 11 0x1be2d02058a2e03cc2d04,.diag 800]⟩,⟨2,0xb400d,0x301102111000,[.raw 3 0x6924924924 8 0x12e012c04020c02,.raw 2 0x1f5f57f 6 0x12d02012e02]⟩,⟨152150,0x4dcb3f,0x7610510431120,[.raw 18 0x1fcde4dcd937367f37994c44dcd93736969b3d9a0631793736e2632b66a 52 0xfaa274f881f25b60e10e6030801c5d42d5dc72c089f2b0caa290384a42501b0fa2401b0fa224f881902841023b20d038ba80a16,.raw 14 0x67919e4679e61f98719e7987e61f987e61c67919e4679 50 0x1ffa32e62b92612e0bc2501e4be2108bec81d01e4be1a07d8ba19668e18668e15668e130a8ae40f01cc9c0d0a1933872c02,.raw 18 0x1d4417510577fdac3af8fe35dff72067c819d9c1f6707d77fd5dff5d441 49 0x24912e01b8c42504ae9a2301defc220eba1624f41033ae0f33ae0d70a20a70a2071402cc932c0fc42a01defc2424f41208,.raw 17 0xc27189c4c4e271ef7189d89c4e299d84e2c7856138c4e2627138a67 36 0x76ef2d05c99a242dc21d0f8e1b2dc2182fc6140c76ef2802841d20b81b0284182fc60e0a,.raw 19 0x3d260c47650b681e9303d26085b410b681e9303d2607a4c10b68216d042da0 16 0x1822e5ca22d0404d1a92e03f6892d04,.diag 0x1dcc2]⟩,⟨129228,0x8b2e28,0x9870654311200,[.raw 17 0x137477938cdd1eafb35b8bbe0ecdd1cd18a611f308fe7b873dc39ee1 67 0xdb8f32d01fff02a03b3fb264eadf1250cdcc22435e3cc2305b0ae20190f16a02a04868125089b82240189d61d0189d61b0189d6180189d6170189d614039d820e0513,.raw 18 0x20000800020000816b201fa800020000fc49a0000800020000800020000 50 0xbac240fa6230411822a1cae2806f7de230cecec2202bdd020019ee81e019ee819019ee8170193bc160bac14019ee8130517,.raw 15 0xc33186630cf9e6f3cd1867cf379e6f3cde79a30cc6198c33 16 0x67cd2e01cf9a0c06a2b2060667cd2c02,.diag 8900,.raw 17 0x10000800040003f8cdfc668000400020001000080004000200010000 27 0x3f8e6240201fcb31d01fcb31b01fcb31801fcb31401fcb312050b,.diag 26522,.raw 18 0x16eaecf70a91525bab96eaea454a91525bab96eae5baba9152a454a9152 17 0x29dc2e02ccae2d0402a2d22e02d8f00b04,.diag 0x18a3e]⟩,⟨2,0x9e0f1f,0x1110012000111,[.raw 2 0x15f7fd5 8 0x12e020c04012c02]⟩]
def pts : List (ProductTerm t13.length) := [(0x9e7e9,0,39),(0x31edc,3,34),(0x16edad55,7,10),(0x3972f07,7,12),(0x11cd85b,7,14),(0xf1f6b,10,39),(0x420b3a2,10,45),(0x2683d94,11,37),(0x591831,12,24),(0x8f8153a,12,34),(0x144ce701,12,35),(0x14ac5c06,12,45),(0x12b21c0,13,37),(0x11f2ff0,14,35),(0x355d9a,14,37),(0x194eb96,16,37),(0x1a69746,18,37),(0x3b5eb1,18,44),(0x406a4b,22,35),(0xe378dc,23,34),(0x5572d,23,35),(0x9abd10,23,36),(0x6c34599,24,35),(0x3950d3,24,36),(0x8a3ba4,28,36),(0x5445ab,28,44),(0x1b9d501,29,35),(0xbe0146,29,37),(0x1cd64f,29,46),(0x2aed1f3,31,36),(0x4768ae,32,37),(0xb04180,34,45),(0x66aa3fb,35,45),(0x4ae8467,36,36),(0x753082,36,37),(0x2d4301,36,38),(0x2d9cdc4,36,44),(0x6f4688b,36,45),(0x155a9e,37,39),(27875,38,39),(0x18967,39,42),(0x3416a,42,44),(0x59d0ca8,44,45),(0x55e7e5,3,29),(0x7bf94d0,7,36),(0x4c38dd,10,31),(0x514e56,10,44),(0x6a28bb,11,29),(0xe6fd5,13,13),(0x569f7,13,18),(0x76677,13,28),(0x12013f,13,35),(0x15357b,13,46),(72239,14,38),(0x1584957,15,37),(0x2f9a55,19,37),(0x34d949,22,34),(66527,22,38),(0xe8b26,22,44),(30535,24,39),(0x219a9,28,39),(0x264748,28,45),(0xcad78,29,29),(0x2cdc5,31,38),(0x4ffcc3,33,37),(0x3fa17,34,39),(0x90d51,37,41),(6921,38,42),(0x2f00b5,45,45)]
def sqs : List (SquareTerm 13) := [(0x2be4f6,![1,-2,0,2,1,0,-1,4,-1,-2,1,-2,4]),(886,![15,-16,-16,-28,40,-49,64,13,-20,-38,40,39,-21]),(64845,![16,8,36,-12,3,-20,-29,39,-23,-1,-43,-35,64]),(20119,![3,0,-16,5,6,2,3,1,0,2,6,-4,12]),(0x29846b,![0,3,4,-4,-4,-2,-1,2,-2,0,0,0,3]),(0x5aecf,![6,2,-11,7,5,2,9,-2,-9,5,-6,-15,16]),(22666,![28,21,-53,-64,31,-14,40,-39,6,21,5,6,-53]),(35493,![12,1,-16,6,15,1,-14,6,-8,-8,9,8,4]),(1182,![139,144,-256,-17,-7,53,141,-169,74,74,-8,-131,-176]),(0x97fd9,![0,7,4,-10,-2,-15,6,-4,-3,-3,15,16,-9]),(0xcd091,![3,-4,0,-4,-1,-2,3,-2,7,2,0,11,-16]),(1345,![214,174,-256,-142,87,-2,-77,-79,-128,52,143,89,16]),(5852,![12,35,36,-55,-64,-20,-2,61,16,-43,49,2,10])]
def scale : ℕ := 0xf9086a74a29506580880
def width : ℕ := 128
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
end W22Vega13.C04.N13

namespace W22Vega13.C04.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨160,80671,0x6115041030211,[.raw 7 0x4b972e5cb972e5cb972cc99 16 0x102a0b2602c0252021201a050b012602,.raw 8 0x9325252fc59325c5c5c5c55757 41 0x6f27029c2624c32549862306e6201ffa1d08d61c02de1a08d60e29dc0d028415192564243223161808,.diag 50,.diag 150,.diag 50]⟩,⟨2,0xa6a44,0x1001200111000,[.raw 2 0x1f7f57f 23 0x12e020525322414230220021f0a1b040e020d0a072313]⟩,⟨566930,0x45a9d,0x1870650431120,[.raw 18 0x845cbf462fd1821172fd1821172fd18bf462fd18bf462fd1821170845c 43 0x2589c12e03fa982903baf52762eed82518dbd62209f1bc1f04f8de190eea9a0e18dbd607051301fd8c2002,.raw 20 0x5ae34b625cb625cab4886d5b6b625cbdc0a33578bdc0a3357833578bf460bf460 64 0x3984e42e01d1a52a03a7b92651e0ba255afebe2451e0ba2301f3ae0f06bbb60e0511019ff625038caa23369e203ffc1f0482c41d30d6190382cc0d14a8bc0710,.raw 21 0x10000080000400002031c4fe71e8000040000314d2500000800004000020000100000 46 0x31e224020ef72a18f12806ce82230ba39a220296d820018bac1e018bac19018bac170181b21609fa14018bac1316,.diag 0x2f26a,.raw 20 0x77a2777a2777a27b0183c995d77a2777a2777a2777a2777a2777a279da8d9da8d 60 0x18ab260e8edc24040a9fc5ac2e08daa22a13a7d62903d7cecd2504ba8a2101c18cdc1f03b5c8a41b04ba8a186a8688146a86881304929ea800019b17,.diag 31150,.diag 31150]⟩]
def pts : List (ProductTerm t14.length) := [(0x220c4e,3,13),(0x85657,7,14),(0xd4141,7,36),(0x42aa3,10,25),(0x1c6c4,10,45),(0x46d7d,10,46),(0x2ca510,11,36),(0x2e908a,12,12),(0x12360f,12,35),(0x67d1a1,12,46),(82315,13,13),(18340,13,22),(0x2d583,13,36),(519,13,39),(0x5671a,13,46),(0x29a102,14,35),(29312,14,38),(0x8dd4f,14,46),(0x520a0,15,35),(88024,15,36),(0x42910,15,46),(0x1edf30,16,35),(0x31185,17,35),(0x62a6b,17,46),(39471,18,24),(0x59ccd,18,37),(8861,18,38),(583,18,43),(37446,21,45),(0x4d02c,22,36),(14271,23,24),(0x1faed8,23,35),(2341,23,43),(11433,24,24),(0x728fb,24,46),(20322,25,28),(21180,25,31),(0x843bc,25,34),(0x4113a,25,44),(0x778c8,27,36),(0x762c0,28,36),(15878,29,29),(11734,29,41),(0x3fb21,31,35),(0x48ab60,31,36),(0x2f815,31,37),(0x19698b,33,35),(0x17654e,34,34),(26097,34,42),(0xbe7b0,34,44),(0x238009,36,37),(0x58294,36,38),(1134,38,39),(35623,42,44),(2801,43,44),(0xa8853,0,35),(0x109bc3,2,37),(24334,7,42),(0x6f9137,8,35),(32876,10,18),(99979,11,44),(0xc8406,12,37),(12142,14,23),(0x25198,14,36),(0x48fbd,16,37),(0x19a77,17,37),(0x2c9bd,18,46),(0x3bfb3,20,37),(0x53642,21,46),(19994,22,46),(0x61eea,23,37),(0x43720,26,36),(0x2d6ad,32,37),(94163,35,38),(21627,37,42),(8692,37,43),(302,38,42),(39698,38,46),(0x10fbd0,46,46)]
def sqs : List (SquareTerm 13) := [(0x284bf7,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x250e1d,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0xeb639,![0,0,1,0,-1,0,0,0,0,0,0,0,0]),(0x3a82bb,![0,0,1,0,0,0,0,0,-1,0,0,0,0]),(0x1c784,![0,0,1,0,0,0,0,0,0,0,-1,0,0]),(0x58a39,![1,0,0,0,0,0,0,0,0,0,0,0,-1]),(4524,![4,-4,-7,1,1,4,7,16,4,-4,-6,-2,9]),(11156,![1,-1,3,-4,2,1,-2,2,1,1,-3,2,-2]),(689,![54,61,-64,-59,8,-4,13,-5,-4,-4,-20,1,23])]
def scale : ℕ := 0xab0c9619c00
def width : ℕ := 86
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
end W22Vega13.C04.N14

namespace W22Vega13.C04
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve9 : AffineWireTree.Solves t9 goal := N9.conclusion
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := N19.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := N20.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := AffineWireTree.combine t16 l16 goal solve19 solve20
theorem solve11 : AffineWireTree.Solves t11 goal := AffineWireTree.combine t11 l11 goal solve15 solve16
theorem solve17 : AffineWireTree.Solves t17 goal := N17.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := N18.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve17 solve18
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C04

namespace W22Vega13.C05
open QuadraticCertificate FlatCases
def t0 := roots 5 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l2 : Linear 13 := ![1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t3 := AffineClosure.positive t2 l2
def t4 := AffineClosure.negative t2 l2
end W22Vega13.C05

namespace W22Vega13.C05.N1
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t1
local instance : NeZero t1.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨420,0x958f2,0x7610510403120,[.raw 10 0x200802009a597802875e60080200e9200 47 0x69240187220401ca2c01d82b01c627088b1f07e31d06871901dc1705fd1601dc1506cd13018c12098d0d01fa0c2d1b,.raw 9 0x1697134ed30069b8b0f00b4b4da769 22 0x62c03271e1f0316060e0a0f281e22151618121e0c0a,.raw 9 0x8e5b2dad501475ab576aa12396d6a 32 0x72b07290327072605bc2405d52303f422281850106e0e05155a286923081d06,.raw 10 0x2277fda565b3a735ff89e6889dcd695ff 19 0x81d151b151403120801d2240d1d1518121208,.diag 315,.diag 180]⟩,⟨400,0x1afeb3,0x111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 25 0x42b192419222820051b2818051505122d0e01af0014012c02,.raw 9 0x1d32190c87d3e990fa7a1d0f4c8643 41 0x292c082b0cc02305801d501c02c00e500d090f172c082b1980240cc0230580185017500f02c00e0911]⟩,⟨350,0x15713f,0x8765043000211,[.raw 9 0xde6f1e979af3d2f35fafd7ebca251 31 0x12c642a29250184240184226e0e020d022b1125222422222320231814120e,.diag 243,.diag 309,.diag 243,.diag 309,.diag 209,.diag 209]⟩,⟨2,0x6b4ba,0x1000110121100,[.raw 2 0x1fd775f 39 0x42c012b03902401c82350180a170a0f280e01e111042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨6,0xa694fc,0x1104300111200,[.raw 2 0x177f57f 19 0x5250a22022002180211040e050d012a022404,.raw 4 0x888ac88888888 17 0x224020a24031d031b0318031403120a0d,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩,⟨7000,0x18ed65,0x1016510403120,[.raw 14 0x121b9435c43616e733616e4a942f715b67ad85bbf2ea85 52 0x82b5f2702ac25089a2307842201c81902de1664140cc00c12432c1b2b072905ee2518ce2404f61d02c01b03ae19460d11ca0b14,.raw 13 0x115b9a7cd3e69f34f9a7d50e2b6445fcecd3e69f34f 26 0x4d2c03f42203f40c06172c01fa2a322703f41f03901603f4120c,.raw 14 0x1e0c7831a2495e16a087d25dcd5f1e0c78321f487d21f4 39 0x3f42d0eec2407e8220fd00a08142b03f428142708cc2427882303901b01c81901c81801c81212,.raw 12 0x17f7f17f1d37d37409d376c5aad6c54097f1d37 35 0xac62d419e2401a51d02b11b04b51804b5141912049c0e021105a32801c81d01821b06,.raw 12 0xf53f530adf53f530ad0adf53f53f530ad0ad0ad 11 0xcd92d1bac2a040ed32d02]⟩]
def pts : List (ProductTerm t1.length) := [(0x275f77d,7,45),(0x580d88,10,25),(0x28b4ff,11,44),(0x31b1b5d,11,45),(0x5b0a2d,12,21),(0x4ec65c,12,25),(0x9f06fe2,12,35),(0xd88d96,12,37),(0x4583a,13,44),(0x169794d,14,36),(0x88a05,15,44),(0x68718,16,44),(61948,18,39),(0xc7925,18,44),(0x9c655b,20,35),(0x48056f,24,34),(0x42688d,24,35),(27942,24,39),(7135,25,44),(8948,26,44),(0x6ef7c7,27,45),(0xa989ec,28,36),(0x26ccae,30,45),(0x17be8cf,31,36),(0x283754,32,36),(0x100b41,32,37),(0x95ed0bd,34,36),(0x4b222,34,38),(0x93c80,34,39),(0x1851bb6,34,40),(0x1a64bf0,35,40),(0x561317b,35,42),(0x95cee,35,44),(0xe32be,36,38),(0x1f7075,36,39),(0x181db22,36,45),(0x1bf09,37,38),(81547,37,39),(0x5e758,37,41),(0x41d99,37,44),(6690,38,39),(0x5b706,39,45),(0x210c073,40,45),(0x72702,43,45),(0xda66e,44,45),(0x6b381,12,12),(0x105b8a,10,29),(0x2df4ec,10,37),(42193,10,41),(53644,11,39),(0x3f4f2a,12,22),(0xe6897,12,29),(0xd2187,12,44),(0x6b388e,14,35),(19903,15,39),(0xe0aa95,18,36),(5898,18,43),(32215,22,25),(0x27ba88,22,35),(0x1ee12,24,25),(0x93db7,25,34),(0x119be5,25,45),(0x821df,28,35),(1079,29,29),(4215,29,32),(0xb3d73,29,37),(7259,29,43),(0xb71d7,31,45),(64485,34,43),(0x4998d,34,44),(0xac40e7,36,37),(81563,37,43),(20806,40,43),(33485,43,44)]
def sqs : List (SquareTerm 13) := [(0x1fabcf5,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x40a266,![0,0,0,0,0,0,0,0,0,0,1,-1,0]),(0x2f34117,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x2c31bf0,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(0xa91547,![1,0,0,0,0,0,0,0,0,0,0,-1,0]),(0x617cf,![1,-3,2,3,-2,0,0,0,0,0,-1,4,0]),(85,![256,17,-173,107,-32,-22,2,83,-96,-96,134,-22,186]),(867,![7,74,-155,-34,29,-90,56,-144,0,0,256,216,-241]),(56990,![4,13,-10,4,-2,0,0,-5,-5,0,2,-9,16]),(301,![89,-151,-58,-121,120,100,74,135,5,126,-87,-256,20]),(210,![26,173,-70,-210,143,-173,-94,-94,-149,256,-61,78,-132])]
def scale : ℕ := 0x69248100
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
theorem conclusion : AffineWireTree.Solves t1 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C05.N1

namespace W22Vega13.C05.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x11e4098,0x1000110121100,[.raw 2 0x1fd775f 46 0x322d092c012b06d2240390230a1901be1814120a10140f500e03f417042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨78,0xa78eec,0x4111001030211,[.raw 6 0x3a820820820820820820 22 0x412d41250182221a201a1b1a181a111a0e05111a0c02,.raw 7 0x493264ce7ce673e7cf9cc99 42 0x272c0ddb23272005e51d2716271303860e270d0a990c32133c2d032c028e24019623061b4e18780b050f,.diag 4]⟩,⟨550,0xfe0042,0x5101401312001,[.raw 10 0x1cc6b9f4731ae7d1d673276e89f47d0e6 27 0x28242822181f081b1a162812080e460010642d2f2c1b271e160509,.raw 10 0x14b52f0d4655fc3523d4c835f70dc3613 34 0x32c04261e230a1d081902182013321208111201e12d012c052732241e2303ea220c,.raw 11 0x3f47e904a04606824fd1fa3f47e904a093f4 20 0x142406120403fe24371d371b371837142b12020d,.diag 520]⟩,⟨4200,0x6cdfe4,0x5010410301120,[.raw 13 0x88991a386a468e1a70d5f1511336017c386bd05a68 45 0x392c3f27089a240b912201d2160b910c0c07842d392b05a325089a2406c81d02e81b06c81901961218ce0b0213,.raw 13 0x115aa2e30a28b98766143b2fc0f33099830a1850c28 47 0x89a2d062c089a2305a32206820c0a012c01d2282327048d240f9e2201af2001af1d01af1901af18028a1206820b16,.raw 11 0x5a4b4862ad25a4315692d25a4b48628c55a4 20 0x10b42401d21d01d21b01d21801d2140a01d21202,.diag 3245]⟩,⟨5290,0x4d2769,0x6115041030211,[.raw 13 0x11143f81fc15e59c088a1fc3381736b9b6700fe07f0 50 0x142d212b02d9252824282201922002c21c081207980e1202c52d0d2b01e6250ca22403cc23058a2201de2005b21801821212,.raw 11 0x4953766ee4ac9592a6ee4af1fe3f254dd9bb 33 0xc9b2908fd2601d2f32516c221118e2016c21a0f9e0e01f00d0f110d2c01921804,.diag 2220,.diag 3790,.diag 2220]⟩,⟨150,0xc6cf64,0x8716015000432,[.raw 8 0x9e9e629e9e62629e9e9e6262f8 8 0x1e2d024b2e2d2d04,.raw 9 0x10b85c2e170b85c2e16d96cc2f430b 27 0x12c02162b2329182704bf256e1f641e6e16641401d213640d1615,.raw 8 0x4848487aa2487aa2d4d4de4848 25 0x322432221c0e06042b192a642804267d25322032180a110511,.diag 100,.diag 40,.diag 90,.diag 90]⟩,⟨6,0x89f959,0x1104100111302,[.raw 3 0x2592d925b6 8 0x22e020004022d02,.raw 2 0x17df57f 19 0x5250a240a22022002180211040e050f012a02,.diag 4]⟩,⟨2,0x44ac94,0x10011000211,[.raw 2 0x3df5ff5 11 0x12d02192e012b01261907]⟩,⟨2,0x1185402,0x1101100111200,[.raw 2 0x175f57f 11 0x192e012b01261907012d02]⟩,⟨1400,0x849ee2,0x5010010403120,[.raw 12 0x800800800800800800cc9337800800800d78800 36 0x9c9220202de2d3f2c1c2b382701af250dd62402de1d01d219018c17018c1203ea0e0217,.raw 11 0x64cc989932664c4c8993264bcc989913264c 17 0x3f42d1c2c14270603f42e082703900006,.raw 12 0x6e08706e08708706e078fd39a008706e06e0870 37 0x1c82d082701af2203900c08022b042901fa28642402ac23048d223c202819141803900b14,.diag 400]⟩,⟨46200,0x372b70,0x710160541320,[.raw 16 0xdc58800080008000800080008000800080008000800080008000 44 0x2bf82c5890290184882719e5c8251194f02203e4881e03e4881d03b7b01b2cd81a03b7b019191501b8d80c02,.raw 17 0xfbbf7ddfbeefe4922d2ed7ddfcdf9d7f2f0f157ddfec0ddf77f0f15 39 0x632751d22478a8220626d62d632b15be2a3c94251fe62007de1d27c4180fbc1208cc1137ee0e14,.raw 16 0xa7726d703dfab58272b6bac880c6a772db0239e039e0a64692f0 55 0x13ab2e632c03c8265a9e2542e6240fbc2007de1d0fbc0e0185cc0a1201ab2c632b03e32912952505d01b1adc19158c185ef60b0ac60712,.raw 16 0x5ab370256c0b802960217025a18ff333702570257025b837b837 53 0x2f12620842462ea222af20c089a0a0a48892d392b20ca2802f1271afa253a9a2468a6230187c6220dcc1d0f9e1914a012338c0b18,.diag 13200,.diag 33000]⟩,⟨48400,0x60435d,0x5010010403120,[.raw 17 0x7a3d7833bc19de0cef0677833bce1dda8f374d3d1ebc19f5aefad77 49 0x4dd2c07c82706a02201ecaa0c0876952d792b17d12801a5b72501bd8824039cf2224bd01d2fa21b4bd01901ecaa0b0215,.raw 17 0x111a988d4bbd26235311a977a4bf56607330f83e649bbd25de92ef49 34 0x22b02d0b2c1c90220614a82e05e52c03882716c01f10f01605d0141c901205d00e10,.raw 16 0xdc78dc7841c8dc78dc7841c8eda8eda897b897b841c841c841c8 31 0x19ad82d02e02c02d7e0220603b82702e02606f02006f0191bc01322b0120c,.diag 30250]⟩,⟨730,0x74044b,0x8716015000432,[.raw 11 0x44b896ed625c4b76aed625c4b896ed5dae8f 10 0x4b2d0202ed2e02a22d04,.raw 11 0x42184308610c2184308610b8b7170877dc21 34 0x32c02422b01a1290180271efd2502ca1f04fc1e02ca1604fc1407c61304fc0d1615,.raw 10 0x23972cbd5ef012f57bc0797e5f972f4bd 31 0x732d019622081d1e1b08180816460e0e7325502450222e202e1836116e0c0e,.diag 540,.diag 390,.diag 310,.diag 200]⟩,⟨39000,0x2232e5,0x6010510403120,[.raw 16 0x86bbd6cf67dfa65f97eb4bf192417491b3d930034bf1c85bbae1 59 0x3ae52d03bc2c04a7271bf7253fa42424aa220b961908ae160cc014120cd92e01862b0295291bf7250e921d02fc1810fa1305e40e07b60c6fdc0b14,.raw 17 0x10000800040002000100008000432c9e69d0000cc2c4000200010000 29 0x19b222020cd92d04c92c02842714a81f0f9e16058a1419b212058a0e10,.raw 16 0x6b2179db5ded79db79db79dbb1b7da5779db79db79db95c995c9 45 0x18f266fdc221dba0c37ee0a0807cf2d018f2b2ad428018f2760be2401898e2308901b0b961905a4122cd80b14,.raw 15 0x49f67704b8235f97a665c10ee0a4fb5e7893ecb8217043b82 33 0x189f2240dfe1b089a1402e8120801fa240dfe1d0dfe1805e4140b96121980080c,.diag 20570]⟩,⟨88,0x221abb,0x5101101413021,[.raw 8 0x80808080808033cd80d8808028 39 0x4a62d0b2c2c2b02932515be2404a61d02ca1901dc1701dc1206820e32152c2c2c270f85221907,.raw 5 0xe46108c49c846318 23 0x192e072c0427181f061b18161e12050f082d0622060c06,.raw 7 0x1c3990e1cc97d09c3993264 31 0x102c042914270c2601c8230d8b222820281801a01301c8121915242d052204,.diag 82]⟩]
def pts : List (ProductTerm t3.length) := [(0x1caec323,11,36),(0x28ab093,11,37),(0x1117a89,12,34),(0x5916df5,12,37),(0x9aa867,12,39),(0x7c3b06,12,44),(0xb8780b5,12,45),(0x3807abe,14,34),(0x558a5c8,14,36),(0x12c32f,14,44),(0x1da9cae,14,45),(0xe11d1,15,44),(0x2ef517,16,44),(0xae03e,18,24),(0xd4dbd,18,29),(0x37630,18,41),(0x40941a7,20,35),(0xc7036df,24,34),(0x14b836b,24,35),(0x8ab6c,25,46),(0x54e6cf8,27,36),(0x111c50b,28,36),(0x252c0,28,41),(0xbeca53,29,34),(0x1674317,29,35),(0x4b62ea2,31,36),(0x26f236c,32,36),(0xe0a4b,32,39),(0x3ff49765,34,36),(0x1162043d,35,46),(0x1b5e1cb,36,37),(0x1b6079,36,38),(0xe24020,36,44),(0xcb7cabd,36,45),(0x3174d2,37,38),(0x306e3b,37,41),(94296,38,39),(1604,38,43),(0x22acad,39,45),(70667,43,44),(52311,44,44),(0x34ebd3,44,46),(0x1d40b67,10,35),(0x237a4,11,28),(0x4d0bf8,11,32),(0x2738ac,11,44),(0x43b62c,12,25),(0x37350,12,29),(83714,22,41),(73567,24,44),(0x458744,25,34),(9501,34,38),(0x23adbf,34,39),(0x3b9db,34,41),(0x90ee5,34,43),(0x1865ac3,35,36),(0x22ea6,36,39),(0x87da6,37,39),(0x235ab5,37,44),(0x2a282,38,44),(0x89f8c,41,46),(0x1b9e646,45,46)]
def sqs : List (SquareTerm 13) := [(1901,![10,-79,165,40,1,-96,-40,-33,60,-70,-72,256,-14]),(8233,![23,-87,119,29,0,23,-67,137,-101,77,-182,-85,256]),(0x5aae4,![16,-13,-8,-6,6,3,11,-1,-4,11,-3,7,-3]),(0x595cf9,![2,3,-1,1,0,-4,1,-1,-4,0,1,1,2]),(346,![121,-80,-46,60,-35,81,20,135,-36,110,-106,-256,120]),(6539,![256,26,-239,-102,121,-55,74,-134,-156,148,63,136,93]),(0x26afbd,![5,16,5,-10,-8,-6,-3,2,-12,1,9,-6,-2]),(0x699d7,![2,-6,5,6,-5,1,-3,16,-7,-8,9,0,-1]),(3779,![89,-11,24,108,-41,-76,-48,-4,-57,-162,172,256,-156]),(4501,![153,53,51,45,-168,91,-60,141,-256,14,110,-137,111]),(0x4fe67d,![1,-1,-4,-1,2,2,0,0,0,4,0,-2,1]),(30627,![16,-4,-3,1,1,0,-11,12,1,-8,6,-1,-1]),(0x20db12,![4,2,-2,-2,1,-3,3,-4,0,-1,1,2,-3]),(29439,![64,27,-35,-25,19,-44,50,-59,3,-20,12,27,-47])]
def scale : ℕ := 0x56254a329639f6b384900
def width : ℕ := 131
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
end W22Vega13.C05.N3

namespace W22Vega13.C05.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x1a46538,0x1000110121100,[.raw 2 0x1fd775f 45 0xa2e012c0a250182243c2302191e18021704120210060f0c0e5519042c012b01c823501d0a1c280e0a0d01e10f]⟩,⟨550,0x147b87c,0x5101401312001,[.raw 10 0x1cc6b9f4731ae7d1d673276e89f47d0e6 27 0x28242822181f081b1a162812080e460010642d2f2c1b271e160509,.raw 10 0x14b52f0d4655fc3523d4c835f70dc3613 34 0x32c04261e230a1d081902182013321208111201e12d012c052732241e2303ea220c,.raw 11 0x3f47e904a04606824fd1fa3f47e904a093f4 20 0x142406120403fe24371d371b371837142b12020d,.diag 520]⟩,⟨5290,0x1ab00e4,0x7116541030211,[.raw 13 0x11143f81fc15e59c088a1fc3381736b9b6700fe07f0 50 0x142d212b02d9252824282201922002c21c081207980e1202c52d0d2b01e6250ca22403cc23058a2201de2005b21801821212,.raw 10 0x1715c5715c5715c5715c7fbfed715c571 30 0xcb32909ad2601d6fb2516e2210f9e2016e21a0f9e180f9e0e0f110d2c02,.diag 2220,.raw 10 0x3241284ac9324c904ac9324c93241284a 24 0x29aa2404911d04911b01ed18049114049112020d01921802,.diag 3790,.diag 2220]⟩,⟨2,0x1a93954,0x1101102111000,[.raw 2 0x175f57f 23 0x322e012c012732220a1d0a181e12320c320b3213012d02]⟩,⟨90,0x130c9c8,0x7615014302110,[.raw 7 0x3c78f1e4678f2346dcf1e6e 25 0x12c0127020e06012c05280a240a22081f0816081232000211,.raw 8 0x6f976f979747d38d976f476f97 38 0xf2e1e2d0a253c23018c22021b041a101806161210080f040e1407031b2d2e1e22081d1a1208,.raw 7 0x5050a2850a07ad50a141428 26 0x3c2e0a2d0a25021d061c02131a120810040e040d140a22081804,.diag 10,.diag 50,.diag 50]⟩]
def pts : List (ProductTerm t4.length) := [(0x165dbc3e,9,18),(0x24ca23f4,9,46),(0x2ff68c4d,11,36),(0x13be3d3c,11,37),(0x2f6bbd7,12,18),(0x6af65ac,12,25),(0x751b21,12,39),(0xa1253c,12,43),(0x12d7812,12,44),(0xeb8642,14,14),(0x8d9460,14,22),(0x2a7ab9,14,37),(0x143b71,15,44),(0x4419bb,16,44),(18431,17,39),(0x1ba039b,18,18),(0x2e8f7b0,18,29),(7892,18,41),(0xde74e,18,44),(0x14ee9021,20,34),(0x3ff9e29,20,46),(0x50278,22,38),(73123,22,41),(0xaef06,24,24),(0x78d0a3a,24,34),(0x2383d3e,24,37),(0x6ab5596,24,46),(0xb0a1b68,27,36),(0x1769594,29,29),(0x5c9bb80,29,34),(0x277c3d2,29,37),(0x1dd4b13,29,45),(0x83edfd0,29,46),(0x863baa0,32,36),(62122,32,39),(0xdfd20,32,44),(0xbcb2da,36,39),(0x670517,36,44),(351,39,39),(0x25b72,39,43),(0x1ced43,39,46),(0x1a3fbcd,9,12),(0x3e9cf39,12,12),(0x546fd,11,22),(0x317c700,11,28),(0x64a0b8,11,39),(0x60f91a9,12,22),(0x11801798,12,34),(0x48a98b,12,46),(70783,14,46),(0xdaa4b,16,34),(0x1ac4e3,18,20),(0x7558f,18,24),(0x9db046,18,34),(13452,18,39),(0x1844a6b,18,46),(0x111a0bd,19,34),(0x31a76,19,44),(0x1a6a2,20,24),(0x1ac8e,20,44),(0x74e7e,22,24),(0xef042e,22,29),(0x70aba,22,44),(97820,23,29),(0xf8cadf,23,34),(0x1afb4,24,28),(87140,24,40),(0xd064a,29,36),(26539,29,44),(0x551c47,32,34),(0xa604ec0,34,36),(0x2c88d,34,39),(0x2e196d,34,41),(0x28609,34,44),(0x922cf0,36,36),(0xa27952,36,37),(0x174c94,36,38),(18077,38,46),(71664,41,44),(83647,41,46),(10243,44,44),(0x176cc7,0,10),(0x1eae9f6,0,14),(0x3d0ca7,0,28),(0x110272,0,29),(34692,0,44),(0x23f32,3,44),(0xa5dbdd,4,34),(0x5247c,5,44),(0x557d2d,6,34),(0x22519,6,44),(0x10155da,7,10),(0x45f93,7,28),(0xa6c7d1f,8,34),(0xa04f1,8,37),(57341,8,44),(0x41367c,8,46),(0x8a9a1,9,34),(54130,9,37),(0x15d65014,10,11),(0x69e9b1,10,13),(0x270795,10,14),(0x2a42a0,10,18),(0x3ef3d,10,23),(75760,10,24),(0x7de619,10,34),(0x24eee7,10,36),(0x56327,10,41),(0x143aa0,10,44),(0x43a7c1,11,31),(0x11e7eb2,11,32),(48699,11,44),(0x33ff2,12,19),(0x8b484,12,20),(0x43241fb,12,24),(0x189be,12,29),(0x551ebd6,12,35),(0x7f825a,13,22),(0x1281ce,13,28),(0x2a72b4,13,34),(0x2e10a,13,44),(0x2e680,13,46),(33406,14,15),(0x18b07,14,18),(0x812d54,14,28),(85706,14,31),(0x518ff2,14,34),(0x47964,14,36),(0x1bfb8,14,44),(0x71de7b,14,45),(8513,15,15),(0x1af919,15,34),(0xee4738,15,36),(0x72dd28,15,37),(10588,16,32),(0x12a5658,16,36),(0x1173680,16,37),(11327,16,38),(7612,17,18),(0x810860,17,34),(20964,17,44),(0x607f0,18,21),(0x4f0f2,18,22),(10118,18,25),(0x42902,18,28),(0x11a69b,18,35),(2374,18,37),(25091,18,38),(0x8dd6c,18,40),(0x1042a3b,21,34),(0x454be,21,44),(8285,23,28),(0x1ec79,23,44),(0x79aa1d,23,46),(78026,24,32),(0x7d4cd,24,38),(10672,24,39),(7345,24,44),(61731,25,34),(11294,25,44),(0xfe139,26,34),(0x291f1,27,28),(0x30a46,27,32),(0xb35eb,27,34),(0x4cafd3,27,37),(0x3113dc3,27,46),(69639,28,29),(0x1205d0,28,34),(0x46ea3b,28,36),(40454,28,41),(0x50dcc,28,44),(0x2920b1a,29,35),(5912,29,39),(0x487bf,29,40),(22711,29,41),(2214,30,44),(0x798fd,31,34),(0x12d8548,31,36),(0x616cd,31,38),(73267,31,44),(0x12919b7,33,34),(0x3aa0d,33,44),(0x224fc5,34,37),(0xa09ad5,34,38),(0x1ed34a,34,40),(0x1f2b41,34,42),(0x2229ae,34,43),(0x2aea41,34,45),(0x11d1cc,34,46),(38866,35,44),(0x2996e2,36,46),(0x5b177,37,38),(0x6a393,37,39),(10297,37,44),(0x34675,38,39),(12855,38,44),(2798,39,44),(18045,40,44),(936,43,44),(95834,44,45),(12482,44,46)]
def sqs : List (SquareTerm 13) := [(0x800fd90,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xe9505cf,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x17012f9,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(0x1ca01d3,![1,-1,0,0,0,1,0,0,0,0,0,0,0]),(0x4e8b4e0,![1,-1,0,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 49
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
end W22Vega13.C05.N4

namespace W22Vega13.C05
open FlatCases
theorem solve1 : AffineWireTree.Solves t1 goal := N1.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve3 solve4
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C05

namespace W22Vega13.C06
open QuadraticCertificate FlatCases
def t0 := roots 6 true
end W22Vega13.C06

namespace W22Vega13.C06.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨14400,0xc5c1000,0x1101706540321,[.raw 14 0x10d53c4e5254f70dcea7564c18d8e45da7569d594964c1 52 0x212a38a02908d11d06e11806cd121cf91004830e10ff0c0b910b1201872c14a829022722c924258e23461914162bae0a32800712,.raw 14 0x24a67999e66929a4a6929a4a69298dccc6f2b7c7998dcc 41 0x1d42c06de2a01959c291f872857d92507d42007c01c07d4184fce0f1bca0e0315432c752702c01706,.raw 15 0x338067014b019c03380a580ce019c06bc067014b029603380 20 0xcc0120201a02b38a02916c00f3ec00a3ec0070a,.raw 15 0x46007e54fcaa13e49848c00813b5d937288c00fca9f953728 44 0xb2c06eb2906d22409b023099220039a1f06b419039a15039a1202de0e6e0d164c270784244bb22202de1708,.raw 15 0x3fea7fd4ffaa033bf6d7fd5e0a9ff5404e809cffa9ff53fea 31 0x22a7d24040d2c01e1290827022601fa233c200a1c4617780d03bbe0060415,.raw 15 0x34fb87a71b05a7ded3b69f71b05a7dc6c18d82d3ee360c6c1 27 0x5b2a078e1805ee0b065b2c29b4240e9c1d078e1701961405f8100c]⟩,⟨2,0x31cf84e0,0x1110110101120,[.raw 2 0x15d775f 27 0x321011e011a02170215031401130e10020f010d140b2817012902]⟩,⟨2,0x23459bd4,0x1100110121100,[.raw 2 0x17d775f 26 0x42c012b01c824281928180a17320f03c20b01e1110129020a04]⟩,⟨2,0x1836e084,0x1111301020011,[.raw 2 0x15adff5 31 0x12c37243c230221181d0c0d01820c410f012c19290126192432223207190d,.raw 2 0x2a7aaaa 15 0x11d011b0118011401120a0b012402]⟩]
def pts : List (ProductTerm t0.length) := [(0xe02dbeb0,7,23),(0x465dc5320,7,35),(0x125268aa,7,38),(0x16b679b6,10,39),(0x7cdfb0a7,11,29),(0x15272cff6,11,41),(0x49e8e619,12,23),(0x1fb6cb130,12,34),(0x15ac2974a,12,35),(0x264883c02,12,41),(0xb451dfe,13,13),(0x1cfc839f,13,22),(0x1c7c880,14,22),(0x821f5662,15,36),(0x5b68cfe,15,44),(0x49be3420,16,34),(0x5045cc5,16,44),(0x66aff266,18,34),(0x5b2048e0,18,36),(0x7a84b7,18,42),(0x67cf6f5,18,44),(0x1196ebeb,22,23),(0x16df53b,23,23),(0xd8703d1f,23,35),(0x12f369e,24,38),(0x4ae7a5a,24,41),(0x4dac313,26,44),(0xdb43386,28,28),(0x24ef0d30,28,29),(0xa83d541e,28,36),(0x1f57b51,30,42),(0x6e296b28,31,36),(0x99e594,31,42),(0x2b2835f,31,44),(0xf250dac,36,38),(0x95b59ce,36,39),(0x452334a,36,42),(0x3ad096d,38,41),(0x27d6ca,39,39),(0x35544a3,40,42),(0x1f010021,0,34),(0x54391b5,0,44),(0x1a47bf2,2,34),(0x29589f0c,7,18),(0xe05c4d84,7,36),(0x5316d14,7,42),(0x1e2f7d76,10,18),(0x6bb25ff0,10,31),(0x8edb249,11,38),(0x15310c07,11,44),(0x150769e,12,39),(0x9eb7fe,13,16),(0x98ded35,13,36),(0x258834,13,39),(0x91b7ac,13,44),(0x1512c18,15,18),(0x50d61d0,16,16),(0x6d34224,16,31),(35474,16,42),(0xd1bca25,18,20),(0x17ec931,18,38),(0x37481d,18,39),(0x1cf341,18,43),(0x8091077b,20,34),(0x4e60804,23,24),(0x6e99379a,23,34),(0x4445a6c4,23,36),(0x89ba51,23,39),(0x9487476,24,35),(0x35d2765,24,42),(0xb9291d,24,44),(0x794517,25,44),(0x235f3cd,26,34),(0x7c86e7,27,44),(0x42f09d8,28,31),(0x4c8dc0,29,38),(0x2aeb36,29,39),(0x80b94b8,34,38),(0x312d0831,35,36),(0x2aa2838,35,42),(0x1135f21,37,42),(0x1f175,38,39),(0x8b8c02,38,44),(9612,39,41),(0x1ea994,42,43),(0x998cf,44,44),(0x7f17e7e,0,36),(0x1f5dc,0,42),(0xbc5ee8,2,44),(0x9eec10,3,34),(0x39402d,3,44),(0x1f7e0,4,44),(0x12932255,5,36),(0x324c08,5,42),(0xd32514,5,44),(0x452db9a,7,7),(0x5c0017be,7,12),(0x1585457,7,14),(0xb945c22,7,15),(0x24ba9dd8,7,25),(0xf7f3e,7,39),(0xeea9a4d,7,44),(0x56d7d448,8,34),(0xc8a9fcf,8,36),(0x477134,8,44),(0x44c728,9,44),(0x139dbb7,10,13),(0x2e4bd92,10,16),(0x1e5f104,10,22),(0x4ffbae6,10,28),(0x216ddfeb,10,34),(0x2b44c93,11,11),(0x439de237,11,27),(0x1158e38,11,30),(0x5d715342,11,32),(0x7ab4607f,11,36),(0x4f2f59,11,42),(0x5be5843,11,43),(0x22dc9552,12,22),(0xc3f669e0,12,25),(0x28fc54,13,14),(0x42396d7,13,28),(0xcb105b7,13,31),(0x4c6a95,13,34),(0x1c99afe,14,28),(0xb14b4fe,14,31),(0x126ec400,14,34),(0x90ee5a,14,44),(0x1a7ed89,15,23),(0x6c4a04a1,15,34),(71044,15,39),(0x3099a,15,42),(0x398ab78,16,22),(0x16cbed0,16,23),(0xae32bae,16,28),(0x2dc1852c,16,36),(0x5646b9,16,39),(0xbede703,17,34),(0x44d1275,17,36),(0xa2b572,17,44),(0x4c15d7f,18,24),(0x5a8243c,18,27),(0x5bcb04,18,29),(0x2c729733,18,41),(0x7dd4ce9,19,34),(0x1d99c4b,19,36),(0xdd460,19,42),(0x4e585e,19,44),(0xcf2a98,20,39),(0xc2898,20,44),(0xf76b3,21,23),(0xaf1d6bc,21,34),(0x9dea0,21,42),(0x2e1d54,21,44),(0x22ff5e24,22,34),(0x56d31d,22,36),(0x356144,22,39),(0x54117,22,42),(0x110febb,22,44),(0x16b014b,23,25),(0x3366d11,23,38),(0x10040a4,23,42),(0x3e57324,23,44),(0x2fd11b2,24,24),(0x49e356e,24,25),(0x1107ca76,24,34),(0x285bb451,24,36),(0x1a26d86,25,36),(0x1c1fb9f,25,42),(0x2dc3f64,26,36),(0x6b339,26,42),(0xe37708,27,34),(0x1ce6340c,27,36),(0x976a8b,27,38),(0x84cada,27,42),(0x17df5ef,28,34),(0xa5d3f9,28,39),(0xdd732,28,42),(0x13b5f3b,28,44),(0x3f51b6c,29,34),(0x62bfb1e6,30,36),(0x1471441,30,44),(0xc7916b2,31,34),(0x44310ab,32,34),(0x7e5a029,32,36),(0x93801d,32,42),(0x130e6b,32,44),(0x10e5e3b5,33,34),(0xa565e,33,44),(0x1d4344835,34,36),(0x1cb67ba,34,39),(0x9e00499,34,40),(0xfd10462,34,42),(0x4d1555,34,43),(0x2b3d05a,34,44),(0xb37aef,35,44),(0x863ad32,36,36),(0x23eb1ce3,36,40),(0x2674ea,39,44),(0x131d974,40,44),(0x3baa756,41,42),(0xfa200,42,42),(0x9e997e,42,44)]
def sqs : List (SquareTerm 13) := [(0x11a870e2c,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xb65310,![0,0,0,0,0,0,0,1,0,0,0,0,0]),(0x24954f60,![0,0,0,0,0,0,0,0,0,0,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t0 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C06.N0

namespace W22Vega13.C06
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C06

namespace W22Vega13.C07
open QuadraticCertificate FlatCases
def t0 := roots 7 true
end W22Vega13.C07

namespace W22Vega13.C07.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨15000,0xa0eebb00,0x1111511043211,[.raw 14 0x3c70f1c3c749b6fb90f1c3c7f97fe5fe5f797d0f1c3c7 43 0x192b03f42103f41f03f41701fa1501fa1403f41305ee0f17b80e1202932c3acc2902ac2657f2247598220a,.raw 10 0x17c5f17c5f17c5f17c5f17cf53d45f17c 24 0x1c02d542707c01f781e07c016781408b812780d100c2c02,.raw 10 0x1715c5715c5715c5715c571feffb5c571 30 0x4e3c3290ba8267190210186ba1d71901a0186ba1902fb880f150f0d2c02,.raw 13 0x100080040002b5ea680040020010008004002001000 23 0x1da62405ee1d05ee1b05ee1805ee1405ee120c1da62402]⟩,⟨14400,0x87f4b000,0x1100510143120,[.raw 13 0x1441a20d106883441a20d1068820eba20d1068820eb 27 0x2d2b0dcc2502a6210ba01d02a61a0ba0190ba01011ca0310632702,.raw 15 0x3bbf777eeefdddfbbbf777eeefdddfcf15e7feeefdddfcf15 23 0x63270201bd2d5a2107841f5a1707de1607841203c20b0e,.raw 14 0x3e00f83c208c81ce00f83c200f83c200f803e0f083c20 32 0x1a02c0a80190a801802c0130cc00f64800b0cc0070e38a02932802470c00a06,.raw 14 0x20008002000e403f408002000800200080020008002000 23 0x3280240206a02405d01d05d01b05d01805d01405d0120c]⟩,⟨2,0xd533a100,0x1110110101120,[.raw 2 0x15d775f 29 0x321031e041c061a0117031503112610020f020e050d1e085a19012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x21c8cbc27,7,21),(0x4ea940fe5,7,35),(0x3f3ec0ad,7,38),(0x280566da,7,44),(0x44ee1d3de,10,31),(0x30826bba,10,45),(0x1bde04234,12,23),(0x587f896ec,12,25),(0x2fcd6c550,12,41),(94058,14,16),(0xae79472b,14,18),(0x4ff4c7fa,14,22),(0x6299fc5c,14,31),(0x74f2d97,14,39),(0x1e27f407,14,44),(0x1ecd625b9,15,34),(0x17d45464,15,44),(0x109a992a4,16,36),(0x258693e3,16,44),(0xd8b41a8,18,18),(0xe16c078b,18,34),(0x38613cfab,18,36),(0x1a004433,18,44),(0x1803bdc16,21,34),(0x6ebecf6,21,39),(0x7b6ad78b,22,23),(0x17937f126,23,35),(0x354e6e,24,39),(0x5c6c9f5,24,44),(0x1372b94c,25,34),(0x1ff66661,27,34),(0x1516ffa1,28,28),(0x61ba9aa2,28,29),(0x5c04d534,28,31),(0xd15d80,32,39),(0x22436c11,36,38),(0x1bbbb8cf1,7,7),(0xe63b6c53,7,12),(0x144dd87,10,11),(0x3673ce60e,7,22),(0x70b4958d,7,25),(0x2b1a3d2,7,45),(0x1fd8e1d0,10,27),(0xb1850a,11,22),(0x493afd4ee,11,29),(0x272ec073d,11,41),(0x6e6d94c3,11,44),(0x1439820b,12,22),(0x50594511,12,35),(0x11acf267,14,14),(0xce491cb,14,28),(0x22dfeb53,14,34),(0x279d1c9e,14,36),(0x26b4189a3,14,41),(0x82d0e6,16,39),(0x220a2320,17,36),(0x273d3f6e,18,28),(0xb7c0dac,18,39),(0x7c51971,19,44),(0x11c0ea25c,20,34),(0x35861a,20,39),(0x5a4e9c1,21,36),(0x6e4addd,22,36),(0x1b9195,22,39),(0x36502ca3,23,23),(0x3d9d341,25,44),(0x3b61386f,26,34),(0x773d1866,27,36),(0x848cfff,27,39),(0xb955df78,31,34),(0xb120d4c6,31,36),(0x52b0a74e,32,36),(0xbe927545,33,34),(0x4119e518b,34,36),(0x183a8156,34,39),(0x52c8973,34,44),(0x218a14ba,36,39),(0x105ab45,38,39),(0x526684f,38,41),(0x322ec,38,45),(0xac74ff,39,44),(0x1ea5bdb,42,45),(0x3114fb,44,44),(0x15be55,44,45),(0x16a324702,0,14),(0x4759bb8,0,16),(0xb4b5caa8,0,34),(0x86ddf325,0,36),(0x241597,0,39),(0x104a7a5,0,44),(0x11c10aa1,1,34),(0x86a6311,1,36),(0xf226958e,2,34),(0x3a9b3e23,2,36),(0x86343ba,3,14),(0x749da8c7,3,34),(0x1a235c43,3,36),(0x4beb46,3,44),(0x25e9210,5,14),(0x1969d6c51,5,36),(0x120a90b,5,39),(0x32908b0,5,44),(0x81f3461d,6,34),(0x39f7029,6,39),(0x64b1698,7,10),(0x3cd4fb12,7,15),(0x6766331,7,16),(0x5315335,7,20),(0x809cbc05,7,23),(0x112b4219,7,24),(0x44dfd16,7,34),(0x163609d7,7,36),(0x1bb0ee,7,39),(0x212c29a67,8,34),(0x9f90e01,8,36),(0x1185cdf,8,39),(0xc7f847c,9,12),(0x12b42e,9,39),(0xa1708b,9,44),(0xdf3658,10,13),(0x657b09a3,10,34),(0x5c7dd48,11,14),(0x1f2f5c5b,11,21),(0x2711cd93,11,27),(0x492677a6,11,28),(0x1ffa1a08,11,32),(0x31aba514,11,35),(0xb8f2f135,11,36),(0x626854,11,39),(0x9e745d3,11,40),(0x541fbbcb,11,42),(0x14ed776,11,43),(0x3c87aa74,12,21),(0xd881774,12,24),(0x5e9af6f8,12,27),(0x1b9cb8a2b,12,34),(0x2d2f9b6,12,39),(0xceb35e1,12,40),(0x1184fc7bb,12,42),(0x706049e,12,44),(0x6306d22,13,22),(0xfebfdf,13,23),(0x36c0bc,13,28),(0x5262bda1,13,41),(0x18ae0323,13,42),(0x1faf224,13,44),(0xc24825f,14,19),(0x61fcbfd,14,21),(0x38eac1f,14,23),(0x2cd7af3,14,25),(0x28bddf,14,26),(0x12e2b5f6,14,27),(0x18a3b36,14,29),(0xa348b4,14,30),(0x18c45da8,14,35),(0x9a8db,14,37),(0xf594890,14,40),(0xa472a93,14,42),(0x7a4de1,14,43),(0xa8909db,15,23),(0x3fa228,15,27),(0x101f16f98,15,36),(0x160e68,15,39),(0xe1da103,16,22),(0x41d946b,16,23),(0x1f562f0,16,27),(0x206be,16,28),(0x13d31679,16,31),(0x210abcece,16,34),(0x251afd4,16,35),(0x77d111a,16,42),(0xd74182bf,17,34),(0x1a0a842,17,39),(0x4b57ecd,17,44),(0x633a22,18,21),(0x7d14868,18,27),(0x2e24b3c5,18,29),(0x68377d,18,32),(0x1136e86,18,35),(0x13e1d189,18,41),(0x10239eee2,19,34),(0xecf4481,19,36),(0xc5d3cf,19,39),(0xa4c49b1,20,36),(0x1ed754,20,44),(0x2e3a85,21,44),(0x6801f958,22,34),(0x1fa652,22,44),(0x3c77d7,22,45),(0x1af1588,23,24),(0xd24372,23,25),(0x1b3b3eca4,23,34),(0x17bddb04,23,36),(0x11f995b,23,38),(0x717f7d,23,39),(0xab739e0,23,44),(0x3e1fca,23,45),(0x3a59f578,24,34),(0x201ee799,24,36),(0x23a3b8,24,38),(0x2ec17,24,45),(0x1ebdc1,25,38),(0x59df41,25,39),(0x2eb6c406,26,36),(0x1d86670,26,44),(0x1acd05a,27,44),(0xb22308d,28,34),(0xd90dcd64,28,36),(0x2d71d9,28,39),(0x27d5e,28,45),(0x2c8e28,29,39),(89072,29,45),(0x2f4846bc,30,34),(0x18a37d86b,30,36),(0xe6612,30,39),(0x2bc3edb,30,44),(0x25720b,31,39),(0x2bcc766,31,44),(0x591291d,32,34),(0x944ec,33,39),(0x1ab4893c,34,38),(0x210b5de9,34,40),(0x1afa96a6,34,42),(0x8691e6c,34,43),(0x1141459,34,45),(0xa43f989,35,36),(0x2de612,35,39),(0xdbb7e6,35,44),(0x8209b,35,45),(0x7fa2975,36,36),(0x56c05cd2,36,40),(0xee0cad,36,43),(0x315c382,36,44),(0x5a42d0,36,45),(0x71460f,38,44),(0x32aba2,39,39),(0x76a24d,39,40),(0x6b1c21,39,41),(0x54cd92,39,42),(0x9f00d,39,43),(0x35b4081,41,45),(0x4e05e3,43,44),(0x50ed97,45,45)]
def sqs : List (SquareTerm 13) := [(0x2a4fcea70,![0,0,0,0,0,0,0,1,0,0,0,0,0]),(0x11c7169d,![0,-1,1,0,0,0,0,0,0,0,0,0,0])]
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
end W22Vega13.C07.N0

namespace W22Vega13.C07
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C07

namespace W22Vega13.Dispatch2
theorem solve (c : Fin 32) (hi : c.val < 8) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits c.val) w) : SparseHalf w := by
  fin_cases c
  · exact CanonicalCaseTable.transfer 0 false C00.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 1 true C01.solve0 w hw hc
  · exact CrownDispatch.eight 0 w hw hc
  · exact CrownDispatch.eight 1 w hw hc
  · exact CanonicalCaseTable.transfer 4 true C04.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 5 true C05.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 6 true C06.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 7 true C07.solve0 w hw hc
  · exact False.elim ((by decide : ¬ (8 < 8)) hi)
  · exact False.elim ((by decide : ¬ (9 < 8)) hi)
  · exact False.elim ((by decide : ¬ (10 < 8)) hi)
  · exact False.elim ((by decide : ¬ (11 < 8)) hi)
  · exact False.elim ((by decide : ¬ (12 < 8)) hi)
  · exact False.elim ((by decide : ¬ (13 < 8)) hi)
  · exact False.elim ((by decide : ¬ (14 < 8)) hi)
  · exact False.elim ((by decide : ¬ (15 < 8)) hi)
  · exact False.elim ((by decide : ¬ (16 < 8)) hi)
  · exact False.elim ((by decide : ¬ (17 < 8)) hi)
  · exact False.elim ((by decide : ¬ (18 < 8)) hi)
  · exact False.elim ((by decide : ¬ (19 < 8)) hi)
  · exact False.elim ((by decide : ¬ (20 < 8)) hi)
  · exact False.elim ((by decide : ¬ (21 < 8)) hi)
  · exact False.elim ((by decide : ¬ (22 < 8)) hi)
  · exact False.elim ((by decide : ¬ (23 < 8)) hi)
  · exact False.elim ((by decide : ¬ (24 < 8)) hi)
  · exact False.elim ((by decide : ¬ (25 < 8)) hi)
  · exact False.elim ((by decide : ¬ (26 < 8)) hi)
  · exact False.elim ((by decide : ¬ (27 < 8)) hi)
  · exact False.elim ((by decide : ¬ (28 < 8)) hi)
  · exact False.elim ((by decide : ¬ (29 < 8)) hi)
  · exact False.elim ((by decide : ¬ (30 < 8)) hi)
  · exact False.elim ((by decide : ¬ (31 < 8)) hi)
end W22Vega13.Dispatch2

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
theorem pair1 (w : Vertex → ℝ) : pairMass w 1 = w (p 0) + w (p 4) := by
  change (∑ z ∈ ({p 4, p 0} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 4 ∉ ({p 0} : Finset Vertex)), Finset.sum_singleton]
  exact add_comm _ _
theorem child2 (solve : ∀ c : Fin 32, c.val < 8 → SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 := by
  intro w h0 h1 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => c.val < 8) solve w hw
    apply stratum2
    · rw [reconstruct]
      simp only [chosen, pair0, decide_eq_false (not_le.mpr h0)]
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_false (not_le.mpr h1)]
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13.ChildRouter

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H2 :=
  W22Vega13.ChildRouter.child2 W22Vega13.Dispatch2.solve

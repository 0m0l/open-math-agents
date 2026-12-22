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

namespace W22Vega13.C08
open QuadraticCertificate FlatCases
def t0 := roots 8 true
def l0 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,-1,1,1,-1,1,-1,1,1,-1,1,1,-1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l4 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![-1,-1,1,1,1,1,-1,-1,1,-1,-1,-1,1]
def t13 := AffineClosure.positive t9 l9
def t14 := AffineClosure.negative t9 l9
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l12 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,-1,1,1,1,-1]
def t15 := AffineClosure.positive t12 l12
def t16 := AffineClosure.negative t12 l12
end W22Vega13.C08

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

namespace W22Vega13.C08.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 22 → CachedRows.Data := ![⟨2,0x1f2e25c0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x12d90db5,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012c02]⟩,⟨2,0x6eb3452,0x210110101100,[.raw 2 0x3dd775f 6 0x12e02012c02]⟩,⟨240,0x1aabb9f,0x1000410131120,[.raw 5 0x7b5ad63d8f639ed6 18 0x282c2825101e0d1d1019101410100e031d02,.raw 8 0x19e6e6be4619e619fa1919e6e6 38 0x3c2d3c2c03264b2501b424782306193418060f7807021514253c230820211d040e100d14030e,.raw 9 0xf88643269ac7c431f0f87c3e2190c 18 0x3c240418043c240c1d0c1b08180c140c120c]⟩,⟨153560,0x591e889,0x1701600541302,[.raw 18 0x1cc69a0d868361a5e25724ba41de978969385846b3d0ce2cd1a5e26bd09 60 0x698e32d39b92a50e12814b688250682a824038ba82240f61d26e0194b801403888e1205154fbf2e01c02b019a882322d01d2ed01b27ee194eb60e0e,.raw 17 0xe1948a15450a9c3286980974e748d06dd4b50273cc6490b5969acb4 55 0x381942d60f02c55eb2a6bbe2611a4d92502b88e240eecb22201d8be1d01a3cc1873a81105157e8c251ee81f0aca1944a20e02c798060a,.raw 19 0x3ed4082580fb50209603ed407da8104b01f6a066a987da80fb5020960412c0 50 0x25c02d0202d1c02e0ca6d82501b3f82106a9e82005a2e81d01b3f81a05a2e81906a9e81801878013049be80f07b0e80d0917,.raw 19 0x3f54c7ea9904039faa63f54c8201cfd53326923f54c7ea990403a08073f54c 50 0xada120206c7e42b0ff7bc2a09afd82904b2ada0270bacdfc8235ddcf0201c8f881a41cde81841cde813018494961202c515,.raw 19 0x3aca4846790b7e95e026047c80ce508cf1d6523fbb475949019ca16fd4233c 31 0xfe8181fd01423f61203e1a0090806c8bc2423f61d23f61b148e1804a6140a,.raw 16 0x16e7e919e91916e7e919e91916e7e91916e7e919e91916e716e7 14 0x1d2992c068ba60b0401d2992e02]⟩,⟨64800,0x6a58d48,0x8117651040312,[.raw 17 0x10db06ab8355c21b60d5706ab8391c1fd610db06ab84a74271a1e190 47 0xf802e03b02810c01f0616f02b18e02a0383c0251e802117e01f1e80170188a0162be0134ee0120de0111e800e0517,.raw 16 0x77a5369b3245b1bbdb055b85279bb1c5fb7bdb05db05279b279b 53 0x1c902e04ab2d03902a54b0256bc0245f802310c02046800e56a0061217e52d38a0251e802211a02016c01d38a0180ba01133a00910,.raw 16 0xca5b4685b5434685ca5bb5434685ca5b4685ca5bb543316d4685 38 0x183eb2e6edf2c04ed290afc2602929c253d961d3d961908b81008b80e120183eb2d08b81204,.diag 54240,.raw 15 0x5950b2a06822ca8595034116542ca85950b2a06820d045950 21 0x1fd902419a81d19a81b19a81819a8140a19a81202,.diag 18880,.raw 14 0x3590d640a70d640a7029c359029c359029c0a70d643590 12 0x2b902d03a4800c042b902c02]⟩,⟨67000,0x1560246,0x7601501413002,[.raw 17 0xe78074a1426a6e0d45e9683f3b9e01cf00dc2c6e165255692abe1e4 56 0x380280baa250291ea245a170cfb120a11ca2e0cfb2b33b12a3088280ebfee250ad9922307841d7aca1b0181ce160298ee0e10aa9e090a17,.diag 30280,.raw 16 0x55dd48c7be8d55dda05bcba34a89f52955dd8a358a35cba355dd 39 0x28c2b02cf2a01af942303c222059e201a961214f8110e028c2975e3273cb22316d422059e190a,.raw 17 0xffd278be45114ba7ddd8a8478bc5f1ffa4f17c7fe9423c6288af17c 34 0x5de1d0aa21b0aa2180df51201f594090a0380a62408971d03d31b03d3180df5140a,.raw 17 0xcccae9414ccd999953336999b3332a666cccca999b4ccd99994ccca 13 0x66b62c020285dc2e019fa62c04,.raw 17 0x1f8e3866abccae19aaf32b7995c3355e6570cd57995bccae19ab0cd5 13 0x19d52d0201ec872d0285dc2c04]⟩,⟨2840,0x23caf77,0x8716051040312,[.raw 13 0xffb77fbbfdff6eff77fbbfdff6ffb77fc71638ba17 33 0x472801fc1f050510d22b0c9a2a7ce72544da1f5ea61616981331f6121698114111,.raw 12 0x85245445488eca671e324baad40ca6ca6324324 54 0x602a10f02508ae2412902304b02002b41f019a1d0ed80e0bf006051306822d0aee2503d6240bf02204a82003ce1d0dc01802b4110511,.raw 10 0x31cc7056c731c15b1cc731cc705615b1c 23 0x472a029c290def2702e32645ab2505c60d050d018e1202,.diag 2126,.diag 1202,.raw 13 0x1098d403da2130f687b44261ed10987b43da2131098 11 0x1982e0201982c13e80b04,.raw 11 0x78b53b58d4ed63ac6a76b1a9dac758d4ea9d 14 0x2e32c0caa0c0404f72d02942c04]⟩,⟨3260,0x461f1fd,0x7601501413002,[.raw 13 0xe7286547627e88f07c03ef1ce4d1e68f4c8a8d9b24 47 0x142801aa250b82244218361736120c05a32e01da2a01ac2833e12521fe2304d81d028e1608f40e1fd20902ac030515,.diag 1670,.raw 12 0x6ec4949806ec778bd8598d686ec836836bd86ec 37 0x212b5d2a1cf4230a942204d82007a21202ca11050f022904f62702a22302d42278192e0d0c,.raw 13 0x100e7624241271b808483b1201d00e8074242120ec4 20 0x421b5c120b8c090612a4245c1d1a1b5c185c140a,.raw 13 0x1005e5bbfee00affb7fdc015ff70057fdbfee00b005 9 0x52e02052c19b20b04,.raw 13 0x18ed6c2c9edb0b27b93db6164f6d8593dc9edb0ad85 14 0x1aa2d06a52c040bb42d06b92c04]⟩,⟨1680,0x370b2fa,0x1908706541302,[.raw 12 0x6c56d46d46d43056c577654e935926a9daacbd8 56 0x26d62e02f72d09a42a0980284ab5250194ea244592221de21d0ea61810d2170ea6140fbc123219062805822502ac23031d01870e01a2060c,.raw 11 0x313ab9573263c7ad7930bf25f11d1ef2664c 38 0x4d82d01872c1b2a30260ba02503c22404ba2303e022062001ba1102152d1d781b3019510e08,.raw 12 0x934934934934934934934934d5c6cc6cc6cc6cc 23 0x2b42502542601e02106c81d01e01a06c81906c80f050d,.raw 12 0x7aa8d67aa8d67aa7aa8d6e3a85672a72a856856 41 0x1962d40250405ee2e1b2a05a32716a22303ea2201ac20028e1c2c1a038e1903d81362110196090519,.diag 378,.raw 12 0x7887888b4788e188b47887887887888b48b4788 17 0x3c120206c824541d541b5418541418120c,.diag 540,.raw 10 0x7ae1b861eb86e187ae187ae1b861e87a 11 0x3862c07840b0403862e02]⟩,⟨37310,0x527e937,0x7600105411302,[.raw 16 0x6d07640b640b92c347a06d0792c3509cab1e56aa7315c789c789 57 0x288922e02c7842d5f2b1afe2a1afe2804e5d62507b62119941b07b6160182e8121a8b0e7de40b58d60a071b34e3250f8c1d12d8190baf0e08,.raw 16 0xa479ad75ad75e5bf4632a8f7ad753d363f2a3aaca8f7ad75ad75 44 0x8fe2d02eb2a0191df2501f39024018bc42336da203aa61803cc1102110d2a01e61d01e61b29a70e70ca090a,.raw 17 0xec41785fc51cde693066387fabdf1f3042efc5816fc279ded9af6cd 54 0x1a912c03c22501e61802e81201821102e8100c07ab2a019ba3271c902402eee62302aede223e8e2010f01c1fc61928a01704fe120415,.diag 13260,.raw 16 0x9419fda56be794196be76be794196be794196be76be794199419 12 0x28992e0228992c01d38c0b04,.raw 15 0x770511f7dc1447df705ee0a23efb8288fbee0bdc1447d88fb 11 0x6e852c47b40c046e852d02]⟩,⟨1310,0x18342ac,0x1601540111302,[.raw 10 0x9ab7adec42dec1b10269441a234c4310 35 0x2b62d01b42c112a152804f625322402b6233222081d341214221d5c1b0a1901a00708,.raw 11 0x4668cd19a3309c8cd6e9703126256eadd5ba 45 0x4bf2e04bf2d3f2a34260dbd2508fe2404a622322003cc1d03fe1801e611051701aa2502a22301880e02d40608,.diag 130,.raw 12 0x7348888884bec527de8887347de7347de888888 18 0x22182214221204f6090807ca24221d221b06,.raw 9 0x3de1f0c7bc3e18f7863de1f0c7a3d 11 0x1c32c07980b0401c32e02]⟩,⟨720,0x67a77e3,0x9817610504312,[.raw 10 0x1eb7acddbe5eb376f97af7b57c5b9dffd 36 0x5a32e05a32d202a212808fe25028e0e050d0d2a0c28058a25028e1d028e19028e12050d,.raw 11 0x3fc7f8ff2033fc7f9019fe4067f9b31fe406 26 0x21002012b012a322514200a1b14180a150a11140e1a96020515,.diag 140,.raw 9 0x16cb617ad96c2f7bad96cb6380bcea 38 0x4b2e4b2d172b1c2a142909fb2701962416a2230c8e2214203c1d50190a191c121a1101820606,.raw 8 0xc8c814c8c814c8c8c8c81414c8 15 0x2e824241d241b241824140a241202,.diag 130,.raw 9 0x33e6f3467cde68cf9a33e6f346633 11 0x1cd2c02b60b0401cd2e02,.diag 410]⟩,⟨39600,0x536cf59,0x9810716504312,[.raw 16 0x862f862f4e53bf9b87bf4e53bf9b87bf9a7f29373f49af01fbc3 42 0x37ee2e37ee2d0397285ec425501016fc0e0c082b03f22a53283acc2516ac1d501c16ac19501716ac1212,.raw 16 0x5d285d285d2886908adc5d2886908adcb4448adcf7d85d288690 32 0x10c81012a40e0401d42b04ae2a02c4266cfe2512a42012a41852e80952e80610,.diag 24200,.raw 15 0x4e0d9c1afc0e706ce0d7e073836706ce0d9c1b3834d3e9a7d 50 0xeb82a04902902932802e8f82701cea02502b5b0240887a02302b5b02229a01d14d01c3df01966a212071901bb2606821104,.diag 2200,.raw 14 0x2e9cba70a16dcd2e9c285ae9cba72e9cba70a16285ae9c 24 0x1a3a4240ece1d0ece1b0ece180ece140a0ece1211980904,.raw 17 0x117a2c1873a17a2f44e85e742f45e89d0bd17a2742f3a17a2f4517a2 12 0x2fa22e022fa22c01d6ec0b04,.raw 15 0x75b61495d6d852575b6eb6c292badb0a4aeb6dd6d85250a4a 11 0x6bb62c5ec40c046bb62d02]⟩,⟨34100,0x1c4caae,0x9810716504312,[.raw 15 0x3a5c49c093827884f1049c13c42788648c9ba09381d2e7a80 53 0x6bb62e03f22b0de82a0e882802dfc82529b41054b00e050f6bb62d202b04b22a01d2f8252afc1d29b41c2afc1929b4172afc120513,.raw 16 0x77387738773877388d2c773877388d2c8d2c8d2cfc6c77387738 38 0x8e40e0208e42b1ede2a03b7882707dbf22503e2fc2003e2fc1857e81357e81279e5ec024b13,.diag 320,.raw 14 0x32a6ca98407ca9b2a6101f2a6ca9b2a6ca98407101f2a6 37 0x12d32a0ad42903d29b270ad426028ab42507a4b623038fce224ff6204ff6190a1312d31202,.diag 11120,.raw 15 0x48fa91f4ca27a3548fa651323ea47d48fa91f4ca25944c8fa 24 0x1b0d22408fd1d08fd1b08fd1808fd140a08fd1256f00904,.raw 16 0x9554eaf46aac95546aac6aac95546aac95546aac6aac95549554 15 0x2ad42e09ec0b042ad42c01aba00b04,.raw 15 0x60123fdd8048ff76012c0247fbb0091feec0258048ff71fee 12 0x40922c018a900c0440922d02]⟩,⟨2,0xf649ae,0x1201001010011,[.raw 2 0x1f7ddf5 6 0x12c02012e02]⟩,⟨540,0x51447d2,0x8706105411302,[.raw 9 0x8944a25ee8944bdd13fb8fa26cbfb 38 0x8cc2e08cc2d4a2b622a0128192502f21f02f21606aa1203b80e14150328018225161d161908,.raw 10 0x2bdaf6bdeb537af6bd4dca1286bdaf6bd 21 0x1872501f0247823362036180a032a4e0e01f00906,.raw 10 0x1ba6ea646e9ce991bafa9ba73a64941ba 31 0xa2c1e12040d2b1e2a112908b3270f2514c62301a4201c1a0188185a130a15,.diag 260,.diag 20,.raw 10 0x255f1dab955ab6ae556ae556adab95655 10 0x552e0201b92e028e2c04,.raw 9 0x1b923ee48fb9dc91f7247dcee48e47 10 0x552d028e2c0401b92d02]⟩,⟨1600,0xa034387,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 42 0xa2601fa25069b2403f423019f1803f40c03f4070e112603a92508c22304861d300e01aa0d01f003020f,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 21 0x1cd243d18040395243d1d3d1b3d143d1202fc080c,.diag 100]⟩,⟨600,0x4aa8723,0x8716015040312,[.raw 11 0x3d57aaf55eabee7aaf55f73ee7dd1ae35e2d 40 0x328050e0403e32b039e2a25d9250f9e2414bc1f03861c03861a14bc16039a130e8812039a114e17,.raw 10 0x23a691a45cb4d69172d36b7d37661e078 36 0x192e022a7d253223141d141b14194b0e1001962d012a4b25642464225a205a183c110211,.raw 8 0xbcbc26bcbc26bcbcbcbc2626bc 17 0x32a0c294b270f2602f7251e0d0c1e1202,.diag 350,.diag 350,.raw 9 0x6acb658d596cb1ab2c6acb658d46a 11 0x1962c02ac0b0401962e02,.raw 10 0x377b851fb851f47ee147ee147d1fb86e1 10 0x1e12d024b2d02ac2c04]⟩,⟨2160,0x1d3c40f,0x7600105411302,[.raw 11 0x46a690d230c28aa15861d64ba1b88eb0c618 42 0xaf82e11982d01882a0190282a982503902303c21d05d01203c20e06a00b0515361d201b019019260e08,.raw 12 0x69ca20a20a8e4d085ea2014c5de41cb2ecf0cf0 35 0x1e12d072a01b42504b02405da237e2001d8185a111002e8255a1d5a1b02900e6e090a,.raw 13 0xfc97e4c0de456dd581bbf2714efc981bc0ddf92fc9 41 0x372c04e22404652a042909fb276ad223282001fa1e01d21d07f21c02a21a07ca1801fa14049c130a19,.diag 720,.raw 12 0x968f08698968698698968698968698698968968 11 0x2e82e0205d02e08b82c04,.raw 12 0xc013ffc013ffc01c013ffc013ffc01c013ff3ff 10 0x8812c6e0c0408812d02]⟩,⟨29880,0x7e2e7d,0x8117651040312,[.raw 17 0x10c2878b83c5c21850f17078b8430a1e2e10c2878b83dba2234180e0 50 0x1adc2e1c2804028b982c23a62b2fb22a19af2807f2df2501b0be1f6af01d6af01701b0be166af01501b0be120496b00c1419,.raw 16 0x80cc5aac50d4947c99f476f43ff4a0fcb4aca0fca0fc66146614 47 0x9ec2e09ec2d01b42a24c82513d82402e8230fa02020d00e499006121adc2535b82202982007f01d19a81803f8110c,.raw 15 0x67f56d170755b45e7f583aada2f3fab68bcfeb9fd4835906b 35 0x1f7892e38b92c0dbb290fdc2604c7cc2562ea1d62ea194ca00d051131b52d0fa01104,.diag 21920,.raw 12 0x5f8d00788d00d00080d005f8d005f8080788d00 26 0x74dc2408ee1d0bd61b0bd6180bd61409be120c02e81d02981204,.diag 8240,.raw 12 0xf7b5fda035fda03a035fda035fda03a035fd5fd 15 0x4832c01d6ba0c0409bf2d05bc2c04]⟩,⟨376800,0x29a8393,0x8117651040312,[.raw 20 0x85a206bda06bda085a206bda06bda079220785a085a206bda0928609fce0d5200 63 0x1d4c02e18e02850801f0602c6c82d0ef8c02c01bae82b02ca802a2ccaa02503f7e0210182d01d04fab01709c7e0160182d0154bd01304b8e0124bd011091b,.raw 19 0x43690540a0a814282685f5706d0a072f4296b86c3b0beae17d5c0e5e81cbd0 61 0x1cea02e18d02a04eae025039cc0240396a02350802002d6c00e06c5c0061001cea02d0fb026039cc02503a980220de02001a5801d0282e01852c01110,.raw 18 0x33371654be38a9654bf33718e2a5952fccdc5952fccdc638a92699d952f 41 0x39ea12e01a3bd2c2aa72944f4260dbad425028a821d028a821964a81064a80e12039ea12d64a81204,.diag 0x4f7e0,.raw 17 0x19330c99808ce326619330119c64cc326619330c99808ce046719330 26 0xbbff0240193981d0193981b01939818019398140a0193981202,.diag 0x1bee0,.raw 17 0x1889f4ce0d98fd3383663fb31fa6706cc7e99c1b31fd98fd338299c1 17 0x1ccbf2c13a2820c0401eeef2d22b02c04]⟩]
def pts : List (ProductTerm t7.length) := [(0x4d0bf62,3,43),(0x9b8a5f8,6,9),(0x3f2689,6,40),(0xf171f4a9,6,46),(0x5bf86183,7,35),(0x6ebcca00,9,36),(0x4d9a9bfe,9,45),(0x4c790d,13,40),(0x1baec57f,14,37),(0x168051c6,15,37),(0x21fb9853,16,37),(0x15c2ee,18,37),(0x290c3b7,24,32),(0x76755c55,24,35),(0x2cb55ec7,24,45),(0x116cc97b,27,45),(0x1092089,29,40),(0x1ee2c2,30,40),(0x62929b54,31,35),(0x34eed28,32,37),(0x1b1619f,32,40),(0xa170313e,35,36),(0x6942f995,35,44),(0xeee78fd3,36,37),(0x17270e1,36,40),(0x4e097fce,36,46),(0x604a3e7,37,38),(0x43e12b9,37,40),(0xc1b08087,37,44),(0x1247af,38,40),(0x1096ca,40,44),(0x16b2ae9,43,44),(0xb9948437,45,46),(0x70766,3,42),(0x3b3e84e,6,29),(0x5af8384,6,34),(0x75eef5,14,46),(0x11609ce,18,25),(0x4a2566,20,45),(0x7ce21c,25,37),(0x674584,27,32),(0x232c4c,28,36),(0x554b264,31,37),(0x35408c,32,44),(0x2a2af653,37,37),(0x39a6f940,37,46)]
def sqs : List (SquareTerm 13) := [(4141,![43,97,-83,-17,-59,256,-13,-11,-145,-73,-210,-10,188]),(4192,![154,81,33,23,-256,52,89,68,-66,-169,149,132,-219]),(10709,![59,-132,-222,18,256,-21,-45,-64,-31,-143,-37,89,175]),(0x14e54ea,![3,-3,0,4,-1,1,-9,14,-12,5,4,-16,12]),(33609,![45,173,68,7,-232,-110,-15,57,80,-118,256,50,-140]),(0x72205,![15,-47,-35,-3,56,-37,30,-35,34,-37,16,64,-48]),(43133,![23,110,66,36,-231,64,65,51,50,-96,136,3,-256]),(11905,![94,91,-148,-115,59,-49,256,-166,13,184,-82,38,-149]),(82048,![9,13,-41,1,6,64,-30,-15,-11,3,-28,-32,36]),(0xa29bf,![39,12,-29,-50,21,-6,42,-7,-64,19,-31,48,-9]),(0xb68cb,![7,0,15,23,-49,29,-34,31,13,-64,35,8,-22]),(0x855ad6,![1,-7,-14,-1,16,9,0,-4,-7,1,-13,6,5]),(2059,![22,19,29,6,-142,250,-158,82,-20,10,-82,-256,219]),(3920,![17,143,-31,59,-157,26,62,-141,256,-70,109,-29,-184]),(0xf60af6,![0,1,1,0,-3,3,-2,2,-2,-4,0,2,1]),(23914,![45,103,195,24,-256,-107,67,238,-232,-16,158,105,-102]),(0x11053a,![31,7,-17,-25,8,-2,-11,25,-61,60,-15,-55,64]),(52441,![33,-59,-81,-109,172,-64,62,-9,-178,-59,-61,256,9]),(18194,![74,-83,-101,11,142,-256,-48,69,7,-43,188,-28,119]),(0x88fee,![33,37,5,-5,-64,-3,-3,9,19,-32,55,-9,-28]),(20239,![107,59,-54,-27,-78,162,-166,139,-245,-29,-34,-113,256]),(2454,![236,167,-164,-232,64,-88,208,-102,-256,46,-63,194,-93]),(1938,![113,139,256,205,151,-180,-192,-115,-191,-213,-165,-126,-189])]
def scale : ℕ := 0x81390a37d5ae22fe5484e362ac364ca5be8cb5843000
def width : ℕ := 227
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
end W22Vega13.C08.N7

namespace W22Vega13.C08.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x93bfe94,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x528749b,0x2010110101100,[.raw 2 0x3dd775f 6 0x12d02012c02]⟩,⟨3300,0x1c877f7,0x9110810765432,[.raw 12 0x83e83e83e83ef4683ebc2bc27767764ba4babc2 26 0x82a1e2809b02507842202e80e0a162a07842401b41c01b41708,.raw 13 0x1023811c08e303023811c606047023762bb17753023 21 0x1af254610040a942c08e527461e461d461946140c,.raw 13 0x105882c41620b118482c4162308fb87dc6f51de0e8c 34 0x22801e6253c0e06082a3c20101e0c1d48180c15041410110c0f100e280414800218,.diag 1150,.raw 11 0x1a334668cd19a334668cd1e5dcbb9772ee5d 20 0x2126582102ca1d581a02ca1902ca0f0c04dd2502,.raw 12 0x8b48b462a8b488262a8b4c06a44a447ba49a724 48 0xfd02e242b2d2a242919271198240dd62368a622018c2010aa1e03b81c04c4190a8a150a1b03c2235020501801821208,.raw 12 0x8f08f0698c748f06988f08f08f08f06986988f0 18 0x10b424781d781b781878140a781207840904,.raw 12 0xe7218e670990670670990670990670670990990 17 0x3902d09e20c10820b0608812e04f12d04]⟩,⟨12000,0xeef452,0x8701601514032,[.raw 15 0x3a2688cf13f627eae23744d119dd133d918e14f89e47f69ce 44 0x612b01842a29282dda243c1b08d6183c12020f02cd2a02d02849d1252cc42308d61d3c1608f40e4ef4030211,.raw 11 0x4a0941282504a094128257b6f6dedbdb7b6 26 0xfd02c089a2506a01e06a01d06a01906a01406a0100e07b62502,.diag 725,.raw 14 0x1829599eb7f61d21d4b505667e3e587487521d4b631874 36 0x302b3c2a4b2418832369200f1804d81203e011103029158c2713ab23048d220f1d69190c,.raw 15 0x414a706b0fb5ac964729a04e0d60a535928295340a1f6b835 23 0x4d81d01871804d812062ef02404d81b03d11804d81408,.diag 8400,.raw 15 0x678d8ea71af5ca1c6bd8d7ae50e35eb9438d7b1af5ca1b943 16 0xe882e4b2d042ea52d20e82c1c900b06]⟩,⟨5040,0x380833a,0x8706504111302,[.raw 12 0x76aa53a53a26459a53a53d9184b79745950d9f9 53 0xba52d08bd2c02a02a02a028509425121d1218121401a21206ba0e4986080417028528092677c4235a1e03c21d07b61b11ca070a0f,.raw 13 0xaffa1bd0de86eb6da1bd0dc46a82f417e8c7463a31 44 0x17862e17862d2b2a01ac2618ce252e8c242e8c232e8c2208ae2008ae18099c11051705fd2503d81b03c20e06,.diag 1440,.raw 14 0x1e0878222f478231b88bd1e087821e0878222f48bd1e08 20 0x1fc120213d82401fc1d01fc1b01fc1801fc140a,.diag 1485,.diag 765,.raw 14 0x3167892605a7e9a05a8169fa68169fa6816a05a7e99fa6 19 0x5a32e03ef2d020523c12d228d2c0ac60b0207]⟩,⟨702,0x20aa1bd,0x6115041030211,[.raw 10 0x1e54350d86ebd79471adf29af6bd5e579 48 0x5a32d7b2a1b26158c2505ee2308b820028e1f028e1111e80e1ebc061915039525028e24068c2236206c1d02fa18050d,.raw 9 0x1b09428a51b05148b6d28d86c0341a 39 0x462b01f4290d8b2701d82636f1250c8e231e1e05a81d1e1908900d19b2071917442d0622361106,.diag 486,.diag 270,.raw 9 0x1ca363ca1cf279439e50e793ca1d0e 16 0xe2d03e60c01a20b06512e5e2d1b2c06]⟩,⟨19000,0xe761fb,0x8010710651432,[.raw 14 0x108751a9cd061358ed63b546a82cfd69542950a82cfd69 50 0x4dde2d15d52a0bde2802cc9d251f8c1f0fc61840d81240d80e03f0be030a1301be2b08b32707e32307e322038e1d01c7190c,.raw 15 0x20e86c0138e1b004e389c70d80271c36009c7138e35903600 35 0x158c2e189c2c08b8100607e82c2aca270ac625049c1e049c1d049c19158c0b158c0910,.raw 16 0x8a288a288a288a288a288a288a288a2868f468f4d078864068f4 43 0x19628219a25043acc2e0ec92a0cca260284df253acc23089a2017b81e17b81d1fd21817b81013f60e0417,.raw 12 0xc4cc4c18ec4cc4c18ec4cc4cc4cc4c18e18ec4c 40 0x22972706b92601a9f62503c21e43fc1d40ba1903c21803c21543fc0f0dd60e03c20d041704a61202,.raw 15 0x511c9090bf7a232e0ad71652122eec407d80fb01f5409c07d 40 0x18b52703f42551ff2307e322058b1d01c71903900d0e7d2a19b72409f123038f2006d31809e2120c,.raw 13 0x1475cb31b632cd9660f3e59a8eb966a3a879cdb1966 23 0x4a9c2405b91d07b61b07b61807b6140a01fd1d07b61204,.raw 15 0x6fa8b52095c2d4825704ae16a412b85a904ae095c2d485a90 11 0x35902d02158c2d4a9c2c04]⟩,⟨23800,0x1e6922b,0x8117615040312,[.raw 16 0x7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f7a5f93f593f5d757 33 0x18328021baa2b15822a01e9b325019cbe1f019cbe1627d8134d8e1227d8110d11,.raw 15 0x3cf573aa9de5c6deadb4ef2e36f56de8e7d5b7ab6c5f78bef 54 0x5e2b7b2a12ae271ac825039023321d01a01b32191aaa0e1203902e1a2a058a27099725089a24089a220ff8200ff81802841207ac1114,.raw 13 0x194cca6083b29994c107653329994cca6083841d94c 20 0x4d329179f2704d326749b2509a60e0a09a61202,.diag 12300,.raw 10 0x2f0bc098bc2f0262f0bc2f0bc098262f0 22 0x5cfc2409a61d09a61b09a61809a61408ae120c781202,.diag 12300,.raw 15 0x6cec2628fc1a07d3f067e0d03e9f8340fa7e0cfc1a07d40fa 17 0x1fa2d5e920c5be60b062df32e2bf92d04]⟩,⟨12600,0x33296dd,0x7006500141302,[.raw 13 0xd6fb1cd8e5adf639f81d8e5aded6fb1ca7ad3d7639 40 0x4b2e4b2d572b01a22a0c2817b8250196221e1c03a41606e6121e0e10b40a183f2803c21f11ca0706,.raw 14 0x16cabd9af669a70a7c9a732225038a7c29f3bb4cbab2ea 50 0x13ab2e2bf92d02a92644c72557f2243cc62209ec1d17f41811ca1104132f2a0ca72519b22303c22006aa1b09d80e05bc060e,.raw 15 0x39d98c4ee766313b9d973b31bbdc88f75f73b2e766313c627 43 0xca72d01c82204018abd2541ee2033821d08a41a28c61937b2180cd41310c80f44860d6cfe0b3fa4070717,.raw 15 0x3b1476291d89d8a6c4c8ec4ec51d8a3b1476291d8a3b13b14 20 0x4f61202319c2404f61d04f61b04f61804f6140a,.diag 5400,.raw 15 0x6f7683850709f1f41c28384f8fa0e13e3e83850709f1f3e3e 14 0x3c22e02319c2d2dda2c07840b06]⟩,⟨1600,0x1dd62eb,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 45 0x1fa2d01fa2c0a2601fa25069b2403f423019f1803f40710112603a92508c22304861d300e01aa0d01f003020f,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 20 0x1cd243d180404d324501d501b1318501450120c,.diag 100]⟩,⟨550,0x17b0da4,0x8701605411302,[.raw 10 0x12f96e5b96d2f96e5b4bd2f4bf23c8f23 31 0x4b2e4b2d012a082864250196240196221e1210012a64250196233c1b1e0e0a,.raw 9 0x140a0502810ea05021d0e871e0f140 31 0xa2e502c0e2a50270d2602e3250a230820041e041d0c1804101804280a0e04,.raw 10 0x1c47125a711c4969c4fa9c47125a969c4 27 0x1e1202032b092a062902ac27142506962334200e1a26181e130315,.diag 200,.raw 11 0x3ec7d90794761283cfb1f63ec7d907a0f3ec 18 0xa1202de090403c2240a1d0a1b0a180a140a,.diag 150,.raw 10 0x3f48ca008020080200802008020080200 11 0x192e192d0403f40c320b04]⟩]
def pts : List (ProductTerm t8.length) := [(0x129c95d,3,43),(0x26e6586,7,18),(0xa4446a,7,45),(0xe38faad,7,46),(0x3e12a2a7,9,36),(0x61ab9c8d,9,45),(0x2ba5b9a6,9,46),(0x716581d,11,32),(0x74f489c9,11,35),(0x22ac17c,11,43),(0x43f377a,11,46),(0x8b8c101,14,37),(0x56f034d,16,37),(0x4645bc3,24,34),(0x210d03dd,24,35),(0x2ac548a,24,37),(0xa9fd6d3,24,45),(0xd18c01f,24,46),(0x12859ab,27,35),(0x267ef8,29,40),(0xc4ae9d9,31,35),(0x1107474,31,37),(0x25c726,34,40),(0x251e876c,34,45),(0x469d316b,34,46),(0x10541c83,35,36),(0x15cccd8,35,40),(0x4b0dda45,35,44),(0x9698fee,36,37),(0xcf0442,37,38),(0x175caec,37,40),(0x2081c784,37,44),(0x2603dcc3,37,46),(0x1bc9ef,38,40),(0x45a380,38,46),(0x81e8e,40,41),(0x54bbe,40,42),(0x252713c,40,46),(0x4500d4,3,29),(0xf280f41,3,34),(0x922091,3,38),(0xaebbaf,7,32),(0x2342a5c,7,35),(0x12758c4f,8,37),(0x2e7d792,11,25),(0x24b0b5b3,12,37),(0x69ae3,13,40),(0x1609053,14,35),(0x6d86de,14,45),(2610,16,38),(22552,16,40),(0x15b9e4,18,34),(0x7643bf0,18,37),(0xcbe31,18,43),(0xd37ac1,20,45),(0x1d67d8,27,32),(0x15e97f5,27,45),(0x1c8afd,29,38),(0x8338d,30,32),(9219,38,38),(0x2cce8d,39,40),(0xb465f9,45,45)]
def sqs : List (SquareTerm 13) := [(0x1a0bda,![3,1,0,1,-4,0,-1,3,-2,2,3,-3,1]),(357,![200,66,13,84,-256,-31,-38,196,-134,101,163,-191,41]),(4392,![112,224,-45,-38,-256,-55,-110,94,126,-22,225,-232,-30]),(0x32ff2d,![4,2,6,-2,-10,-5,-4,14,-10,4,11,-16,8]),(0x8e8044a,![1,1,-2,-3,2,-2,3,-1,-2,4,-2,-1,1]),(12308,![104,20,-110,20,-21,21,-124,178,-208,-68,3,-41,256]),(28084,![27,-184,-186,24,256,-2,-33,-77,61,-53,-71,71,28]),(0x1fc1fca,![1,0,-1,2,-2,1,-1,1,2,-4,3,1,-2]),(0x2f4614,![6,4,-1,0,-7,-5,9,-1,-1,-8,8,16,-10]),(0xaf8e0,![7,10,-11,-11,9,-10,16,-11,-9,16,-7,-2,0]),(0xb178c,![6,4,4,3,-16,0,10,0,9,-7,8,-4,-13]),(0x28d45fd,![1,2,0,0,-3,0,2,-2,4,0,1,0,-4]),(0x1b6b0,![12,11,11,27,-43,-12,-25,48,-24,-6,64,-36,9]),(0x2f9a5d,![2,0,-1,-1,1,-4,3,0,-2,0,2,2,-1]),(0x285bb,![35,62,-15,-54,-34,32,21,-2,-64,45,-34,-21,18]),(26134,![7,-2,-7,2,-1,14,-64,30,-7,-3,6,-37,61]),(65301,![35,6,-3,1,-33,-31,-10,8,37,-48,64,-8,-21]),(0xa4f30,![16,2,-14,-15,1,-8,12,3,-15,6,4,1,8])]
def scale : ℕ := 0x108665397a7f17b9000
def width : ℕ := 123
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
end W22Vega13.C08.N8

namespace W22Vega13.C08.N13
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t13
local instance : NeZero t13.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨2,0x207b0,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,50590,0x1101201010001,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,63176,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04012d02]⟩,⟨2,47532,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e022304012702]⟩,⟨142800,62766,0x6100101541302,[.raw 17 0x12caa1ecd4b2aa5954b16c96552e3625955253e58b64b2aa5955a07c 37 0x7b62e0cba2a0ce02802bee0250eec2231a61f2eaa1201e7d20b1009a22b31a6152eaa1406,.raw 17 0x198588a736bd9330b01b7ccc2c453993ddc1b7c4f776616330b19858 54 0x3aa962f45922e038aab2d09f42b1def2a16ed2605ead72502a5ae2401c89e207edc1e47b41b01e3f218031934ca1663e20e2e8c0a06,.raw 19 0x40be7817cf02f9e05f3c0be7817cf02f9e05f3e06277b0af05db60bb6bd857 37 0x2c32833c8250407c92a3baf294ac1260bb5d22562c6214bda1d62c61a4bda194bda100313,.raw 18 0x21cc962ac62ef3917fe1049917fd0f73cfda5d0077019e3a798e9e605bd 66 0x1ed52f1ed52e35db2d01d8280180c22402ddce23099c2028801e1ffa1201f6be061401902b01c62a299b2703d3ca2206a02010be1d0aee19158c1821ae150fee1414,.diag 10550]⟩,⟨18,44471,0x111011030211,[.raw 5 0x184211842318c6108 22 0x322d0228322703264b250196233c1b320e1911082f02,.raw 2 0x3575ff5 29 0x4b2d032b4b27462520215a203c1d201a3c195a183c0f780d4b19012f02]⟩,⟨1000,20620,0x110651040312,[.raw 12 0x79d79d79d79d79d79d79d79d79d79d79d95fd47 25 0x9260201af2d142a01291428048d2502de240a1f50160a1312,.raw 11 0x4907f4feb74490920fea484909216291c238 28 0x62a02ac2504d82402ac231e205a0e0c052a0e267d251e1804d8090a,.raw 11 0x5c754e9d553dc74eaa9ee3df9b8f334d6aa7 42 0x17d12d412b17b827552603f42507e82301962004a61b1e1a78160c8e0d04d8070b1903a92f192d052806,.diag 850,.raw 9 0x1006740391008033a00ce8040390ce 19 0x642e04d824281c281b28181e140c642d321404]⟩,⟨14,77691,0x1400100131200,[.raw 5 0xd6ce6d9cdad6ee73 17 0x32f060b04012a042664251e1b1e15190b,.raw 5 0xca528ca519a63294 31 0x42f0202de2d0e2b02de2708263c20261e261c261b261a3c1802940d018717,.diag 6]⟩,⟨73500,24403,0x1601500411302,[.raw 17 0xaf2b8ccec66755e56b7f58869c6675b31b1f477ccac667621a7982d 43 0x33962e06d32a0689280197e12511ca2203c21927881412cc121005b52b0183a02303c22027881f0ce80e0a,.raw 16 0x7588bb74bb7461068140afbcd410328a328a6cbebb74afbcafbc 61 0x2c2a22f01c4f02d10ff2c32c02a4acf260ddd842509d7ec227bfe1d01a69618019fb01549ea1103ada602091929822404d82017a41f1fbe0e319c060a,.raw 18 0x2003f8a50e29438a50e003f8a50e2943c7d6da6036980e14c18f715cf07 51 0x29822f04b7285a9e250635a92f5eab2d06c82a01d22902912818ce2701e5d82339b62213d8201bf21e0bbe19089a181bf2141a,.raw 17 0xcb807c4f444e96dfdd61a92de3e279c838f89e720e496f22274f89e 30 0x18ce2e089a1d1aa0141aa0120818ce270286c02412861d1aa01b1aa0180a,.diag 6300]⟩]
def pts : List (ProductTerm t13.length) := [(52383,3,43),(0x25f7e2,6,9),(49363,6,27),(0x26abfa,6,34),(30811,6,42),(0x23cb30,6,45),(0x48056,7,35),(0xb189a,11,36),(0x124860,11,37),(0x1912e5,12,37),(0x2174d,13,37),(12198,13,40),(0x1ab31,14,37),(4031,14,40),(12293,15,37),(8343,15,40),(62530,16,37),(1221,16,40),(2213,17,40),(31455,23,32),(0x19aa0,24,35),(0x1e789,24,47),(3193,26,40),(92060,31,35),(1117,33,40),(0x10f582,35,36),(0xaa8c7,35,37),(0x3f757,35,45),(0x985a2,35,46),(0xbbd84,36,37),(27075,36,38),(0xc3c25,36,45),(12692,37,38),(346,38,47),(4091,43,44),(34621,43,45),(41001,43,46),(0x3f10b,45,45),(61455,3,35),(42424,6,38),(34588,6,40),(20137,7,18),(30535,7,29),(16441,7,32),(75964,7,45),(48912,9,36),(0x3d04f,10,46),(24549,12,27),(3449,12,40),(50689,13,45),(2278,14,36),(94294,14,45),(55651,14,46),(46466,17,36),(419,18,38),(3479,18,43),(1178,19,40),(968,20,40),(10048,21,46),(3127,23,29),(10145,24,29),(1307,24,40),(3226,25,32),(33267,28,36),(1154,29,38),(45896,32,37),(39883,32,46),(8236,35,38),(11307,36,42),(82363,37,37),(605,38,44),(16540,38,45),(1737,40,47)]
def sqs : List (SquareTerm 13) := [(1799,![13,4,-1,4,-16,4,-10,12,4,6,-1,-12,7]),(10733,![2,1,-3,-7,7,1,-10,1,-11,14,-7,-12,16]),(226,![7,-20,10,-36,17,21,-12,6,-55,-64,10,63,10]),(181,![43,12,-5,-45,10,-55,54,-6,-63,64,-7,10,18]),(3310,![2,-1,1,4,-5,14,-10,10,-16,7,-1,-14,12]),(1271,![6,-8,12,6,-8,0,11,-3,6,14,-3,-16,-1]),(5357,![4,0,0,-2,-2,-1,0,1,0,-2,2,0,1]),(2164,![2,-2,2,-4,2,-4,0,-1,-2,-4,1,4,3]),(48,![64,3,9,11,-64,9,-23,54,-4,-29,31,-27,18])]
def scale : ℕ := 0x663c7f312c80
def width : ℕ := 88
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
end W22Vega13.C08.N13

namespace W22Vega13.C08.N14
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t14
local instance : NeZero t14.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0xc21800,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x24a971,0x101001010021,[.raw 2 0x377ddfd 8 0x12d020127020c04]⟩,⟨2,0x1a251b,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e022304012702]⟩,⟨33050,0x2227f5,0x1010610541132,[.raw 14 0x2ba9ece7b39ece7b30aea7b30aeb9293950e54cd37929 34 0x5952a04f7286fd22549f9230ee51f0ee51849f90c0bdc03101e2b0bcd250ee51d06,.raw 16 0x179b83398339833989ab833981137cc77cc77cc77cc7fde17cc7 35 0x6b9250cf22301d79e0c04a606087ad42d67a92719e42401dc1e07de146e1002ca0d0e,.raw 9 0x10d068021a00868341a0d06802010 27 0xfa7290f8f2602b1e4251ede211ede1a01f01801f00d030f502002,.raw 17 0x111ed7e633a369e924f65488f6bfbb32ddef352851dc2cd5cf98f352 57 0x5280bcd250ccd1d0492146e1001c80d13920a0e07c02d03912a14fd270184b62402f0d62325c02203ec200cf81e1bbe18099c1715aa120217,.raw 16 0xb421b83b4b0dc1ffb83b4883b83b497db6ab497d48834883b83b 30 0x2c52d6ad22722e224321b0182180284140c6d972e01821c501b13c40908]⟩,⟨800,0x7034f9,0x6100105411302,[.raw 10 0x23f4123f8fd048fe3f8fde57963f8ff20 40 0x29cd2e272b01882a01d02828d025539a2210d21f03861b0386120386102815092801e1257e150207,.raw 10 0x28b88ac2e8d14b0ac25f4dd376c2b0ac2 39 0x3f2a572617862515f02404d82304a62202b62002b6186e11089a0b0a150b1b2015360e01e10908,.raw 10 0x15e52a8f6ba58a3daef51ae6ba8fa3dae 41 0x282e01fa232d121010140b0a102b292a0bf52708fe23058a2202a22001a01d02a21901a01828150a15,.diag 225,.diag 360]⟩,⟨270,0x6cbc86,0x817016050432,[.raw 9 0x15157abd5f5157abea351a8d455fbd 33 0x512f0203952e362a36280ddb2506aa2406aa2301a22001a21801a21406aa0c0a15,.raw 9 0x12d69b4da72d69b4e5b2d96cb7c2d3 20 0x2d2f022d2d2d2c2d255a24122012192414121010,.raw 9 0x1067d3eb49067d3ea190686431f4f4 43 0x1962f032b5b2a01842619e425219a2410822303b80e19110f2e0f251e23062006180c1406110696090511,.raw 3 0x7e7f3cf24f 27 0x3f2b03294b271e2105b2203c1a05941805b20d18ce011913032e02,.diag 264,.diag 94,.diag 264]⟩]
def pts : List (ProductTerm t14.length) := [(0x1ac439,6,32),(0xc27656c,6,34),(0x3500d2a,11,36),(0x6047f3c,12,34),(0x2ce1b3,12,43),(0x241e7,13,40),(0x4af388,13,46),(0xf251da,14,36),(0x26a58,14,40),(0x7a185,15,40),(0x1176ee7,17,36),(0x53528,18,43),(0x4c2e6,21,24),(0x3b0a7,21,38),(0x34904,24,40),(0x130d347,25,46),(0x46b42,29,38),(18732,29,40),(0x83cb64,29,46),(0xc6bd9f,29,47),(0x4409b4,32,37),(0x8132e,32,38),(0x92471f,32,44),(0x3c346e,32,45),(0x1525f0d,32,46),(0x79d9fd,32,47),(0x7b21f,34,40),(0x212d8a4,35,35),(0x15f258f,35,36),(0x24ce31,35,38),(0x1fe0e,35,43),(0x2aab1c9,35,45),(0x2333b2f,36,46),(0x3b72858,36,47),(0x166209,37,38),(0x1322b3,37,43),(0x1fa8433,37,44),(0x9d0a0d,37,46),(92682,38,40),(0x19048c,38,46),(42345,40,43),(0x145231,40,44),(0xbee25,40,45),(0x787dc4,47,47),(0x27f4e05,10,12),(95591,3,42),(0x343c41,3,46),(0x1204ba,6,28),(0x1f9ed14,6,37),(0x1d4ccb,6,47),(0x14d8781,9,36),(0xbcb52,9,40),(0x1091ac7,10,44),(0x483a45,12,29),(0xe13be9,13,37),(0x1423cdd,15,37),(0x238be0,16,46),(0x2a4949,17,37),(0x3b21c,18,24),(0x2d6a1d,18,36),(0xcc252b,18,37),(45793,18,38),(0x545d4e,18,47),(0x19042,24,42),(0x3685b2,24,46),(0x513b7,25,28),(0xd5972,25,32),(0x1802df9,28,36),(0x33e83b,31,37),(0x2f70fa6,34,36),(0xdcb33,35,40),(0x4bc2e1,35,47),(0x109e54,37,42),(0x1ce704e,37,45),(0x2cf7d,42,45),(60011,42,47),(0x295cf,43,44),(0x64bed1,44,46),(0xd7ada,45,46)]
def sqs : List (SquareTerm 13) := [(0xbbcd35,![0,0,0,0,0,0,1,0,0,0,0,0,-1]),(0x8b387,![2,-3,0,-5,7,-2,5,-5,-1,-15,0,16,-10]),(0x1ae8f,![0,4,1,3,-13,-6,16,3,5,5,11,2,-11]),(33647,![35,13,-18,-46,28,-34,31,-6,-64,52,-15,1,1]),(477,![239,-21,51,46,-247,157,-211,128,-37,-256,129,59,99]),(0x4d54e,![3,4,-6,-11,5,-2,-13,8,-7,10,-5,-11,16])]
def scale : ℕ := 0xb9667e990400
def width : ℕ := 94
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
end W22Vega13.C08.N14

namespace W22Vega13.C08.N10
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t10
local instance : NeZero t10.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x2598f7e,0x1101001010021,[.raw 2 0x177ddfd 6 0x12c02012702]⟩,⟨2,0x8fa7b4,0x1010110101120,[.raw 2 0x1dd775f 25 0x192e322404210219021702150e140410020f320c4115012d02]⟩,⟨80,0x5d5c0d,0x1004310121100,[.raw 7 0x1acb9701f3594d6a346b2e5 32 0x12619255a2432231418320c3207020f372d05250a230220061d040d6e0a020f,.raw 8 0x7e838383c97e837e7e7e7e8383 18 0x5240118042324041d041b0318041404120c,.diag 5]⟩,⟨140,0x230bf06,0x7615014000312,[.raw 8 0x6a6a6a6aa16a6aa1a1a16a6af6 24 0xb0e02662b7a2a732811982716bb25461f461607b6125011,.raw 8 0x828250b4a55082a5a5a5dc5050 27 0x192e012b3224110e080b2a042602932546204618641103f4090a0f,.diag 90,.diag 40,.diag 90,.diag 90]⟩,⟨2,0x806037,0x1010310101120,[.raw 2 0x1d7775f 12 0x12e020c020906012d022404,.raw 3 0x4934924924 6 0x22402020902]⟩,⟨19950,0x2c1e9c,0x7600500411302,[.raw 15 0x13ea6aa15ad9aa83550ad6cd541aa835506aa15adab5b56b6 26 0x1e42a01e4282cc4250dae1242e60c0a21b32e01ab2b0dae1b06,.raw 14 0x2ab042db041e621bd8c106ab0aac03b90ee7041c107041 49 0x2d62a05e5260190dd253bb02404ba1167f40b020d01be2a39280b912504ba1d04ba1b04ba1814e41504ba140eec090213,.raw 15 0x40006b7f0002000400080019bdf37bc000800100020004000 46 0x4df72214c10b0445dd2e02bb2a089a2510b42422ba2003a41d1f961906c81709ec1506c8141bf212019bee060419,.raw 15 0x400080010002c0ff5cf800100020004000800100020004000 24 0x309f24023bb0240fcb1d0fcb1b0fcb180fcb140fcb12020d,.diag 19250,.diag 18525]⟩,⟨140,0x7c1cfd,0x7605104111302,[.raw 7 0x3d7bbde86def5c0671bf7bd 31 0x1d2b1b2a1b28322705a32502de24461b461402a21202ac081415192e0b0e04,.raw 8 0x659797977497974274429797c9 28 0x1fa2e0b2a042602932546204618641103f40c0a11012b0a1b070e06,.diag 50,.diag 50,.diag 50,.diag 100]⟩,⟨51150,0x6d6123,0x6101501413002,[.raw 17 0x1054d7c98c1535f263054d82a6be4c60a9af3237f9fc41be08a7baf1 37 0xc8e2d58280687250605922b02ed2a16a224322119da1f32171ec61615a01204ba11320f14,.diag 10850,.raw 16 0x16cc473ce4a84d4a3b20b438473cc662412ea20ea916e5a24d4a 58 0x42cd2c048f2b07c12a03db2601d9fc2401b5d22330b82209d8191d881850da1212cc110217019db62e3e2a1a28189c230c8e2215e61d02b6190e,.raw 17 0x118386dd63e7c9ab3da37a953136eb23070e7c88c1c4a989f3e4dbac 30 0x13b01d04ec1b0c8e120c8e090801cdee240ec41b13b01813b01407a2120a,.diag 44950]⟩,⟨11000,0x319982,0x7116051040312,[.raw 15 0x41476abb051daaec499828ed57624cb8af8933420e24ce055 43 0xbf52d4e2801aa0e0601822b02942a018f28299b252fd42402d420058a1f02d4180ece166e12049c110217,.raw 13 0x1f780b20593ef1f78b700592dc1f78b705b802c8164 28 0x6e2a15be2511982308cc2003b81f08cc0e0c03b81d0c841811980c06,.raw 13 0xe199e19f65c3316b117cf0f407d55d01b86490f3c3 52 0xf9e2e03a92c3d2a352901802619802517ea2405ee1d018c19078418018c0f09c40d18112b04a62508cc23038620641804e2120c,.diag 6950,.diag 4750,.diag 1700]⟩,⟨43300,0xc11746,0x7106501431002,[.raw 16 0xa81b5a91a81ba81b5a91a81b5a91a81b2e3b5195d089a019ca49 38 0x38b92d04c72841b72570f22408b81f059e12039a110e01d82b058a2a01f82628b7251f82160a,.raw 17 0xfe3d7f1ebf8f5fc7afe3d7f1ebf8f5fc7ba7617f1ec18fe0c7efe3d 33 0x29280220842c01a42a029f29208427588b25239e20239e18239e0d08a8ec040413,.raw 15 0x1b9c2541b8e985a30b4dc744a8371d3ef63738f72b71d4c0c 44 0x1aaf2e01b52a2a982466ac2303cc1e1be81213b0110e52cf2e02a62b01af2a01f82908b81d08b81803cc140e,.raw 17 0x100008000400023c298b108000400020001000080004000200010000 23 0x3c9424026cfe2410f51d10f51b10f51810f51410f5120c,.diag 8050,.diag 21150]⟩]
def pts : List (ProductTerm t10.length) := [(0x819047,3,43),(0x4f7b40f,6,11),(0x3f5ae77,6,29),(0x126e6e50,6,34),(0x162f0cf,11,32),(0x1c211e8a,11,36),(0xd8a2a7e,12,24),(0xd620e89,12,34),(0xaaa9f64,12,37),(0x10ab5cd4,12,45),(0x2180dfa,13,37),(0xf3ac0,13,40),(0x50d5d39,14,35),(0x9be050,14,36),(0x26282e,14,43),(0x17ce770,14,46),(0x2b51121,15,37),(0xbab50,15,40),(0xee24a,16,32),(0x1ffaeb0,16,37),(0x410be87,18,46),(0x17b89e,19,40),(0xd9989d,21,45),(0x3ec7ac,24,32),(0x392ad41,24,35),(0x14582d,24,37),(0xd49dee,24,46),(0x58a57,25,40),(0x4a60d2,31,32),(0x80a23,32,40),(0x364a6f9,32,45),(0x1126b825,36,37),(0xcc90e2,36,40),(0x1084afa,36,42),(0x1b5849,37,41),(0xc3997,37,43),(0x94ba379,37,44),(23998,40,41),(0x4a07c,40,43),(0x2a30da,40,44),(0x2c13d5,42,44),(0x3cdfab,42,46),(0x240472,43,44),(0x466c33,43,45),(0x4b30301,6,9),(0x60e8ba,4,40),(0xeca359,6,27),(0x126e1b,7,42),(0x407111,9,25),(0x2a470e6,9,46),(0x14c6e4,10,40),(0x27ecfae,10,45),(0xfb838a,11,35),(0x1c8e844,11,37),(0x244e45,12,42),(0x21b025,14,32),(0x3a8b4d,17,46),(0xf5535a,18,36),(0xb8af2,18,40),(0x8bb5a4,25,37),(0xef876e,29,36),(0x5c78b,29,38),(0x89559,35,40),(0x3b21de,35,45),(26163,38,42),(18703,38,43)]
def sqs : List (SquareTerm 13) := [(0x6f168,![4,6,-7,-4,0,7,-7,3,-9,6,-8,-10,16]),(0x6723a,![4,-3,2,-7,3,2,-9,7,-12,8,-7,-7,16]),(3190,![1,-66,62,130,-82,121,-183,133,62,-256,88,-78,50]),(0x1ae2c0,![5,3,-5,-16,9,-6,8,-10,-2,4,-11,9,4]),(28718,![64,51,-42,-11,-42,5,-20,26,-14,27,-6,-49,52]),(2830,![28,-55,44,7,-39,15,61,-12,-19,-256,41,255,-120]),(4004,![83,-14,-18,-256,172,-177,142,-122,-27,81,-107,93,4]),(3126,![46,37,-48,-7,-52,31,29,-43,108,-256,34,169,-97]),(2235,![256,122,-70,-12,-178,-171,161,64,-94,106,171,-21,-98]),(33,![16,-3,51,256,-211,123,-116,171,110,-72,57,-183,18]),(5981,![14,-12,2,-21,10,47,-54,38,-40,-2,-49,-43,64]),(855,![256,185,-202,-232,-20,-52,126,-18,-231,48,-62,148,-24]),(2389,![140,116,-87,-149,-58,-156,145,34,-38,256,36,-108,4]),(0x12f8e1,![0,1,-1,0,-1,-1,3,-2,1,-1,2,4,-4]),(2373,![20,-68,45,-27,87,65,-202,115,-78,70,-106,-256,234])]
def scale : ℕ := 0x279c71b07596b9db00
def width : ℕ := 118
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
end W22Vega13.C08.N10

namespace W22Vega13.C08.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x3f1d761,0x1101201010011,[.raw 2 0x177ddf5 6 0x12d02012c02]⟩,⟨960,0x4b720cd,0x1004310121100,[.raw 11 0x24eb3766e78b2f49d66d2760e49c93acdd9b 37 0x62601962502f72402ac236d1802ac0c02ac070e552501e123222001871d0b0e440d37030e,.raw 11 0x3d288b11659eb17a5115e93d27a4f4a22c45 20 0x1e12417180401ff24301d301b1918301430120c,.diag 60]⟩,⟨2,0x79784f,0x1101001210011,[.raw 2 0x177ddf5 8 0x12d022304012c02]⟩,⟨2,0x54d3c89,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨20,0x9f4ff5,0x1101401311002,[.raw 6 0x20820820820820320834 9 0x140302022b022a0505,.raw 5 0x44e098c2709c6309 23 0xa2e01141406060a2c05270525021e021d02190210020f,.raw 3 0x63b6c71db1 14 0xa24011d011b011801120a011402]⟩,⟨280,0x3825ea,0x1701605413002,[.raw 9 0xa76cd314ea7bf42ceaa78d636fd7e 44 0x48d2e05d52c0c2a0328029325642401d21d6e190a1602c01207b60c0a17732c7325281f14192e0e140d020d,.diag 115,.raw 10 0x1fa7ea097e9fa825fac49fa7e9fa82609 38 0x3110209a62e0be12c122901e12504f62303af2004891e03af1903dc162d150480132d121e19,.diag 130,.raw 9 0xd382cdda7eb82c160ad382c160b05 20 0x192d0a18040f2d282c64240a1d0a1b0a140a120e,.diag 180]⟩,⟨6,0x15f5398,0x6504103111200,[.raw 3 0x37e9f493ff 32 0xa2e052c0f2514240620061802130c11041014130a2c0525021d0219060e050b,.diag 2,.diag 2,.diag 4,.diag 4]⟩,⟨50,0xc34525,0x6110511004312,[.raw 7 0x4766e23bd70e26477af5c6a 27 0x31f010d050b06192e192c042b052a04287d25141514141e120a13,.raw 6 0x1d60eb363939f6b3b393 37 0x52c05250f240f23011e070e010d050610192e4b2c032a02267d25281d28182811320c0a13,.diag 10,.raw 4 0xe49ee94e4e994 19 0x3224051d051b051801140312020d0214011204,.diag 15]⟩,⟨256,0x30a1664,0x6514011000312,[.raw 9 0xe170b85c31e70b863d0e8a43dffe1 39 0x3282d0e100d320305092fd42c04962b02de2a3b282fbb2513a61f13a6160e881318a61201c813,.raw 8 0x795b1fb5e21f1fe2f2ecf1011f 51 0x1962c01af25039024642328201e1e141d3c1901fb0e040d051502ac2e03a42c012a02f7252a20781d01a2183c1401e4110a13,.diag 106,.diag 196,.diag 166]⟩,⟨140,0x37f9a5,0x5111011040312,[.raw 8 0x64646464aa6464aaaa646464f0 34 0xe0e46030401af2e06eb2c1c2b232a1c2806eb2502de24461d461901d21346121917,.raw 8 0xd0808080808080808080808080 28 0x322e642c082a0c2602de256423141e141d3c1b141914110517500c02,.raw 8 0x795656569c56569c9ce2e25656 37 0x1af2e01af2c2a291c2605bc25461e018c1d461902980d02de071415232c23250e11230c08,.diag 25]⟩,⟨3166,0xc2ca2b,0x7610511004312,[.raw 13 0x147c66433228f8cc863433228f947c66435a1ad1926 37 0x10280fb41f03e007050726c22e14992c102a17a925088a1d07aa17088a15601228b20c0513,.raw 13 0xe676cdb66e0177bf6fdb52e0171f596165659f6d4b 65 0x1c2801d92661ed2501a4882403d3982307c02008b81e75de0e18ba0d1fa006321503902e3dc32c01802a37a3253bc42414941d15d41817ae1110ae0e08b80c0a15,.diag 1277,.raw 10 0x3a86f96eea3a85b9beea1beea16e5b9be 25 0x7bd6240caf1d0caf1b0caf1804db1403bb120a0d6214721204,.diag 3086,.diag 420]⟩,⟨31460,0x5f895e,0x1706105141302,[.raw 11 0x668cd19a334064cd19a0323666ccd9b34668 48 0x187ad2c0193bc2b4f932a0187ad2742cd251bc02105ab9a1f1bc01a05ab9a160697be122d15019a0e019a0d06820306,.raw 16 0x70cf70cf80f1b8d74ab980f192c170cf829f80f1fbd580f1829f 49 0x10912e6cb8240790100608b32e59882c11b02a18ca260592fe2501b6842311e81d11e81948840e04f7a009028b98060517,.raw 15 0xf572ab7e865ce1bb71f4337f64aadfb6d046e08dfd0cf86b 49 0x268b2e02a526399d251988110ec8100c840c0c63882c27fb2536e2241bf61d17d219019a185614259c0d0fb2071ee40614,.diag 2160,.diag 2160,.diag 29920]⟩,⟨506,0x3cc7041,0x1105100141302,[.raw 7 0x40810204081ba0408102040 31 0x11fc2e05b22b02c22a172804bf251ec61f17ae1607981417ae1264132e0602,.raw 10 0x16659af295966bca56598f83e2f2bcaf2 43 0x2ac2e172604bf2504d8240294117810050d07de2c0b2a03ef2501c61d01c619038c0e01d20901d2060511,.raw 11 0x39d73b02e3cb9d8171e5cee0581702e05c0b 50 0x372e6e2416100622e72c31ec270af5260296ef2513f8212e9e2039e01d13f81c09fc1b4dd81942961809fc1564840d01ff1b,.diag 46]⟩,⟨2,0x3338f50,0x1101001210001,[.raw 2 0x177ddfd 8 0x12e020604012702]⟩,⟨120,0x1efb2e1,0x7610514300112,[.raw 7 0x1e3c6636e331b76edc64cee 34 0x642e7d2c032a0529072802ac2501c824281001d20e0a13282c1425081d081911120a,.raw 5 0x16b1ed63dad6b1cf6 22 0xa2e0a2c1e220720071e071904160315041312031202,.diag 40,.raw 7 0x4890d3848692244890d1a48 16 0x5024041d041b041804140a0412280904,.diag 80,.diag 80]⟩,⟨9100,0x1422e5a,0x6510410300112,[.raw 14 0x21b086c08ecb46222823b2ce1897f8fd8a949237d1390c 55 0x36f12e02aec52c05892a03ff2801b2f42572882416e8105ba00e20c00d0a1302932e06eb2c032a112877c4252dd01d2dd01964f8120a11,.raw 14 0x240a8f119f18f4e3fb68df026902a40a8f11a0068de3fb 44 0xbfa2e1fcd2c642a0fdf2548a22301ac200ce21d07bc1906b6180ccc10021537240e1903f4120311189c060a,.raw 13 0x4bf25fed761b7ba3d8b92ff6ba4bfdaeec5c97e4bf 24 0x16cf2d18e2240e1b0e180816cf2c0e1d0e140e1217d6090a,.diag 6035,.diag 5965]⟩]
def pts : List (ProductTerm t11.length) := [(0x177b3d0e,3,6),(0x139f77ca,3,12),(0x17019945,3,25),(0x1eee85d4,3,29),(0xd2415b6,3,32),(0x9f94a9d,3,36),(0x3c05a893,3,37),(0x1eb63df,3,38),(0xe29b7,3,43),(0x223d4e5a,3,44),(0x13874c,6,16),(0x36c1acfe,6,46),(0xba45c33c,7,12),(0x20e6cd14,7,35),(0x14dcf5be,7,37),(0xee14f24e,9,12),(0x24ff2821,11,37),(0x385a080,12,24),(0x50cad14e,12,37),(0xdbc991,12,40),(0x60f7e49,13,18),(0x1447663,13,46),(0x32efafd,14,37),(0x12da73cf,16,37),(0x12c12dd1,24,35),(0xfc4df,24,37),(0x23c907d,29,36),(0x3abcd58,31,35),(0x18b515f5,35,36),(0x650499,35,40),(0x1b0c0bac,35,45),(0x1c73594,36,38),(0x240b6053,36,46),(0x18b971f,37,40),(0x1e50c70b,37,45),(0xdbc625,38,44),(0x901b713,45,46),(0x17e59e18,6,11),(0xed41b,3,40),(0x832c4,6,40),(0xe5d5b9,12,14),(0x1f4cb72,12,20),(0x5e65b00,12,31),(0x29d8983,12,44),(0x32c005a,12,46),(0x16c5f6,13,44),(89402,14,14),(0x3e2c5a,14,25),(0xaf321,16,38),(0xa44652,17,36),(0x5813b,18,29),(0xb9317,20,45),(0x4ce9bd,25,46)]
def sqs : List (SquareTerm 13) := [(0x3b24c3,![11,-5,-16,-8,11,0,5,-8,-3,9,-6,5,3]),(0x46fb0,![13,5,-6,1,-4,21,-10,48,-61,11,-23,-27,64]),(11719,![153,256,-28,-94,-108,-47,255,-105,-33,223,-159,89,-15]),(15951,![146,111,96,-105,-70,-71,-84,-16,-105,27,-92,-97,256]),(0x2f94b,![61,36,-57,-16,21,-29,64,-42,-17,29,-16,44,-18]),(7755,![162,164,4,-61,-28,80,122,-13,-209,66,-256,-102,65]),(0x26898e,![10,16,-15,-12,-12,-4,13,-1,9,-3,15,5,1]),(60699,![9,6,21,-14,23,-27,10,-52,14,-23,-37,64,-13]),(2574,![89,256,137,-63,-207,-120,116,-90,47,57,-14,-11,168]),(11332,![188,-45,-75,-91,-30,-57,120,-31,-123,-33,21,256,-118]),(6333,![30,10,-4,-23,159,30,32,-100,-70,62,-256,2,84]),(5544,![79,20,29,30,12,-74,-85,159,-256,-9,32,-75,94]),(10056,![237,-10,-7,-97,15,-177,256,-120,-103,-35,-79,254,-135]),(0x1e99e,![2,-4,-30,-11,64,1,-2,-47,18,56,-58,-20,25]),(0x6439c,![3,-12,6,8,6,-1,-7,5,-16,0,-6,-1,-2]),(0x4578c,![31,37,-20,-24,11,1,-11,1,-39,19,-26,-34,64]),(0x28d44b,![1,-5,3,1,-10,0,-5,16,-9,-2,12,-4,2]),(0x1029b8,![13,5,3,-4,-1,-1,1,0,-16,-5,-13,9,5]),(3449,![50,21,12,-14,-2,-4,3,1,-64,-20,-51,38,18]),(2874,![106,229,31,-106,-256,-69,159,53,-2,115,117,-156,45]),(0x1b7251,![8,2,-15,-8,8,-4,14,-16,12,5,-4,9,-1]),(7245,![9,47,42,38,-96,-13,62,5,31,-176,80,139,-256])]
def scale : ℕ := 0xc408fbd7d1ec9951c4000
def width : ℕ := 134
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
end W22Vega13.C08.N11

namespace W22Vega13.C08.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨1120,0xa2786,0x1605140131200,[.raw 11 0x3598c518a315c08c518982304609d9231462 48 0x72601af2502de2302890c083be22c0aec2a05e12601cbdb2577c4241afa2117f41d2dc61b32ee1817f41126c20e6e17,.raw 11 0x277af373ac40105997396672c598b32e75ce 48 0x5bc24019a18550c550b0810af2f38261acd252d9e2301a820048a1e08961d01cc1901ce1602bc1402be110cec0d0c19,.diag 770,.diag 70,.diag 85]⟩,⟨19200,0xd5eef,0x8701605413002,[.raw 15 0x2da7541f32fd417a82fbb3eebbd327ad1198538dc68d0e461 57 0x9b02c02e02b03ec2a018c2805a32501b6e82224c81d02e81978164a88120180900c051722d82c602829b9250af82405a81f06e01910e80e0e,.diag 10760,.raw 16 0x7a918d518e417a917a917b818d51c59175af75af75af895f895f 49 0x4f12507c01830110602ee2a0195292cc4270194862403a8ce230ae41e01821d24be1c02f21607f2151adc1307f2100519,.diag 9600,.raw 16 0x79a077c08a8077c0c2c08c6077c079a077c079a08c608a8077c0 22 0x601d07c012044b802406e01d07c01b07c01807c0140a,.diag 13920,.diag 17320]⟩,⟨2,0x1573b3,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨54,0xe5c82,0x1101301210011,[.raw 2 0x177ddf5 23 0x12a0a23642214200a1e14190a1602130a120513012c02,.raw 6 0x61ba1bae86e86eba186 20 0x2842d0a24011d011b0118011401120a0f1a2c02]⟩,⟨5040,0xc6b8b,0x1706150141302,[.raw 12 0x3c83c8c383c8c38c38c383c83c8c38c38c383c8 27 0x1d82b02a02a02a02838a02554b02210f01210f00e050f08b82e02,.raw 13 0x9b55e8d26e41815e93fb0ad2b69b54daf597acbd65 47 0x2d2610d7245a226c1803c2110a05e42f0be62c292a1cbd250e9c230bfa2202861d02a81b02d61902a8140a9e0e0217,.raw 14 0x20ab8416105a7a20928416975841745b60ed83b60ee0ab 51 0x8e525732403b0105a0c081eba2b08cb2947df2648f62110c42003be1e02c1881d09ba1c09ba1b6dbc1a02b6c01910c40d5c19,.diag 540,.diag 540,.diag 4410]⟩,⟨12060,0xf60d9,0x9810716504312,[.raw 14 0x198666199868ebb3626619ecce1123ae79a1986661a890 57 0x2a62a07bc2801badc2530ea240ac6103dbe0e050d05a32f34892c4d2a0f852509d82204981d01ea1c06941901fc180ccc13088c1212110219,.raw 15 0x39b87370e6e24b639b8737125b1cdc496c7371a351cdc496c 43 0x6a410024ec22f1a962e06a42b10e02a14f82604bfe4253ee81b0abc190abc180abc173ee81549a4110f19,.diag 6620,.raw 12 0xbca6e8251bcabca7336e8bcabcabca7332516e8 46 0x3bf62c01962b018d2a01962904972701bae6232b9a2214ae2015881e08d21915881623d813061901fa1801eb1204,.diag 2500,.raw 13 0x11c8b552b8ed556aa300daaa3916aa8e418055c76aa 23 0x2f8e2402e11d04db1b04db1804db140a01fa1d04db1204,.diag 7870,.diag 7870]⟩,⟨18240,0xd7528,0x716511040312,[.raw 16 0x82f184777c2582f17dab7a9f7a9f847784776a557c257a9fca31 53 0x8a92e4e194e0e26d603083cf82f3cf82c52f62b48f22a11972803eab72572ce1f18b01b01f7de1602a8be1230e010049fe00b2819,.raw 15 0x61fbb7c6cd5e284e74169baba9f03ad1efc0ef81dcd5e8c35 61 0x198f72f50a32e7abb2c09d42a2726029bc72510b42430fe192df80e2dda072ef00605171bd42f03872513d824068c220bd618109c1110f01009920c10,.raw 13 0x2f01780bc05e02f01780bc05e1d10e887443a21d10 24 0x7902913802147a02013801a47a01847a00d050d1a902502,.raw 13 0x1bc481527d3789bc44fa40ab78902ade227d13e902a 23 0x47a02407901d07901b07901802be140a04d21407901204,.diag 7410,.diag 4140]⟩,⟨2,0x85315,0x1121001010011,[.raw 2 0x177ddf5 10 0x12f020c020106012c02]⟩,⟨2,0x3d1c6,0x30110201110,[.raw 3 0x49249a4924 6 0x22202020602,.raw 2 0x3fd5f57 10 0x12e02012f0222020c06]⟩,⟨2,0xf42ef,0x1020110101100,[.raw 2 0x1fd775f 10 0x12c020c04012f020104]⟩]
def pts : List (ProductTerm t15.length) := [(0xec176b,3,12),(0x270ef,3,13),(0xdd81f9,3,36),(0x1e0ac,3,38),(0x1ad0cb,3,47),(0x2b003d,7,47),(0x16d65a7,9,12),(0x43831,9,45),(0x35772d,11,36),(0x132c1b5,11,37),(0x46ec2a,11,46),(0xbc3b33,12,24),(0x7a9769,12,37),(0x78804,13,14),(0x87053,14,25),(0x76d4f,14,35),(0x3ecc66,14,37),(0x76bf9,16,17),(0x16eaf9,16,44),(78237,17,40),(0x5df3f,17,45),(0x8f11b,18,25),(0xbc2f8,18,29),(0x25fb3e,18,37),(0x899d2e,24,35),(0x79805,24,37),(0x14f0e0,24,47),(0x12c5ae,27,47),(0x306386,31,35),(0x1ddfc0,31,47),(0x89bf1,35,40),(0x1de9af,35,45),(0x9b6303,36,44),(0x47ebb1,37,37),(0x418db,37,40),(0x202fb5,37,45),(0x348b00,37,47),(3116,38,40),(0x69015,40,47),(0x17f6ef,44,44),(0x32d362,44,46),(0x43b435,45,47),(0x60e803,46,47),(0xac34e,1,14),(0x34abb1,3,14),(0x58bbb,3,24),(0x21140,6,20),(0x280f24,9,25),(0x2511cf,9,36),(0xb6018,9,46),(0x1398ed,11,13),(0x1dc76f,11,45),(71487,12,40),(76386,14,20),(0x1dfcf,14,46),(18793,16,18),(60595,16,31),(62342,16,42),(0x1cf92,17,36),(15198,18,41),(0x46fda,19,45),(0x13d2cc,20,47),(7142,24,46),(0x7136b,34,37),(0x39c1c6,35,36),(0x23900,37,42),(12555,37,43),(1732,38,46),(153,42,42),(0x672b7,46,46)]
def sqs : List (SquareTerm 13) := [(0x7b517e,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(1084,![28,20,-64,-25,38,-13,16,-50,31,43,-4,-38,15]),(3125,![21,33,31,-23,-26,-37,20,31,-64,52,-5,-29,40]),(113,![112,206,78,-148,-200,-198,161,-144,145,-67,143,256,-136]),(8820,![7,-16,5,0,-5,-3,-9,1,-5,-6,11,-2,5]),(0xd6faa,![3,4,-1,-1,-2,2,-1,3,-4,-1,-1,-1,4]),(169,![1,130,26,-111,-31,104,207,-207,226,137,-256,74,-214]),(0x1048eb,![3,3,-1,-2,-1,0,1,-1,-2,2,-2,-2,4]),(898,![52,40,-12,-25,-19,-2,10,-10,-31,30,-26,-33,64]),(18074,![2,8,8,7,1,-5,0,-1,-7,-9,-8,16,3]),(2490,![33,2,-28,-64,-44,7,10,6,-13,-6,57,64,-19])]
def scale : ℕ := 0x20e7a7ae5a290000
def width : ℕ := 105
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
end W22Vega13.C08.N15

namespace W22Vega13.C08.N16
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t16
local instance : NeZero t16.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x597dc6,0x1101201010011,[.raw 2 0x177ddf5 6 0x12d02012c02]⟩,⟨2,0x11da8a2,0x10110201100,[.raw 2 0x3dd7f5f 8 0x12c02012d022304]⟩,⟨350,0x2fa4f1,0x7615014000312,[.raw 10 0x1dc771dc77236771dc8da368d9dc7733a 29 0x120e0207842f4e2b3e2a292808812501d21f02e81c01d21601d2121413,.raw 9 0x109849d683793ab46f379bcf4cea75 49 0x192e02d92c012b01e62503fe240298232e1d2e1902840e2e0d0515018c2c092a092602ed25029822381d381801cc110511,.diag 258,.diag 146,.diag 202,.diag 202]⟩,⟨580,0x79d7d6,0x8716514000312,[.raw 11 0x3f57eafd5fabf57eafd5fabf57eb09e13e39 29 0x1280202be2b01cc2a04fb2501c4210cb61f01c41a0cb6160cb6122d11,.raw 10 0x25b96d076c71941db1c6719c6719354d5 31 0x1aa2c012a6e25221d22196a0e0c0426552501aa2401aa220420041844110e,.diag 360,.raw 6 0x34d02d340b4d34d020b4 17 0x2a2241d1d1d1b1d181d1413120c0a1202,.diag 360,.diag 190,.diag 190]⟩,⟨90,0x625c95,0x1605100141302,[.raw 6 0x175f55e6d752179a6d57 25 0x4b2c062b0c2a092802ac2502ac225a123c0e0a110f2e030d04,.raw 7 0x2d6f92319c919b8a33cf264 38 0x3264b255a241e220c1d0c181e11460c1e0b04132d2c012a1e252823061d041b0619160e0211,.raw 8 0x6f74749274749274ec74747492 28 0x610050c04152b0f29362605a8253a211e1e01d21d581a01b4191e13,.diag 30,.diag 75]⟩,⟨50,0x57e633,0x9807605413002,[.raw 6 0x165aa591a9645183eaaf 34 0x642c062b062a1429052801e125321f321601fa122813642c012b012a6425320e0a0b,.diag 35,.raw 7 0x387131c3898e353870e264c 26 0x41102192f322c022a012902283225019623141d0a190a100515,.diag 45,.raw 7 0x3e7d0df7086f9f3e7d0e1be 17 0x112023224051d051b051805140312020d,.diag 45,.diag 45,.diag 45]⟩,⟨330,0x14e5b2,0x6101501413002,[.raw 10 0x1d475242751d4909d4751d47524290b1e 27 0x16120203ef2b02882a0b286e2113e21f01dc1a12f41604a60a7311,.diag 115,.raw 9 0x11654459bea8a6aa3e4a8bfd362ca8 38 0x2932c102b102a05266e206e1d6e1901a0133c1204a60b0a15372f372c02ca2316146403020b,.raw 10 0x1a877e4d6a329859df77ddf77e16935df 20 0xb1816120b0e06372f372c6e242c1d0b180b0e0c,.diag 275]⟩,⟨3870,0x3f9e8a,0x9810716504312,[.raw 12 0x6976974adb1fdb34adb1fdb3da973702f219f93 38 0x9c92c6b2a019e2835a92509881012860e050d078e2c172b0a2a01e81d01e81903cc1202110e,.raw 14 0x1f717dc5f717dc5f717dc5f717dc5f717dc711987edf71 32 0xd280201e22a07b1272c92250eda200eda1802fa1111d40e0ee2040ad0010513,.diag 1650,.raw 10 0x2bfafcd5afebf356bfafec9b26c937cdf 44 0x22a62c602b042a44cc233f862202d12009fd1e07e81c0ab91909fd150dc81302bd1207e8100a1b0525621104,.diag 660,.raw 12 0x9ac9ac57ec409ac57e9ac9ac9ac9ac57e57e9ac 26 0x4972f04972c0dc22403ac1d01d61801d60e0c01d61205940904,.diag 1820,.diag 1820]⟩,⟨650,0xb0c0ab,0x1000510141302,[.raw 6 0x71f91f9e791c7e79e47 25 0x4a2b262a0128192502a21f02f21602f21203900b0811192e02,.raw 11 0x3f57eafd5fabf57eafd5fabf57ebac613bf5 36 0x1280203c22d6b2a03c22716ed2509e220641b01b41a08ae1864156411640f09e20e1219,.raw 10 0x111c1705b4d43446d350f05444dfcdf05 38 0x1962f072b0b264b256424141914180a0f0a0e120126322501fa23641d0a100a0e1e0d640310,.raw 10 0x1ce99232a5bf467264672646719c73a64 25 0x4b2f192c322406322c64243c1d1e1b1e181e1201960c320810]⟩,⟨2,0x1fd523,0x10210101100,[.raw 2 0x3df775f 6 0x12c02012d02]⟩]
def pts : List (ProductTerm t16.length) := [(0x2cc62fc,3,13),(0xff2276,3,14),(0x519674a,3,36),(0x2e1cac,3,43),(0x141cc79,3,45),(0x4d2ed52,6,11),(0x14a5a1d,7,35),(0x648ace1,7,37),(0x5a8fb21,9,36),(0x416c514,9,47),(0x675e4bf,11,12),(0x2c0ccb,11,17),(0x813bfe,11,32),(0x65130e,11,35),(0x83a70a8,11,36),(0xa2390e,11,46),(0x5533e8e,12,24),(0x20ee8b4,12,27),(0x3e7e410,12,37),(0x675f2,12,40),(0xa33cb02,12,47),(0x18ca29e,14,35),(0x89282d,15,37),(0x47643,16,31),(0xa052ad,16,44),(0x10819d5,17,37),(0x4e7a7,17,40),(0x4c59b8,17,47),(0xcd73e8,18,29),(0x1753ca,18,45),(0xfac9a0,19,37),(0x3a998,20,40),(0x33b23dc,24,35),(0x1654166,27,35),(0x1478f8a,29,44),(0x24b19f9,34,46),(0xafe3b5,35,40),(0x4017a4a,35,45),(0xd4767b9,35,47),(0x16a1aad,36,44),(4161,38,40),(0x308d69,38,44),(0x824ba,38,47),(0x3608769,44,44),(0x1277571,44,46),(0x2762bb6,3,11),(0xe00989,6,9),(0xfbb9c4,7,12),(0x4c74a1,3,29),(0x870a0,3,40),(0x71751d,9,18),(0x6331eb,9,25),(0xe36dd,11,38),(56945,12,31),(0x348c08,13,35),(35844,13,40),(0x2f6339,14,46),(0xe4799,14,47),(0x15009fe,16,37),(0x646f63,18,37),(0x11dd90,20,36),(0x26d2f0,21,37),(0xad51ae,22,37),(0x13c5fb,23,37),(85656,24,38),(28188,24,40),(0x21d58,25,40),(0x34a839,26,37),(0x70185c,30,37),(0x9b2a9,37,40),(0xaf965,40,47)]
def sqs : List (SquareTerm 13) := [(0x33e83b,![1,2,-1,-1,-1,4,0,-1,-1,-1,-4,3,2]),(0x6f3000,![2,1,-4,-2,2,-1,1,-3,2,3,0,-2,1]),(36393,![21,33,31,-23,-26,-37,20,31,-64,52,-5,-29,40]),(1146,![112,206,78,-148,-200,-198,161,-144,145,-67,143,256,-136]),(1019,![108,-238,22,56,-11,-126,-139,208,-130,-221,256,-18,91]),(1778,![256,147,-70,-102,-195,43,-6,68,-137,83,-21,-76,82]),(376,![166,-40,-218,118,23,-120,256,-103,-24,64,172,143,-193]),(3000,![7,-2,34,-72,23,130,2,35,-103,116,-256,28,38]),(2051,![41,-56,58,40,-55,-28,-125,256,-224,-1,112,-73,114]),(0x44210f,![4,3,-3,-3,-1,0,0,0,-1,0,0,-1,1])]
def scale : ℕ := 0xcbcf2250159e98
def width : ℕ := 103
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
theorem conclusion : AffineWireTree.Solves t16 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N16

namespace W22Vega13.C08.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨1600,0x18911000,0x1004310121100,[.raw 11 0x15acd39a734a272b59a4ad79a2b456b34e69 72 0xfd02d019b261ea32546fd240c8e190e991805ee1205ee1005ee0f05ee0e01fa0c01fa0b0d190f802d31261bd92537b22301a01e23961d01a01c01a01607a01101a00e12aa0d1217,.raw 12 0x7868b78b7853cf97868b77867867867868b78b7 20 0x1cd243d180404d324501d501b1318501450120c,.diag 100]⟩,⟨360,0xa1a9f00,0x8710610504312,[.raw 7 0x66cc1f3660f9b366cc1c3e6 29 0x6e02b03d42a242802e82121e01f02e81a21e01606a51201b911131202,.raw 10 0x1f67d9f683df67da0f7da0f7db5e7da0f 31 0x510020f2b01ba2a01c92620fc2502c22101961b02c21a0196150196111e13,.diag 180,.raw 9 0xf5502824f547acef533b7abd5413b 47 0x1b423111d04141b10140b0a02842d11ac2c1f2b3e2a06872501a024582002cc1d06821901a01703cc120494111e19,.raw 8 0x6fc46fd8c41ac46fc46f1a6fc4 17 0x1be24111b1118111408111d1112140906,.diag 180,.diag 180]⟩,⟨1120,0xd4f0800,0x6501403111002,[.raw 11 0x3676115d184308ca0f91841f0611942ba574 57 0x62b162a2c2808cc2508cc2201dc1d04ec1204f10c051106f52d0aa32c242b0c2a04ec2708cc2510f024781f01f21b03b81970140aa60e0a19,.diag 400,.raw 11 0x2c89792f1647287c12f1643e0590f825e4bc 17 0x2c18381438120604b024381d381b0c1808,.diag 620,.diag 1025]⟩,⟨2700,0x98f3460,0x5141301210001,[.raw 12 0x68527ce3388888a40743a404a06bca40ce3743 55 0x7842d0a2b5c192b18028c1301bc126411080e080d0c840c07e80b05e4091807de2d122a028e250580246c1e02a01d6c192d1807840112,.raw 11 0x50e4d69adab6c6a1c9ae8750ea1d43935a6b 23 0x78e2401871d01871b0187140187120a03b82401871804,.raw 12 0x9f87289f87dc9f89f850c9f850cd7c9f89f850c 42 0x42e62d6c2b12281c902419a81d049c1902e81308b81108b80e02e80d4dac0c05170190146c1007840306,.diag 2520]⟩,⟨60,0x165cc180,0x1050410301120,[.diag 5,.raw 7 0x369f3db366d3f9366cda7cf 24 0x518020f2d0a242323031f051d0215061302120210050c14,.raw 7 0x40810227881020408102040 8 0x4240238243c0904,.raw 7 0x2c9f3f230593d66858b254f 40 0x372d012a34240a1d02146e0c3203020f01a52d022b732501e62301ae1d22184211700d01fa091413]⟩,⟨18920,0x15562240,0x110541000312,[.raw 16 0x81b87920792081b881b8792079208a508a5081b879207920c308 36 0x3b81f03b80e0455f82c12de2b07b22a01bb2924c3253ba61f5dd61613e2136ca4120a13,.raw 15 0x5c5e56d86f6ee2f5c5e4206adb29e36424b8bd970cdedab6c 62 0x62db2d3d2a2edc250185c2240cba1e18f61d01e41b14e619069e112d880e67fe0b021722b02d01842a22b02511981d13a0182a1406c7120de01155f80c12,.diag 17600,.raw 13 0x16de3405846dbd6deb089a02dbc680b6f5846c22680 25 0x52ac2406c61d06c61b06c618069d1210f0090c06c614291204]⟩]
def pts : List (ProductTerm t6.length) := [(0x247b9018d,3,12),(0x119f1abc,3,14),(0xc5c568f,3,17),(0x4c3f34f2,3,29),(0x23d98183,3,32),(0x4ed26ec,3,43),(0x112c55707,7,12),(0x1e1beb4fe,7,37),(0x77262349,7,45),(0x60ab3d2,9,38),(0x1d3c548bd,11,12),(0x1021cc73,11,16),(0x42f2ff3c,11,18),(0x232c557a,11,20),(0x562fc81,11,31),(0x15c07ae6a,11,36),(0x82222e4b,11,37),(0xababfd,11,40),(0x177e3b1c,12,14),(0x8267bc5b,12,16),(0x3340aa8f,12,24),(0x1486e4e31,12,37),(0xac89a3b,13,45),(0xaf394e3,14,16),(0x8f9893e,14,25),(0x1ab93c60,14,45),(0xe11c03a,16,17),(0x63ec127,16,18),(0x3bc8570,16,19),(0x5192c42,16,25),(0x12aed951,16,37),(0x6e4cd25a,16,45),(0x26c68d6,17,20),(0x3c9370e,17,24),(0x353b0f8,17,31),(0x17f4289,18,18),(0x3c2f3ba,18,25),(0x29ab6c2,18,30),(0xc790416,18,36),(0x7d66ec,19,24),(0x71fc102,19,31),(0x3d6621a2,19,36),(0x8bcf950,20,25),(0x3cc62ec,23,37),(0x3d1d6172,23,45),(0x39e5ccf,24,24),(0x10a34266,24,25),(0x4266441b,24,45),(0xf8cd98,29,30),(0x273162d,29,31),(0x8844e7,29,40),(0x3b4c06f9,30,36),(0x55280aa,31,37),(0x2b024b5d,31,45),(0x11a7e9f3,36,37),(0x113fd7db6,3,11),(0x3f22c17,3,19),(0x1d64f06,3,36),(0x158222,9,24),(0x191850ff,11,23),(0x51f684f,11,45),(0x1cdf30f,12,20),(0xcc83b3,12,40),(0x7c9db427,12,45),(0x2c16c8,13,18),(0xa2769,16,42),(0xae7d6,17,36),(0x6f357,18,19),(0x3386f0,24,29),(0x1e63dd,24,37),(0xab17be,1,11),(0x2cf0498,3,13),(0x1aa94c4,3,18),(0x8f38e70,3,35),(0xc576feb,3,37),(0x6166817,3,45),(0x1db3e265,6,11),(0xa1ae14,6,18),(0x1807699,7,17),(0x2e1e83d,7,19),(0xf75517a,7,29),(0x310a06,7,42),(0x238ab3b,8,11),(0x41da732,8,45),(0x532ad75,9,12),(0x6d90d4,9,17),(0x22965a,9,36),(0x5313d5,10,11),(0x644b99,11,14),(0x5e73b1,11,15),(0x6cb856,11,17),(0x14ac28,11,19),(0x13095e,11,21),(0xfd75ae,11,22),(0x541884,11,29),(0x64a1d4b,11,30),(0x4fed7d3,11,32),(0x3b049cd,11,33),(0x29e49eb,11,39),(0x326d5ea,11,44),(0x43bf54f,12,18),(0x829a13b,12,23),(0x3063038e,12,25),(0xcb458,12,31),(0x4ca14,13,13),(0x21a09c,13,20),(0x7b794e,13,40),(0x3f6c535,14,14),(0x728ba,14,17),(0x79344e,14,20),(0xb192f,14,24),(0xbe74f4,14,37),(0x7a82251,16,35),(0x1ed6262,16,36),(0x18ef23,16,43),(0x8c305,17,18),(0x1016cf,17,23),(0xb22f2,17,27),(0x8cca3,18,31),(0x5a070b1,18,37),(0x148de75,18,45),(0x27aa153,19,23),(0x296974,20,45),(0x7c5af,24,38),(69913,24,41),(0x5823db,24,42),(0x40a51,24,43),(0x6cf58e,25,36),(0x85ebd,27,36),(0xcd2e89,27,45),(0x410e8d,29,36),(0x1c870ba,31,36),(0x12c8db3,34,36),(0x506950,35,36),(0x8510dc5,36,36),(0x20fe95,36,39),(0x25cd15,36,42),(0x5351ef,36,44),(0x64f8cc8c,36,45)]
def sqs : List (SquareTerm 13) := [(0x5de31d1,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0x26948079,![1,0,-2,0,0,1,1,0,0,0,0,0,0]),(0x4925633d,![0,0,1,0,-1,0,0,0,0,0,0,0,1]),(0x29b5df0f,![1,0,-1,0,0,0,1,-1,0,0,0,0,0]),(0x6270ddc7,![1,0,-1,0,0,0,1,0,-1,0,0,0,0]),(0x30da0455,![1,0,0,0,-1,0,1,0,0,0,0,0,0]),(0x1a9f9eed,![1,-1,0,-1,-1,1,1,4,-3,0,-1,0,4]),(0x3f6a79,![6,-3,-4,-6,-4,5,6,16,-11,-1,-3,-1,16]),(0x3df846b,![1,2,-1,1,-1,-1,1,2,-4,-2,2,-3,4]),(0x39cb753,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x10b26a,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 53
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
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C08.N6

namespace W22Vega13.C08
open FlatCases
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve13 : AffineWireTree.Solves t13 goal := N13.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := N14.conclusion
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve13 solve14
theorem solve10 : AffineWireTree.Solves t10 goal := N10.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve15 solve16
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C08

namespace W22Vega13.C09
open QuadraticCertificate FlatCases
def t0 := roots 9 true
def l0 : Linear 13 := ![-1,-1,-1,1,1,1,-1,-1,1,1,-1,1,1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,-1,-1,-1,1,-1,1,-1,1,1,-1,1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l4 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,1,1,-1,1,-1]
def t7 := AffineClosure.positive t4 l4
def t8 := AffineClosure.negative t4 l4
def l2 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
end W22Vega13.C09

namespace W22Vega13.C09.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x1d70c3e,0x10210101110,[.raw 2 0x3df7757 6 0x12702012e02]⟩,⟨6,0xa5ca078,0x1103100111200,[.raw 2 0x17df57f 19 0x5250a240a22022002180211040e050f012a02,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩,⟨6,0xd913a3,0x1106504311200,[.raw 2 0x177dd7f 19 0x525022002180211040e050b012a0224022206,.raw 4 0x8888a88c88888 23 0x22302142428220220061e041c04180217061506131913,.diag 2,.raw 3 0x377db5b76d 19 0x12d042404052a011d011b011801140112050d,.raw 2 0x17df57f 8 0x32d022a04012a02]⟩,⟨150,0xae5ff8,0x8761015430211,[.raw 8 0x73875541d7417dafc3c3c34141 24 0x192a0a2528220418140e0a0f2532240a220a2006180a110c,.raw 6 0x2082080c820d20820820 27 0xf2602f7251424782101d21d01ce197c1801ce0f400d1013142302,.raw 5 0x4c609826318c6084 18 0x14232822041e04170415041332050e042002,.diag 70,.diag 110,.diag 60,.diag 100]⟩,⟨2,0x527bb3,0x10110201110,[.raw 2 0x3dd7f57 8 0x12702012e022304]⟩,⟨90,0x1f263fc,0x111401030211,[.raw 6 0x208203b2820820820820 21 0x5a255a222420121b241812151211360e0511122402,.raw 7 0x681c61056e463468d1c8c18 41 0xe2c1e2507842310210c200c1f03a61d5a0e280d02b60c01fa0b1917012c052a5224322312180a0e0c,.raw 4 0xdd3dd33ddd333 18 0x52a3224041d041b0418041404120e052d02]⟩]
def pts : List (ProductTerm t3.length) := [(0x12686564,3,34),(0x1587df,3,38),(0x34bd6556,11,36),(0x3032031,11,44),(0x1a0dadb8,12,35),(0x5e81ce,15,44),(0xd2449,16,40),(0x8f3eba,16,44),(0x206823,17,44),(0x4d0662d,18,34),(0x2295b0,18,38),(0x43413,18,43),(0x9e7068,18,44),(0x255f64,19,44),(0x292c9c8,20,34),(0x17791e22,20,35),(0x353049e,21,35),(0x2209a5,23,24),(0x1412764,23,34),(0x8b2717b,23,35),(0x4f59e4a,23,45),(0x45f5f1e,24,35),(0x5319242,24,45),(0x96e61d,25,32),(0x2d39c07,25,34),(0x3866f8a,25,39),(0x30de7,25,40),(0x15745c,25,44),(0x1d278e74,27,36),(0x9c22248,27,45),(0xdd9f158,28,36),(0x4b5b37d,30,34),(0x1909e74d,30,36),(0x5e34c25,31,36),(0x3198b28,32,45),(0x242e2e,33,44),(0x59c3b9d2,34,36),(0x784902,34,37),(0xac5b753,35,36),(0x4430e258,35,42),(0x3057b14a,35,46),(0x24c192f9,36,37),(0x17db2eb,36,38),(0xc02d68,36,44),(0x30103665,36,45),(0x2c6cda,37,38),(0x33ce6d,37,40),(0x436424,37,41),(0x181f23,37,43),(0x242207dd,37,45),(0x1493c04,40,45),(0x6edb608,42,45),(0x1e08db,3,43),(0xeb7a2d0,6,35),(0x126c8e,13,44),(0x2012e0,14,44),(37714,20,43),(0x58cff6,24,39),(0x142d94,26,44),(0x189d81,29,29),(0xa6a0679,30,45),(0xe11f38,32,37),(0x5da95fd,35,37),(0x43a84b,35,38),(0xaee1dc,36,40),(0x1a95e6fd,36,42),(0x57847,37,44),(87101,38,40),(0x5797a,39,43)]
def sqs : List (SquareTerm 13) := [(0x21891aa0,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0x1846d57e,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xc3bc037,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(0x2066656,![0,1,-1,-1,1,0,2,0,0,0,1,-4,1]),(160,![59,54,-66,108,-87,-86,-153,183,-102,-36,178,-209,256]),(2881,![220,164,-129,-256,-13,-53,26,-53,101,101,10,-70,-79]),(0x34807,![45,-3,-12,-14,14,20,20,-20,-5,-5,-23,-64,49]),(0x8ecba,![12,10,-14,3,-3,-8,-5,-10,-11,-11,16,13,10]),(35243,![2,56,-60,10,-9,-22,-32,-1,4,4,39,64,-52]),(0x1a476f,![3,0,0,-1,1,1,-1,0,1,1,-4,-1,-3]),(6617,![52,-91,-133,-63,67,-55,112,-91,85,85,45,256,-252]),(82144,![37,-10,-7,1,-4,-7,49,26,-64,-64,27,6,-5]),(5189,![122,-256,73,28,-15,124,42,142,13,13,-115,-228,115]),(3847,![61,-16,165,-35,-12,-38,-119,24,9,9,-256,133,-139]),(199,![240,-121,-70,-70,56,2,256,-130,-191,-191,-19,182,-7]),(0x2ab9a,![12,49,46,-1,-17,-9,-10,37,-64,-64,25,-52,-31])]
def scale : ℕ := 67500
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
theorem conclusion : AffineWireTree.Solves t3 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N3

namespace W22Vega13.C09.N7
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t7
local instance : NeZero t7.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨16,0x1def2,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0x25806,0x1010010201110,[.raw 2 0x1df7f57 8 0x12e020c04012f02]⟩,⟨6,41023,0x14311000211,[.raw 4 0x9977977999d77 19 0x12a0205250a240a22022002180211040e050f,.raw 3 0x7e7f27fe49 8 0x32a062404032d02,.raw 2 0x17df57f 8 0x12d040904012a02]⟩,⟨46,40527,0x1040310121100,[.raw 6 0x9df3d4b277277249df7 54 0x1a02e0e2c0d2602c52513ec24088623021f4219049e18401701820f01cc0e02ca0c501b022c052564232c1d0219140e140b0a060511,.raw 7 0x40810216c81020408102040 18 0x2240201d224171d171b1718171417120a0d,.diag 4]⟩,⟨6,0xa8a7b,0x1104300111200,[.raw 2 0x177f57f 19 0x5250a22022002180211040e050d012a022404,.raw 4 0x888ac88888888 17 0x224020a24031d031b0318031403120a0d,.raw 3 0x25b2d925b6 8 0x32d012a04022a02]⟩]
def pts : List (ProductTerm t7.length) := [(71192,6,43),(0x250b0,11,44),(0x3fb2d2,12,12),(0x5408d,12,21),(0x6bb7c,12,25),(0x358d6,12,35),(0x712d2,12,37),(0x432375,12,46),(6510,13,44),(0x59dda,14,35),(0x9b49e,14,36),(10340,15,44),(29257,16,44),(4066,17,44),(0x62d91,17,45),(0x3e143,18,35),(9398,18,38),(7455,18,43),(3095,18,44),(0x1bd16b,20,35),(0x33262,20,46),(16777,22,44),(0x4ba0d,23,35),(24430,23,45),(97856,24,24),(0x2a8a9,24,35),(0x2102a,25,37),(4666,25,38),(1011,25,40),(7009,25,43),(0x4f0e8,28,36),(4339,29,40),(0x886bf,29,46),(0x3aeeb,30,45),(0x1dbeff,31,36),(0x3d6486,35,42),(0x2b9ce,35,44),(0x13cdeb,36,37),(42425,36,40),(0x82ade9,36,45),(0x4ddb30,36,46),(20868,37,38),(2934,37,41),(0x1a6d1,37,46),(14180,38,46),(1661,44,44),(0x338ce,44,45),(0x3f7c6,45,47),(10591,6,40),(4702,10,25),(0x8508f,12,22),(0x1b92c,14,29),(5448,14,41),(35137,14,44),(0x67f6e,14,46),(47410,17,46),(0x51257,18,34),(0xcc76d,18,36),(0xc7956,18,45),(25569,20,45),(10897,22,25),(1471,23,43),(54219,27,36),(0x158ce9,27,45),(17525,28,44),(2412,30,40),(46322,32,46),(5343,33,44),(84125,34,37),(62669,35,37),(18545,35,40),(27548,36,38),(0x1ff85b,36,42),(16092,37,43),(766,38,47),(0x6285b,42,45),(0x19be7,45,46)]
def sqs : List (SquareTerm 13) := [(0x13aad7,![0,0,0,0,0,0,0,0,0,0,0,1,-1]),(0xe004b,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x4bc0c9,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(3825,![4,-15,10,-1,0,7,6,1,3,3,-16,-2,-6]),(0x2af2f,![1,1,0,-1,1,-1,4,-2,-1,-1,-1,-1,3]),(21847,![3,0,0,1,-1,2,-4,1,-1,-1,-1,-3,4]),(0x246ab,![0,2,-2,-1,1,0,0,0,0,2,0,-4,2]),(68393,![1,-4,1,2,-1,2,2,2,0,-1,-1,-3,3]),(1485,![3,-4,-16,0,2,1,15,-2,-1,0,9,6,-2])]
def scale : ℕ := 0x94c80
def width : ℕ := 61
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
end W22Vega13.C09.N7

namespace W22Vega13.C09.N8
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t8
local instance : NeZero t8.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨16,10901,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,34590,0x1102100111000,[.raw 2 0x17df57f 6 0x12d02012a02]⟩,⟨24,20045,0x1010010003120,[.raw 6 0x1b95b9656e59656dbce5 29 0x52f02232f1e2e1e2d062901b425481e0c1d0c1b0c19541302ac092317,.raw 6 0x199d99e76679e7c59667 25 0x72f02142e052d012c05250a23021e021c0c1b021714120515]⟩]
def pts : List (ProductTerm t8.length) := [(3102,6,43),(54998,6,47),(83447,11,11),(30715,11,29),(14749,11,44),(0x1b844,11,45),(98253,12,37),(5827,14,25),(7175,14,37),(1993,14,44),(3937,17,25),(5717,17,37),(93978,18,35),(75642,18,36),(1123,18,38),(59788,18,45),(22427,18,47),(20725,21,25),(404,23,38),(1854,23,43),(11195,23,47),(7810,24,24),(2514,24,25),(63254,24,35),(11215,24,36),(9711,25,29),(171,25,43),(32732,25,47),(6626,27,29),(0x1d78e,27,36),(847,27,38),(116,27,41),(44376,28,35),(9526,28,47),(6342,29,29),(830,29,38),(1342,29,43),(53582,29,46),(0x26ae4,30,36),(1105,30,38),(862,30,43),(61367,30,45),(29759,30,47),(12108,31,35),(1197,32,32),(19680,32,35),(1537,32,36),(29057,32,42),(526,32,43),(1819,32,47),(5203,34,46),(0x7e2d1,35,36),(53751,35,37),(629,35,40),(0x5f5bb,35,42),(3252,35,44),(88070,35,46),(0x224bc,35,47),(0x55998,36,37),(13539,36,40),(3201,36,43),(7424,36,44),(0x57403,36,45),(1942,37,38),(2623,37,43),(0x1b5d6,37,45),(79823,37,47),(1034,38,46),(84,40,44),(3188,40,45),(922,40,46),(703,41,46),(3849,42,43),(21,43,44),(994,43,46),(7472,44,45),(186,44,47),(53504,46,47),(1413,6,32),(13358,23,45),(126,28,38),(293,31,32)]
def sqs : List (SquareTerm 13) := [(0x1fe72,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x2ac09,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x1e668,![0,0,0,0,0,1,0,0,0,0,0,-1,0]),(63420,![0,0,1,0,0,0,0,0,0,0,0,-1,0]),(0x200b4,![0,1,0,-1,0,0,0,0,0,0,0,0,0]),(23,![8,64,1,-32,-31,-25,19,8,-22,-22,56,-8,-18])]
def scale : ℕ := 2304
def width : ℕ := 50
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
end W22Vega13.C09.N8

namespace W22Vega13.C09.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x32c347,0x10110101120,[.raw 2 0x3dd775f 6 0x12702012e02]⟩,⟨2,0x530fa61,0x1101001010021,[.raw 2 0x177ddfd 6 0x12e02012702]⟩,⟨2,0xcfe33c,0x10110121100,[.raw 2 0x3dd775f 11 0x12b192701261907012e02]⟩,⟨2690,0x978c89,0x8716015040312,[.raw 13 0xfbe7df3ef9f7cfbe7df3ef9f7cfbe7df43aa1d5a40 29 0x6280201962d062b01962502ac2402ac223c1b3c1678123c0e0bd20014,.raw 12 0x8838833b56d5d0b3b56d5d0bd0bd0bd0b289289 42 0x3902d022c082b0f2a019625039022501b501402b80e1201d72503ae2403ae2201922001921801f6110c,.raw 9 0x178bc132f178265e2f178bc1309978 33 0x23942a06a7260196df2502e0213f861d02e01a3f86194d8e0f46a8011e133c1202,.diag 1590,.diag 1590,.diag 1160,.diag 1160]⟩,⟨228,0xaea8d5,0x8706504111302,[.raw 8 0x5959ab7259ab92595959ababc4 37 0x202b39280b912516a22416a22202c01b02c01608f41204ba0e3213392d012b0a1b0a160209,.raw 8 0x6c6cb8b83fb8b83f3f3fb8b8b8 24 0x1be2502fc2402fc224c204c184c116b0e050f262a090e04,.diag 50,.raw 9 0xf67b43dedda87bd9ecf67b43e1ef6 18 0x5120204ba24391d391b391839142012050d,.diag 82,.diag 183,.diag 183]⟩,⟨670,0x2f44b6a,0x8716514000312,[.raw 11 0x3df7bef7defbdf7bef7defbdf7bf1d63ae7d 33 0x328020d8b2d432b07280d8b251a96241a9622059e1b059e160abc12059e0e1415,.raw 10 0x2807a92c7ab344b1c2cd334cd33425896 35 0x5f2d4b250196221e1b420e0a28253c243c222e20041d32180415041404122a116e0c16,.diag 370,.raw 8 0xbcbc26bcbc26bcbcbcbc2626bc 18 0x59e24431d431b431843140712020d1e1202,.diag 330,.diag 330,.diag 180]⟩,⟨18,0xb10576,0x1000110131200,[.raw 6 0x208208208227a0832820 21 0x22202052a05250a24022002180211040e3c020511,.raw 5 0x7ce7273dd3939f39 45 0x12c5a24282312180a0e0a06050d2d2e3f2c18ce2305e4222420121e0aa21d121c241a121605880e240d02f219]⟩,⟨228,0x350b9f5,0x8706504111302,[.raw 8 0x6b6bbd843ebda43e3e3ebdbdd6 38 0x202b39280b912516a22416a22202c01b02c01608f412780e3213392d012b0a1b0a16120e020b,.raw 7 0x1a3598d1acd98d1a359b366 36 0x132b132607b62507b6240eec2201be2001be1b01be1801be1404ba1104ba0e1917262d02,.diag 50,.raw 9 0xf67b43dedda87bd9ecf67b43e1ef6 18 0x5120204ba24391d391b391839142012050d,.diag 158,.diag 183,.diag 183]⟩,⟨9900,0x8c7937,0xba90810765432,[.raw 13 0x10008004000cab9ab80024fad850008004002001000 34 0x13ab2d632b632813ab250bd22207de1b07de160fbc1207de0e021313ab240dc22204,.raw 14 0x191197d591197d591164472d96446c17493d24fe3eec17 26 0x6e125059414059410060cf22e06912505941e05941d0594190a,.raw 15 0x3f877f0efe1dfc3bf877f0efe1dfc3bf877f0fa1660d6bf87 38 0xb28020cf22d0b2b0cf2250cf22419e42204a6206e1d01dc1b05941801dc1406f01109ba0e18,.diag 8780,.raw 12 0xb04b0437ab04b0437ab04b04b04b0437a37ab04 49 0x196e42e0196e42d04bc290196e4271099260394f1250196e4230193b61d578e193ca8180193b60f1e940d141903821202,.raw 13 0xac0bf03d7158bc9f5604d13f113445603d71eb9344 37 0x52423e42301ec1703b4140810ff2407c02311842203b42003b41b01c81901ec1301c81210,.raw 14 0x217085c1dd8e6f2170776217085c217085c1dd87762170 23 0x3efc2401b81d01b81b01b81801b8140a01b81230cc0904,.diag 8720,.diag 390,.diag 7050]⟩,⟨150,0x87f3e,0x7615041030211,[.raw 8 0xa27a5c70ca705ccaacacac3e3e 30 0xa2d0f2a192514220420041b0411100e101e241e2206200a180611140c0c,.raw 7 0x4132660c182660dfbf7dbb7 30 0x9267325682101f02002ca1d681a02ca1902ca0f01f00d1e130f25081804,.diag 90,.diag 90,.diag 120,.diag 40]⟩,⟨20700,0xb41ab0,0x1870610151432,[.raw 13 0x100080040002f1e8880040020010008004002001000 38 0x48d42d02f42b02f42848d4250191a8221d881b1d88163a90121d880e01e3ac0005151d882402,.raw 14 0x151bb2f605bc03e05b4fbfb454fbf00f159c567ed1700f 32 0xec92e1afa2506a61e04fc190ae4140ae4100c0cb12e04be1e0ae41d05e81908,.raw 16 0x7f037f037f037f037f037f037f037f037f037f03d45d83817f03 39 0x1728021afa2d172b1afa251afa2435f42208fe2001e61d03cc1b0ae41803cc140eb01113e20e18,.raw 14 0xcf08912244891224433c211838731f872916fab13ac4e 47 0x32fd2a49d1251cee215a9e20099e1d14b61a5a9e195eba1814b2136ab40f5eba0d09171d2c0a852502ac2208c41d08,.raw 15 0x36849a1cf56b2d058446f613439b4247646d08dec1ead4d0e 28 0x5e9c2402a21806e0143c120806e01d06e01b04be1806a4121adc090a,.diag 10610,.diag 3420]⟩,⟨740,0x470bc4,0x9817615040312,[.raw 11 0x389758de9c4c656f4e762145b8850ce19e54 36 0x4b2d022b2528461602f20e0a0b01aa2d072b01b92502f22402f2224a1b3c160194120211,.raw 10 0x27466198662b566251b62bfb63c337cc6 38 0x12b01b92502f222581b720e020b01eb2d372532240a236422602060180a14681103860c0215,.raw 6 0x2eb8bbae2eebaeb8b2ee 30 0x2fe2b05bc2a03e72614c125089a1d089a190ab20f01a094012811071202,.diag 300,.raw 8 0xcaca11caca11cacacaca1111ca 15 0x2f224251d251b251825140a251202,.diag 505,.diag 470,.diag 285]⟩]
def pts : List (ProductTerm t5.length) := [(0xf19d81a,9,35),(0x1f43d660,9,36),(0x29be52f5,9,45),(0x93a55e6,11,36),(0xc1bf1,11,40),(0xcfe64c,11,43),(0x1f3e449,11,44),(0x41b3747f,11,45),(0x620c72d,12,24),(0x6674148b,12,34),(0x628b8c5,12,37),(0xd0f96,12,43),(0x1859237,12,44),(0x991a1f,14,25),(0x1be31fb,14,34),(0x84f7f1c,14,36),(0x12a518,14,43),(0x2a02cc,14,44),(0x3c8554a,16,37),(0x137748,16,43),(0xdb416,17,44),(0xe88bbc,18,24),(0x28dd7c2,18,29),(0x4d2a49f,18,34),(0x113c438,18,36),(0x1d39db,18,41),(0xa96f8b,18,44),(0xb94b3f,18,45),(0x53fb7b6,23,34),(0xb3aa9e,24,32),(0x407fcd8,24,34),(0x4e1bf3e,24,35),(0x2250f6,24,40),(0x1d256b,24,44),(0x28955a1,27,35),(0xcc870,29,32),(0x23bfc6e,29,35),(0xb5d40,29,40),(0xb9f0f,29,44),(0x78f0c,30,40),(0x26f8f08,31,34),(0x181f97,32,40),(0x1109afd,32,46),(0x182e8f2,34,40),(0xbce636,34,44),(0x1a6f0c13,34,46),(0x8d6333,36,37),(0x8bbd7f,36,40),(0x76453d,37,41),(0xe79552f,37,45),(0x1d512,38,40),(0x10bb9d1,40,45),(0x5c5020,43,46),(0xde6b05,10,37),(0xcad8f8,12,29),(0xbc1963,17,34),(0x57feae,20,34),(0x325f5,25,40),(0x9d2cb,29,38),(0x115c9be,34,36),(0x5cd38,37,38),(0x1e96bd,37,44),(0x3dea2,38,44),(0x49fd0,40,46)]
def sqs : List (SquareTerm 13) := [(24589,![16,4,13,-9,9,-3,-10,7,-57,31,-36,-30,64]),(297,![18,45,-14,-6,-11,-29,-13,4,-19,25,25,-64,52]),(2780,![147,141,-14,-53,-51,-256,191,-68,-18,-142,110,81,-169]),(10145,![55,-16,3,-176,138,-132,-61,111,-175,256,-29,-253,254]),(9122,![57,73,-45,-7,-90,66,18,38,-87,146,-19,-256,143]),(0x2de7a34,![3,0,-4,-3,4,-4,4,-3,-2,3,-1,1,0]),(2775,![80,119,11,141,-162,-93,-120,199,-2,-34,184,-256,73]),(0x2c1da,![4,1,9,-17,-8,24,5,-2,-10,64,-33,-41,21]),(0x1d2a85,![11,4,-2,-8,2,-11,5,1,-16,1,2,3,3]),(0x1da89,![11,22,3,-44,-64,27,22,10,23,9,27,33,-9]),(4407,![174,42,15,87,-172,-36,-62,219,-181,39,105,-228,256]),(18810,![51,16,-7,-21,-64,6,31,8,35,-53,34,31,-25]),(2838,![110,212,-48,54,-256,42,24,67,-87,114,140,-184,-31]),(0x344b0,![2,0,0,-10,7,-1,1,0,-13,16,-10,-5,12]),(0x5249e,![9,-2,6,2,3,-12,-6,11,-15,-16,3,-3,4])]
def scale : ℕ := 0x6e28224be071bc20b1390
def width : ℕ := 132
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
theorem conclusion : AffineWireTree.Solves t5 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N5

namespace W22Vega13.C09.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x6eecb,0x10110201100,[.raw 2 0x3dd7f5f 17 0x12e02012c282302151213080e0a0b2d0d]⟩,⟨2,0x24fd28,0x20110101100,[.raw 2 0x3fd775f 23 0x12e02012c2d230120131d011601130a0e010d5f0c3213]⟩,⟨3420,0xa9aae,0x1987605411302,[.raw 12 0x5f04bfab97624bfab98165f05f05f0ab9ab9d5c 41 0x242b01ab2821b32542e62442e62207ca1b02e8161adc120dae0e0a1306d72d1b2b01941b028e160209,.raw 11 0x154b91722e45c8b91720aa1542a9722e45c8 29 0x4ba2d04ba2508f42201e42001e41801e41101e40e08f40c1001e41b02,.raw 13 0xef27794655de4ef28cabbcb89cef2779465632aef2 41 0x18712025dc22e092959d32702eeaa2356912211f72011f71b5a1a119d1911f71537ab1311f70f2219,.diag 1350,.raw 13 0x1000800400297f89d80040020010008004002001000 23 0x9bf240203ef2401ab1d01ab1b01ab1801ab1401ab120c,.diag 315,.raw 9 0x1ccc6633198cc660381c0e6633198 21 0xdae2e262c0eec2305ac1d02b00e1dd80c0c4c1b02,.diag 2205]⟩,⟨1170,0x191b71,0x1876504111302,[.raw 9 0x793ce1cf279c3afe82793ce1f0f87 37 0x1b2b1b2805a3250ac62402de22028e1b028e16049c12028e0e03c200051501872d01c82204,.raw 11 0x26a7a57b9e930abdd7b8d11a23457baf75ee 32 0x2d2e0926028e255a24049c22121d12187e110e0e02e80c14028e2d481b280e06,.diag 200,.raw 11 0x400801002507f28010020040080100200400 19 0x1a0240206d224751d751b751875147512020d,.diag 650,.raw 9 0xd46a351a8d46a351a99cce351a8d4 34 0xe882e04280cc02301c822282005f81d5015281003900e1c900c45a60a0b17042c02,.diag 810]⟩,⟨2,0xa14d8,0x1020110101100,[.raw 2 0x1fd775f 29 0x12e020c04042c052a01d2230221541d02160211260e040d0a0b01d715]⟩,⟨20800,0x1b90e8,0x8761501413002,[.raw 16 0x78b078b08af878b078b08af878b078b078b078b08af88af8c9f0 37 0x7a812022dda2d01ea2b01ea282dda255bb4245bb42212a41b12a41612a40e03bef0000515,.diag 4680,.raw 15 0x39c173833b8dce0b9df9dc6b98fabda98194033b8e771ae63 45 0x35c22e38eb2d03a02b03a0266c9a2335f41320c012050f05c62e04f12d2bae2320c02206c01e06c014029c130e,.raw 15 0x3bf077e1410147a778ca080efc1df827a077e141028203bf0 23 0x2d42408901d089018089012084ecc2408901b08901406,.raw 14 0x1e855b9de856fede857a1545d7a16d8fdedde857a1545d 39 0x478c2e02c52d422c1a2b1a284c96230284201ebc1d10a00e0193a20c1401812c03861401821006,.diag 17240,.diag 15290]⟩,⟨80,0xab82e,0x716541030211,[.raw 7 0x607a9214c5c93060c181224 36 0x52e232d0a2514220220021d0a1b0611080e0213012619250a24322204180a11320c020f,.raw 5 0x1821318c1318c6084 20 0x12290c2602de2528213c20281a3c0d0f0f041802,.diag 50,.raw 6 0x20820334820820820820 16 0x1424041d041b0418041404120c142402,.diag 50,.diag 55]⟩]
def pts : List (ProductTerm t6.length) := [(0x17c0f58,11,36),(0x763a77,11,37),(0x21f6d1,11,45),(0x43fa41,12,24),(0x728e97,12,37),(0x14d319,13,14),(0xe4b1a,13,37),(0x4e3ec,14,14),(0x225324,14,37),(95364,14,43),(97814,15,44),(84065,16,17),(0x109aa7,16,36),(0xfc9c5,16,37),(55115,16,38),(84904,16,44),(0x1af0b3,16,46),(0x8d402,17,18),(0x808a5,17,20),(0x2117da,17,27),(0xc6470f,17,36),(43830,17,40),(62348,17,44),(0x770ef,18,24),(75297,18,25),(0xde4c7,18,29),(0x1f31fa,18,35),(0x197bd,18,43),(0x2c9f3,18,44),(0x1e28f6,18,45),(0x11c89f,20,35),(0x4f47c,24,29),(0x122f69,24,34),(0x19fb15b,24,35),(0x3018f,24,44),(0x8f757,25,37),(0xb2f13,27,29),(96507,27,44),(0x574d6,29,31),(0x5b85ea,29,36),(0x2b25d,29,44),(0x2609a,29,46),(0x2b970,31,34),(0x443504,31,35),(78556,33,44),(0xfbc973,34,36),(0x86b092,35,36),(0xc35d11,36,37),(0x10eb81f,36,46),(20588,37,40),(0x40bc7,37,44),(87969,40,45),(0x80753,11,24),(0x40ed9,11,25),(0x94421,11,30),(0x9ebc0,11,31),(0x204a10,12,14),(0x164d69,12,20),(0x55131,12,44),(91517,13,44),(0x6c267,14,36),(32698,14,44),(0x379f7,16,45),(92261,17,29),(11728,18,38),(35177,19,44),(0x6cdbe,19,46),(0x39f59,20,32),(947,20,38),(26689,20,43),(3529,25,40),(0xaaef5,27,35),(0x70e39,30,37),(2781,35,37),(59098,35,40),(18715,37,38)]
def sqs : List (SquareTerm 13) := [(87,![82,153,-174,97,-51,82,45,83,-256,-225,0,256,120]),(36556,![6,-4,0,-5,4,-15,10,1,-9,8,3,12,-16]),(203,![39,-47,-23,15,3,-147,-72,117,-88,-86,167,-51,256]),(88750,![6,0,-4,2,-1,-3,7,1,-8,-10,1,16,-5]),(6048,![11,-9,-4,-7,7,-1,7,7,-16,16,-12,-2,2]),(2229,![20,-20,11,-14,22,-64,25,-23,14,13,4,35,15]),(0xd1713,![0,1,-1,0,-1,-2,1,2,-1,-4,4,1,-4]),(1895,![28,-34,-6,5,-3,-9,-6,42,-64,9,11,-10,47])]
def scale : ℕ := 0x17030002200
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
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C09.N6

namespace W22Vega13.C09
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := N7.conclusion
theorem solve8 : AffineWireTree.Solves t8 goal := N8.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve7 solve8
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C09

namespace W22Vega13.C11
open QuadraticCertificate FlatCases
def t0 := roots 11 true
end W22Vega13.C11

namespace W22Vega13.C11.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 1 → CachedRows.Data := ![⟨2,16384,0x1110110121100,[.raw 2 0x15d775f 29 0x52a0421031e031c041a0317031404130111270f040e020d5519012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x53e39,7,10),(0x1b4a6,7,12),(88689,7,14),(3409,7,38),(73674,10,11),(10308,10,14),(78382,10,16),(3409,10,38),(29206,11,20),(44035,11,29),(36414,12,24),(21585,12,27),(589,13,44),(7424,14,14),(64665,14,35),(30171,14,36),(1471,14,42),(1968,14,44),(25335,15,34),(627,15,38),(462,15,40),(2461,15,44),(45775,16,35),(19240,16,36),(837,16,38),(16291,16,41),(10435,16,42),(282,16,43),(360,17,44),(10187,19,41),(7178,20,24),(9749,20,25),(9835,20,27),(1,20,38),(899,20,44),(4103,21,34),(31083,21,36),(695,21,40),(553,21,44),(3333,23,34),(88141,24,35),(50442,25,35),(46353,26,36),(224,26,40),(834,26,44),(8551,27,29),(5857,27,32),(40466,27,34),(11651,27,36),(862,27,38),(282,27,40),(1006,27,44),(834,28,44),(1250,29,30),(32412,30,36),(1306,30,44),(38449,31,34),(635,32,40),(773,35,40),(60966,35,41),(3242,36,38),(33,38,43),(1764,40,42),(70,40,43),(0x1cf65,2,34),(0x27c7a,2,36),(40248,7,36),(7622,10,27),(17648,18,41),(210,19,44),(9492,20,35),(2160,20,36),(256,21,25),(1140,24,34),(411,24,40),(8212,30,34),(413,30,40),(70365,34,36),(18991,36,39),(2,38,45),(4,40,44)]
def sqs : List (SquareTerm 13) := [(47902,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(75570,![0,0,0,0,0,0,0,1,0,-1,0,0,0]),(47902,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(48332,![0,0,0,0,0,0,1,-1,0,0,0,0,0]),(75137,![0,0,0,0,0,0,1,0,0,0,-1,0,0]),(48765,![0,0,0,0,0,1,0,0,0,0,-1,0,0]),(55130,![0,0,1,-1,0,0,0,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 38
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
end W22Vega13.C11.N0

namespace W22Vega13.C11
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C11

namespace W22Vega13.Dispatch3
theorem solve (c : Fin 32) (hi : 8 ≤ c.val ∧ c.val < 12) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits c.val) w) : SparseHalf w := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (8 ≤ 0 ∧ 0 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 1 ∧ 1 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 2 ∧ 2 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 3 ∧ 3 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 4 ∧ 4 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 5 ∧ 5 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 6 ∧ 6 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 7 ∧ 7 < 12)) hi)
  · exact CanonicalCaseTable.transfer 8 true C08.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 9 true C09.solve0 w hw hc
  · exact CrownDispatch.eight 2 w hw hc
  · exact CanonicalCaseTable.transfer 11 true C11.solve0 w hw hc
  · exact False.elim ((by decide : ¬ (8 ≤ 12 ∧ 12 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 13 ∧ 13 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 14 ∧ 14 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 15 ∧ 15 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 16 ∧ 16 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 17 ∧ 17 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 18 ∧ 18 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 19 ∧ 19 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 20 ∧ 20 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 21 ∧ 21 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 22 ∧ 22 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 23 ∧ 23 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 24 ∧ 24 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 25 ∧ 25 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 26 ∧ 26 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 27 ∧ 27 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 28 ∧ 28 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 29 ∧ 29 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 30 ∧ 30 < 12)) hi)
  · exact False.elim ((by decide : ¬ (8 ≤ 31 ∧ 31 < 12)) hi)
end W22Vega13.Dispatch3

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
theorem pair2 (w : Vertex → ℝ) : pairMass w 2 = w (p 1) + w (p 2) := by
  change (∑ z ∈ ({p 1, p 2} : Finset Vertex), w z) = _
  rw [Finset.sum_insert (by decide : p 1 ∉ ({p 2} : Finset Vertex)), Finset.sum_singleton]
theorem child3 (solve : ∀ c : Fin 32, 8 ≤ c.val ∧ c.val < 12 → SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro w h0 h1 h2 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => 8 ≤ c.val ∧ c.val < 12) solve w hw
    apply stratum3
    · rw [reconstruct]
      simp only [chosen, pair0, decide_eq_false (not_le.mpr h0)]
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_true h1]
    · rw [reconstruct]
      simp only [chosen, pair2, decide_eq_false (not_le.mpr h2)]
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13.ChildRouter

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H3 :=
  W22Vega13.ChildRouter.child3 W22Vega13.Dispatch3.solve

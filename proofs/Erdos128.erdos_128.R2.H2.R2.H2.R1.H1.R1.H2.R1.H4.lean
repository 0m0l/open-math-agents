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

namespace W22Vega13.C12
open QuadraticCertificate FlatCases
def t0 := roots 12 true
def l0 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,-1,1,1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,-1,1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l3 : Linear 13 := ![-1,-1,1,-1,1,1,-1,-1,1,-1,-1,-1,-1]
def t7 := AffineClosure.positive t3 l3
def t8 := AffineClosure.negative t3 l3
def l7 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,-1,-1,-1,1]
def t15 := AffineClosure.positive t7 l7
def t16 := AffineClosure.negative t7 l7
def l8 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t17 := AffineClosure.positive t8 l8
def t18 := AffineClosure.negative t8 l8
def l17 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t31 := AffineClosure.positive t17 l17
def t32 := AffineClosure.negative t17 l17
def l18 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,1]
def t33 := AffineClosure.positive t18 l18
def t34 := AffineClosure.negative t18 l18
def l4 : Linear 13 := ![1,1,1,-1,-1,-1,1,1,-1,-1,1,-1,-1]
def t9 := AffineClosure.positive t4 l4
def t10 := AffineClosure.negative t4 l4
def l9 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t19 := AffineClosure.positive t9 l9
def t20 := AffineClosure.negative t9 l9
def l19 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t35 := AffineClosure.positive t19 l19
def t36 := AffineClosure.negative t19 l19
def l20 : Linear 13 := ![-1,1,1,-1,-1,1,-1,1,1,1,-1,-1,1]
def t37 := AffineClosure.positive t20 l20
def t38 := AffineClosure.negative t20 l20
def l10 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,-1]
def t21 := AffineClosure.positive t10 l10
def t22 := AffineClosure.negative t10 l10
def l22 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t39 := AffineClosure.positive t22 l22
def t40 := AffineClosure.negative t22 l22
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
def l5 : Linear 13 := ![1,-1,-1,-1,1,1,1,-1,-1,1,-1,-1,1]
def t11 := AffineClosure.positive t5 l5
def t12 := AffineClosure.negative t5 l5
def l12 : Linear 13 := ![1,-1,-1,-1,1,1,-1,-1,-1,1,-1,1,1]
def t29 := AffineClosure.positive t12 l12
def t30 := AffineClosure.negative t12 l12
def l30 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,1,-1]
def t45 := AffineClosure.positive t30 l30
def t46 := AffineClosure.negative t30 l30
def l6 : Linear 13 := ![1,-1,-1,1,1,-1,1,-1,1,1,1,1,-1]
def t13 := AffineClosure.positive t6 l6
def t14 := AffineClosure.negative t6 l6
def l13 : Linear 13 := ![1,1,-1,-1,1,-1,1,-1,-1,1,-1,-1,1]
def t25 := AffineClosure.positive t13 l13
def t26 := AffineClosure.negative t13 l13
def l25 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,-1,-1,-1,-1]
def t41 := AffineClosure.positive t25 l25
def t42 := AffineClosure.negative t25 l25
def l26 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,1,-1,1,1,-1]
def t43 := AffineClosure.positive t26 l26
def t44 := AffineClosure.negative t26 l26
def l43 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t47 := AffineClosure.positive t43 l43
def t48 := AffineClosure.negative t43 l43
def l14 : Linear 13 := ![-1,1,1,-1,-1,-1,1,-1,-1,-1,1,-1,1]
def t27 := AffineClosure.positive t14 l14
def t28 := AffineClosure.negative t14 l14
end W22Vega13.C12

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

namespace W22Vega13.C12.N15
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t15
local instance : NeZero t15.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0x30db9fc,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨22,0xb7baf8,0x4111011030211,[.raw 6 0x34820820820820820820 19 0x1e2f012619253223141b020e3c03050f140c02,.raw 5 0x5294bb2977bdeca5 23 0x22901260a210a1f0a1a0a160a11420d0f110b2f160304,.diag 2]⟩,⟨26,0xf9dbdc,0x4100100131200,[.raw 6 0x201a082082082083a820 15 0x1a0b0202c52e0d2c02c5280d261909,.raw 5 0x9ef7a3ef47d18fbd 26 0xd2f140c1a03060126192564230a1f1e1d200d32090196070a11,.diag 20]⟩,⟨26,0x124d210,0x3000100111200,[.raw 5 0x9ef7a3ef4631f7bd 23 0xd2f140c1a0306012619256423281b160e0a0d32030a0f,.diag 20]⟩,⟨2,0x4ce694,0x1011011030211,[.raw 3 0x4d24924924 13 0x192e012c192801261909020b02,.raw 2 0x1575ff5 24 0x22901260a210a1f0a1a0a160a11420d01a511012f020304]⟩,⟨22,0xbf3fa0,0x1000310101120,[.raw 5 0x8c630846118123d8 25 0x830160304062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x33002032d0609100806]⟩,⟨22,0x1db2e98,0x1000310121100,[.raw 5 0x8c630846118123d8 32 0x1c8300b2b0b2604a6031909062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x33002032d0609100806]⟩,⟨2,0x289f24,0x110201011001,[.raw 2 0x35fdd7d 8 0x12d020130020904]⟩,⟨392,0x21b4980,0x6101501413002,[.raw 10 0x1ea7aa217a9ea885ea7a9ea7aa2188772 31 0xb1202119d2b08e72a3129312603ea2158861f03ea1a58861633c31203a913,.diag 105,.raw 9 0x7b3dddcf759bb9ef8e94af5deee7b 29 0x3f92f09290b822303f81201fc0e700d0a0d192f012901fc276e230209,.raw 9 0x1136bcb1af819635e26be89cb258d7 22 0x4ab24621d491b62180d146212050d5524051b111406,.diag 332]⟩,⟨2,0x329ddc,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩,⟨1230,0xcfc3e4,0x7610150403120,[.raw 11 0x3be5b0b626b2d8705359df51277ce0bd34d6 27 0x221d0c1b6610061e2f0c2c1e235c1d7e191810060d3c0c05d00312,.diag 890,.raw 11 0x5ffb22b06c8ac158364754d5565e85d60d91 28 0x552f02e82701aa23161b085f2f042903f423019012320e200d6e0c0e,.diag 1060,.diag 510,.diag 170]⟩,⟨14,0x561d68,0x141301010021,[.raw 5 0x108461084210f4210 21 0x2d30012c2823121d0219080d0a0b0a0f010a0e0304,.raw 4 0xf111ff1f11ff1 8 0x72d0e0904073002,.diag 13]⟩,⟨2730,0x71b8e4,0x8701651413021,[.raw 11 0x46fb6990138e409f69c6379e59f73ef20271 32 0x462f1c2c462301c91d028a191c1263102a0d0af803121c1f411d1c1401a71008,.diag 510,.raw 12 0x3f03f0acb3f0acbacb3f0d55535acbc10acb3f0 30 0x8d12f272920c0230afc1205be0e02b80d040d02c52f0ddb27058a230207,.diag 325,.raw 8 0x11cacacacacaca111111cacaca 23 0x15aa2402911d01c71b029118029114029112020d251b02,.diag 1895,.diag 2405]⟩]
def pts : List (ProductTerm t15.length) := [(0x2ad3ad36,3,7),(0x2b3d99d,3,11),(0x971a29e,3,24),(0xd231d35,3,34),(0xa482b87,3,45),(0x8830e66,3,46),(0x13bc3a28,6,9),(0x2b4d689c,6,11),(0x33eaabea,7,12),(0x192950c7,7,35),(0x1bea519e,7,46),(0xc9913f,9,48),(0x11f6d20c,11,37),(0x15acdc34,11,45),(0x39b1628,11,47),(0x1d095633,12,35),(0x30f0c9ba,12,37),(0x3b5d1b3,13,35),(0x112ef45,14,35),(0xd88920,14,37),(0x2125bf4,14,46),(0x43a1de9,16,35),(0x12a69e8,16,37),(0x2537e0,16,44),(0x2bba06a,16,47),(0xe675f,20,38),(0x77be3eb,24,35),(0x1f11a61,24,47),(0x49b4fc,30,45),(0x269e4b,31,38),(0xca1f731,35,45),(0x773bca,38,48),(0x44d3227,46,48),(0x232d172,6,7),(0x2c13a66,3,16),(0x9dae7,3,23),(0x60a1043,9,45),(0x1db1dfb,9,46),(12350,11,46),(0x44e32,16,38),(0x44be644,35,36),(0xba973,45,48),(0x2b8aab,3,3),(0x26eca15,3,9),(0xadf27,3,15),(0x1eb03b,3,28),(0x233e72,3,43),(0xc1e936,6,24),(0xb9a32,7,14),(94820,7,20),(13378,7,38),(10902,7,42),(0x22f8ee,10,48),(67540,13,48),(8548,16,30),(0xa76964,20,30),(28910,24,45),(0x585f25,24,46),(0x6f2b47,37,48),(0xbebc07,3,13),(42812,3,14),(0x23210,3,18),(0x60bebc,3,20),(0x24aa8f,3,22),(0x2ae1c29,3,27),(0x153b7c,3,29),(0x2082ef,3,31),(15953,3,38),(0xcc6a3,3,41),(0x5a732,6,16),(0x5063e,6,20),(0xe623a,7,18),(0x1ae5f,7,45),(0x59c8d8,9,30),(0x2484c,9,31),(0x211120a,9,36),(0xb7bf1,9,37),(58870,9,44),(19765,11,35),(0x18dcb,11,44),(66410,12,24),(0xeaf88,12,25),(0x116fc5,12,47),(26166,13,44),(0x42756,18,24),(19581,18,38),(0x245fef,18,47),(0x7cc72,20,25),(0xd9ff1,20,35),(15815,20,37),(45035,20,44),(0x18c7e,23,35),(2921,23,38),(0x1f800,24,44),(1361,27,38),(0x36efc,29,30),(22736,29,44),(0xde7e02,29,48),(0xb40f95,35,48),(0x80ce6a,47,48)]
def sqs : List (SquareTerm 13) := [(0x2514df,![0,0,7,1,-8,-2,0,4,-2,-3,6,3,-1]),(0xbe744,![1,-7,10,-1,-5,2,1,6,-10,6,-9,-2,16]),(0xa19b4a,![1,-3,0,1,0,0,1,0,0,0,1,2,-1]),(0xcdbb17,![0,1,-1,-1,0,2,0,2,-1,2,-3,-4,4]),(0x34382a,![8,-4,-9,3,4,1,8,-6,2,4,-4,3,-3]),(1175,![52,290,-162,4,-102,-44,52,60,-128,124,222,115,-22]),(0x8b655a,![3,4,0,-4,-2,-4,3,-4,-2,-2,2,8,-3]),(0x183cb0,![7,8,-1,-8,-4,-8,7,-8,-3,-3,4,16,-7]),(0x279453,![4,1,-9,-2,1,3,4,1,-1,8,1,-2,1]),(2325,![199,3,-294,-250,256,-120,199,-196,-44,109,-85,62,-48]),(0x12429c,![4,5,1,1,-7,-5,4,0,-4,1,9,8,-5]),(4650,![45,67,-93,2,10,36,45,142,-203,92,-63,-53,256]),(0x331a08,![3,2,-11,1,3,3,3,0,3,2,2,0,-4]),(0x9ea25a,![1,-3,-3,4,4,-1,1,-4,5,-3,1,2,-8]),(0xe7b53,![7,1,-7,-5,1,-2,7,-3,-5,4,1,8,0]),(39500,![2,-67,46,-25,19,-3,2,-32,-6,-42,-61,32,31]),(0x165a47,![0,0,0,1,0,0,0,0,0,0,0,0,0]),(70600,![0,-1,1,0,0,0,0,0,0,0,-1,0,0])]
def scale : ℕ := 1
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
theorem conclusion : AffineWireTree.Solves t15 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N15

namespace W22Vega13.C12.N16
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t16
local instance : NeZero t16.length := ⟨by decide +kernel⟩
def p : Fin 13 → CachedRows.Data := ![⟨2,0xd4adcaec,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨26,0x566f8258,0x4100100131200,[.raw 6 0x201a082082082083a820 15 0x1a0b0202c52e0d2c02c5280d261909,.raw 5 0x9ef7a3ef47d18fbd 37 0xd2f140c1a030601fa30072c032b04290196223c1e1e1d1e1b1e191e18018a0d02de072819,.diag 20]⟩,⟨2,0x1c12b990,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩,⟨13080,0x84916d40,0x6510140301120,[.raw 15 0x36676634cc6a858b31a6b854031b33d0b14636d70b319500c 50 0x211f01881d0bca1025a7030826f9300b882c10af2503fc1e59ca1d66e4190d801706c61403fc1202ca1103fc0d11ac030a19,.raw 15 0x597f9300cd6a46db35a66b52603192c8db86b2c2c99ad4980 46 0x9d32f16932713a62302e61d03cd1b01a5090dfe070e0ea12f6a2a01d1290cf22403e4b02358cc1202bff60c0a0f,.diag 12400,.diag 7410,.diag 2470]⟩,⟨4410,0xf8117418,0x7101601514032,[.raw 14 0x1f4c7d3210e7d31f4c8439f4c7d31f4c7d3210e843b086 37 0x5a1202019b852b4f9f2a03b92903b92622ba210698b61f22ba1a0698b61604a9ae1202d413,.raw 10 0x2c436ac4b12c4b10dab10dab12c4b10da 24 0x1f52d312c03881d03ea1903881003ea0b0fa8030e621402,.diag 900,.raw 13 0xa6053055cd4c12d0ab9a98302cb41a4955ceae6a60 32 0x12d12f3f292fe82311dc1208ee0e02c40d040d01e12f1693270ac6235a0d0209,.raw 12 0x8776dd9584f3dbd9586dd8775fc8779589586dd 28 0x10f02403b91d02df1b03b91801bb1403b912020d08e5242d1b7f1406,.diag 3510]⟩,⟨238,0x3fd3f2a4,0x1000110131120,[.raw 8 0x37b4b4b4af48b432b43232b4b4 28 0xd2c2d2441236c19091409126c10280c04dd030513191d010d110706,.raw 9 0xd2a1d0e865a60d0daf436bb5e8743 49 0xece2f0ad02d332c55256621441f221e241d05ec1805ca1705ca1006ac0d1e1903a930112c06d2235a1d7e0d01aa0c0a0d]⟩,⟨14,0x82e4f5b8,0x1300100111200,[.raw 4 0x1eff1ff111fff 25 0x72f0e0c010b0e03081930012c2823121b0215080e32070a0f,.diag 1]⟩,⟨14,0x49fbf108,0x1000110131120,[.raw 2 0x2aaeaaa 27 0x22c05240a23141d11190114011311100a0c640314010f17010702,.raw 5 0x9bdee945d374a6f7 23 0x72f0e0c0f070e03081930012c3223141d080d0a0c0a0d]⟩,⟨2,0x2b84a820,0x111011020011,[.raw 2 0x3575ff5 32 0x2330052f012c0a255023041e1e1d021b160d140901dc077d17012f020c020306]⟩,⟨50,0x115e0798,0x110511040312,[.raw 7 0x406d0204081020408102072 10 0xa0b02052e0528280006,.raw 6 0x314c9c71249c7b9fb249 36 0x530052f052e0a23061f021e0219040e1005300f2f05250218021402111e0c0a0b140912,.raw 5 0x108421084210d4210 23 0x132c072b172902ac281726039025780f780d23110a0302,.raw 5 0x1873b1873b0ec39ce 19 0x3224051d051b051801140112020d0214021204]⟩,⟨6320,0x10aa4f00,0x6110150403120,[.raw 14 0x1b886511b249b99b246c926e66e2274a6e21b24cf526e6 34 0x141b04da1003e00b063230322f01f02d442c04c81d05bc1960140210640c17cc0314,.diag 3410,.raw 14 0x2b35699188495c98848e4a572c34250e8df98846212572 53 0xadf300baf2f502e372c332a02c02718a622058e1e04c61d201403fe10021701c82e022a082616de23501903e61701b01208b30c10,.diag 3490,.diag 1435]⟩,⟨42,0xce6328c,0x1400100131200,[.raw 7 0x167b0204081020402daa040 27 0x2a0c030b2a03064b3001d22f032c7823361b0615180e0196070a11,.raw 6 0x354b5d4bd752f5d4bd75 21 0x152f230b0401af2e0726461d46190e0d0682030a0d,.diag 38]⟩,⟨2,0x1fd67060,0x111011030211,[.raw 3 0x6924924924 29 0x1c83001c82f0a2c012b012603c2235a1f0a1c5a1b5a1803c215020c02,.raw 2 0x1575ff5 24 0x22901260a210a1f0a1a0a160a11420d01a511012f020304]⟩]
def pts : List (ProductTerm t16.length) := [(0x8df15cfd8,3,7),(0x2858bd5df,3,11),(0x50cde4511,3,16),(0x28277e33e,3,24),(0xa2d099728,3,34),(0x2ae8c883,3,38),(0x8878cb06f,3,48),(0x827559310,6,11),(0x1de8cce56,6,24),(0xb5896df30,7,12),(0x61138e7af,7,46),(0x642ff25a,7,48),(0x53c3b0ab,11,37),(0x7b089b4f,11,44),(0xd331515f9,11,45),(0x1a53fe9d5,11,46),(0x4b84dc602,11,48),(0x158faca40,12,24),(0x22c663b26,12,25),(0x1049c4fdc5,12,37),(0x19acb57e4,13,35),(0x2a8feaf1,13,37),(0x6e68ba64,13,46),(0xfdb6138,14,35),(0x195e33e,14,44),(0x2c638d18,16,30),(0xc45deda,16,44),(0xbbf45795,16,46),(0x2344b3a49,16,47),(0x475eb854,16,48),(0xc046ebc,20,38),(0x2d2f5a616,24,35),(0x100b2e485,24,46),(0x1a42003eb,24,47),(0x363dd8b2,29,30),(0x3387482,29,44),(0xc3cdd985,29,47),(0x8d2e79f5,29,48),(0x1d9605380,30,36),(0x1cf5521,31,38),(0xb4bbfb5,31,48),(0x46eaa7a9a,35,36),(0x145cce2e,36,38),(0x11becf457,36,47),(0xbb14fbe08,36,48),(0x544d2796,9,12),(0x28e934a,7,47),(0x26e62aa,12,34),(0x36ca99a6,16,35),(0x1ebf928f,16,37),(0x10944604,24,48),(0x48b118,30,31),(0xeb8d913,36,44),(0x1369a3c2,3,42),(0xe57cde,7,35),(0xfd2cacc,7,45),(0xc5f87c1a,11,35),(0x18281d4d,11,47),(0xee069d7,18,48),(0xe1abb10,20,46),(0x2831e,27,35),(0x6f8c32e,31,35),(0x5648c0cd,3,9),(0x1e8e12,3,14),(0x10411715,3,20),(0x4c5fe,3,27),(0x216d7a,3,41),(0x2321daae,7,16),(0x22d8864,7,36),(0x10b0e28e,8,48),(0x8c77c4be,9,36),(0x217ed4c2,9,45),(0x18c1fe1d,9,46),(0xe69db3fe,11,36),(0x29e69af,12,44),(0x39f2e,13,25),(6280,13,44),(0xcd5be,13,48),(0xab3a1,14,37),(0x97a5e0,14,47),(0x1c798dbe,16,39),(0x135ac900,23,48),(0x1944c,24,32),(27556,24,38),(0x3a6f79,24,45),(0x7fc23c,25,29),(0x5196344,29,35),(0x23e9011a,31,47)]
def sqs : List (SquareTerm 13) := [(0x2b79fb,![36,-35,31,-15,-26,-6,36,-64,-6,-10,-35,48,6]),(0x1cfb6ffa,![1,-4,-10,2,8,5,1,-3,6,-1,-4,1,-2]),(0xd1016ea,![6,8,-9,-6,-2,-3,6,-2,-3,8,8,4,-3]),(0x9151e091,![1,-1,0,0,0,0,1,0,-2,0,-1,1,2]),(0x6371d,![111,-77,-11,-35,-9,-14,111,-57,-200,56,-77,82,256]),(0x8cb7a6b,![1,1,4,-12,4,-10,1,-15,2,-12,1,16,-12]),(0x9fa94afd,![1,-2,-1,1,1,1,1,-1,1,1,-2,1,0]),(0x2249567,![3,0,3,0,-4,-2,3,-9,13,-1,0,6,-16]),(0x43af8a0,![4,-4,0,-4,0,0,4,-5,-1,-2,-4,8,5]),(0x75f792a,![3,-2,-17,9,16,0,3,-5,-2,5,-2,-1,-5]),(0x45596b,![47,64,-36,-49,-32,-43,47,22,-60,42,64,24,-30]),(0x45c4762,![0,0,-1,0,1,0,0,0,0,0,0,0,0]),(0x3957b0,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 56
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
end W22Vega13.C12.N16

namespace W22Vega13.C12.N31
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t31
local instance : NeZero t31.length := ⟨by decide +kernel⟩
def p : Fin 6 → CachedRows.Data := ![⟨2,0x66bc8,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013002]⟩,⟨2,0xf4e17,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨176,0xbc1a8,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 53 0xb2602932504d82404a62301f21804a60c04a6070a0f01962f51eb2d03a32c042602ac2501aada2350203ef21d3c0e21ea0d02de15,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨2,0x13c6d6,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨18,0x686da,0x1101001310021,[.raw 2 0x177ddfd 8 0x131100104012702,.raw 5 0x846118c2308c6308 10 0x830100b020506082702]⟩,⟨2,0x436c8,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012e02]⟩]
def pts : List (ProductTerm t31.length) := [(0x14cb3be,3,7),(0x35c159,3,24),(0x9e38be,3,34),(0x16dba1,7,14),(0x35f567,7,35),(0x6e0e7,7,38),(0x2af7b4,7,47),(0x8042c7,7,48),(0x3a985f,9,16),(0x5a84bc,9,36),(0x516db,9,38),(0x59b064,11,32),(0x36ba62,11,35),(0xa4f568,11,37),(0xebbd4,11,44),(0x92eec4,11,45),(0x3436d9,11,46),(0x5b0389,11,48),(0x82702,12,24),(0x500ba9,12,37),(0x149e33,13,48),(46738,14,38),(0x1099c8,14,46),(0x3cb59,16,27),(0x1395b7,16,34),(18300,16,44),(0x478b1,18,29),(0x35530,20,24),(0xad8e4,20,34),(47591,24,44),(0x2c2fed,24,46),(0x2e49b2,24,48),(0x1913c6,27,35),(34579,27,38),(0x89aa5,27,46),(0x73b8c,27,47),(0x93dd3,29,45),(0xfd66c,29,48),(0x1e4940,34,35),(0x1a8844,34,45),(0x1b52cf,35,47),(0x49b1a,37,38),(64950,37,41),(0x39cbc8,37,46),(0x29662f,37,47),(0x301b5a,37,49),(2026,38,38),(664,38,44),(0x10a4a0,39,47),(43171,43,47),(0x24751,43,49),(0x1db92,44,46),(0x214c8c,46,46),(6655,6,24),(0x6e602,7,31),(0x5f173,9,20),(0x2de28d,9,29),(0x563b9,9,32),(0x1e4db1,9,39),(0x5208c,11,13),(0x6fc145,11,36),(16400,13,27),(19589,13,38),(6274,13,42),(0x32346,14,25),(22549,14,44),(0x3fc21,24,25),(0x10c005,24,36),(37552,24,38),(0x8ee25,29,37),(1752,30,35),(71155,30,47),(0x587da,31,46),(0x5c9e8,34,37),(0x2ba44,34,48),(0x17ea6d,35,35),(0x1dbbd1,35,46),(27065,38,46),(0xb8e04,40,47),(4286,43,45),(2705,44,44)]
def sqs : List (SquareTerm 13) := [(0x555efc,![0,0,0,1,0,0,0,0,0,0,0,-1,0]),(4780,![46,-3,-64,-7,25,10,35,-32,-16,45,-20,-15,7]),(99,![40,-256,-109,191,134,90,-25,-104,151,-206,-46,248,-66]),(223,![6,170,-94,-49,-59,-142,105,-78,70,28,256,199,-228])]
def scale : ℕ := 0x4c920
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
theorem conclusion : AffineWireTree.Solves t31 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N31

namespace W22Vega13.C12.N32
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t32
local instance : NeZero t32.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,912,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04013002]⟩,⟨2,2902,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨4500,1884,0x1600510141320,[.raw 9 0x5c9249249242e490b9242e493d924 37 0x8e52f01c52c11ca2503c21e16b61d18ce1903c21403c21118ce1046a8030715042c281d04,.raw 14 0x1f887e21f8882d1f887e220b47e220b47e2311c7e220b4 29 0x3c10023d2c3e2b1b2a7d283d2602981f0a1b0298160a1502a211320e16,.raw 13 0x924b5bdf8ed6ea694925add2498c44922172e376b7 54 0x3230642e242606a02512c72408cc23501903db1807840c03f40b07e8071604d82f02ac2e042c392608e5251afa230be61d02ca0d0211,.raw 13 0xf2e89dc4ee277eb579744ede5cf2e7973cba27713b 24 0x48d246918040dbd2401e11d01e11b781801e11401e1120c,.diag 300]⟩,⟨8,1634,0x1101301210011,[.raw 3 0x13cfe79fc9 31 0x1963001962f062c012906a0233c203c1a028e13320d02ac0b029315033102,.raw 2 0x177ddf5 19 0x192f012c012a6424141d14180a12190f013102]⟩,⟨18,859,0x10110301120,[.raw 3 0x6924924924 19 0x531012c0a1d0a1908100a0b3203050f020c02,.raw 5 0x17c9f273e73939f39 38 0x931020c0401b43001b42f092c01b42508b823281d121c3a1902c0134811680d058a0b019119]⟩]
def pts : List (ProductTerm t32.length) := [(11475,3,11),(19308,7,35),(899,7,38),(14135,7,48),(7800,11,16),(13583,11,18),(7976,11,29),(50408,11,35),(4395,11,44),(48375,11,45),(24654,11,48),(9009,12,24),(1151,12,27),(1585,13,18),(6944,13,49),(289,14,44),(2789,16,37),(3841,16,49),(1296,24,35),(32,24,38),(39,24,44),(136,24,46),(4329,24,48),(1876,24,49),(126,25,44),(3349,25,47),(1706,29,37),(9942,35,36),(10755,36,37),(26583,36,48),(301,37,38),(7292,37,46),(88,37,47),(614,38,49),(50,44,46),(1836,46,47),(7803,49,49),(42213,7,12),(8989,11,12),(2067,3,29),(7207,7,37),(346,7,44),(3028,9,16),(347,9,20),(1338,9,46),(2903,10,24),(1649,11,20),(556,11,32),(1929,12,44),(7933,12,47),(1716,13,14),(1670,13,37),(35,13,38),(750,13,48),(54,14,38),(1627,14,46),(607,15,47),(1347,16,27),(56,16,44),(38,17,44),(22,17,47),(1905,18,47),(639,20,37),(168,23,44),(136,23,46),(2355,23,47),(536,24,37),(692,24,45),(209,25,25),(974,25,36),(815,25,48),(2467,26,47),(12,27,38),(195,27,46),(795,31,47),(1729,32,47),(436,35,44),(87,37,44),(2773,37,49),(84,38,46),(50,43,47),(8,44,44),(2604,46,49)]
def sqs : List (SquareTerm 13) := [(24720,![0,0,0,0,0,0,0,1,-1,0,0,0,0]),(226,![11,-1,-16,-2,6,3,9,-8,-4,11,-5,-4,2]),(171,![0,11,-6,-3,-4,-9,7,-5,4,2,16,12,-14])]
def scale : ℕ := 0x269fb20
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
theorem conclusion : AffineWireTree.Solves t32 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N32

namespace W22Vega13.C12.N33
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t33
local instance : NeZero t33.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1f639a1,0x1010010000112,[.raw 2 0x1df7fd7 8 0x12e020128020b04]⟩,⟨2,0xcb34e17,0x1101001010021,[.raw 2 0x177ddfd 6 0x13102012702]⟩,⟨176,0x2cdacf7,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 53 0xb2602932504d82404a62301f21804a60c04a6070a0f01962f51eb2d03a32c042602ac2501aada2350203ef21d3c0e21ea0d02de15,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨2,0x10b10964,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨6,0x2bef3f5,0x104101111302,[.raw 3 0x73c9e493ff 8 0x328060b04032e02,.raw 4 0x888c888888888 17 0x22a03264b25642432230a0e190d040902,.diag 2]⟩,⟨24200,0x38fdbb2,0x110100431120,[.raw 13 0xf303fd9fede605677983cc193961076dc5bf1498a4 49 0x25e83107de30038c2c119825038c200f901e31941d2bcd19129c14038c12319410019ad803031909ba2502f11901840e06,.raw 15 0x75473be877d3aa3925aea8f50c644bee672e285202a18d431 58 0x28b73008e52e07a6972d26862c02a62b168d2607e82507cece2216841d2eb41803c21105ee0f3fa40c0a1b04dd2f15d9190d9e186e0e0f900d0a,.raw 15 0x3acd759aeb35d66c8fb759b6f8f508bacd759aeb36937d26f 56 0x79261cae2342962206049fc72e08c12c792b05c4fe2817d12705f4a02408bf8e2302fa901e558a1c558a1901a0da1502a586135ec412281b]⟩,⟨480,0x29bfb21,0x6115041030211,[.raw 10 0x235886213d74d88621886218862162d8b 28 0x202a212609b02506a023141b018c0e0bdc09050f032602ac24140c06,.raw 10 0x2393bcef8e5a38e4efb3ecfb3ecf61585 27 0x7cf2d272c3c29182601d2213c2002e80d0a0f4b25019623421806,.diag 150,.diag 450,.diag 130]⟩,⟨1430,0x2af2586,0x5410010300112,[.raw 11 0x41b836c0ecbd9760765ecbd97b2e694d2d97 31 0x1be2e072b072a01af2502de22461f0e12460e1e0b120f28461c4617381208,.raw 10 0x320c832cd3340cb34cd334cd19064334 34 0x8cc2e072c212a4d294d260cf22437ee230cf22206821011980b0a15072c03812804,.diag 1150,.diag 1150]⟩,⟨180,0x1cc8664,0x1500410131120,[.raw 8 0x4aa19aa49a72a44aa44040cca4 32 0x92c5a24019123281912140b122b1001910c038b0305131430121d0a19070b08,.raw 8 0x6c9ed06c76449e6c9e76769e9e 43 0x3f431048d30242b0d29212602c52564221e2001961e01e61902e8181417192d012c2823081d280c320a0c,.raw 8 0x709870caca7098709870707098 16 0x5a24081404091d091b0918011409120a,.diag 3]⟩,⟨4320,0x291751f,0x1005410131200,[.raw 13 0x99176bbb5ddaeed776bbb5ddaeed776bfede83b41d 46 0x1b260ac60c040df62c09da2b0d8a2a0bcd260282b32501d2f82345ce1f2a981c2a981b2a98181bb6161bb6112819,.raw 13 0xdffccce66678ed7d45ce66517399945ca2e68a7453 47 0x5a3250bc8240ac62304d2180ac6070a05a331232f232e192d012c0126232501be2302a02002b61d02aa0d0a800a18,.raw 13 0x10008004002989c1c80040020010008004002001000 11 0x9c4240209c409189c0804,.diag 270]⟩,⟨318754400,0x11c4b05,0x9810710605432,[.raw 26 0x1343094a35fc128d7f04330c8792f51504d0c25225808ed896cd3ae2e887e9bbe0a120884d0c253ae2e88 88 0x1db9f8c52e598bf12b06b8f9e02805b2ceb8250cdeb4fc230feaf3ae2205e793fe1f09ed98c01b75d39c18019ecc941703f0afbc160fd4acbe121805b2ceb82d178c922b0be1f629039ffcf6240e98d8aa23039ffcf6220c,.raw 30 0x1f631a6082739681f631a608273968209ce5a07d8c698209ce5a08273968209ce5a082739681f631a60c98ba301f631a60 62 0x4f3cba02e0202b9e5d03109e796c03001bca3b02c04f3cba02301fb84c0200edae1e01d10d5e6a01901fb84c01402f8c6e0120cdfdda01044d29dc00316,.raw 30 0x1de302ef8873f445de302ef8873f44621cfd11778c0bbe21cfd118873f44621cfd118873f4470e2d14f778c0bbdde302ef 77 0x10f3fa912e0232d2f3c82c32d2f3c82b0dbdbb8d2a04d097bdfe2305aa8ddbd62001fd9ec1e81f039cc0bdd21b01afd0d8861a03fabd83d01801fd9ec1e8160599deffba1103848590ea0e3d19,.diag 0x665155c,.raw 29 0xb74068d5ba0346add01a3695034d3444fb375ba0346d2a069a6889f66f3f927e37a3e90bb01c5a6599aa9fb89331d1 59 0x42cf972c4eb18d295e9f8f2605bbe586244bffceb02305bbe586220dd0f3de100e13d8f72c509fd42b5e9f8f2a23a1f4d5284fa68a1d4fa68a190c,.raw 27 0x51eae14bf0d3104e1d7c3a8dbfc751b7f852388c17e1a6228f570a51eae14a3d5c28a4711809c3af85f86988 42 0x4bffceb02407cce1b81d048aaaa41b05b8c2881807cce1b8140a03c2b7941b02949fb01807cce1b81206,.diag 0x8cc1566,.diag 0x1072e4ac]⟩,⟨42565700,0x22c27da,0x7610510401132,[.raw 22 0x2785429e150a785429e150a785429e150a785429e150a78542155858556169e150a78542 61 0x4a2f9b02e10b4a42b0188deac2844af9625039a9b84230291bcd8220188deac1f1bacbc1c0188deac1b1bacbc1836d8f8160291bcd8121802de862902,.raw 27 0x46127317740baee79838e3e6612bba05d773cc1c71f330963e6612c619f1d5c2976ce0ccf6f065a0fc45fa29 74 0x385c6a73037a4fa2e36ad842505f69a99030802e8fbf43110cb8b2c04adf8e62404e59de023168ee42015dee81e01bbcdd61d01d1dcba19019bb8fa142196961235f3c4100feb930318,.raw 25 0x4d61925decadadb877f7f2da1a56d8c24350b6fe5b42ad1cdf71bb77455ee32171929a41dcff668cc 80 0x9f7be3009f7be2e078ace2602b7b6d9240ba2969f2372ffc422318ba41927a4d11801e5f495101213eefc310ad7962c10e1c82b1d9c892a07f9b0832807feec267eb1ac2301b9b0fe1d08d194190213,.raw 25 0x169e04c806bf5979df6a01afd7ddc77d6677d1c035faed3c09969e04cb4f026333be8cbcefb500d7eb 43 0x6d990d9240181f39d1d7dc6d51b29c3a8180181f39d140a03b9efc92404acc81b58aff5180181f39d1208,.diag 0x1c683c3,.diag 0x124d1d1]⟩,⟨1380,0x3286ab9,0x7605100141302,[.raw 9 0xbf5fafe82abf5d07af41a0afd7f41 43 0x588b2e652b602a02ac2823942523942207c01f0e921c0e881b0a1a321623d0121e19412801962302ac0706,.raw 11 0x429aab55696ab7853e14c5a21443556aaf85 38 0x382c56260881250a942415f0226e20039a18050f01962d092a01822801962501ba0e02ac060c,.raw 12 0x6ec6ec99e6ec6ec99e6ec6ecc506ec99e99e6ec 36 0x18a120208fe3008fe2e172c172b5c2904bf2701b82616bb2508fe2303cc1d03cc190517,.diag 600,.diag 690,.diag 990]⟩,⟨1060200,0x297ee6f,0x110160501432,[.raw 19 0x647f83d8b15b80163281ec58c8ff0b194163282c6503d8b15b802b70056e00 54 0x6ce8c2e34a82b03b3f82801d9fc2506e7f0230a9be82203b3f81f57981c03b3f81b01aeb01606e7f012160781d42e08dc2657981906,.raw 21 0x15dc8b67a162c7cea91e18b1f3a78f7acec70abb9173b1c24dd3ea896df20b413b1c2 56 0xdbdcb3005b29e2d32f72c0185b31d01bbca140ae4bc030c0ae4bc31128c2c1096da2415c8f8230298df1d05b29e1903f6d414018a861210,.raw 22 0x2014e67fac69feb1a805399feb1a7fac6a014e680539a014e67fac6b018827fac6a014e6 54 0x29e6300204ceac2c04ddb22b01cbbc2a26fab4201787dc1f0795841b26fab4181787dc1608abc0151fb39c110795840f26fab40e0919,.raw 20 0x7dd4b51dae370f8cac726f2a063095d89bcb5ef3d89bc8575d46a7b5b7faae20c 73 0x180f42d2dad2a03acdb270592fe241396a62311dbca2201b5d220309f1d0398f4101206d9b63108c92c0fec2b139ea7283ff426029ce22506d9b62304b2f2195fa80e06f594060215,.diag 0x89418]⟩,⟨741480,0x4d70a15,0xa901807615432,[.raw 21 0x100caa74ec740af5a019551416a8cd793a7639ca0bce9d8e788ab466bca24e559edf6 56 0x73e43102ef8e2d08e09423718012080aa1902e17942b02b4e02801fbaa2508e0942201c8d81f0391e01b2ea81864c4174d981603bb901216,.raw 17 0x10fa487d243e936ac50fa487d243e921f48c88c644643e921f490fa4 52 0x2d2a93117c72d329b2c02d2a927478c25018e98241cb82003ecd81d0492c6190492c6101cb80d14add0031802ec2a02cbbe0904,.raw 17 0x1dccd1199f733446662333ee6688ccc466623331199f7337b99bdccd 42 0x4de912e60c62a12edd6250dc9ec200684b01b0684b01a07c5bc180684b01107c5bc0e031303b9cd2e02,.diag 0x58fac,.raw 20 0x58a01680f5b6e496f91d66a1b9ff2d680f5f035b680f58f9cf9ff2da72f548043 66 0x19912c65b82b0196ea2a1cd78c2424afbc23378a2201fbaa1903e2f21811eaac1209b1c80b051534a32c34a3292cc9ee2766c52664a9e62305de9c1d01f0a814050f,.diag 0xb0950,.raw 20 0x921a464d8a921a437970ec9d8921a464d8a921a464d8a921a4921a4921a464d8a 26 0x2a1d21d02a1d21b02a1d21802a1d2120816d0b42402a1d21404,.diag 0xb0950,.diag 0x60374]⟩]
def pts : List (ProductTerm t33.length) := [(0x6f415388,3,7),(0x8bbbf7a,3,24),(0x45278ae0,3,48),(0x6571791b,6,48),(0x73a2d1e9,7,46),(0x4d60e066,9,35),(0x6fea49,9,38),(0x4dce2f59,11,32),(0xd19d44d,11,44),(0x565c4969,11,45),(0x322c5b6,11,46),(0xa23b16c,12,24),(0x91e0a28,12,27),(0x480c987c,12,37),(0x5c2d7c,12,43),(0x3ebdef8,14,39),(0xa0d81d3,14,46),(0x7b785e6,16,37),(0x17988a,16,44),(0x1c85410,17,25),(0x28b1b96,18,25),(0x12424f0,18,29),(0x6675665,18,48),(0x20cc0da,20,24),(0x18079bb3,23,35),(0x3f7b890,24,35),(0x5a404f,24,38),(0xedaf839,24,46),(0x51286b7,24,47),(0x5a41353,25,35),(0xf66a15,25,38),(0x5300010,27,46),(0x18bdd5d,27,47),(0xe3b039,29,45),(0x3a4bbfb,29,49),(0x13193e6c,32,48),(0x1cc8479,34,38),(0x19575e8,35,44),(0x58ba2547,35,46),(0x1475c954,35,47),(0x17ecb69,37,38),(0x617317,37,41),(0x3cbd12,37,42),(0x2a96c1a3,37,49),(0x149d4d1,38,40),(0x1e46ac,38,44),(0xf934981,40,47),(0x1bd1eb7f,40,48),(0xb9696,42,44),(0x6ef5fc,42,45),(0xa652ce,42,48),(0xe77612,43,47),(0x29c2ae6,43,49),(0x407ec32,44,46),(0x288ea1,44,47),(0x27c26728,46,48),(0x5e7b33,3,42),(0x3724cdb,6,25),(0x43d23bb,20,35),(0x1a09aa,25,49),(0x1b51833,34,45),(0x3c43a4,35,42),(0xb507dc8,35,48),(0x4f4859f,37,47),(0xbaa29,42,46),(0x5faf594,45,48)]
def sqs : List (SquareTerm 13) := [(0x6cc4c3,![1,-8,13,3,2,-3,-12,5,-3,-10,-12,-10,16]),(0xa50e9,![25,30,-52,-34,14,15,36,5,2,44,-64,-52,36]),(0x163b0d,![10,-1,-9,9,-8,12,-1,3,12,-16,-4,-3,-3]),(0x2e062c,![6,-16,-9,-12,9,-1,15,-2,-1,-10,16,12,-9]),(46096,![12,-11,-18,46,-37,-2,4,37,-2,55,64,-11,-18]),(0x1ee7d,![26,10,-34,50,-49,40,-24,64,26,23,-2,-60,14]),(0x3ba419,![6,11,-6,8,-7,8,-10,-13,5,-8,6,11,-16]),(0x9d9038,![10,-13,-16,6,16,4,2,-6,0,1,-6,-1,-1]),(11898,![2,74,149,-4,80,138,-256,-95,-162,-160,-253,-147,105]),(8985,![178,129,-93,-120,-45,40,84,27,-256,33,39,10,7])]
def scale : ℕ := 0x7579e3a94e37484da7290dbdd94330b3a1878400
def width : ℕ := 210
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
theorem conclusion : AffineWireTree.Solves t33 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N33

namespace W22Vega13.C12.N34
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t34
local instance : NeZero t34.length := ⟨by decide +kernel⟩
def p : Fin 3 → CachedRows.Data := ![⟨2,28655,0x1110010000112,[.raw 2 0x15f7fd7 8 0x12e020b04012802]⟩,⟨864,9987,0x1005410131200,[.raw 11 0x2f280100200487801001bcc00801d8200400 45 0x18723028e0c04049f95314ea12c4ea12b089d2a38c426029ad41f0390e41b029ad41603f3f61110f00e07b615,.raw 10 0x15eec3b0a18bd143b035fb014050ec3b0 47 0x1b2605a3250bc82405a32304d2180ac607050d322f1d8d2d01952c0426642556f523168e1d140e0be60d34de0c1915,.raw 11 0x4008010027a66c8010020040080100200400 11 0x1f4240201f40904ec0804,.diag 54]⟩,⟨2,26894,0x10110201100,[.raw 2 0x3dd7f5f 23 0x13102052f012c0a2564231a130a120411020e100d6413]⟩]
def pts : List (ProductTerm t34.length) := [(17611,3,36),(19521,6,13),(13102,6,20),(0xa5877,7,35),(81112,7,47),(0x65a92,9,48),(22363,11,44),(0x29879,12,23),(0x38944,12,48),(85297,13,49),(18194,14,46),(5823,14,47),(3877,16,44),(20533,20,49),(14500,23,35),(32286,24,35),(9467,24,46),(49694,25,37),(2838,25,38),(264,25,44),(5438,29,45),(20484,29,49),(8794,31,35),(0x1a4b5,35,48),(4904,36,44),(262,37,38),(23658,37,46),(87224,37,49),(3051,38,46),(2708,38,48),(7211,38,49),(0x2376b,40,48),(3504,44,46),(0x2ec04,45,48),(73883,46,48),(50690,46,49),(15434,48,49),(0x2dec7,49,49),(0x18a52,6,12),(0x1e7c1,9,11),(0x1f1b0,3,11),(4134,3,17),(33826,3,18),(2418,6,25),(29227,6,37),(5794,7,44),(37526,7,46),(40726,9,29),(1324,9,46),(80838,12,27),(0x1cc2c,12,37),(66786,12,40),(32837,13,37),(1143,14,35),(3017,16,17),(3962,17,18),(3067,17,48),(7624,18,32),(40269,18,34),(67338,18,35),(127,18,38),(421,20,27),(15671,20,37),(352,23,38),(281,23,44),(120,24,49),(31476,25,47),(6569,25,49),(35498,27,35),(2894,27,46),(18525,29,40),(2161,35,44),(1013,36,38),(2727,37,37),(1242,37,44),(19604,37,47),(29,38,43),(1854,38,47),(42,43,44),(213,43,47),(439,44,47),(4508,44,49),(55190,47,49)]
def sqs : List (SquareTerm 13) := [(23120,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(21,![4,-30,52,12,8,-10,-48,18,-13,-39,-48,-39,64]),(20380,![2,2,-3,-2,1,1,2,0,0,3,-4,-3,2]),(28,![10,-2,-2,-2,8,-9,1,-16,4,-7,-7,9,0]),(32802,![3,-1,-4,1,0,2,0,0,1,-1,0,-1,-1])]
def scale : ℕ := 0x3cc00
def width : ℕ := 57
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
theorem conclusion : AffineWireTree.Solves t34 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N34

namespace W22Vega13.C12.N35
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t35
local instance : NeZero t35.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0xd6ec41cdf0,0x1101102111000,[.raw 2 0x175f57f 8 0x12e020c04012f02]⟩,⟨2,0x78bed49d1c,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨2,0x30faa31e2d8,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x277223eb1c0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013002]⟩,⟨24,0x24e93182380,0x1105104111302,[.raw 2 0x175f57f 19 0x82b032a1e1f0a1b281632120a10190f012f02,.raw 6 0x20820c20820820820820 20 0x82a0c2602ac2503902401c823280e190d100902,.raw 5 0x52eca5deca52ef7b 10 0xb2e160c0206060b2f02,.diag 8]⟩,⟨12540,0x26ddf24dd90,0x8701601514032,[.raw 15 0x3cd479a9130a074b8bf8984f351e6a3cd479a9130a2616dd0 36 0x895240396120428e92f0bb72b03a22a51d22230fe1f10aa1b41a81631f61210aa0e0a13,.raw 11 0x5f4b3f7d2fa167be967cb39122cf7d2fa59f 39 0x7da33158ef3024b42e01a1d72758ef2514fe1e13f61423c613328e1023c60d0815111401e90e04,.diag 3195,.raw 14 0x15c549f6dcb5266150b72d151e919151b72edcbb72d151 42 0x22c93132fd3002a32b03b62a03b6265a9e240188c32339b622229c12051318832718fb2301a8143c1008,.raw 15 0x43fd6f7d0ff5806610887fadefa1febc4b87fb0ff61feb7be 26 0x38a1d04f31b038a1804f3120830fe2401e91d01e91804f31408,.diag 12240,.diag 8180]⟩,⟨930,0x1fbcbc7ff24,0x6115041030211,[.raw 11 0x44f3eea0de1d9989e7deccd99b33895419f7 50 0x2de2e08fe2d202c252a02de2508fe2305bc0e050f01af3101af2f072c022602de2505bc2405bc2202842005d01846140515,.raw 8 0xb8b82cb8b82cb8b8b8b82c2cb8 39 0x7e2c7e2b18ce271ea825038e21198a200f9e1d038e1a0f9e19198a180f9e0f22f60d2d191c1202,.diag 470,.diag 470,.diag 330]⟩,⟨683820,0x6cdfb72f90,0x1610510401132,[.raw 17 0x1000080004000042cfde998000400020001000080004000200010000 43 0x11b1fd2f04efa32b01b28a2a22e3fa2214ef961f06fab21b1be9c81622e3fa1206fab20e0a1303bd992402,.raw 21 0xe570a72b85395c2a0666d0a14572b8540ccda1428b27d715d886b95c2b18c6d03336 47 0x1bebc1001eabf0e13e0b8030636fae2310994bb302de6a72e03f9d82c05e4972936fae2272de6a725078d9c100a11,.raw 20 0x4e9cb7eb8a4e5d4ad2d79ddfa4e9cbb2aa2d0ebcb2e9978fc84e9cb4e5d4b2aa2 75 0xacbfd310acbfd2f35f62612b8e42315888c2249b41409bab8100fee0a021107b4ea3107b4ea2f43edf82e02cce32b02dbb82a3cb0db2825fa261488ae243fc8aa2314c6ee220fee180a17,.raw 19 0x38795bb37ce2e3388115d9be70f2b766f9c3cab8b8c70f2ae1e55c5c65d9be 33 0x17a5c82401eabf1d01ec8a1801ec8a140801cb1d01ec8a1b01ec8a1204ece40908,.diag 0x51b44]⟩,⟨42,0x24904dadd58,0x1510014000312,[.raw 7 0x4073020408102040810206a 24 0x70b0201af2d152b152a01af25461f4617018c1646123211,.raw 7 0x405102040810204081aa040 28 0x180b0201963101962f4b2d122a0c2602f7253c205a181e161e141915,.raw 6 0xbd4bd752f5d75d4b2cb 8 0x152f2a0c04152e02,.diag 31]⟩,⟨62,0xa09a93535c,0x5401301010021,[.raw 6 0x350ffa57fc1fc1ffffc1 27 0x5311a302824080b08192f01261925642332140c100a0d32030511,.raw 7 0x408100c6881020408102040 8 0x2809160804282402,.diag 60,.diag 10]⟩,⟨1690,0x172c3b6691c,0x115401030021,[.raw 12 0x8367dc7dc7dc7dc8367dc8367dc836836e767dc 26 0x121d020d9a3106cd3006cd2702d21e028a1d02d21a05a410040f,.raw 11 0x7171ae35c84f49e2e35f8bf71e2fc5c6b8d7 40 0x68730192d012c32230a0d0c8e0a0c2d310a2601fa25089a2403f42301dc18120f039a0c03f40712,.raw 7 0x408100c6881020408102040 9 0x28090cf20804282402,.diag 1680]⟩,⟨61460,0x3a0bab6720,0x1700160151432,[.raw 12 0x2dbb6eb6eb6eb6e2dbb6e2dbb6e2db2dbb6eb6e 39 0x55df2f1eef2b0ddc2a55df22019aab1f119318019aab1601bcd11211931011930e051503b71d02,.raw 15 0x19d5dd8dbb192bf611a3a3bbb18614ddd2aae274752bf6ec6 64 0x569ae2310180c68d3012949c2e03dc802c6da42943c4dd2701df902005dcf21e0eddda1a1eb2a8191fd5b81440f09c1001aa1949a42d03ad1d01a81b05bc0e08,.raw 17 0x100008000400032bb06a288000400020001000080007c05200010000 46 0x2abd8240209982c09982b0192e42a01e6f2262ba6ca251da28c235bf01b5bf0165bf01105ed9c0e36f8e8091917,.raw 17 0xb346803151759f28cf94698cd5175981e556ca3bd52bffb1e3d45d6 71 0x3b22b28ca260588862504b3a42228bc1870d41205bc800c0183a00b05110190f63103ada63001caac2f03962c0bbe2b0ed42904be9c270bbe2602e8f82428bc1d0190b00d0517,.diag 28280,.diag 17780]⟩]
def pts : List (ProductTerm t35.length) := [(0x2615a444453c,3,12),(0xab024ea1ee,3,42),(0x3b9299b8c9ac,7,12),(0x12c31b6a8c4,7,14),(0x8c9e3a4a9a,7,42),(0xe854baefdf,7,43),(0xe2afa0ac48,7,45),(0x2e886a72fee0,9,49),(0x2687acefca54,11,35),(0x1dd2ba0fad84,11,37),(0x292695256432,11,45),(0x3fef9f718e36,11,47),(0x411c66e074,12,23),(0x1f90ac016c86,12,37),(0x31be99794a6,12,43),(0x7001ca4e1ce,13,37),(0xcc7da8c16,13,43),(0x36b22e2f7e,14,43),(0x3583f82d1f2,14,49),(0x65d7cb912cc,23,34),(0x32e77355978,24,34),(0x122b5e5c0e40,24,35),(0xa840f43c04,24,37),(0x1e0a8d960a8,24,45),(0x94c10655f30,27,35),(0x13e8f414b2,27,38),(0x6f11bfaab0,29,35),(0x1857e30652,29,38),(0x33dab066a9e,29,46),(0xa89a2f215bc,29,47),(0x141c5693802,31,45),(0xe5e8942112,32,48),(0x2d74903e5558,34,45),(0xebd375b3ea4,34,49),(0xbfd81a5550c,35,48),(0xbdc8cb48a6,36,37),(0x3f992d8dda,36,38),(0x6161d50d596,36,45),(0x1f1e2c47c48,36,46),(0x639713f41a6,37,45),(0x5c416cdeef,38,48),(0x7f39310ece,42,48),(0x1f638906e98b,45,46),(0xf728c96c310,45,48),(0xb630d5cb824,3,45),(0x4062719a600,7,34),(0x410ce9490ac,9,36),(0x152903f958,14,23),(0x1574e711550,24,47),(0x45c3f2ad60a,34,48),(0x746ef5427,43,49),(0xb3acd6bb21,45,45),(0x39b1d7159b0,3,34),(0x146e6918ec,7,22),(0x1870193c51,11,43),(0x212ab6d760,18,45),(0x5af2e950,18,46),(0x4fc471c7d0,18,49),(0x1615601ac30,28,36),(0x2595efe6a,8,45),(0xe9626e1bc,9,47),(0x59ee39b5a,12,48),(0xb429747e,16,45),(0xbc8e4a188,18,23),(0x13c748a064,18,36),(0x2f75a23c36,18,37),(0x9e92ca5,18,43),(0xa815d610,22,23),(0x36a2ec09,23,43),(0x1b59596588,23,45),(0x14b8a6dc,24,42),(0x37b05a86,24,43),(0x48887d0c,31,34),(0x18397ad0f4,34,36),(0x528fa105a4,35,36),(0x462a79a64,42,49),(0xfb506762e,43,45),(0xef4bf49b,43,48),(0x91fe90e2b,48,49)]
def sqs : List (SquareTerm 13) := [(0x1b24db1ce92,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb05dfac108,![2,-1,-2,2,0,-1,2,0,-1,-3,3,4,0]),(0x1e3888c6e06,![0,0,3,1,-3,-2,0,3,2,-2,4,-3,-1]),(0x623954966a,![14,2,-6,-13,4,-16,14,-1,-5,-5,6,6,-10]),(0x856fa6a14,![8,-2,-14,-3,2,8,8,4,-14,13,-6,-4,16]),(0xf7291dad0,![2,4,11,-6,-1,-16,2,10,-12,0,4,-9,1]),(0x46036fa56,![9,4,-7,2,-4,-6,9,10,-16,8,12,-12,10]),(0x541c165362,![4,5,-3,-8,0,-4,4,-4,-2,2,1,4,-7]),(0x132ca12e,![112,159,-29,-124,-225,-57,112,73,-113,256,239,-132,-113]),(0xcc0be1a62c,![1,0,-3,-1,3,1,1,0,-6,5,-4,-3,8]),(0x160f058,![208,-62,-255,14,217,-136,208,-256,-7,60,-6,132,-179]),(0x357a68f8b2,![4,-6,-3,5,-2,1,4,8,-5,7,6,-6,6]),(0x1c521c20,![131,30,63,-256,117,-254,131,23,-155,74,-144,-139,-39]),(0x1ab76b36,![2,-113,-226,64,250,165,2,-256,-11,221,-269,6,115]),(0x12f7e8bb6,![15,-26,4,-14,12,-20,15,26,-5,33,4,-64,27]),(0x291eaa8d44,![5,7,-9,-3,-5,4,5,-3,-5,8,3,1,1]),(0x2e36e4546c,![1,-4,-4,4,4,2,1,-3,1,1,-2,1,1]),(0x147885a3f4,![7,-2,-2,-7,12,-16,7,0,-12,-5,0,10,-1])]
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
theorem conclusion : AffineWireTree.Solves t35 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N35

namespace W22Vega13.C12.N36
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t36
local instance : NeZero t36.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x48727b4,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨2,0x6311c00,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020c04012702]⟩,⟨2,0x59b58a4,0x101001010021,[.raw 2 0x377ddfd 8 0x130020127020c04]⟩,⟨500,0x3b5dc10,0x7101601514032,[.raw 10 0x2126b9fe849ae989ae849ae6ba6298ba2 28 0x322d10120419311930052b052a32250a1f14171e1604120a100a0e16,.raw 6 0x30c30c08c30208230c30 36 0x7e83001dc2e09c42d322c01fa250c1e641d04cc1903f4140c1204cc100c0d0b19080e02,.diag 220,.raw 9 0xbe4df091918af26fac9baf57abc9b 40 0x8e53005bc2e212b492a05260da4241eee2303901803c21207b60c14155027322478230714640a0a,.raw 10 0x22a6b62a5634c8a9ad8a9d58aa2a8a9ad 19 0x111d191b111819120801fa24081d0818191408,.diag 240]⟩,⟨1650,0x1c8f66c,0x115401030021,[.raw 12 0x84f7c37c37f57c384f7c384f7c381d84fe677c3 33 0x192d121d0402ac3002932d0f2c4b251e1e0c1d0196190196141e120196101e0d16,.raw 11 0x6ea2084108274edd441375776e39ba869104 42 0x5f330012c32230a0d0be60a0a012b0b2601fa2507f224039a23121901ca18120f039a0c039a07320316,.raw 7 0x408100c6881020408102040 9 0x28090cca0804282402,.diag 1640]⟩,⟨1290,0x73da084,0x7116051040321,[.raw 12 0x869797797869797869797869797797869d73797 38 0x692d021494300b912d01812c05852502821e02821d0a8a190a8a140282120a8a1002820d0b17,.raw 11 0x41c3109b99b692810622e0692d25a98ce188 56 0x1fa3101fa3001fa2f7d2e06b92d392c202a7d250ac623501c01b41207980e0519022c172b048d25089a2403b82006d21801e614640c0511,.raw 9 0x15cae1dab95c3b572b95cae1d8ed5c 34 0x452c018a2b02be2903832638f025028c2105b21e028c1a05b21405b20d0f152e1202,.diag 670,.diag 650,.diag 420]⟩,⟨2,0x76cf800,0x1210110101100,[.raw 2 0x1dd775f 8 0x131020c04013002]⟩,⟨20,0x28ba130,0x510014000312,[.raw 6 0x2279e89e7a27a279e8b6 25 0x231023230322d042b042a32256424141728161412140e1915,.raw 5 0x174a6e94dd374f6f7 25 0x7310232307d2f072c052b322802261e1103c20c01fa091913,.raw 5 0x6d1b5a36b5ad18c6 8 0xa2f140c040a2e02,.raw 5 0x1bce4f9c9f27ce4e7 10 0x1310a30040931140c04]⟩,⟨6300,0x25d9f10,0x7610510403112,[.raw 12 0x683b6f3ae683d093aed09683d0981d214700d09 44 0x18ce3110cd2d01fc2b01fc2a18ce2506d21713d81604971209ec0e051304f63001cd2d09ec2452170191120a,.diag 2280,.raw 13 0xbb15d8aec6d2f5ed5d8d2678e74998f8b52ce17499 42 0x772c682913f62464b22311e81004b00d050d442b01a02a36bf284e2616d42313f622039a20039a180511,.raw 12 0xa02a024fde8aa024fda02a02a02a024fd4fda02 23 0x1d922402811d02811b0281180281140a02811209880904,.raw 13 0x1d70d963d5a154f567ab42a9ead0aa7ab3d5a1550aa 17 0xe8d310ce3300401aa301c9a0c15820b06,.diag 680]⟩,⟨1750,0x634d248,0x1807106511432,[.raw 9 0x1405050280e6a02830ca0a050280b4 24 0x7e2b382a04f61f03d61604f612460e050d462304161c1406,.raw 7 0x1dc78cee33b8cee3c674ee3 35 0x238030152c1fdc250cd81e0cae1d0e80190eaa142a130e80102a0d3de60c0f17232d02,.raw 12 0x8a686081ad387c08608607667c076686081a860 43 0xeec310eec2f4a2c432b102604f12510822409e223462005b2111dd80c0517121d20180e12400e08b8090a,.raw 12 0x8507b07b08507b07b0850e868507b07b0850850 44 0x50310204bc2b05cb2a04bc2901dfb82876c727078bb6232cd8202cd81821c21550f81356d2100dd60c019119,.raw 11 0xdb1dfc44778efe23c94778ef1dfc4788f11 16 0x6912e0cb60c01a00606069b2f0a2e04,.diag 260,.raw 12 0x6a7ea982d7d382d82d7d382d7d382d82d7d37d3 16 0x2d3003860c0401c3310196300ad00b06]⟩]
def pts : List (ProductTerm t36.length) := [(0x4a0ff218,3,34),(0x5bf0a6d,3,49),(0x382da31f,11,37),(0x3c7a2dbc,11,45),(0x385d7384,12,12),(0x15008c14,12,24),(0x4b4e453f,12,37),(0x34fdb47,12,43),(0xfa4dd34,13,37),(0x16e64d,13,42),(0x11e220,13,43),(0x2ec3e0a,14,25),(0x8b93e05,14,35),(0x409023,14,43),(0x14144750,14,47),(0x13f4a83,17,45),(0xc776295,18,35),(0x7fa80c0,18,46),(0x67acfc1,20,46),(0x7c9489,20,49),(0x764465e,23,34),(0x2d97c3,23,42),(0x5a05c8,23,43),(0x3b44b026,24,35),(0x5884348,24,37),(0x1f8158,29,38),(0x29fceeb,29,46),(0x1c0d9e40,29,47),(0x55d797b,29,48),(0x656af28,32,36),(0xd144bac,32,48),(0x7571531,32,49),(0x16129204,35,49),(0x1a2f8ef5,36,37),(0x103fdd21,36,45),(0x92a61d7a,36,49),(0x199ab80c,37,49),(0x73e938,43,45),(0xd5db2b,43,48),(0x1a592580,45,46),(0x5c87dc3a,45,48),(0x16d6a3ec,47,48),(0x2e36f651,47,49),(0x70a99c8,3,16),(0x143da8,10,18),(0x123096,10,24),(0x5bb2a8c,12,16),(0x23ed4b,12,36),(0x48b09e,12,49),(0x9a6a4,13,18),(0x5ad5e,14,38),(0xbeb25,14,41),(0x12cc42c,16,18),(0x2455c,18,29),(0x18077e6,18,45),(0x38f70,20,36),(0xa945da,22,23),(0x31e09,24,44),(0x36967df,24,45),(0x3a39541,29,45),(0x1a54cdf,34,45),(0x34b47dbc,35,36),(0x205f4306,35,48),(0x4db155,36,36),(0x802c12,36,47),(0xcf1bc,38,45),(0x22c50f0,44,48),(0x4184e5,44,49),(0xa885a18,45,49),(0x4f808,48,48),(0x2867476,3,12),(0x8fd404,3,18),(0x55696,3,20),(0x15bb574,3,36),(0x4b1b77,6,49),(0x164d10,7,12),(0x8bdcec,8,45),(86572,9,38),(0x14542e,10,14),(0x93840,10,36),(0x33a6f8,10,48),(0x13cdb6,11,12),(0xf2b4cb,11,35),(0x198ef7a,11,36),(0xc411fa,12,13),(0x41a95f4,12,14),(0x4ef2dc2,12,15),(0x3e132,12,17),(0xdfdd80,12,18),(0x47a85a,12,22),(0x4d46e,12,26),(0x61568e,12,34),(0xc9faf,12,38),(49402,12,44),(0xb7595,12,48),(35810,13,14),(0x1cfe9,14,36),(0x3110cc5,15,45),(0x9b8f79,16,16),(9631,16,35),(0x133e8bf,16,36),(0x37241b,16,37),(0xb67e44,16,45),(16377,18,18),(0xc26150,18,20),(0x4302e,18,23),(95836,18,24),(0x52660,18,25),(0x7332e,18,32),(0x89c676,18,34),(0x2c9f7,18,36),(0xff8d9,18,37),(0x6cc30,18,38),(34522,18,41),(0x4a51e2,19,45),(78604,20,23),(19669,20,38),(0x748e4,22,24),(0x63b85d,22,36),(0x880c0a,24,32),(32254,24,42),(0x58480d,24,47),(0x3b7390,27,35),(0x10790c,27,45),(0x4789e3f,27,47),(0x4d16986,28,36),(0xbe944a,30,36),(0x49df6,30,45),(0x44f98,31,34),(0x3429889,31,35),(0x74140,31,36),(0x5ba3f,31,45),(0x1d01c8f,34,36),(0x2eeda,36,39),(0x613c87,36,44),(0x17a7235,36,46),(0x26627f,36,48),(0x18b91f,37,45),(0x40173f,39,49),(0xefc171,40,49),(0x62f85,41,45),(75260,42,45),(0x27d43d,42,48),(0x5e2f9c,44,45),(0x217965,45,45),(0x626b4d,46,49)]
def sqs : List (SquareTerm 13) := [(0x39cfe2e1,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x1d5c252,![2,0,-3,1,-2,2,2,0,1,4,2,-2,0]),(0x541cc47,![2,-1,-2,2,0,-1,2,0,-1,-3,3,4,0]),(0x1202c26,![0,0,3,1,-3,-2,0,3,2,-2,4,-3,-1]),(0x5d2bea,![0,0,1,-6,3,-5,0,1,-6,-4,2,8,0]),(0x28f28,![52,40,-46,-64,7,-5,52,-36,-2,21,-56,-10,-14]),(0x34bd90,![2,-14,2,-10,14,-13,2,16,-8,-2,4,-9,1]),(0x67166e,![1,-2,-6,4,-5,8,1,8,-4,1,6,0,3]),(11145,![86,-170,-256,38,249,112,86,-163,-11,246,-212,1,8]),(0x65cf9eac,![0,0,0,0,0,0,0,0,0,0,0,0,1]),(0x10b7899,![1,0,-1,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 51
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
theorem conclusion : AffineWireTree.Solves t36 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N36

namespace W22Vega13.C12.N37
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t37
local instance : NeZero t37.length := ⟨by decide +kernel⟩
def p : Fin 17 → CachedRows.Data := ![⟨2,0x46a4d54a8cb9fa04,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨30,0x5bf33c85871cd23c,0x1510014000312,[.raw 6 0x206e082082082082083e 21 0x50b02192d032b032a19250a1f0a1714160a120a11,.raw 6 0x202e082082082083e820 23 0x150b024b301e2f062c032b4b280326120e3c0c3c090a13,.raw 5 0x1f87ff0fffff8421 8 0xf2f1e0c040f2e02,.diag 26]⟩,⟨168,0x20f98a0c9411d540,0x1105104111302,[.raw 4 0x11f11ff111fff 22 0x382b152a01d21f461b02981602de124610190f072f02,.raw 8 0x808080f8808080808080808080 34 0x7843007842f242c242b0c2602ac2509b02404d82302e811780e0e880b1917780902,.raw 8 0x3333cd3333cdcd333333cdcdcd 11 0x4d2e019a0c0e06064d2f02,.diag 48]⟩,⟨24,0x536c5abc78f7cf40,0x1101103111002,[.raw 2 0x175f57f 19 0x82b032a1e1f0a1b281632120a10190f012f02,.raw 5 0x52eca5deca52ef7b 10 0xb2e160c0206060b2f02]⟩,⟨152,0x43a2059db12990c0,0x5101401310021,[.raw 9 0xf0804020100804020100804033100 26 0x100c02142e082c14272822081f481d48194010080d02e8030515,.raw 7 0x790fe43f9f21fc87f3e4387 35 0x2cc42e4c2c01e42a0185292cc42559882307b61d05f81c0dae1942e60b01af15393002,.raw 6 0x33373373ccdccdcf334d 18 0x5f3101be24261f4c1d26182612050d133002,.diag 16]⟩,⟨16,0x22d88e84b1ea5500,0x1010310201100,[.raw 5 0x9ba6e94df374a6f7 23 0x73002642e042a0129642501c8231e1d1e1901960b1911,.raw 5 0xf8be3f7c5f17be31 19 0x1300205310a24021f041d021802122808050f]⟩,⟨1600,0x265e7f75ed7a000,0x116541030211,[.raw 11 0x2cb3521cee6ce75966a673fe99cfacdba9a9 48 0x3813001e62f02ac2d0c2c062a02ac235c1201a80e03cc0b1206872e4d2c1f2b172604bf2508fe2303cc1d08a4180511,.raw 11 0x6ed6bf255afcd192ad7e68b5f9a325591b5f 55 0x497c62e14a22c1fee2b02c9d8270fe126018581251bc020359a1d1bc01b1bc01a359a19359a0f01e6940d01aa1b01b9300c12049c0c06,.diag 1000,.raw 10 0x368761d876368761d8da1d8da1d8121d8 20 0x1c831039024501f01a01d50180a01c830501204,.diag 540]⟩,⟨4280,0x2615f9f3ca473080,0x5101401310021,[.raw 12 0x8e27208e28e286f8e272086f6add608e28e2720 34 0x732e03c22d5a2c732505fe1d07b21906ac10059e0b08ae0302135a14170e09f10306,.raw 12 0xa0b281d492816e6ecf281f42281a51ecfd49281 54 0x48d3040a12e072c02c22b02c92a02de2462ea2302de2206d21d4619461312c2120a19068230172c04e22706eb234e194e1001980d0e,.raw 13 0x10ab701c8c5883907855b80e156e76855c2ae462e03 26 0x3f924711d01d61b01bf1801d6120a0ce324651d171801d61408,.diag 1220]⟩,⟨5520,0x286dc149b1888e00,0x110541000312,[.raw 14 0x20f06f21f6083c1f607d81f6083c20f07d81f607d834f0 32 0x501f07980b0411fc2d02942b02942a11fc2504881f0798170eb0160798120511,.raw 13 0x172746614d2f4956068994d2e4f934c5bf86d210534 63 0x4f13069d52f4edb2d01e82c02c72a3cf82301fa120c980e018bba0b0a130eba30018a2c282b622619e42523f82203d11d13b0180cfc1123f80c33c8090517,.diag 4360,.raw 12 0xab18a48a4a34e0854d8a4ab18a4ab154d4d08a4 30 0x3ea310df42401c41f02ad1d501b0294180c03ea3001ab1d501402941208]⟩,⟨20,0x102a684444376b50,0x5110410301120,[.raw 6 0x1c71c99c72672649cc26 33 0x2100a03040a31052e0d2c0621021e01861d041a01841904150213040d0a044419,.raw 5 0xb5aeb05d755aad75 17 0x1930012c01291923320b050b0528052304,.raw 5 0x147bdfe7be8f7bdef 19 0x11f011d011806053105300a24021d0212020b,.diag 15]⟩,⟨79560,0x1c2af58f19c85200,0x1610510401132,[.raw 14 0x20008002000186b9e68002000800200080020008002000 38 0x181bf2f24a12b0aae2a0282fe22019bb21f33e61b01cf98160282fe1233e60e051333e62402,.raw 18 0x1e45479151e45484cbdfaa779152132f7ea9e298252745e454c6c72132f 43 0x12df1008f70e02e1d6030601df9f3001df9f2e46de2c1a8b2901df9f250497e41d0497e41902dcae100a11,.raw 17 0x8f2e7d6123cba9e774b3f479753cef5f477e2a94d8a3cb91e5d4f3b 53 0x8b3e4302b842c12e32a09f12910b7f42302d1f21002cbbe0d0a0f01d7942e06e12b04ed2a01d794285cb62401c8e4235cb622020f,.raw 16 0x711ab8fa711ad2e0bb98711ab8fa711a73b8711a711a711ab8fa 30 0x2ce88241bda1d1bda181ce0140801861d1ce01b0186181ce0122ec8090a,.diag 33620]⟩,⟨2980,0x1fa71c68a4fe8950,0x6510410301120,[.raw 13 0xd986cc3662738d986cc4e71b3139c415366327939c 32 0x2b4100aee030406bd2c22291a962804f12731d81d31d81901fa130cb60d1911,.raw 12 0x571571535841a4e535ad5df0aa3aa3535535ad5 39 0x1962f482c3d2a0e29482619fd231c902205d01004c40d0513012a05b228059424069b230c120a,.raw 12 0xa4a7617619f5dec761761a4a793761761761761 32 0x4e22401951f018b1d018b180805e93105e930028e2402be1d141802aa12020d,.diag 2920,.diag 2175]⟩,⟨3550,0xa4e17b53cb72328,0x117651040312,[.raw 13 0x10097fd3fea012ffa7fd3fea0130097fd3fe9ff5dd8 26 0x31f020def2d06d42b03f12a20eb1f05c61a21a41621a412130f,.raw 13 0xf5349d9aee9151d37a9a4ee91570a8e9dd7dd8e93b 52 0x3493301b932f55ad2d02a42c01982a4b253a9a231e200aee1220de0e36a60b0a170cc02e01ce2c402b1b932305b71d16cf18050d,.raw 12 0xe776c09406c09409406c09406c09409406c06c0 50 0x69cbe2e1fee2c32dc2b03d7be2701f2c52035f91d35f91a019ffb1803dec70d018f9509039cf20701821702c0300ab70c04,.diag 2060,.raw 12 0x91c91c91c656be265691c91c91cbe265639091c 26 0x5c63105c624018e1f029c1d018e180a02e33002e32d018e1206,.diag 1350]⟩,⟨397560,0xd088755157e9080,0x6101501410032,[.raw 20 0x7ffe47ffe48002a7ffe47ffe48002a7ffe47ffe47ffe47ffe48002a8002ae10dc 49 0xe120214d0862b0af5d62a04ed982168abc41f02b6cc1c04ed981a02b6cc1768abc41668a4b61202b6cc0f02b6cc0d4117,.raw 18 0x25d8e6e78a5d8e8fd363598976399ba18d66173abfb04a5d8e976399ba1 48 0x27fb2e01a3d62d20de2c27fb250295ee1d02d7aa190299df1001f7b60b03b0b6031241bc140c8d100ffe0e06ecfa0308,.raw 19 0x4a5f04452982d717cb8b0326c533a9035728eca40d5936bf8a67705ae240d5 64 0x2ff3872e01e4f52b01f59f2a69d528239ccc2447fbaa2306b0b42279821d0c8eda120a1306d8ff301fee2c0687ad270ce0f223189a190193d81402a6b20d020f,.raw 19 0x481276365527da0df717cfda9024ec6caa4093b43209024f2049e4fb431b2a 31 0x7f9b1d019ba61b018ba818019ba612080c90fc241c8b1d0ffe18019ba61408,.diag 99315]⟩,⟨8520,0xa93f44b25e4edc0,0x110651004312,[.raw 15 0x41687308fc420b43f107e20fc420b441687e20fc41f886058 32 0x781f0b8c0b041bde2d03aa2b03aa2a1bde2506b41f0b8c171698160b8c120511,.raw 14 0x2cbd4d64dcdb2f66c3771cdcdb2f6cbdb2f7767587cdcd 64 0x4ae72f4ff12d01c42c02992a3280230a800e5e920b050f309f3006b32c01b42b0399265cfc2513c42301a6b422059e1d658c1834ca1101b9f80c0280a0090f19,.diag 600,.diag 6560,.raw 13 0x127f93fc9fe4ffad1516c9fe4ff27f93fa8b545b27f 26 0x8a93110d22403aa1f03aa1d03aa180a08a93003aa1d03aa1206]⟩,⟨320,0x59dcd912a07b8000,0x1650410301120,[.raw 6 0x10a5ab9a42e438690bae 41 0x1e2f1b2c132914240a23441d501910140a1362100a0c0ac60306190f2e0f25061d0219020e040d020d,.raw 9 0x74c61d318743a633698c3a1d3198c 26 0x18c300203902e102a042903902506a023781d781904d80b0511,.raw 10 0x1fc81a0681b327f2067f1fc7c9fc81a06 23 0xa2402180a0306053105300a24041d021b0212028e080e,.diag 300,.diag 5]⟩,⟨176,0xbdab095818e97e00,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 46 0xb2602932504d82404a62301f21804a60c04a6070a0f0bf52d3d2c0126192518ce2308fe1d0a0e04ec0d32033213,.raw 8 0x808080b2fe8080808080808080 18 0x32240201be242c1d2c1b2c182c142c12050d,.diag 11]⟩]
def pts : List (ProductTerm t37.length) := [(0x1509d6dd8dd4241154,3,35),(0x2a1de8f1b94e6c82,3,38),(0x1d0c01fa6680e82e,3,43),(0xb240b79260f400c34,7,48),(0x2ab74a4f56b25620,9,25),(0x18271c0da6b5aeb2c,11,36),(0x76bf27a928816cd7b,11,37),(0x42cd847e9f5ff5057,11,46),(0xa756928fac62b4c88,11,47),(0x1b003270b5169a2a2,11,48),(0x1f1e784ad6226fa18,13,37),(0x3be4f4092f38e85a,13,48),(0x9746f7e3660d4b50,14,36),(0x288d25f55ef00c54,16,37),(0x931d4b502038bce9,16,46),(0x12578e79688e713e1,18,37),(0x1394e440c007b93ff,18,46),(0x5ac75f7921296bbe4,24,35),(0x72d84ccbca0c38ea,24,37),(0x3cc8b265d1f4c86,24,44),(0x49ad77d6a5147c0,24,46),(0x1e27f404ccdf1b15,24,47),(0x237c8847c2bf07674,24,48),(0x6194d29209c53ac2,27,46),(0x256191c1e06261388,29,35),(0x12fef9e92154f3073,29,46),(0xc9e753ea89d39696,31,37),(0x374efbea329d381,31,46),(0x267eb75bb866e6a10,35,36),(0x425112e50c03f6906,35,49),(0x2900c1f58dcd9e232,36,37),(0x14fe5c9e862fca30,36,44),(0x1e95b0a92f1201d6a,36,46),(0x3e81ce754f5ad1f03,37,49),(0xae56d439877bf8,44,49),(0x267ce59a96f125864,46,49),(0x3ef6c6626a13e56b,47,49),(0x48599e4bae0b4be2,3,37),(0x35758cfc9bee3c,9,36),(0x456015b9dcbb26,6,24),(0x579a4d078e79390,7,18),(0x2bbdc152dbfb21f5f,7,37),(0xfdde0ec83c34370,14,37),(0x3679bc5ab1dc15e,16,47),(0x2a8ff3a0819c,24,38),(0xf08a84309434110,34,36),(0x1357408def6dc4,3,44),(0x2a9e4bd30f6a585,3,46),(0x76f7cf48bcea54,8,37),(0x45dd300e35d9e472,8,46),(0x88fb906b3f41634,9,46),(0x2255b7bcc5eaf54,11,23),(0x41f2d0a217e8d50,11,25),(0xd6324cd086552a,12,24),(0x125cad31f775a4,12,34),(0x104a5801b324b35f2,12,37),(0x809412f1a1e,16,38),(0x4085bfa35d132,20,44),(0x2222d6bbf4b0d9c,20,46),(0xb00a6edf873648,23,34),(0x3b4f7d0e8e920d2d,23,37),(0x264feea6a6e248,27,37),(0x2a4b462584f54,34,45),(0x3e0be9e45e7b1d,37,48),(0x2950126fb49b,38,49),(0x548ffe8fcc2c3,44,48),(0x91018e7036da0db,45,46),(0xa8dbe6cf63a48,46,48)]
def sqs : List (SquareTerm 13) := [(0x1bcbd1e552cf8294,![1,0,-1,0,0,-1,1,-1,2,-2,2,2,-4]),(0x25172463399476c,![3,5,-4,-3,-2,-1,3,-1,-3,3,3,0,-1]),(0x1fd8b3e6b86de70,![7,7,-8,-16,0,-3,7,-6,2,7,1,1,-12]),(0x7eb20cc0c94c0,![1,49,-23,-48,-10,17,1,-24,-11,64,-19,-12,14]),(0x5ef1242dc22a62a,![6,4,-4,-2,-3,-2,6,-1,-2,-5,2,8,-3]),(0x39c0c7d13e47a0,![14,-39,-54,64,57,29,14,-59,5,32,-53,38,-11]),(0x2b729ca7d60d6e8,![5,0,-11,-15,3,3,5,9,-9,16,0,-12,5]),(0x35b2330a4f540,![36,-39,-88,59,28,46,36,-23,-21,-3,-5,64,8]),(0x3e0e964f17124,![55,192,-35,-256,-94,-28,55,13,-48,89,12,-24,-3]),(0x4733aa2973d5fe,![11,-10,-12,-18,13,9,11,24,-45,0,-32,27,64]),(0x3b75df88d5d0202,![3,-1,-1,-3,-1,1,3,4,-2,0,-3,0,2]),(0x33c45e9c0536ae,![22,-14,-30,47,14,-1,22,-22,-4,-41,4,64,-14]),(0xa5186f22c013a,![91,100,21,-256,-75,-147,91,56,-34,22,120,-47,-125]),(0xcbf56f3c9cf02b2,![8,1,-5,-7,1,0,8,4,-8,7,-9,-1,6]),(0x1991e798e3619d10,![4,-2,-11,4,3,5,4,-8,3,0,0,8,-5]),(0x8186b0a21fbf2a,![6,4,1,-16,-4,-7,6,-1,7,-4,4,1,-14]),(0x4ee4e53142e37e2,![2,7,-4,-9,-4,6,2,3,-11,1,-7,11,16]),(0x5127da93daa2,![256,-94,-323,3,113,-85,256,197,-216,74,172,-35,-128]),(0x3358752a52f582,![7,-19,-45,39,29,30,7,-52,21,-15,-23,64,-14]),(0x280cfa11c3553792,![2,2,-2,-3,0,-1,2,5,-8,4,0,-1,6]),(0xf4fb6b3e3df5b4,![5,-3,-3,-3,2,2,5,-1,0,-2,-9,8,0]),(0x187c7dbeeea0d6,![36,-20,-13,-20,6,-49,36,39,-9,-46,60,8,-64]),(0xa46ea66a4e24,![82,284,-228,-130,-88,33,82,-256,40,212,118,30,-134]),(0xdb462939eff4,![153,48,-247,-214,-116,15,153,161,26,113,342,-171,-256]),(0x1fc2d590b8852e,![28,-10,-3,-49,7,4,28,64,-51,29,-62,-14,44])]
def scale : ℕ := 1
def width : ℕ := 87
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
theorem conclusion : AffineWireTree.Solves t37 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N37

namespace W22Vega13.C12.N38
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t38
local instance : NeZero t38.length := ⟨by decide +kernel⟩
def p : Fin 9 → CachedRows.Data := ![⟨176,0x3d6af0900,0x1004310121100,[.raw 8 0x28d8d89b5a28d828d82828d8d8 54 0x2afc3104a62f792c632a10822409ba191dde1801dc1209ba1001dc0f50156b9d3108da2c049b2903f42324dc1d2c921c2cf60d03c20f,.raw 8 0x808080b2fe8080808080808080 8 0x32240232097e0804,.diag 11]⟩,⟨176,0x5a95a3600,0x114301020011,[.raw 8 0xd8282865a6d828d8d8d8d82828 54 0x6b9d3108da2c049b2903f42324dc1d2c921c2cf60d03c20f2afc3104a62f792c632a10822409ba191dde1801dc1209ba1001dc0f5015,.raw 7 0x40810077281020408102040 8 0x32097e0804322402,.diag 165]⟩,⟨2,0xc3a16674,0x101102111000,[.raw 2 0x375f57f 8 0x12e02012f020c04]⟩,⟨4200,0x4dbd63dc0,0x6510410301120,[.raw 13 0xe136c1360a77ad826c14cb1c273bd162360bbd532c 31 0x1d1f02a21015be030604a62c01e7291d260baa2218f61d18f6190baa0c0a0f,.raw 13 0xea5752ac0e722f90581d36f26d41da0eac0d6074db 37 0x12952f7e2c0e2a7e297e26099723319c2209ec1005115f2f05bc28018c240a992301e0120a,.raw 13 0x10eb816bd1e1cdb227a3c0b61d705a875bd1de8f02d 30 0x696244b1d541b4b182e140a0a9e2401871d7e1b01871801a41401d2120c,.diag 3040,.diag 2705]⟩,⟨6,0x394fe684c,0x1401103111002,[.raw 2 0x2eaaaaa 21 0x192d032b032a19250a1f0a1714160a123211010b02,.raw 3 0x13c9fc93ff 8 0x32e060c04032f02,.diag 5]⟩,⟨100430,0x2592ef7c4,0x6510410301120,[.raw 17 0x104e63ca515682573856a4827353d1a0bd54f463ba1417abbbdd4f46 68 0x468e1d0ea21455cc10340d029da8030a17d7b9310b92c82e05c2932c07912b06fbcd2547aa1f01a8ea1d03f3a61b018ed41a30bdc6190581fa1704bad012049a900d501b,.raw 18 0x18affc90b5e09fa43a619a75356e5345b52966f4776bfd4c577827e5345 73 0x2a7c6303dd22f21d12e04cb2c21d1253a86233af4190e1be9aa3146c4db2e08c92c5fb52b01cfb12a32ec9a2342c482220cdae61d6a821907ba921609d0e81317ae0e64e8d80b321b,.raw 18 0x1e99888672059a81e8b53dc7a662219c7a662059a7a661e9988166a219c 31 0x3c8a240b9a180b9a14060598ba244ebb1d4ebb1b3887183887144ebb12020d,.diag 1300,.diag 84650]⟩,⟨6,0x332aeed28,0x1401130111200,[.raw 3 0x15c9dc93ff 34 0x19311930022c32220a1d1a180a120a11320c640b32091e1719317d2f012c012a3209,.diag 1,.diag 5]⟩,⟨220,0x3ef49bdb0,0x110431000211,[.raw 9 0x1583e2ceb1587c9f2b158ac63d667c 36 0x1af3102f72f072c072a371205ee0b050d19313230032c3223141d2c180912320c320912,.diag 150,.raw 7 0x56ac7eb563f5ab56ac7cfd6 14 0x6e240b1d0b1b0b180b140a0b1202]⟩,⟨13940,0x41e03ff30,0x6151401310021,[.raw 9 0x190c86405190c80a32028c86432028 36 0x5b92c1b9d250af21e36ba1d36ba190af2140af213338a100af20d0290a2030615481002,.raw 14 0x29064d8b2fc3cd0dcca4194cad14161ed142906cbf14ca 51 0x19e812e06852b08ca2a39e82465c8230e882213f618050f1df13109fb3001aa2e662c11a22302d42207fc1909981406f01012,.raw 15 0x42a86cbf0ff195c692c9be4d97e154350b855137ca1fe365f 25 0x5b91d771b01bb1805b9120836ba2404c21b03fe1805b91408,.raw 12 0xbb2275bb2bb2bb2bb2275bb2275bb2bb2bb2275 40 0x1b8e23101b8e23003d92c03d92b03d92903d92601b8e22349f41d24fa0e0b9f880a141503d91402,.diag 2890]⟩]
def pts : List (ProductTerm t38.length) := [(0x413426efb,3,24),(0x2b3b085a23,3,34),(0x2c453b7aa6,3,35),(0x40d8b2de3c,3,48),(0xfc49069a,7,48),(0xabbc9fd68,9,25),(0x118581574a,9,35),(0x62cbd7deac,11,36),(0x3571f0946,12,34),(0x50b688a27,13,37),(0x65ec38b70,14,25),(0x163c249c0,16,16),(0x3e330706,16,31),(0x9e75bccd2,16,36),(0x434e9cffd,16,37),(0x8a0c5a2b,16,44),(0xbee2c6b,16,46),(0xeaf02d4ac,16,49),(0x2a90c5d2,18,25),(0xf7352f0a8,18,35),(0x4fdf48a37,18,37),(0xc483b5056,18,46),(0x9ba79bcdb,18,49),(0x5d89af806,20,46),(0x63df0d4ec,23,34),(0x42f1f2fd9,24,24),(0x1ae05d84ff,24,35),(0x24a4a3545,24,37),(0x3db561f1e,24,46),(0x5fe65a81,27,44),(0x2854272fb,27,49),(0x9a96f1621,29,34),(0x83e0f280,29,42),(0x12685db23,29,44),(0x5db36aefc,29,46),(0x6fa47c5f6,29,48),(0x1a30000410,29,49),(0x300b3da5,31,42),(0x40ef9d861,31,48),(0x12f74b6412,31,49),(0x14738ec74c,34,36),(0x4c472f1f00,36,46),(0xec88ea68f,3,46),(0x43e6134be,7,14),(0x2fbde1665b,8,49),(0x4499696b7,11,24),(0x272a7112e,11,44),(0x4b23d7a078,11,49),(0x1218932fc2,12,37),(0x1c8603ca80,12,46),(0x107e9d,13,43),(0xaef0e57,13,49),(0x5b419a92,16,20),(0x140815fa,16,29),(0x584e5171,18,18),(0x3a1c607b3,18,24),(0x445d252,18,44),(0x1164b323d,20,34),(0x2d5a58db1,23,37),(0x56b7cb1cb,23,49),(0x95ca90c,24,25),(0x24ec7ab27,24,34),(0x401f0b54,27,42),(0x179bb9181,31,34),(0x140af1f,31,44),(0x1e7c1a024,31,46),(0x1782762e9,36,42),(0x452dc03,36,44),(0x1470621a19,36,49),(0x8a89825,3,38),(0x5f514f,3,44),(0x2e2c4a6,3,49),(0x188b9404,7,16),(0x1a3ca838,7,20),(0xb4f01ea5a,7,37),(0x5e3ff53,7,43),(0x1667e49a4e,7,49),(0x4dca8afc4,8,34),(0x18ed06,8,44),(0x2636468492,8,46),(0xc11bccd8,9,24),(0x5d5c8c1b,9,34),(0x19112c7a,9,44),(0x19b79936b,9,49),(0x10ce38c,11,12),(0x16961d04,11,14),(0x3a6150,11,23),(0x67029dd96,11,37),(0x9795969,11,38),(0x250b1f68,11,43),(0x58f76b9e,11,45),(0x9879dfe0,11,47),(0x516806a4a,11,48),(0x31133739,12,24),(0x2ea7d5e,12,25),(0x15c34e2,14,24),(0x156c04f8,14,34),(0xf4b1e7b9,14,37),(0x5c4bda,14,44),(0x778d95a,14,46),(0x3fb451f,16,24),(0x142b195cf,16,39),(0x2d10332b5,16,48),(0xada2d8e9,18,34),(0xbc7f94,18,43),(0xcc634a3,20,20),(0xee2a0be,20,35),(0x57a7fea,20,37),(0x657a845,20,39),(0x7671258,20,44),(0x557b8c88,20,49),(0x44db2d6c,22,24),(0x505724,23,43),(0x2099fb8,24,44),(0x124c4619a,24,49),(0x7f3352,27,30),(0x218fdc,27,31),(0x5aca4360,27,36),(0x23f51ee,27,46),(0x3b3ef464,27,47),(0x3100acd2e,29,36),(0x30b2828,30,31),(0x1e0631776,36,36)]
def sqs : List (SquareTerm 13) := [(0x3283c20974,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x178dfa4ac,![1,0,-1,-1,0,0,1,0,0,0,0,0,0]),(0x1d7cdfdf8d,![1,0,0,0,-1,0,1,0,0,0,0,0,0]),(0x34ed8a0daa,![0,1,-1,-1,0,0,0,0,0,0,1,0,0]),(0x33d7f223c,![0,1,0,0,-1,0,0,0,0,0,1,0,0]),(0x19aa21b6,![3,-1,-7,-1,3,2,3,6,-8,-1,-1,-4,8]),(0x9cf33da5,![1,5,-4,-6,-2,0,1,3,2,6,5,-6,-8]),(0x5b09f114e,![2,1,-4,0,2,-1,2,-4,-3,4,1,2,0]),(0x67b9633,![0,1,-1,0,0,0,0,0,0,0,1,0,0])]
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
theorem conclusion : AffineWireTree.Solves t38 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N38

namespace W22Vega13.C12.N21
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t21
local instance : NeZero t21.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨16,0x1f7fbb4,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2750,0x267dd4f,0x1000410131120,[.raw 9 0x3aa6d34754d1d534754da6d369b4d 43 0x1c82f02de2e672c4b256e1f07981d08f4196e16018c141e1208a410018c0d1ebc03041b02932d0b2c0205,.raw 12 0x367d12d12b37542367d12367d12254254d12d12 46 0x162604a62509972406b92302ca1806b90c06b9070e03db2d132c05267d250fd02306a01d320e02de0d01fa030213,.raw 12 0x800800800aeefd0800800800800800800800800 11 0x5ee240205ee090fd00804]⟩,⟨10,0xd713d5,0x110401031002,[.raw 5 0x117be2f8be2f7c639 29 0x12d0202de300e2c2e2b232a01a01f321a018c1702ac1602ac1203db13,.raw 4 0xb55b5b5bf5bb5 34 0x32d0202c52f342c1a2b152902c5272a2601fa2301a01a018219641801b40d02c517,.raw 5 0x117be398be2f7c62f 23 0x12d02192f012c012a64240a1d0a1b0a180a170a141913]⟩,⟨295200,0x4578a24,0x8701601510432,[.raw 20 0x833277b43d80c217f3df7b43d84bc37ccd97f3df7b43d7b43d84bc384bc3c8d41 59 0x18ce2f3fa42e3fd12d0628b73004e5992b02f0942a09f8d42503ec982315c9f01f03fd88171882881612c2f81202a88210038aba0e089b960c1419,.raw 18 0x1eee87bba26f085e5f26f089bc21797c9bc21797cd175a6f089bc21797c 38 0x19d02c01cd801d01cd801933a012019e841033a00d04d3b2030e018090272efc1003adce0306,.raw 13 0x3b21d90ec87643b21d90ec8765c4ee27713b89dc4e 42 0x8b5bc2c08b5bc2b04f5942a098ff226049c80212a8bac1f049c801a2a8bac162a8bac11251318ce2502,.raw 18 0x13261369f75e654c9866efbc7b0d3261dda9d3261b1b7f0627c189cda7d 67 0x7b2d72f05f5cf2e04f62c44962b55812a0beb9e242696dc237fa21903deea127fa2110186d80e02fa9006051902c42c03ecb12703c22601afe42323941902af860a0c,.raw 18 0x2735054c2273504b00bba9e9cd4153089cd4153089cd4273509cd415308 25 0x3f2c22473a81d73a81b73a81873a8120a058ece2473a81404,.diag 0x47c34,.diag 0x2851e]⟩,⟨2970,0x268843c,0x7605100141302,[.raw 9 0xf065763b1b27832994ca6532bb0ca 51 0x1cbc230019e9a2d04af2b0ce72a028e2601d2f82507b62462862351b4172bd61640e212539a0c321901e81d028e14260d0507,.raw 12 0x9b879c964ef6668a4c8d05fa5fa5faa72964a72 64 0x1e8a3001872c04f02a07ee2601c0e32502868e24018de62309882011e811191301d12b1aaf28132603db2505e41b09881801be1510aa142ffc0e01b4bc091915,.raw 13 0x100080040022aceaa8004002001b9a8004002001000 31 0x2d6240201ab26148525288a230ad81d05ac1a05ac1808820d02f2c6041411,.diag 58,.raw 12 0x199e67b9146f46fb91d3346f46f46fb91b91b91 20 0x1d13008e22f05d60c0609fc3002eb2e11c40606,.diag 2700]⟩,⟨2,0x7a90a0d,0x1110010000112,[.raw 2 0x15f7fd7 8 0x130020c04012802]⟩,⟨7790,0x1e58a3f,0x7600100541302,[.raw 11 0x47bc2b8563dae18f7854a3e15c2a51e3de15 48 0x48893048892d02f12b07d82a108228588b252084242084230ce81816b6171cea161cea120a1901cd2d01a40d06b40306,.raw 14 0x25ed5e0e453c7c185097b6453914d7835e0e92197b6453 61 0x408830292a02f126488925788f24039a20039a1216b611051101a42c01cd2a08812801a426208425039a1d10821863a615039a1410820e03c0b8091417,.raw 14 0x20008002000800280280020005ffbe6e80020008002000 31 0x1082230228852d01cd2c308624039a2109ce1d1cea18139c0d01dd82040611,.raw 14 0x17d65f5a82a75c523ba0aa82ad9117d65f5a82aa0aa82a 37 0x10aa2f0b9b240409d330132a06d72806d72702932414e42302d62002d61903ee1505f80614,.raw 14 0x1f5bf7260a57d6df5b82960a57d6df5b7d6e0a582960a5 14 0x1a52f0201a5303aa40b02ca0606,.diag 4510]⟩,⟨8330,0x160a106,0x110100431120,[.raw 13 0x17a82421212f50484bd45ea2f517a82421212f517a8 32 0x1f53003ea2f05df2d622c621e05ae1d01c41405ae10620e1ae6031407d41902,.raw 13 0x17cf9a8cd466a2587bbfcd44b0f7e3a08a866eff77f 69 0x65c82e0185d42c0189dc2b01a0bd2965c82702982605c9a42211d2e020049fae1d0282861a018ed4190ec286186a8c0d02c51b022604c92505c20d08fe0c08ae0713f8030c,.raw 14 0x20ce5f997e695325b0847a54ccc5a0ba5c9a11e847a11e 65 0x4a13004d32f099c2d1cae23041e01ee1401e6105c03103ca32e08a62c16e22a028bd9280e882701fbd22451b42302b88e2271c62001c4c21952fc1812be142d19]⟩,⟨3540,0x20fbb01,0x6150100431200,[.raw 13 0x11ca5f22f923951ca5f2472a3951ca8e566e225512a 38 0x5f3301b260411b12d01ac2c01bb2a109b2824c3250a9421118e18118e15118e1120b60c0a15,.raw 13 0x17d7853c29f12aac1bc8c6ad583895560a6f649724b 52 0x1af303b2c132a0bc32812f9251ebc241ebc220fbc2001d2180513412f022c5025201d201902a8182e171a14059e0d1e093c0716,.raw 13 0xc8b645cdd5916c8b9bacdd74bec8b645cdd66eb375 37 0x6f52f020bc3303b2b3b2a0bc3280bc3271786242e8c2304ce2004ce1e04ce19099c150517,.diag 1770,.diag 190]⟩,⟨33150,0x123945b,0x7610510400132,[.raw 15 0x3dc47b88db69d073a0e6db4e83a2984882ccc906620cc44cc 57 0x3bfb3059d32d1b9b2b15b22a03db2546a81f0bf01b23ee1752b61617e01454861217e00e081903db2f0adf2507b6240eec2301a4123be2030c,.raw 16 0x825d825d825d825d825d825d825d825d825d825d779ff91d825d 13 0x372c02372915be0301edc00106,.raw 15 0x22d945b28b66f4ede9d45b37a76f4edb4b7ad28b6516cfc7f 36 0x3a92f01992c01992903a92701992606d2240184e82316ca101001992b01aa2a3be22806,.raw 14 0xc5f5e05781c59f1675e07167991664599157815e07167 30 0x19f32f019bb2240aae1d05f41b0aae180aae140aae0e0e19f32804ba1b04,.raw 16 0x9b3ae6446bb0945094506bb094509450945094506bb06bb06bb0 18 0x2fc53006f52e0428d02e5f8a0c01a3f40b06,.diag 22060]⟩,⟨2650,0x8c395f,0x1761015040321,[.raw 13 0xfd881e40f1fb103c7ec3f61fb0fd881e40f3464fd8 39 0x14190204922c02892102891e29b41d02891a26901902891402891329b41002890d01cf84031517,.raw 11 0x44a895128ae4e0894bb2a22ec895ce2bb12a 54 0x6a02d029a2b029c2a07b62803c1264b992501d21f0fe41b02c0180bd21605e41511b611099c0e101b0f2c092603902401fa2346100a,.raw 12 0x2e379379356dbdf2e3a1dbdfe37c759eb1b7603 40 0x2c53002932f0b2c01c82504a6246e190182186e1403b80d640c14092b02c5284b2502ca205a180a,.diag 2300,.diag 1350,.raw 12 0x7ced147ce8328327ce3508328328327ce7ce7ce 20 0x3230640c0a940b09e2060804f13004f12f322e06]⟩,⟨692750,0x1577a23,0xa110987654132,[.raw 18 0x2d87c2ed18bb46b61f0bb46b61f2d87cb61f2d87c2ed18bb46b61f2d87c 42 0xcd7d1301592872d15d32b0181f22a0cd7d12503b0fc1801d8be170589ba160589ba12021301d8be1902,.raw 20 0xb91b1796f1796f19747b796f1b91b1796f1b91b1796f19b427559e5dcebd796f1 46 0x3ddc52d3fd62c01d8be1d06019f973002beae2f3fd61e01e59c1d04fcdc197fac1403bdda103fd60e11b4c20312,.diag 0x46596,.raw 17 0x51af28d7946bca35e51af28d7946bca35fae51d728eb9475ca3ae51 24 0x6c9f296c9f260e989b2501d8be2101d8be1a0a02dcd12502,.raw 20 0x5af0f5af0f5af0f861af816fa5af0f861af8ac64cc745861af5af0f5af0fcc745 54 0x89cc52e1bd02c45dd2a1bd0291bd02608c188242c99e82301cb9a1e03a5821404a8c01007f8820c02172d832b05b2d0280195b52306,.diag 0x5c238,.diag 0x2fd55,.raw 20 0x8e0c77640476404b48b2f8e278e0c7764048e0c776404764048446e8446e76404 53 0x5f9c32d0cc12c139fd62402070bf3862f23f42c3cf62a2295ea2407a28f1d07a28f1b07a28f1804e19c1707a28f1402c0f3120415,.diag 0x2fd55]⟩,⟨2,0x25634a9,0x1201101111000,[.raw 2 0x1f5d57f 8 0x12f020604013002]⟩,⟨104500,0x1ac97ef,0x8701601540032,[.raw 18 0x1fa887ea21fa887ea2208347ea21fa88820d20834820d1fa887ea2392bc 36 0x5bc0e0201e6bc2d01cc922b6a8c2a0283e22707c8e01f5c981a07c8e01608b0d4121311,.raw 17 0x142047ed44a28101513e1cb67e2ae8304f0aba0a46d4a282d9f8aba0 42 0x2afc2f08cc2c4dac1d32801911980e08cc0d02ed9e030e2afc2755f8242afc231bac193c941040ba030c,.raw 18 0x207f381fce07f381fce07f381fce07f381fcfa02781fcde3d178f4607f3 40 0x1b92c020190c42f0bc82b0190c42705e42639e82015d71c4fbf1715d70f0189a70d3ec4f1040b15,.raw 16 0x904911c8d4a59049a9ad904911c8bf295624f8c7f8c7b46b11c8 63 0x59ae63010e62f0a81eb2e1f942b3b962a0eba2906c7261483d62424b6f22301c2ba194efe17028480120a1901a52644ae2515be230eba2041871440ba0a0c,.raw 16 0xa3564affa356497efd2ea3564affa3564affa356a356a3564aff 28 0x1e4c22428e91d28e91b28e91805be1428e9120c01b3d82423ab1404,.raw 18 0x1d6fcdbcc2290475bf1d6fc8a412290475bf1d6fc75bf229048a4122904 16 0x52842f02528430058cac0b01a4880606,.diag 32000]⟩]
def pts : List (ProductTerm t21.length) := [(0x18c39c5,3,29),(0x6f52eb,3,35),(0x26b4823,3,40),(0x134ca4f1,6,29),(0xffa39e3,6,47),(0x5d5690e9,12,37),(0x32f8a031,12,46),(0x4195719,13,37),(0x2752a3b,14,35),(0x402eca1,14,37),(0x401e6,14,44),(0xa9678,20,38),(0x156fe5e,20,46),(0x8162c4c,24,35),(0x23081b9,25,37),(0x4dbd8cd,29,35),(0x20b2985,29,36),(0x7505cc1,29,46),(0x43434c,30,44),(0x1c0d24,31,32),(0xab75f,31,44),(0x1fde65f,32,47),(0x37709e,35,44),(0x283ff778,35,47),(0x2e6e1043,36,37),(0x2b81a64,36,38),(0x165c6faa,37,47),(0x25d97,38,38),(0x14d49a,38,44),(0x2c04ab,38,48),(0x6c07e2c,40,47),(97984,42,44),(0x3c4931f,44,48),(0x379c10c4,45,46),(0x5bfd7ec6,45,48),(0xc9e4a6,3,10),(0x3b98353,3,32),(0x2c1215,3,43),(0xab1e316,6,48),(0x208f7f,7,38),(0x929884b,10,46),(0x13229f7,12,25),(0xf9dd5,16,44),(0x1d8a68,18,44),(0x3bb8519,20,35),(0x4af1ae0,23,35),(0x2656c8,23,44),(0x52eaaab,24,36),(0x142486,24,38),(0xbbd05a,29,37),(0xcd2450,29,45),(0x2faa340,30,37),(0x14e929,30,38),(0xd415c,36,43),(0x705ba72,36,46),(0x65300d3,36,48),(0x7c4274,37,46),(0x59c93,38,42),(0x3a7032,44,47)]
def sqs : List (SquareTerm 13) := [(0xc49fda,![2,-2,1,-1,2,-1,1,1,-3,0,-4,1,1]),(1407,![23,-37,81,85,-42,6,-134,256,-70,-184,76,-70,-88]),(5821,![37,53,-256,-177,75,126,182,-203,144,164,-124,-27,-88]),(16109,![61,-5,-47,20,-11,12,-14,33,-63,64,0,-34,47]),(4481,![253,133,-77,-252,-256,-65,146,253,97,-182,207,-66,-130]),(0xa62f3,![15,7,-10,-1,0,-10,15,-13,-12,3,3,16,14]),(4121,![51,-108,175,-54,-34,-55,135,-81,-24,-82,-180,68,256]),(0xa1cd20,![1,4,-4,0,2,0,3,-3,1,1,-2,-2,1]),(0x63e61,![13,5,1,-15,-6,-11,15,0,-5,-9,8,12,-16]),(0x2dbfaa,![9,-6,-4,-2,3,-2,6,16,-11,6,2,-12,6]),(0x1193fe,![6,-1,1,-8,1,-2,-4,-6,-12,4,-10,16,8]),(6294,![205,48,-248,-78,104,82,131,29,9,23,-188,-256,184]),(0x1ea528,![8,8,-12,-7,1,-5,9,-3,-7,7,13,4,-16]),(8525,![69,-198,-197,106,219,-70,4,-161,256,-180,-8,190,-50]),(0x163d01,![12,-4,-1,-9,2,2,2,-4,-6,0,-16,3,6]),(7217,![56,175,-171,-106,25,-49,38,-256,91,-4,74,183,-149]),(0x269ef,![7,-4,7,-2,0,-16,10,2,-16,-1,14,7,2]),(11476,![89,-255,-256,104,74,61,85,67,95,23,99,64,39])]
def scale : ℕ := 0x4e84ebb948f8c09b38be975da04d100
def width : ℕ := 172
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
end W22Vega13.C12.N21

namespace W22Vega13.C12.N39
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t39
local instance : NeZero t39.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x165f36b,0x1110010000112,[.raw 2 0x15f7fd7 6 0x13102012802]⟩,⟨2750,0xf756c7,0x1706500411302,[.raw 8 0xabadadab3fabad3dad3f3dabad 34 0x1a32d422b2c2a01a5256e236e2202e01f2c18161702e01602e0120217012d160d04,.raw 11 0x1718578decfd05c738dcef96f3bba9f1ce37 58 0x33962f362c372b07ca2a0aa72601f7892548a22472ec230a200188dc0c19150293270b26058f2508ae1b6c1702881505ee0a01dc0705f8060513,.raw 13 0xe1870c47a1c30e188f447a31ace1870c47a23d11e8 48 0x3e82f0241ec2b3eaf2a45c4280bd1d327018b882419b9b62302a9f72002e8c11e02a9f71902e8c115028e8f1203c217,.raw 12 0x6ed6ed913a15e839139136ed6ed6ed913913913 28 0x2932f06a8240402932d0b2c0b2a02a4246e1d6e1b6e186e176e1412,.diag 872,.diag 2050]⟩,⟨2250,0x5e0435,0x5110100431120,[.raw 10 0x2ae3ecfbab801abaaeea2ae3ecfbabaae 31 0x7d2f192c01fa24321f01c81d71193214019610320d07e8031401fa23571904,.raw 12 0x9f54a04a09f52debb79f5833bb74a04a0bb7bb7 53 0xdbd3116a22f319c2d02912c01872b0291261afa2207842005941d01f01b03c21808f41401d20f0a1b01e1250291195a0d03c20708,.raw 11 0x400801002e16bc80170b4540080100200400 51 0x3c22408fe2303c2220606bc2c04d22a02a92903dd260cca2101be20179a1e37c61c06b41a07d41837c617179a14179a134f1b,.diag 450]⟩,⟨10,0x43f44d,0x110401031002,[.raw 5 0x117be2f8be2f7c639 23 0x12d02022b022a192532220a1f0a170a160a120a0e1913,.raw 4 0xb55b5b5bf5bb5 34 0x32d0202c52f342c1a2b102902c5272f2601fa2201a01a01b419321801b40d02c517,.raw 5 0x117be398be2f7c62f 23 0x12d02192f012c012a64240a1d0a1b0a180a170a141913]⟩,⟨48,0x69beb5,0x6115041030211,[.raw 6 0x228200be820820820820 24 0x102a182604d8250390230a1b460e05ee09190f1e24020c04,.raw 6 0x29208a5aa48e38e38208 30 0x11e32d5b2c7e2902ac23039a2105940d01c80d03264b2501962342180a09,.diag 15,.diag 45,.diag 13]⟩,⟨405650,0x1b07b28,0x6501401310021,[.raw 18 0x1d4329ebfb21ca1dc12ce64c87291dd0b39907704c872b21cac87291dd0 46 0x1a6e62f21ae2c02ac9e1d02ac9e195dec1021ae0d02cdcc0c0ab6b0031001a6e62701a6e62342dc1f018bd61008,.raw 18 0x3be838ad3c50638ad323b2db0a0e2b4efe38e2b4c78eb1e3addc6094c6 66 0x5faa73009b6d22f02f4d42e60c42b6ce12a02982612eda4243de1ee2301b1de1903ffaa1202cdcc1102e8b20e051905e2a927038f2602c2d42342dc1d019bee070a,.raw 18 0x229db39cce3179637ff2633a295ce733a295d8dffb6116d8459fd9d3521 59 0x1b2903002caa32f0198932d01852b0c962a4a9c2508e0da2479dc1d01a4e21b5696183cee1726cc0e1860be274df72502b7dc2423c6185dc2140a,.diag 0x4d364,.diag 0x4de54]⟩,⟨300,0x122a3a8,0x1500410131120,[.raw 5 0x5ce5f92e4b9795f9 40 0x1d730372f028e2e412c01d7256c1f049c1d04f4196c16161405b4106c0d0f9e03161b052d021d04,.raw 9 0x75c1e367abb3ae34eb8d359d72f8d 54 0x192f012b0b2601fa2504a62403c22301b41803c20c03f407051302de2d102c01264b2507e82303901d0a0e01be0d640a640632030a17,.raw 9 0x10080402b5d2804020100804020100 9 0x5a24025a0901d20804,.diag 10]⟩,⟨36900,0x724e43,0x8170100651432,[.raw 13 0x11586fe37f22b06c28ac45631251586fe37f22b1158 48 0x32cb312b862f75932d16a32b10882a5dd12569fa1f149e1b09b4181c86177b96160382146cfc12071b0eba2301ac1904,.raw 13 0x18023ff1ffb0058023ff600b005802c011ff8ffc7fe 30 0x39a2c20842206b41f19d01d19d01919d01006b40d018090031010823002,.raw 16 0x9982810e9982998299829982a13491d053285328e34c7f1a7f1a 62 0x18ba3118ba2e01e12646ad250fb2220a0ca2c12d02b3eb2c0181a42b02e9f62a02d48a260491922101cea01f0985ac1708bec81601cea0110295840e5a17,.raw 17 0x11c996cc3b661e7baeb8498e4cc138d5c5784317bb4b58ae6e033701 49 0x562c562b05fd2a05fa2602ccb62403b1cc2201869220050f219f3053ae25088c1d04861911ca182c960d1a820942be0710,.raw 16 0x675f675f98a1675f675f98a198a1f783675f675f98a198a198a1 46 0x31a12f023a922b38f72a189c280af7832730b82416cef6230297e72002adcd1e0297e71902adcd15028e8f121e17,.diag 18030,.diag 8510]⟩,⟨2,0x6ec0a5,0x2110010000111,[.raw 2 0x35f7fd5 6 0x13102013002]⟩,⟨2,0xe2d0df,0x2001101111000,[.raw 2 0x3f5d57f 6 0x13002013102]⟩]
def pts : List (ProductTerm t39.length) := [(0x50e608,3,43),(0x2d64eda,7,35),(0xb84421a,7,48),(0x22e92dcc,9,35),(0x1179d379,11,37),(0x17b6830,13,37),(0xda9adb,13,40),(0x850b9,13,43),(0x191a240,16,37),(0x60b38,20,35),(0xc45c2,20,38),(0x7c4802,23,48),(0x2fbe145,24,35),(0x112ecd,24,44),(0x638bfb,24,48),(0x904396,25,37),(0x9df123,25,40),(0x272ce01,25,48),(0x39953,27,44),(0xd293c,29,29),(0x1275850,29,35),(0x1779401,29,45),(0x31498,34,38),(0x15a2eb,35,43),(0x359b8f,35,45),(0x57f8163,35,47),(0xecd15c4,35,49),(0xb31f7e,36,36),(0x12452d1,36,37),(0x4c59eef,36,46),(0x1c4ecb,37,38),(0x8349495,37,48),(47295,38,42),(36192,38,44),(0x2aa5bb,38,49),(0x3027a5,43,47),(0x2ad3bf,43,48),(0x1f140,44,44),(0x227ec4,44,45),(0x69b4165,45,46),(0x3b24cac,46,48),(0x10ae505,3,36),(0x2b889d,6,37),(0x11f6a5,7,22),(0x281a91a,7,37),(0x452a749,10,46),(0x68bfb,13,28),(0x724957,13,34),(63408,13,42),(0x158ffb,13,47),(0x2424b1,14,14),(0x603af,14,43),(0x473f2,14,44),(0x418ee,20,44),(75413,22,25),(15182,22,38),(0x3784a1,24,30),(0x556bf1,24,39),(0x43744,27,38),(0x1d6d8f,27,48),(29213,29,32),(89586,31,38),(86452,31,44),(0x36960f,32,49),(0x2eece4c,36,39),(0x24e8065,36,47),(0x558c09,36,48),(0x6bb9240,37,49),(0x21732,43,46),(0x2c51f5,44,47),(0x3788ade,45,47)]
def sqs : List (SquareTerm 13) := [(0xa19774c,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0xf4919,![4,-2,-6,-11,4,-3,16,-2,-3,10,-7,1,-2]),(0x2218e8,![16,10,-5,-4,-3,-8,0,-2,-5,-8,11,4,-8]),(0xbe97bb,![4,0,0,0,2,-1,-3,3,-4,-1,-3,-3,4]),(333,![29,-181,256,53,-101,-70,78,77,-49,-129,-33,85,97]),(0x1ab72,![10,11,-3,-16,-2,-10,13,-10,-15,10,-14,11,15]),(0x783eea,![0,1,0,-1,0,0,1,-2,1,-2,1,4,-4]),(0x1313e8,![4,12,-16,-6,3,3,4,-10,0,11,-5,-3,-1]),(63026,![27,-8,2,-16,10,-29,2,-13,-26,-3,-10,64,1]),(40966,![16,-9,-10,-1,4,2,3,11,-2,-6,0,-7,4])]
def scale : ℕ := 0xeb25e489eff6098100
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
theorem conclusion : AffineWireTree.Solves t39 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N39

namespace W22Vega13.C12.N40
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t40
local instance : NeZero t40.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨208,0x12c833d,0x5114031020011,[.raw 8 0xb8181825e8a718e8e8e8e81818 42 0x42664250390230d1f018f1d041b170e690d01870305130d2602c5250a9424058a23029e1801aa0c0a0d,.diag 65,.diag 195,.diag 48]⟩,⟨18400,0xb968b4,0x110100431120,[.raw 12 0x5a63353355a63355a65a65a698e71dd5dfce98e 42 0xeb03101982c03a42502f01f0bc01d0ac31902f01602f01211a01005e00d1ce00316202c03f4257d1906,.raw 15 0x69d6509ea13f4eb2467d3ad435a16369d648ce68fe35750d6 49 0x1fa2f0185fe2d06a02c142b01fa2703a92602f7250198ac2201961d02ac1801960f02170c93190a80180488170fd00d08,.raw 15 0x3c747118e231e3a3c7478e955d31c2388c7118f1d2aba518c 54 0x3f42d01802607e82339e8220826a43134ac2d01c02c03ac2a1ac8252da82462b8230bf01e19d0190bf01604b01307c01206a010031b]⟩,⟨36432,0x9ac991,0x8170106541302,[.raw 12 0x800800fe8800800800800800800800800800800 38 0x56fc2b2fb82a01c5d425038ba82203dab01f4f8817038ba81603dab0124f880e19130fe80a02,.raw 15 0x5bb434ad19472d53265cb551945e2d9a5634ad96ab2d56a1e 74 0x3f2862f08f42c0190fe2a01ddf72629cdcb2507e48c2404f2fa201ac9fa0b32111ff62c308f2b33d72a04cb8e2501c79c1b48f21948f21803e1961702c5c61504aa881404f2fa0e3217,.raw 17 0x1023a7ee33f71a0474fdc6811d3f71a04758c167ee3408ea0474fdc6 46 0x4ba2d0202c8a9e4310e9b8a2c0d91842b0899d0290899d026479be4215280a01a0183aaa80f0183aaa80d068713,.raw 16 0x60bc60bc9f449f4448ad9f449f44c89360bc60bc9f449f449f44 63 0x3ec42f7d88244cf923061ca999316cf22c01fdf32b1bbf2a1ca999276cf22601cfa28a2308c0f41e08c0f41c1d82921b08c0f41908c0f4161d82921501fa1b,.diag 9165,.diag 7141,.diag 18558]⟩,⟨2750,0x246786d,0x1706500411302,[.raw 8 0xabadadab3fabad3dad3f3dabad 34 0x1a32d422b2c2a01a5256e236e2202e01f2c18161702e01602e0120217012d160d04,.raw 11 0x1718578decfd05c738dcef96f3bba9f1ce37 77 0x33962f362c372b07ca2a0aa72601f7892548a22472ec230a200188dc0c191502aa86310dd12c15952b0ca7270edc2601e3b61f0aee1d04c4bc1b0c981936e21601d8c81547dc14338c0d03a91b,.raw 13 0xe1870c47a1c30e188f447a31ace1870c47a23d11e8 37 0x3e82f026ef33109e32b05a22a01dde62308a62035b01e08a61908a6162d8a152cae102315,.raw 12 0x6ed6ed913a15e839139136ed6ed6ed913913913 28 0x2932f06a8240402932d0b2c0b2a02a4246e1d6e1b6e186e176e1412,.diag 872,.diag 2050]⟩,⟨499550,0x1270590,0x6501401310021,[.raw 18 0x18c3a91973007e148fac80cc01f90c60b20309b7cd55d349bcd26f10c60 57 0x1ba912f259d2c02fafe1d02fafe1901b2f8101da60e16ca0d02f4a20c0ccc8e031201ba9127499f2570f2232d941f1da61e7dcc1017b8030e,.raw 19 0x1ef254c013805a53004d5813c02d2980271cedab4ffb210b670f6ce1ea441b 65 0xff99b300ff99b2f0bc4e12e149e2c0192a72b018f832a1ff2b62453ad922303c3c81207fb9c0e05153c2c03b32b07a1b02704c22602d2d6232d941d01e1e4070e,.raw 18 0x25fd230fa2cdc85f82baf90b3720c3e8b3720dfd6ba6dae9b6ba6d8dfd6 53 0x3edf9300489f02f1bf72d12d22b029e2a0bbff02416ac1d02eaac1b16ac180b96172bfe0e166dfb271bf72503c3c82401a4e21408,.diag 0x66562,.diag 0x5f47e]⟩,⟨16,0x1a47190,0x1540310121100,[.raw 5 0x8bddd24611842318 37 0x126192532231418020f320c32070a0f01af2d072c022901962401c8235a1d0a19280d3211,.raw 5 0x10843568421084210 8 0xa24020a09060804,.diag 1,.diag 1]⟩,⟨2,0x2dd997c,0x1101211000,[.raw 2 0x3f5dd7f 30 0x13102122b082a03902332220520051e05190515051201b410640e03c217]⟩,⟨24,0x12c15ce,0x1110310200111,[.raw 4 0x111ff1ffff111 33 0x1cb2b01942a39e82304881e0488160488130be61004880f04a60e05d513073102,.raw 4 0x333dd3dddd333 19 0x142f012b5024081b081402100a0e050f053102]⟩,⟨37570,0x223f204,0x7601501410032,[.raw 17 0xf8ee7c7741c49f1dcf8ee838941c49f1dcf8ee7c7741c4a0e2599d4 49 0xe922f0202f2da2d02a4ea2b019aee2a02f2da2502f2da230cc28e1f0194a4170aae96160293f8150999f2124a920e4b17,.raw 14 0x23ce8f3a3ce22796a48f3889ec3e16c2c7cb1f2c7c96c2 45 0x7d310d95300d952f02d12c0ac41f1adc1d1adc1905a214109e10320e05a20d4efe03180e92251aaa230af01006,.raw 15 0x198835cd9b313276474cd989eb33e327accd9962a2c541988 60 0x1ee8b3106eb3002b4e52f02ea2c0cd02b08e32a04dbf42407fb92231ca41201a2840e05150ce33101af2d40bf27072604d823460d16e80a19c60710,.raw 15 0x4c6b3e875ed5762f55baf6a7d0ebda9f43af6b5ed6bda9f43 30 0x38b93138b92f02a12b018ff42412881b1b8c0e0c0ba5273ba62412881406,.diag 37500,.diag 26290]⟩,⟨36850,0x23fb9a4,0xa980765141302,[.raw 11 0x6948dd1bb4a022d29a512469404408b4a694 37 0x8cc2d03c32b029e2a06b92504a62304a62212f41f02ca1812f41612f412146e1901dc0d04,.raw 16 0x888b888b888bcb0f8cab888b888b64f760ab671da09f9a2d9a2d 68 0x1a52c01a52b0cbf2a1bc02604b78e250599942404938c2323880e051106bfb93106bfb92f01a1912d1ae82b1cb02a04d9fa2502ccca1b40ba1802ccca1405b0ae0e1915,.raw 16 0x54c854c8ab3854c854c8ab38ab3854c8e4ba54c8ab38ab38ab38 46 0x56b82f02059ec12d01abbc2c02a1a62b1ca09b2701abbc26029aa21f028c9a19029aa2150ba6be0d2e83b4063215,.diag 4514,.diag 4514,.raw 16 0x800080008000a58eea6480008000800080008000800080008000 12 0x4b8e24024b8e0901d4e40804,.diag 5064,.diag 27192,.diag 26642]⟩]
def pts : List (ProductTerm t40.length) := [(0x2e8ca1c,3,43),(0x18acc038,7,12),(0x23d4a9ab,7,36),(0x2118eb,7,43),(0x12a5840,7,45),(0x226a09c2,11,45),(0x2a9b629,12,25),(0x162138a,12,43),(0x1bad5b3,13,35),(0x8082e21,14,35),(0x873f43f,14,37),(0x7cafcb3,14,47),(0x227845,18,43),(0x7e60750,20,35),(0xf61d4,22,44),(0x7e1d4d,23,35),(0x206a21,23,43),(0xebf0edc,24,35),(0x62d6b0f,24,36),(0x4e6af6,25,37),(0x108f23,25,43),(0x322c3ae,29,35),(0xabb2e18,34,36),(0x160dc0b4,35,37),(0xb9d631,35,43),(0x16cba512,35,47),(0x1fd2c64a,36,37),(0x798677,36,38),(0x1d6e87bc,36,47),(0xa579a75,36,49),(0x5aaf22,37,38),(0x4e9644,37,41),(0x22e6f9,37,42),(0x2a1ace,37,43),(0x7a9177,37,44),(0x244e863,37,46),(0x13147d20,37,47),(0x5c0fece,37,49),(0xa071d9,38,49),(0x1448b8,43,47),(0xcd1ed5,44,45),(0x20afd3e,45,46),(0x1eabe87,49,49),(0x134d527,3,36),(0xda33ab,6,49),(0x4412c08,9,35),(0x2900ba,12,24),(0x2378631,12,34),(0x3ab8f9,12,44),(0x1bdb3db,12,47),(0xd10fd,14,43),(0x118acf,16,43),(0xa3701,22,35),(0x21fd01,23,49),(0x14eebb,25,25),(0x60676c,25,48),(0x4e2407,26,35),(0x32de0ab,27,35),(0x45dac7a,31,36),(0x1796ea,34,44),(0x318761,36,45),(71473,43,44)]
def sqs : List (SquareTerm 13) := [(0xdb71e9b,![0,0,0,0,0,0,1,0,0,0,0,-1,0]),(0x2d071d6,![0,1,-1,0,0,0,0,0,0,0,0,0,0]),(0xe556e0,![1,-1,-1,-3,1,-1,4,-1,-1,3,-2,0,0]),(0x2846e,![17,-9,-23,-46,15,-14,64,-9,-13,41,-28,5,-7]),(0xa2bcfc,![4,3,-1,-1,-1,-2,0,-1,-1,-2,3,1,-2]),(89898,![64,42,-18,-15,-13,-30,-2,-8,-19,-31,46,15,-33]),(29403,![57,0,-4,-2,37,-12,-40,47,-64,-9,-47,-45,62]),(580,![47,-154,-21,164,256,-193,2,-120,71,-154,-113,198,-25]),(0x842c48,![1,4,-1,-3,-1,-1,2,-3,1,0,-3,4,-4]),(0xfc070,![3,7,0,-10,-4,9,-2,2,-11,16,-11,-16,4]),(94446,![64,27,16,-48,-23,-33,-26,32,-43,-31,42,25,28]),(742,![117,-256,225,-112,-18,-56,117,108,68,-41,-221,157,-211]),(44892,![16,38,-12,17,-18,-42,26,19,-27,-15,22,64,-4]),(0x40a4877,![2,-1,-4,-2,3,0,2,-3,1,0,1,1,-2]),(11173,![59,-58,35,-2,-17,25,-25,36,-2,-2,-15,-61,64]),(7011,![77,-68,-70,19,6,-18,256,-88,29,29,-29,-68,-8]),(0xc5e7b4,![1,-3,4,-2,0,-2,0,0,1,1,-1,2,-4]),(77904,![64,18,-4,-14,-40,-25,9,10,-19,-19,40,46,9]),(5039,![99,-172,-106,170,256,-66,-87,-35,-82,-82,-21,136,15])]
def scale : ℕ := 0x6779a8a945b47de8710012d8100
def width : ℕ := 156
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
theorem conclusion : AffineWireTree.Solves t40 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N40

namespace W22Vega13.C12.N11
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t11
local instance : NeZero t11.length := ⟨by decide +kernel⟩
def p : Fin 15 → CachedRows.Data := ![⟨2,0x1c9c5e2fdeb692ccc40,0x1101001210001,[.raw 2 0x177ddfd 8 0x12f020b04012702]⟩,⟨2,0x3e0e78978c8730192a8,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x164741d51b759839114,0x1001001210001,[.raw 2 0x1f7ddfd 8 0x12f020127020b04]⟩,⟨2,0x53f40166265b290514,0x110110201110,[.raw 2 0x35d7f57 8 0x127020b04012f02]⟩,⟨2,0xbae3fdb063c6b2ba0c,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012e02]⟩,⟨650,0x28f1ea13ff756d9059c,0x5000140131120,[.raw 6 0x1db2cb1d76c39d39db2c 32 0xb2c3725101e7a1d01801910140a1206110180100a0d0492030217031d030e04,.raw 10 0x154ce739ce4be5533933748334bece739 39 0x642d042b07264b2503e524018723391801b9031005267d2503f42301c21d2c0e6e0d01fa03020f,.diag 500,.diag 500]⟩,⟨146,0x142585d9f57e4ab8428,0x1540310101120,[.raw 8 0x41b1b1ac6841ba41bf4141ceba 44 0x192e04b02d012c07a22464230a1e08100a0d320c09c4030a15022c232501aa2305206b1d270d2d0664030511,.raw 8 0x768f7b9de1768f768a76767b8f 22 0x2724011804140602d424491d491b3f18211449120a0d,.diag 29,.diag 9]⟩,⟨15010,0x72253c2b12e1f321c,0x7101601514032,[.raw 15 0x3cc479891369e623cc489b4f311e623cc47989136a26d7766 39 0x39e1202048fd92b028ddb2a0bdd290bdd2675a22115898e1f75a21a15898e160cbdb61202d413,.raw 11 0x6780999e33c678cf01333c04ccf19e33c04c 32 0x19e2c0cac240696230b8e1d0b8e1908d210019e0d0cac0b3ddc031202bc1402,.diag 8510,.raw 14 0x224f3a2f0eb940525fc3ace8beecd13d69d70ebc3ace8b 48 0x1fa02f172a37da287fca2458862301b81f06bc1201adf40b031170a72d452b49862745266be82305b21d01c5d40a050f,.raw 15 0x426276291450f396bb68a28ec52131386284c5145228a3b14 26 0x4801d02f61b04801804801225a2090a4da224018a1b04801406,.diag 6500]⟩,⟨208,0x9e15c63791aa628200,0x5114031020011,[.raw 8 0xa7181825e8b318e8e8e8e81818 45 0x92602e3250b8c23342004b81d018e0e03960d01f00c05c60314130d2602c5250a9424058a23029e1878070a0d,.diag 53,.diag 195,.diag 65]⟩,⟨850,0xaf80793f441b1aa4f8,0x6151401030021,[.raw 10 0x30834cec39ea9d24d3dc4bfdc749d74d3 48 0x192f092c142502e823082001ea1d6a0d500c320b02f2030215142e04c92d19271425089a247823101e08190a8a030213,.raw 11 0x3f07e1061f83f0830fc1f87427e10620c3f0 30 0x812020c2c182b01f32901ff26279c2503a621781e03a61a7814780d0f15,.raw 10 0x248652346031092194921a8922488d194 23 0x3c224551d551b4d1815145512020d01c8240418201406,.diag 625,.diag 105]⟩,⟨650,0x6174d2944f3639d6b4,0x1000150141320,[.raw 6 0x1db2cb1d76c39d39db2c 32 0xb2c3725101e7a1d01801910140a1206110180100a0d0492030217031d030e04,.raw 11 0x36a8010020040080100200400801a2a00400 33 0x1960c021e2c182b162a252602c52502ac2301961f3c1c3c1b3c185a165a110419,.raw 10 0x154ce739ce4be5533933748334bece739 39 0x642d042b07264b2503e524018723391801b9031005267d2503f42301c21d2c0e6e0d01fa03020f,.diag 500]⟩,⟨1100,0x7121b52a5c99f41010,0x1000410131120,[.raw 5 0x7b5ad63d8f639ed6 25 0xa2c3225141e611d6419141414126410140d03900314031d02,.raw 11 0x225b7b6f6deabb44b6f512e6244a896dedbd 51 0x21cc2d01ac2b01bb2602f72543982405ee231e0d04d80c04d8074398030a150b2602932506822302f01d2c0e6e0d01dc03020f,.raw 11 0x3be8c718e31f6577d18ddf3be77cefa31c63 20 0x1a524211804038124371d371b1618371437120c]⟩,⟨730,0x20884dec2d28a3b99c,0x7651401310021,[.raw 10 0x31840501bacb6cc4d4d28bbd2b4ad28d4 41 0x22c232503d12401aa2305206b1d2c0d190c2d06640314192e04b02d012c64230a1e081009c403020f,.raw 7 0x64479324bc88e5a3972f223 41 0x1cf42f08e52d01a22b01e32a1c902301bdba221dec2020e81e1aaa190c8e1615a0125a170d14050d04,.raw 11 0x4187b8ffcc26ac830f720c3f5831061ffbdc 20 0x71d071b0218071204ce090a0594240518071406,.diag 585,.diag 685,.diag 25]⟩,⟨2018,0x27b5c25444af7ea5d0,0x8171601543021,[.raw 11 0x70f20640f87813e1e40fcd8d11a3d07a0903 40 0x6e2e2a2c01eb25378a2412a4235e200bae1d05920d01dc0652c003051506862d012c01be230a0e08,.diag 1738,.raw 12 0x7dc7dc8367dc7dc8367dc7dcfbe7dc8368367dc 49 0x12120209932c02cd2b41852702cdd12501e0f82001c6f61d41bc1a0185ba19019fbc1841bc1701c6f60f01fafa0d01b919,.raw 9 0x1883360f1156c419aac6bab55b0666 55 0x592e52f08bc882d15ba2b212a40ba250db29c240bca982302cdd61e03b49a1c5dae164694135dae0f06d2e40b02ca1b011839140a0d06,.raw 12 0x8247ca7f709cfac8247ca8247f78248247f77ca 18 0x91d091b09120eae09080f88240918091406,.diag 1598,.diag 90]⟩,⟨4390,0xc359e82e3fcb88351c,0x8761501430021,[.raw 12 0xe221cf20bda5030edb152fbc0d5fbcf58f58152 50 0x102c019b25169d2407f223192004f71d02900d01b90c3c0b01b90605bc03167d2e19d02d052c3c2705bc23321e38dc03020f,.raw 14 0x1fd87f6203c7f61fd880f1fd87f630fe7f6203c80f1fd8 41 0x14120203db2c4a2b0eba270195d32560fc205b981d1faa1a3bee1941d2181faa175b980f66e00d2519,.raw 9 0x1f804fe3f17bfc026f609bddeff009 39 0xf9e2f7d2e10d72d582b04e22404e223322006f01e06a41c641204f81003ea0b02196314190d04,.raw 14 0x20847cea00743e30108211f3a8211fb78212084801df3a 20 0x291d291b101829121bf2090a1f8c241918291406,.diag 3405,.diag 4265,.diag 285]⟩]
def pts : List (ProductTerm t11.length) := [(0x1285c1094a6102338334,3,7),(0x3394fd2c31c9d261bca4,3,11),(0xd950b314766ec6370e4,3,24),(0xa265d01d219b948fa10,3,34),(0x2c1a846b6fa44c0bcc,3,43),(0x7ee46f042eab3c7969d,3,45),(0x1043d8e8abb64c271ab4,3,46),(0x7869ae22292899a4a04,7,10),(0x6802083ef5ebf88ad6e,7,37),(0x260e250a59448fae2,7,38),(0x1c3e2868efdd58cfd71a,7,47),(0xf40da3b20c1cffb068c,11,32),(0x1f3f14c65b2d5ebe75e2,11,37),(0x2ea51c6c3b288b7045c2,11,47),(0x2ba9263dec6789b32fc,12,27),(0x5097a61f40f334378dc,12,31),(0x5708c3d12d3ef7d2aac,12,35),(0x1e832e22321359e5ba38,12,37),(0x13ceb129a29624ce0db4,12,40),(0xf861cc687b987d70fa,12,43),(0x1e78b6ac18d9027584a9,12,45),(0x37f9591ae37d3379c,13,28),(0x74a262ca4a86e8a584,13,31),(0x9d0d2d49aeb59878a0,13,32),(0x14cdd867b50bf027f0a,13,37),(0x3b125610a777a9162de,13,47),(0x6ef70a1175b6f55cc6c,14,37),(0x34ab8e4a20a94483d63,14,45),(0x22866e25c51a284caa6,16,37),(0xa658c2842b259d274,16,38),(0x4f65508fe20cf4d34,16,47),(0x3688b6ea98449bc15ce,18,45),(0x87c556d393e2221a58,20,35),(0x1744b5abdeadd31348,20,38),(0x3d39087e2d10ddb3c32,20,45),(0x263fa078e3db81b76,23,38),(0xa6859b14b14100b300,24,32),(0x5bbb8326b39981514c0,24,35),(0x12b324fd269f5fe4a90,24,37),(0x23db5b14083d81d0cc,24,44),(0x390460635dbdd490f60,24,47),(0x14f2fcd93f66ad4db8,27,38),(0x3719525df25c090ff84,29,45),(0x359cc02cc05357135e,31,38),(0x3af02af995e892afad,31,45),(0x1b2f1927d94c4257a6,31,46),(0x14593499af7d701b186c,36,37),(0x1793150478da86126ea,36,38),(0x3a85591cf4e14504f0,36,43),(0x404c603483a10a,3,41),(0x1282629bff57d1e4,11,44),(0x8d6fe271d45d1a09e,14,47),(0x3b3ad526644c394,16,43),(0x2fd7dd1325eea30,18,44),(0x71ec065cf3d352fc,24,30),(0x28a190b6c4307a2,27,37),(0x2090f140797cf5d853,36,45)]
def sqs : List (SquareTerm 13) := [(0x167569e176405bee,![19,20,2,-64,-7,-34,19,-36,5,-31,20,63,-14]),(0x6d2b0e0fc9a9888f1e,![3,-3,-8,2,6,2,3,-8,6,1,-3,-1,-3]),(0x1948915587da9e99e,![8,1,-16,0,15,-8,8,-6,4,5,1,-16,-8]),(0x7f834270e32d56a1dc,![5,5,-2,-6,-3,-5,5,-2,-5,1,5,8,-1]),(0x3e9a1ea8a5c4790e,![27,-24,15,-24,-10,-8,27,40,-58,45,-24,-44,64]),(0x288671a047b616f634,![2,1,-4,3,1,0,2,0,-2,4,1,-3,-1]),(0x7befd7a0e9b0482a,![35,10,-73,42,22,6,35,-8,-25,64,10,-52,-23]),(0x1199cb5d6f494f2914,![5,12,-7,-10,3,-13,5,-10,4,-5,12,12,-16]),(0xa8cc371c73253fa,![4,4,2,-10,-13,3,4,-34,7,-9,4,64,-7]),(0x252fc9c22e7f0e2142,![3,-3,-5,2,4,1,3,-4,2,1,-3,-1,0]),(0xab5a183ca0272c2afa,![8,-1,-10,2,6,-3,8,-7,0,4,-1,-1,-3]),(0x241ff5e991a42f7c,![2,-3,17,-64,23,-39,2,-21,35,-40,-3,5,-8]),(0x7b5337e6e722c282,![17,-19,24,-45,-4,-18,17,-31,2,-20,-19,64,21]),(0x4ede94351b25546262,![0,3,-5,2,3,-1,0,-7,7,-3,3,3,-8]),(0x9f518567b6b8f3c8,![10,-12,30,-64,-2,-26,10,14,-15,-11,-12,-2,35]),(0x1ee7a2949ee7a22aba,![4,-3,-1,-4,3,-3,4,-8,4,-4,-3,7,1]),(0x47d5d1d1d2a39880,![32,-25,-8,-33,26,-25,32,-64,30,-32,-25,56,4]),(0x15abcc766976cf10,![208,-193,-153,-30,102,36,208,25,-170,246,-193,-243,256]),(0x17654e9a4d8290b2,![157,6,-238,41,47,28,157,-256,40,50,6,237,-84]),(0x1e8b9b3341ef925a,![1,13,47,-59,-15,-46,1,-10,-3,-42,13,64,4]),(0xc4627204e18369a2,![54,-16,-3,-64,7,-42,54,-30,-39,15,-16,55,45])]
def scale : ℕ := 1
def width : ℕ := 97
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
end W22Vega13.C12.N11

namespace W22Vega13.C12.N29
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t29
local instance : NeZero t29.length := ⟨by decide +kernel⟩
def p : Fin 20 → CachedRows.Data := ![⟨2,0x13cd9dcd,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x13bb3f9,0x1101000210001,[.raw 2 0x177fdfd 8 0x130020127020604]⟩,⟨160,0x1c4a4b4,0x1000410131200,[.raw 9 0xf57abd5eaf57abd5eaf57ae564f27 10 0x12602012c6e02320006,.raw 8 0x3bdbdb9f773bdb3bdb3b3ba9a9 30 0x3902d102b0b2603f42406a003050b052514230c20141d020e0e0d0a030e,.raw 8 0x808080bce48080808080808080 8 0x3c24023c09640804]⟩,⟨38,0x12b7711,0x1001010300120,[.raw 7 0x3e8509f427d09f4284fb242 25 0x22d020d2c19251a2101b01d01a61901b010320606be032d11,.raw 6 0xfc713f13f1d71c4f3f1 25 0x112d02192e012b01f024018c230a203a1c0a0d320664030a13]⟩,⟨38,0xd104c7,0x151401310021,[.raw 6 0x2e49452cb92b92e2eb92 27 0x12c05253c231a1d0c0d0a0b0a06050f0d2d01271824020c24030a,.raw 4 0xd33d3d3d33dd3 38 0x562b512a0fe92701c824219a2306c320191e07841c06c319191506c31206dc1003c219052d02,.raw 5 0x108409c8421084210 8 0xc091a08040c2402,.diag 36]⟩,⟨160,0xcc2222,0x1761015430211,[.raw 8 0x4182780faa4178aaaaaadc7341 45 0x530012b0f280525011d091b1718081605140712300e140902191930642d012c01267d2501fa245f200a1e0511,.raw 8 0x727272a4a472a4a4a4a4724072 26 0xf2c2129122605f8251a211a1a01960f01960d0f111928012604,.raw 3 0x1d8e3b6d89 23 0x5a30022a642714232120101e2419101614120313012002,.diag 50,.diag 100,.diag 90]⟩,⟨38,0x84167,0x110101311201,[.raw 3 0x64b2cb25b2 29 0x4a2c5a2b3e2a6b2603a92501a02103c21f03c21603c21101c813022d02,.raw 6 0x313cfc4fc4fc4f3f1c4f 25 0x192e012b01f024018c230a203a1c0a0d320664030a13112d02]⟩,⟨42,0x2b80fca,0x1000510141320,[.raw 2 0x15557ff 29 0x152c32252a1e01d21d01d2192a142a1201d2102a0d06c8033715012502,.raw 7 0x3b8b15dc57715dc58b95dc5 30 0x52d021a2c422b662a0187260dbd2503902102ca1f02ca1602ca1101c813,.raw 6 0x11c71bd347146f14fe6f 33 0x3902d152b1526192505ee24089a03190d012c462302201e1d020e0e0d0a03050f,.raw 6 0x20820b3e820820820820 8 0xc24020c091e0804]⟩,⟨112,0x2389c07,0x6115041030211,[.raw 6 0x1a9a644c99af5a9a699a 49 0x2f2b088b2a1c90280a912601fda925779224018c1f15821d1582180cac1408d61203d6112c880e04d81b062f0924232306,.raw 8 0x9b42425ecc9b4e9bbeb2b2424e 41 0x1e2f282502cf231020491d100e370d3c0c5003051302ac2d0c2b2f2606eb2517ea24058a187817320f,.diag 23,.diag 105,.diag 35]⟩,⟨180,0x5e39f90,0x1650410131120,[.raw 8 0x35c1c1bc5d35c630cb3030e4cb 41 0xf2f018c2d052501f02428231e0c14060298030211012c0f255a230220361d020e140d0a063c030213,.raw 3 0x1d8e3b6d89 22 0x6929662610af2501d42101d41a1e181e0d1e0f012002,.raw 8 0x749279a1fb7492748d74747992 20 0x2d2401180514062d24091d091b0818041409120c,.diag 30,.diag 5]⟩,⟨38500,0x4b92d9e,0x8760100541302,[.raw 9 0x148a4521f076a43e1b4f8543e29148 59 0x4a0dd2e07c7fa2b04809b2a02abf62125e9dc1f0284ee1c07e81b0284ee1a1fa018028cd61725f1c41625f1c41213c41001fa1b282e3223100d06,.raw 17 0x100497cbebfdde0ef2f36f8024c0265f3d6ff773e39c190e0be7958b 56 0x1913005fd2f05c62d05aa2c05c7260eb02402c62001f81101fcac031202c52d1bb32b1a982a23c6281df12550180bfa161afa0e64090513,.raw 17 0x102d5816ac0b57171a7a1d816ac0b5605ab938f7e95bf4adfa56fd2b 38 0x5d5250291b8240452842d03a42b0682263ed9250188dc2320e81d1bac0d6db00901a4880312,.raw 17 0x10000800040002000100008000400032cc9000079de4000200010000 45 0x18c4030204a7fa303daa2d168a2a02ba293daa2804a7fa277ad42401f5a82301dce42001c4a01955cfb0052d17,.diag 210,.raw 16 0x3834ce98c7cc3834c7ccc7ccc7cc38343834c7ccc7ccc7cc3834 17 0x18fcc3002018fcc2f0dcc0b029f980606,.diag 36760]⟩,⟨1260,0x223a198,0x7160100541302,[.raw 7 0x408102040d1020408102040 29 0x8b22b04b42a322503f42128801f141c2bf4162bf412640c4113280702,.raw 12 0x78b67d7e5a0156f78b94d67d7e57e59a794dc77 44 0x1b43001b42f01b42d092c122604f62436200e122b092a0ca72809260ac62501b4165a1507840e03c20a0513,.raw 11 0x47583756ec1b0db6b06e0df9f566f060db0d 44 0x12c01b425028e24122040120a0be62d402b0cc0277f2601e12508862303dc1d401c741808c20d25a2040a17,.raw 11 0x2f25e54397950ea1d43bef2f25e543a872f2 34 0x28e30049c030401962d362a06290196280ac62702ac2404d823049c2003e0190513,.diag 40,.diag 900]⟩,⟨2,0x8b5204,0x1301001210001,[.raw 3 0x49248b4924 6 0x20602022202,.raw 2 0x1f7f5fd 8 0x13002012f020604]⟩,⟨58,0x75c3e54,0x6101501413021,[.raw 4 0x91797f1f17ff1 26 0x32c282414231c1d1419061214100a0d01a0030513042d032704,.diag 8,.raw 6 0xa2be2b6d8ad8adb6d8a 27 0x182300f2d0a28052514240a23081e021701e60605131627080a04,.raw 5 0x10841188421084210 8 0x809320804082402,.diag 50]⟩,⟨1034,0xa8acca,0x7610510403112,[.raw 10 0x200802001d38c8020080200a1a0080200 35 0x1fd23001c12b0d2a1fd22807842309ec1f02e81b0cd4160e880e1913038c2401860304,.diag 262,.raw 10 0xc1304c1cff3f3073fcff3fcfcc13073f 38 0x2933002932f1bf72e209d2d0b2a019a2908cc244986230c84200c841004a60a191702bf2802,.raw 10 0x20080200e320080200802008020080200 11 0x38c2404fe0804038c0902,.raw 11 0x4c6e88cea6333a67531a634c6674ce99d4c6 14 0x1c62f0201c63004fe0b038c0606,.diag 638]⟩,⟨6880,0x27e06b9,0x650104131200,[.raw 14 0x191f7eaeb95861632f8cbed6f647d91f8cbf5a98cbe185 55 0xbf53001ed2f08b32d2b2608b32510e6240c02b12c4e2a36832803d92620e8251dce2413821f018e1b05f615018e1415ce0e53fe0a0519,.raw 14 0x2cd86979f4091c96dac6e96da47e2cd85b69f40c6ea472 42 0x4f13008b32807b2200604b02f08fe2d152b09bf2511f2240e1d0e1b03bc182c1701fa140ae00d3c0718,.diag 430,.diag 2580,.raw 14 0x2779cd9d8879de5887621e7799de6779621d887621e779 14 0xef92f021af0300bf72f35e00606]⟩,⟨3086,0x4adef9b,0x7601501413021,[.raw 12 0x9b55456419b54b1bab47dc7344b641babbab44b 46 0x7d307e2c3692240eb0230ea21d03b81901ca1201be1006b40d09e20c5fbc030517642f05b52d7e270390230a1e0a,.diag 1386,.raw 12 0x69e69ee5e69e8f48f469e8f47988f48f48f4798 41 0x21ef3016c02d0d862804c9251a8c2410fa230aea1e01ea1701fa1220c0060515052b02ab270aea0a06,.raw 12 0x90467a90420affe90467a90467a90490490467a 23 0x1821d01821b01821801821203e6090a0dfa2401821404,.raw 13 0xf9cdd54191f390648324191f38f9c83241920c8f9c 13 0x6430020ba3300c872f188e0606,.diag 1300]⟩,⟨2,0x38be21,0x1401001311002,[.raw 3 0x4924924526 9 0x20302012b012a1905,.raw 2 0x177fdfd 8 0x130020127020604,.raw 3 0x4d248a4924 8 0x206020130012f04]⟩,⟨48160,0x3d1b68b,0x160105431200,[.raw 17 0xf3115138bcc465bb6b8477988d0ec5e622f3117988ebcc65bb72ddb 44 0x50d03050d02f02ad2675ca240810902c05b02a0393902819ef260499c02501daae2401a1a01501a1a00e0511,.raw 17 0x1774d7afbc60967906dd5bccbdb756d765b3c835148b756ebd6301b9 48 0x2297303ae5283ae52533de20081ed02f3ef22d01932b07d4257d9e24621d621b18a41802b4170dd6144ba00d03a40718,.raw 17 0xf3b284c443139e7650c4e68c24c50b5fa52e7c862734611a3092e7c 61 0x2e33024fa2f3ae52d060783ce3001c0bf2b1e9e2a01f4c8290a95e12835d5f6273a809c2401a5ac8823138dd02007c4921c10dfa4152292c612019119,.diag 3010,.diag 18060]⟩,⟨3650,0xe9676d,0x160105431200,[.raw 12 0xb1d659659b1d659497cdfb1dcdf659f87145cdf 40 0x6c32f01e12d112c0601b9301a2b2f2a039a2840260997255a2001aa1560125a0e06b40c02f20618,.raw 13 0x17477e13f0ae8e59aba3aab955d5853a1b15f533585 49 0xa9428452606eb2514a824068220020b148f30148f2f289e2d672b1a2918e72509e22401fa1d03f4170886141e9e0d0617,.raw 13 0xcbd5624d0d97b4ec9a1d4f32accbd9a1cd0e686cbd 46 0x10ff3003f92f06d22302070bc3280ec9270fe42402c02304ce2006881e04ce1904ce1503941407a20c0ece060417,.diag 600,.diag 1475]⟩]
def pts : List (ProductTerm t29.length) := [(0xe96f844,3,6),(0x72f7d37,3,23),(0xdb298f2,3,37),(0x51211e6,3,38),(0x1666a15e,3,40),(0x43c88af,3,43),(0x1414f772,3,45),(0xe4596e8,6,13),(0x62bfa24,6,23),(0x1e9f4fb,6,29),(0x273865f,6,43),(0x4c55f718,6,47),(0x19029964,6,48),(0x2de0c039,7,12),(0x35b9025,10,38),(0x385f8fa6,10,45),(0x6d3e7306,10,47),(0x2601e49c,12,23),(0x726338c2,12,35),(0x3f0c934f,12,37),(0x653195a6,12,40),(0x5b71d3b,12,43),(0xf996ca3c,12,45),(0x11d78c2,13,32),(0x146f3c1b,13,37),(0x63759e3,13,40),(0xcda09b,14,14),(0xe7ff8a,14,44),(0x22881cd4,16,37),(0x6d7e7d0,18,37),(0x2a11ee0,20,45),(0x81f787f,29,35),(0x257f007,29,36),(0x19d9962,32,45),(0xd614e6f,32,47),(0x18c04c0,35,38),(0x2874b38c,35,40),(0x6957a58,35,45),(0x1ea4d344,36,37),(0x3c8c339,36,38),(0x2e6abfb1,37,47),(0x1d3bacfc,37,48),(0x6097a,38,44),(0x1a3e2ef,38,47),(0x1d05518,44,47),(0x14465d40,6,9),(0x860d7d,6,38),(0x5c07b8,11,37),(0x813b4e9,12,36),(0x278846,12,38),(0x5ac4cb4,12,48),(0x3a6b9a,37,38),(0x3cc3253,37,46),(0x1ef0bd,38,39),(0x4850a,44,45)]
def sqs : List (SquareTerm 13) := [(0x1978b015,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x7298f,![4,8,-64,27,-7,29,-28,29,26,53,30,-49,-19]),(0x224cc48,![1,0,-1,-2,-1,-1,1,-2,-1,2,4,4,-3]),(0x32474,![3,24,-64,7,27,-12,8,-30,31,39,-31,13,-23]),(19707,![47,-28,66,-129,-65,-4,-110,-154,44,-85,-39,256,-41]),(0x4643a,![2,23,11,4,-7,-64,34,12,-13,10,39,29,-20]),(6064,![79,254,19,-37,-256,-15,-98,72,5,77,-110,-59,47]),(0x2cd793,![7,-2,14,10,-16,-6,0,6,-6,-1,0,7,10]),(0x89e2f3,![3,-1,1,-6,5,-7,1,-12,-7,0,3,16,-2]),(0x2358281,![2,0,-2,2,1,0,3,-1,-2,4,-3,-1,2]),(0x17e1a1,![9,2,-10,9,5,-2,11,-4,-10,16,-10,-5,7]),(6426,![256,91,-153,-102,-136,-46,179,37,169,-125,21,30,-46]),(9258,![25,93,213,-95,-256,50,80,-172,-104,-9,30,179,-71]),(0x3791364,![4,-1,0,-2,-1,-2,-1,2,0,-2,1,1,1]),(0x945de8,![11,-1,-16,-1,9,-8,13,-15,10,-1,4,13,-12]),(97948,![20,-10,-2,-9,26,1,53,-5,-64,27,-26,-10,34])]
def scale : ℕ := 0x174877982b00491cbf7ac1d6182400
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
theorem conclusion : AffineWireTree.Solves t29 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N29

namespace W22Vega13.C12.N45
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t45
local instance : NeZero t45.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0x62e3adf,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨2,0x125bdf0,0x1010110101120,[.raw 2 0x1dd775f 8 0x127020c04013102]⟩,⟨2,0x914769,0x1101111002,[.raw 2 0x3f5d57f 6 0x12802012e02]⟩,⟨38,0xc822fb,0x1001010300210,[.raw 7 0x3e8509f427d09f428591f42 29 0x22d024a2c5a2b3e2a6b2603a92501a02103c21f03c21603c21101c813,.raw 6 0xfc713f13f1d71c4f3f1 25 0x112d02192e012b01f024018c230a203a1c0a0d320664030a13]⟩,⟨303750,0xd2620b,0x9180107651432,[.raw 15 0x140e281dafc8a074000d7e5afca000140ed7e5afcb5f9140e 34 0x2bf92f2bf92e21b32b0fe92a7b861f11ca1b019e9a1601c1ae121057f23057f22304,.raw 17 0x12b209597b5382565e646f6a77b538337412b2f6a77b53bda9c12b2 57 0x9a2c33107b59c2d2fbb290eeab8250eb2982302fbd81d02fbd814029ce21302fbd81205f7b010029ce20d03dace0c041903dace300e882304,.raw 19 0x2b03469d34d3a6ae49614f1469d34f2699a82e3c9a669d35fc482ca3860f7c 56 0x1e12f17a32607ff862430c21002c0a80c0a04fac92d04f62b10be2a7b862813a22608a7bd25258e23319c2001ccce1c3fae1b01f6b40e16,.raw 19 0x4c59d8aa3b9528e62cec551dd8a47154753476ec5234453a88a763fa6c7f4d 50 0x3ec982d632c04b2c02501f1f02001ccce120a01f68c3001f68c2f1ea72b16c02913ab2712e3262d801862b81401f9ce0d12,.raw 20 0x8dbba72446724468dbba72446724468dbbad7e408dbba7244672446724468dbba 41 0x3b7ba2f0203e3b32d08e52b08e52a08e52903b7ba28048fac240afea02357f22069bc1c06eef40c14,.diag 15750,.diag 28800,.diag 0x318f8]⟩,⟨33640,0x9f74dd,0x7161501430021,[.raw 15 0x44833f6eedf6241985fe28e92df6b48eb9e4d3c51f8a38eb9 60 0x1be3312584301d2c0192ff2501f3f42402de230183b21d17e8193ba01330d01025a00d01e1bc0c051915ff3010ff2f35e52d05e427469e236dec030c,.raw 16 0x7c437c437c437c437c437c437c437c43ffab7c437c438d418d41 13 0x572602572b01e4ea0421fe0106,.raw 15 0x40008001fcd14f756128000ec022804000800100020004000 55 0x64803111a48e2d0d802b04802a0edf8e2804802612fda62420ce9c2332802201aa801e01aa80121aae9c0b23192c92240a80227eb40a06,.raw 16 0x93086252832c5398d700942a6252930873509308942a832c6252 28 0xcd81d0cd81b05f2180d9212080183b4243a1d3a1b07a0180d92140a,.diag 1940,.diag 11750]⟩,⟨33050,0xe33201,0x170106541320,[.raw 14 0x62e18bb9d218bb9d2e74b9d218b862ee74b9d2e74862e 45 0x1818d3167a42d05952901cec82501cec82329a81d29a8141efe1329a81252d0101efe0d33d20c041933d23002,.raw 16 0x8fe658e658e68fe658e658e6905c8f708fe658e6da008da2c4a2 46 0x37802f028e267622063b2c37802b4a8d2a0bc32815ea260ebcc52504a1b21504a1b21104ce0e17860c1786061917,.raw 16 0xca79805f805fca794cbbcdd58bf94e91ca794cbb4cbb991995bd 66 0x2ef2c01ac2a58bd2801bda12501f4922402a4fc220199ea200db81d0cac1806dc1406dc12051703ae2f0ed32d09e22509e22401fa1d1019158c1805ee1731c80d12,.raw 16 0x80008000800080008000800084bcfc5e80008000800080008000 12 0x9bc220209bc0601f8de0504,.diag 1450,.diag 19830]⟩,⟨60,0x19721e0,0x5141001030211,[.raw 6 0x2082080c820d20820820 26 0x42a06260196253224051d191b051805140512640c0515142302,.raw 7 0x3d44c5172bc8a55ebd79122 34 0x1e311423210c2d0a0802f73003c22f4b2d212b4b2812260bdc2403f42303a4183213,.diag 45,.diag 33]⟩,⟨2,0x164fd15,0x1000110121100,[.raw 2 0x1fd775f 17 0x192d012b012632243203190b0131020a04]⟩,⟨277200,0x20174f0,0x7101601514032,[.raw 20 0x810d87d4b0810d87d4b0810d8810d87d4b0810d87d4b0810d8810d8810d8c4ba8 29 0x3c943102b426041cf02b0eb82a78a8240190b01f01a8b8160190b0120c,.raw 15 0x1a80351f9600d47e58fcb1f9600d401a8fcb1f963f2c01a8 40 0x2b5b03101b8d83002b5b02502b5b0233df01d3df0197be0147be01301b9d0103df00d147cd83002,.diag 78815,.raw 18 0x17a21444ff84836dbb9460ad1ed8948ff3524d517872eb47b6e120cd517 66 0xcf8eb3104e0812d40e42b5acc2a09def0285acc2636efb82438dbb0230eb6aa120a13119d30028acd2f04d5fc2d05ed2b04ffab2708cdfa2330d21d09abf80a0211,.raw 19 0x47d9f67603126d54aa96882e90d04cec063ecfb77298fb3f21a0a24dab3b01 33 0x47fa2468fe1d68dd1b50d5186ca4120a07f2ee2403a61d03c71b1bcf186ca4140a,.diag 0x25328]⟩]
def pts : List (ProductTerm t45.length) := [(0x13110c24,7,10),(0x4adafa3,9,35),(0x24a30446,10,35),(0xbe6245,10,38),(0x194ae778,10,47),(0x169d616,10,49),(0x1257bb49,11,37),(0xf22b6ce,12,23),(0x7286c44,12,31),(0x102904c9,12,37),(0xd3ae2e4,12,40),(0x9b4e3c,12,43),(0x55d52c16,12,45),(0x2e1e00b9,12,49),(0x486e2ba,13,37),(0x2d557ee,13,40),(0xbd188,16,43),(0x2772dba,18,37),(0x3186919,21,47),(0xad6409,22,45),(0x1424ccb,24,48),(0x142caa1,29,49),(0x548870f,32,47),(0x50f068,35,42),(0x476678,35,43),(0xffd361e,35,45),(0x252df0f,36,38),(0x101e81d7,36,40),(0x9207fb,36,42),(0x155dd68,36,49),(0x5473df,37,38),(0x69f850f,37,45),(0x37ac8de,37,46),(0xb5f1f0,38,45),(0x1a6ea6,38,46),(0x260298,38,48),(8228,41,43),(0x2fa3f2,42,49),(0x1ce0b7,43,48),(0x11796d6,44,46),(0x26c254,44,47),(0xb07e696,45,45),(0xf89c70e,45,48),(0x5b45fe1,46,48),(0x4afcb2,47,48),(0x4de278d,3,40),(0x26d9726,6,36),(0x24b9323,10,45),(0x442c0ff,11,48),(0x1c44f7,12,18),(0xd2aaa,12,38),(0x289a69,13,32),(0x261888,13,42),(0x19cec6,13,43),(0x4547ed7,16,37),(0x48a750c,16,40),(0x48dce81,18,35),(0x14937b,18,43),(0xeed156,20,35),(0xa54df2,20,45),(0x2477c80,28,35),(0x152dedd,29,35),(0x8f67d,32,36),(0xc93c1,32,41),(0x29cb413,32,46),(0x325aeff,32,49),(0x459430,35,38),(0xcc10a6,35,40),(0x18ce7c,37,41),(0x1c7be14,37,47),(0x31343,38,38),(0x30c6bc,40,41)]
def sqs : List (SquareTerm 13) := [(0x9cd1a9,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0xfb28ff,![1,4,-4,-3,1,1,0,-3,-1,4,-1,-1,-3]),(0x2503f,![5,16,-16,-11,4,5,1,-12,-6,14,-4,-4,-11]),(0x3b1902,![4,-6,-9,6,5,6,-2,11,0,4,-5,-16,6]),(92063,![43,25,10,-45,-21,-64,26,51,-45,10,12,-9,30]),(0xbd10c6,![1,-1,-2,-2,-1,3,-4,1,2,1,2,0,-1]),(18486,![67,38,-256,14,61,-43,187,-63,4,219,69,-3,-147]),(4421,![24,-15,149,-141,-112,-142,37,90,-178,50,256,213,-77]),(0x157fa0,![1,-5,0,-5,7,2,-5,8,-16,13,-5,-8,8])]
def scale : ℕ := 0xc52faacc932668e21e7a62840
def width : ℕ := 149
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
theorem conclusion : AffineWireTree.Solves t45 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N45

namespace W22Vega13.C12.N46
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t46
local instance : NeZero t46.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,0x2cb91,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12e02012802]⟩,⟨146740,62535,0x7610510403112,[.raw 17 0x14f0f8c939ccb69e1f4f0f548ad0656b9137d13a4bc9b65ce65b7d13 62 0x15af3179a52e4a2c20d92b17ab2a0190fb2504ce2307d02001c7961f09bc1d2fcc1c01bed01617e60e031b099a2b018f290186e2226be81702cbfa12050b,.diag 27010,.raw 17 0x4b9925cc92e6751038d8d25ccea207fde7a881d440a1c5c97336d03 48 0x6a9fb2e04bee72d02bf2a22f2297cce240dbc9c237cce2201e5f62002dcf41005133bbf2d02dcf42835f42317e62008,.raw 16 0x431eb484a2a0a70ac1fe6cb8b484431e7906431e6cb8a2a0b484 33 0x4a2a02423e11d21c31b39a91839a9143295120c1afa2415c81d17e61b07941208,.diag 99670,.diag 0x1c0d4]⟩,⟨10,54009,0x1001010300120,[.raw 4 0x4cc4c4c4cc4ec 23 0x42d02052f05251e241423081d020d0a0c0a0628030513,.raw 5 0xf8c5f17c7318bdf1 38 0x12d02182b1d2a04f12709e22303c22202ca20281e01f01c02ca19281602a21201f01004d819]⟩,⟨22,0x2258f,0x1000410131200,[.raw 6 0x1d8e37637637638f3763 38 0x32d0208b33101932c01b02b2d2a01852602a22106f01f03ae1c03c21606f01103ae0e04d817,.raw 5 0x8c630846118123d8 35 0x1c82d0b2b0b2603902404a603190b062c0126192503902301a01d0a0e460d32033211,.raw 6 0x208209b0820820820820 8 0x624020609100804]⟩,⟨22,83872,0x5010410301120,[.raw 5 0x1b842108421084210 24 0x372f6e2d37256e246e23161e421d161901dc0314130b0c02,.raw 5 0x9ba6e94dff74a6f7 23 0x73102142d012c2d282824018223121d0a19018c0b0a11,.raw 6 0x1c91c93272472471c924 25 0x431020a2f0f2d052528240c1d041b02180417061202110515,.diag 11]⟩]
def pts : List (ProductTerm t46.length) := [(0x620bb,3,25),(9317,3,43),(0x23b28b,7,35),(0xafd13,7,37),(47264,11,37),(14009,11,44),(0xa5d70,12,31),(0x1ff8ec,12,37),(34470,12,38),(0x63f7e,12,40),(25179,12,43),(0x2e8f5a,12,45),(54076,13,37),(31357,13,45),(13010,13,48),(58284,14,46),(0xae9be,28,47),(42345,31,35),(72496,32,47),(31991,35,38),(0x19797d,36,37),(23154,36,38),(14981,37,38),(0x79936,37,45),(0xa1666,37,46),(0x765ce,37,47),(0x3d013,37,49),(828,38,44),(17848,38,45),(24400,38,46),(3704,38,48),(34780,38,49),(5922,43,48),(915,43,49),(58712,44,47),(0x3dd99,45,45),(0x5c917,45,48),(0x8cb2d,46,49),(82160,47,49),(0x788bc,48,49),(0x2643db,6,12),(0xdb3c7,2,35),(0xa86da,6,36),(39716,6,45),(0xf082f,7,48),(0x2e630f,7,49),(0x19116,11,32),(0xaf7c8,11,45),(0x708ca,11,49),(13011,13,14),(18025,13,32),(404,13,38),(6826,14,29),(0x67e42,14,35),(0x4a003,14,36),(0x45bed,14,47),(6271,14,49),(14787,16,32),(12232,16,40),(22054,18,18),(0x43574,18,35),(45764,18,36),(3664,21,47),(16195,23,48),(17544,25,45),(0x1d7e8,27,35),(34861,28,35),(17019,28,48),(0x1e711,30,35),(26841,31,49),(0x76918,35,37),(0x9d657,35,40),(45203,35,43),(0x14ef27,35,45),(0x10d4aa,36,45),(307,38,38),(0x29887,40,47),(2581,41,48),(210,42,44),(12325,44,46),(0x6e42a,45,46)]
def sqs : List (SquareTerm 13) := [(50539,![1,4,-4,-3,1,1,0,-3,-1,4,-1,-1,-3]),(342,![16,-25,-38,24,19,23,-6,44,0,17,-20,-64,22]),(2261,![11,6,2,-11,-5,-16,7,13,-11,2,3,-2,8]),(87,![19,-6,-24,0,-19,-3,-36,17,-10,47,64,5,-32]),(11,![39,-130,-66,-226,-147,251,-116,-106,256,-159,84,50,98])]
def scale : ℕ := 0x50371d290
def width : ℕ := 76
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
theorem conclusion : AffineWireTree.Solves t46 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N46

namespace W22Vega13.C12.N41
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t41
local instance : NeZero t41.length := ⟨by decide +kernel⟩
def p : Fin 7 → CachedRows.Data := ![⟨2,0x1918ae80,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨29000,0x3220a440,0x7610510403112,[.raw 14 0x22e6afd971f920336c5c7ebf68b9a2e68b9971f5c7ebf6 46 0x28853152f72b1f9c2a01d0f42302e3f21f03c7bc1601f61501dffe1211f81039e60e1c150ef62403d01b08ab1206,.diag 23665,.raw 15 0xd411a823507894623c1a83c4a39617a382ca235046a0f128 42 0x18d261bc52501c1c2234ff61012a20e0b820d378a03020f01c7e72e07ff2b06de2a21862305aa0e020b,.raw 12 0xafc386afcafcafcafc386afc386afcafcafc386 23 0x71a4240baa1d0baa1b0baa1808ac140baa120c02fe1402,.diag 25575,.diag 25985]⟩,⟨2,0x4fceab70,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨3610,0x483d6d94,0x1000510141320,[.raw 5 0xec630e7608e23b18 40 0x1cb82e02e72c0eb52505ce1f16b81d16cc1905ce1605ce1221fc100b9c0d388c030a17021d020e04,.raw 13 0xf55868c345eab0137aac345eab013809f5be0270d1 44 0x5f2d2618043c8f2c41ce2b21a02a3cc8263bb02136f62002c8861f04ba1a02c8861602c8861136f60e01b917,.raw 12 0x1a0e34e34b3c5561a0e341aaefc0ec1a0ef2e34 53 0x5803103d12d012c032b04b525021901de1801ea171e1003ce0f02820e165f31029d2507b62326214c2004921d26104a0e01e40d12,.raw 13 0x100080040028e99a680040020010008004002001000 11 0x8f4240208f40913a60804]⟩,⟨36,0x2ebabf30,0x615041030211,[.raw 6 0x215d737184daf1c7544d 39 0x3a92e1f2c1a2a02c52803a92503c22302ac1c07de0e0196110a2d03263225642432220618050d,.raw 5 0x1ea2a9455294a2954 33 0x642e4b2d062c0e2b7d270a2664253222321e281d0a181e0f640d191b02120a0c04,.diag 20,.raw 7 0x437af70bd86f61bd7b0e1bd 8 0x32f020f2f122d04,.diag 26]⟩,⟨30,0x3de4be4c,0x5403102111000,[.raw 6 0xfb7e82083e0a082083e 32 0xf310f2d110c110b0855314b2f032b05251c1f041b02163c0e01a00a0a070a15,.raw 5 0x1f087e1f87e10ffe1 6 0xf2f020f2d02,.diag 17,.diag 17]⟩,⟨110,0x2e15c22c,0x6504103111002,[.raw 4 0x3333d3dddd333 21 0x82b032a1e1f0a1b281628120a100a0e0511053102,.raw 8 0xdd6f85850df37b7b0d0df3f385 26 0x3c31372f160c160b0801fa3102932d0b2b3727581001dc0e050d,.raw 7 0x9efdfbf713dc4f7ee244f7 6 0x372d02372f02,.diag 22,.diag 22]⟩]
def pts : List (ProductTerm t41.length) := [(0x7359d7b,7,42),(0x1d10cc21e,9,49),(0x292286db2,11,12),(0x28a3959a4,11,36),(0x43416f8cc,11,37),(0x47ef5f73,11,48),(0x1ab4754df,11,49),(0x3d3e81da,12,13),(0x110a72a6d,12,37),(0x223ecfe8,12,43),(0x37c2b0d1b,12,45),(0x30bd9a7c,13,37),(0x1711f7f,13,43),(0x1cd1ba16,13,47),(0x3f58f62a,14,24),(0x57af2bda,14,29),(0x2d02957,14,43),(0x32ab149a,14,48),(0x11b9052e,16,16),(0x5b9adc2,16,31),(0x10f52b29,16,37),(0x5422876,18,43),(0x3e9a0918,18,46),(0x88de8f0f,18,49),(0x4e33dfac,22,24),(0x5a08589a,23,34),(0x741ace70,24,35),(0x203c5b16,24,37),(0x9c9009fb,24,45),(0x1061ea0b2,24,49),(0x6ca98,27,49),(0xd23bac4,29,37),(0x25ff1d90,29,49),(0x918214,31,42),(0x136bc663c,36,37),(0x984383a,36,38),(0x228a1e53,37,48),(0x5447fb0,43,47),(0x28fb172,43,48),(0x100ddcd63,45,48),(0x491c7499,48,48),(0xcd5d9ac6,3,12),(0x51e97c87,11,11),(0xa1c3400a,3,16),(0x5440115a,3,18),(0x416e69aa,3,34),(0x39ec92f,3,38),(0x106804fc,3,42),(0x1458d3eb6,3,47),(0x1338aa64,7,18),(0x7b309ef,9,43),(0xa03377e6,10,24),(0x442755b2,11,14),(0x1d59f93a,11,29),(0x2d209f33,11,38),(0x1271d4fe,11,43),(0xaef5c04a,11,47),(0x1b535da4,13,14),(0xb4beee8,16,22),(0x376b4a2c,16,34),(0x64baf9,16,38),(0xcd644ef,16,47),(0xbabbe81e,18,34),(0x3245316a,18,47),(0x40b14e2,20,22),(0x17640cfa,20,34),(0x4371588,24,43),(0x45bca0c6,24,48),(0x1c5d09a,27,36),(0x2d279ee,29,29),(0x106616db,29,47),(0xcf8e0d62,34,36),(0x1a85b89c,36,47),(0x28bb7e8,38,48),(0x3ad0af5,42,45),(0x8d8d860,47,48),(0x689b1a70,47,49),(0xd59238,3,20),(0x33abf80,3,22),(0xc21636,3,28),(0x82cbaf2,3,32),(0xbab1c,3,49),(0xf0dc0be,7,12),(0xb7700a,7,14),(0x4f3e81,7,47),(0x55c50d2,9,18),(0x27d4790,9,36),(0x4f947fea,9,48),(0x771906,11,18),(0x4b274c,11,32),(0x23816,12,24),(0x229ffc,14,36),(40615,14,37),(0xbd8035,14,45),(0x4938ad,16,49),(0x3ed12a,20,49),(0x27bddb,23,47),(0x37001,24,38),(0x4b1806,24,46),(0x2422de,29,38),(0x119e2d,31,37),(32756,31,47),(0xc2e4f8,35,36),(0x7bbbae,36,45),(0x2c589db,37,47),(0x5b757,41,47),(0x144624d,43,45),(0x212c30,45,45),(0x24c02eb7,45,49),(0x182b08,47,47)]
def sqs : List (SquareTerm 13) := [(0x3d9084d8c,![0,0,1,0,-1,0,0,1,0,0,0,0,0]),(12200,![64,19,124,-256,-193,66,64,-59,204,-137,-141,84,-165]),(0x2fff030,![8,-10,-4,-1,6,-1,8,7,-11,10,-8,-16,7]),(0x3134180,![13,15,-11,-15,-12,1,13,-9,-8,16,3,-3,-6]),(0x15f2110,![7,-9,13,-10,-4,-11,7,5,16,2,-1,-10,-16]),(0x2b768e95,![0,0,0,0,0,0,0,0,0,0,0,1,0])]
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
theorem conclusion : AffineWireTree.Solves t41 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N41

namespace W22Vega13.C12.N42
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t42
local instance : NeZero t42.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x963709424,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨2,0x1a5075fe0c,0x110110101120,[.raw 2 0x35d775f 8 0x127020b04013002]⟩,⟨2,0x1d9be58180,0x1101310002,[.raw 3 0x4924924d24 9 0x12b012a1905020302,.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨14,0x1c2d35ce0c,0x141301010021,[.raw 5 0x108461084210f4210 23 0x2d2d012c5a242823121d0219080d0a0b0a11010a0e0304,.raw 4 0xf111ff1f11ff1 8 0x72f02072d0e2404,.diag 13]⟩,⟨2,0xf84c6001a0,0x1101001010021,[.raw 2 0x177ddfd 8 0x130020b04012702]⟩,⟨4030,0x237cfd8ba4,0x7111651040321,[.raw 13 0x101a7cc3e61f3101a80d3e6213901a84e406beacf98 40 0x1a1d1a0e0422c42e02f92c13e72505f21f17c81d19cc1905f21605f21227b4100be40d3af4030a17,.raw 8 0xc13f3fc13fc13fc13f3fc1c13f 36 0x49832c4ce42b27db2a4e8d2632e42102fff41f0d9a1a02fff41602fff41101b913412d02,.raw 13 0x16fd46523296db4e1938232ae05806bc25e110908ca 46 0x1b2606a52517902301da1f341e09a01d05860d07d40702110d2b018f2619b225468f242dda2313a6182dc10c050f,.diag 1300,.raw 11 0x4008010006df258010020040080100200400 11 0x6a5091999080406a52402,.diag 135]⟩,⟨210,0x5604cb44a4,0x1001650141302,[.raw 6 0x14cb2523f321458f2cb2 32 0x192e342b1b2a642501fa243222781f281c0298160298121415061f030e0a0706,.raw 8 0xa1bfbf4738a1bf563838ddbfbf 36 0x2ac2f01962e0c2c0f2a0c2602f72502ac221e2001d2180a130f255a243c230620210e0a,.raw 9 0xa68040201008040201d2804020100 31 0x5a0c0201962e062c0f2b0926502501a0225a1e3a1d1a1a20181c0f5c0d0519,.diag 50,.raw 9 0xdc8c461b9ae7d461b8fa6e3ea3118 22 0x618061406120601d224151d151b091809140912020d]⟩,⟨2530,0x778ef309fc,0x1600510141320,[.raw 5 0xec630e7608e23b18 40 0x14802e01fb2c0a992503f61f0fd81d0fec1903f61603f61217ec1007ec0d279c030a17021d020e04,.raw 13 0xffb802c015ff70057fdc015ff7005802e775ff7005 36 0x52d022f9f2c2fc42b19cd2a31af2615a02101edd41f12ae1a01edd41601edd41101b913,.raw 12 0x362bbec72a2e664362c7236cd3a362362c7cc72 56 0x2bae2d01df2b01e92601fa2540882403c22303f40c07840b03f40756dc0305155f3001c32504ce234e20261f02de1d0210019c0d01b40a12,.raw 12 0x7b4872872ac0e8a7b48727b47b47b47b4872872 26 0x68c2426180407ca2401fd1d01fd1b01b11801fd1401fd12020d,.diag 180]⟩,⟨22,0x1b92e3ccc0,0x110140131120,[.raw 4 0xd33d33d3d33dd 10 0x5270a0b0c0106053002,.raw 5 0x1652acaf595652ad6 21 0x126192532220a200a1d020f280c050f0630140704,.diag 2]⟩,⟨2,0x71f180c8dc,0x2101111000,[.raw 2 0x3fdd57f 6 0x12e02013102]⟩,⟨2,0xb37c575804,0x1112010000111,[.raw 2 0x15f7fd5 6 0x13102012e02]⟩,⟨565800,0x4a8936a640,0x1706150141302,[.raw 18 0x128c0acdc2b3704a3027d88ba562b3703cb6128c09f6227d88acdc2b370 41 0x38882b20ac2a0294266be8256be8247ab81f15c81c02adf01602adf01212019df01f15c80d6be80706,.raw 20 0x6dc5c9cdf49cdf4d3edf4e0b971b54c80945bd7c5691c41454a22549ec6cdd55c 74 0x594942d5584260b9b9425139dc32405bbd8220c98180188a8107df80c1035faa02e119fcf2d0188a82b02eefd2a09b0263a95a82504f5d82379f0201bc3d61c01fbf01b3c81be0e0a17,.raw 20 0x6637066370a6ad872fd55970ba6ad86637066370f059866370a6ad8a6ad866370 55 0x398e524039cc812041e89e72e1ff7f22d0393852c04b6c72b50ca882703eea9261ff7f22506b1ca2006b1ca1d0c83f60f32d3900d0a17,.diag 0x29b30,.raw 17 0x4660326c193637341b9a023306e6833651b9a0dcd0119808cc064d8 21 0x2d4e4310eaef42f0ecdb02d061ebc2f02d4e42e04,.diag 0x40768]⟩,⟨33948,0x75cbf32470,0x7601501413002,[.raw 17 0xfc5181d7c0ebdf8a303af81d7bf146075efc5181d7c0ebdf8a380ed 31 0x7af300258b42b2c9a2a07af2602f0ae220483da1f03ba841603ba8412190f,.diag 5602,.raw 16 0x90a994fbac6f45137049ac6f4513c25159dbac6fac6fb3cd4e17 59 0x6c81300ee1d32e4ea12b55b82a0bd82609f0ba2301eac4120188820e1911018aef270283265fd525039a94230193f01003a60f26a20d2b9a0b0511,.raw 16 0x734a734a92307c4ece5692307c4e7c4e67867c4e92309230734a 35 0x982313bcc2408a81d08a8180cae120a09822e52842404861d0cae1b0486180cae140c,.diag 13914,.diag 16906]⟩,⟨368150,0x3f1cf653c8,0x8710610504132,[.raw 16 0xf19ea3e236bea3e2f19e847aa3e2a3e2a3e2a3e236be36bef19e 44 0x229a2b12d42a4dde254dde2301ab821f1f8c1c01ab82167fae120fc60e124dde31019bbc241f8c172bd41208,.raw 20 0x7f9347f9347f93480a327f9347f93480a327f93480a327f9347f934d974a80a32 58 0x6e6100221daa13016bc962e16bc962d21daa12504bf9e1f0dbdda1e11fcf81d04bf9e1a04bf9e1904bf9e1604bf9e131ab0d21008febc0d0b1b,.diag 0x4847c,.raw 20 0x7eccc7e1787e7227ef60785527e7227e9b6848707ef603708e834de83a88cb95a 61 0x25f1832e22c72c339e2630c6ec230baa1e0f98e21003f5820d38d20b2188e80305131ca9300cf22e01e6952b01f4ca2a0384d62507b3a2230baa16050f,.raw 19 0x14c25333c26678758cbedee72984badd0734c2eb197d79d653094a33d999e1 41 0xa9db03153b32d15e1c62404c41d02a2180a53b32f0a9db02e2da82404c41b02a21804c41404c4120e,.diag 0x5369c,.diag 0x52b48]⟩,⟨2,0x192a0b9058,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131022404012e02]⟩,⟨2,0x6ab14342c,0x1002010100110,[.raw 2 0x1ff77d7 6 0x12d02012f02]⟩,⟨2,0x2762e0690,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨36,0x18a4a3a350,0x615041030211,[.raw 6 0x215d737184daf1c7544d 39 0x3a92e1f2c1a2a02c52803a92503c22302ac1c07de0e0196110a2d03263225642432220618050d,.raw 5 0x1ea2a9455294a2954 33 0x642e4b2d062c0e2b7d270a2664253222321e281d0a181e0f640d191b02120a0c04,.diag 20,.raw 7 0x437af70bd86f61bd7b0e1bd 8 0x32f02032d1e0904,.diag 26]⟩]
def pts : List (ProductTerm t42.length) := [(0xd36811597fc,7,12),(0xf8117c8b548,10,11),(0x43d7ba69408,10,49),(0x3dccd8101fc,11,32),(0xf8d63006cc,11,35),(0x80a38b4cd92,11,36),(0xa65264b1cf3,11,37),(0x2c57058f36,11,43),(0x4eec3989ca,12,29),(0x805730902ba,12,37),(0x65dd0eb62a,12,43),(0xf37445549a9,12,45),(0x554dbaf0f2,13,14),(0x108f8568d51,13,37),(0x70aa8f2a7,13,42),(0x11d644b6cd,13,43),(0x5902b5b06b,14,49),(0x1aec476ff4,18,43),(0x875cf44bf4,18,46),(0x842b0fe6f,23,48),(0x3403dc6a590,24,35),(0x6ed0631539,24,48),(0x541042954,31,38),(0x45e75d4ef,31,42),(0x970c695c0a,32,49),(0xa6c10066932,35,36),(0x8fdc84558c,35,47),(0xd47da3c91e4,35,49),(0x1435bf9712,36,38),(0x2816dcb8a40,36,47),(0x7989a5daa,38,48),(0xe519cbd2f,41,48),(0x102dd7803d,43,46),(0x1341bb10210,45,45),(0x46f97efc765,46,46),(0x14a0515cc64,46,48),(0x8659b7f6d0,10,18),(0x9a85b1c1d0,12,24),(0x3a44c26a,14,29),(0x46189a1dcc,14,36),(0xac1fbb12,14,43),(0x7fb211c45c,29,35),(0x5fac377e11,37,45),(0x4ba113ae1,44,49),(0x1a45f5fad7a,47,48),(0x753594f16,3,45),(0x1e3eb7132e,7,14),(0x145bfd0ad8,7,36),(0x1fdcf5004,12,20),(0x8b82981d37,12,49),(0x93780bf8,13,18),(0x5f6c1daada,16,34),(0x3a27f9a,16,43),(0x1ffc6ea59d,18,37),(0x4de71a2e,24,46),(0x33f59d4764,28,36),(0x4ff6100,29,43),(0x3f172f5d09,36,49),(0x11e33fcb0,37,49),(0x14dfa955,42,48),(0x3b630606,45,46),(0xa38b4964fa,3,12),(0x176966136,3,38),(0x7c73afb,3,42),(0x30f966290,7,32),(0xfa7970354,9,12),(0x8fc0de11d3,9,48),(0x3011208aa0,10,36),(0x52d4ac18,11,34),(0x4a770efa,11,44),(0x9a399a1cfc,12,13),(0x3167dfc9ee,13,36),(0xd0b9e11ba,13,48),(0x107661e6a,14,14),(0xb5a4f8c34,14,31),(0x98ae27a,15,36),(0x14d2ba298e,16,16),(0x1186353828,16,37),(0x52050382,16,45),(0x211a962630,18,35),(0x226729692,18,45),(0x1433349d50,18,48),(0xfdbed4a,22,36),(0x9c66cd90d,24,37),(0x12e794d0a0,27,36),(0x87347ba4,29,32),(0x14989d9524,29,36),(0x4acc743d,29,37),(0x1223995fe,29,48),(0x4581eff9a,30,36),(0xe66abc2c4,31,36),(0x16e782140,32,36),(0x5e3af4e0,34,36),(0x49016b75c,36,37),(0x977c0ed,36,42),(0x3a72c9c62,36,43),(0xc5b067bbc,37,46),(0x61adf6b3,43,47),(0x8aedf640,44,45),(0x47e3e3d16,45,48),(0x236fd8b7f,48,48),(0xb7432cc68,48,49)]
def sqs : List (SquareTerm 13) := [(0x37093cef2,![12,1,-5,-10,-13,7,10,10,-7,16,-1,-11,-2]),(0x23016fee,![19,19,-29,22,-6,18,-47,-1,-11,-2,43,-6,20]),(0x29e754e,![31,238,-132,-185,-183,167,26,-251,155,-165,1,256,-247]),(0x2258a6c0,![3,-10,20,2,27,-41,-18,-9,-7,-26,13,64,19]),(0xb6b925f6a,![8,1,-15,-5,8,-2,10,-8,-15,16,-1,6,0]),(0x27f1226,![83,137,-67,256,-117,22,-59,19,8,-70,163,-2,19]),(0x25c27ac,![161,93,-98,-143,8,-166,131,-70,48,57,127,-48,18]),(0x20cc962368,![0,1,-1,0,2,0,-2,-1,0,-1,-1,-1,4]),(0xb0061f264,![1,-3,-3,-4,1,4,6,1,0,2,-8,-1,-5]),(0x2013fa194a,![1,-1,-3,4,-1,3,0,1,0,0,2,-1,-2]),(0x5c34650,![36,-62,-175,256,-45,159,22,67,6,11,126,-44,-113]),(0xe0c43a4da,![1,7,-4,-3,-3,-4,7,-10,3,-6,7,16,-12])]
def scale : ℕ := 1
def width : ℕ := 64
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
theorem conclusion : AffineWireTree.Solves t42 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N42

namespace W22Vega13.C12.N47
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t47
local instance : NeZero t47.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨2,0x30a498,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12e0201310223020c06]⟩,⟨14,0x61174,0x141301010021,[.raw 5 0x10844f984210f4210 23 0x2d2d012c2823121d0219080d0a0b0a0f0924010a0e0306,.raw 4 0xf11a6f1f11ff1 10 0x72f092404072d052404,.diag 13]⟩,⟨2,0x1ac924,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨42,0x181038,0x1000310121100,[.raw 6 0x10c30b92430430190eb0 33 0x3902d152b152605ee24089a03190b012c0525462302201e1d020e0e0d0a030511,.raw 7 0x3b8b163e37715dc58aeddc5 12 0x52d0c2404052f02091e0806]⟩,⟨400,0x35b600,0x7650410301120,[.raw 6 0x9c71b1827627b249db6 48 0x2ca2e642d492c0289257e1f04c81d05c0191a1664147e1206d81001840d148003141b05250a230120071d030d05060c,.raw 9 0x1af289475e5128ebfc3af289475faf 23 0x1af3002642e042a0129642501c8231e1d1e1902de0c10,.raw 10 0x1fe80e038377f7fa037f9fe7f9fe80e03 19 0xf2401180401b924141d141b1318141414120c,.diag 355,.diag 355,.diag 50]⟩,⟨42,0x1fa760,0x1111301020011,[.raw 6 0x64104aec10c3aeb0190 45 0x12c0525462302201e1d020e0e0d01d20c0a030513048d30048d2e02932d152b1526048d2503c224089a073211,.raw 4 0xd331fd3d33dd3 12 0x52f02091e0806052d0c2404]⟩,⟨2,0x117114,0x111031020011,[.raw 2 0x3579ff5 36 0x530052e05250a23031d011b010e050d0f111930192e192d012b012619253224640c3211,.diag 1]⟩,⟨1020,0xfe010,0x7601501413002,[.raw 11 0x3b08010020040080100200400801002007fc 35 0x500c020390320390300f2c028a2b7e2a19250b821f01a01c01a01909e2160b82121417,.diag 255,.raw 11 0x4338674c99a334a648d718b34a654ca99235 46 0x9fb2e332b332a09fb2409fb2301ff1201ff0e050f01ff3001ff2e01ff2d01ff2503fe2301cc10660d03fe0a0211,.raw 11 0x3cd79b331676ca998f35e6ace79b332663cd 15 0x331d331833120603fe24331b331406,.diag 510,.diag 590]⟩,⟨1050,0x21a548,0x1706150141302,[.raw 10 0x1c79625828334962585f1c78360d96258 36 0x3c2324b304b2e0f2b4b2503cc2403c223021f5a16028e12780e021702a7241d1f0f0d06,.raw 11 0x3677f142ef61af8f597db3ad65ad55a62cc5 51 0x1883306c2c522b05d52512ae24039a1d05bc1802841202a21130860c0a1502933202f22e4b2503b8233a2002a60e03ea06020f,.raw 12 0x8237dd7dd8237dd7dd8237ddc3d7dd7dd823823 48 0x23300201f8ea2e09fa2c0c992b3cda2126a42026a41d26a41a3cda1926a41816b61416b6110189e80f01a09e0d01cd1b,.diag 145,.raw 10 0xa228acdd7933b35334cd334cecdb36cd 25 0x3ef2f039a2e03ef2d08d60c08d60b020b04ab3201912e0205,.diag 830]⟩,⟨2,0xfd7d4,0x2101111000,[.raw 2 0x3fdd57f 10 0x12e020132020c020b06]⟩,⟨2,0x1fd564,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131020c04012e02]⟩,⟨2,0x901fc,0x102101111000,[.raw 2 0x37dd57f 10 0x12e020b040132020c04]⟩]
def pts : List (ProductTerm t47.length) := [(0x14c9f2c,3,35),(0x7f74de,3,37),(0x183f90,3,43),(0xdda158,11,32),(0xb9cd3c,11,37),(0x8de127,12,16),(0x2635761,12,37),(0x38ef096,12,45),(0xe3e8a,13,14),(0x7043d3,13,37),(0x503fb8,13,50),(61047,14,38),(0x773682,18,35),(0x6336dd,18,37),(0x3fbd3,18,43),(0x19a1a82,24,35),(0x57b43f,24,37),(0x595b2f,35,49),(0x3a8039a,35,50),(0x1bc73c,36,38),(0x1d0b71,36,43),(0x10b904,36,44),(0xbda3cb,37,45),(0xe414e3,37,49),(0x6c0f46,3,32),(0x691fd8,9,36),(71548,10,18),(0x3ecaf1,11,48),(0xdbf9a2,12,13),(0x76bf49,12,18),(0xcc958,12,43),(0x205aca,13,35),(0x187c91,13,36),(0xab812,13,48),(0xa4193,18,48),(26319,29,44),(0x70cca,29,45),(0x19f96,31,43),(0xe24597,36,46),(0x42b84,43,50),(0x666a25,45,50),(0x131b086,7,12),(55322,10,13),(0x2808f,12,14),(0x24d35,12,22),(0x7941ba,12,23),(0xd44aef,12,31),(14863,12,44),(0x1662bab,12,49),(648,13,44),(0x2e0c2,14,24),(2120,14,29),(0x37a3cc,14,46),(89678,18,32),(0x6d65c,20,36),(0x56ff1,21,36),(0x80852a,22,36),(22137,25,50),(0x3e2305,28,36),(0x40d276,29,35),(19486,31,38),(0x2f28a1,36,45),(4905,38,45),(0x2d534,38,50),(63038,41,50),(84936,43,45),(39688,43,48),(0xa2242,0,12),(0x26525,1,12),(0x8742e,3,10),(0x1575bb,3,12),(0x56597,3,36),(0x306c1,4,36),(67720,8,37),(0xfa91c,10,11),(0x1b5c9a,10,36),(0x846b6,10,45),(0x4e87b,10,49),(0x19e7a,10,50),(0x705d7e,11,12),(50976,11,35),(56805,11,36),(0x19e47,12,19),(82467,12,20),(0x2f89dc,12,24),(0x4dcdcc,12,25),(0x493426,12,26),(0x1ca27,12,27),(0xe332d,12,34),(0x1a79b,12,41),(35550,12,42),(0x3c000,12,46),(0x6ff0e,12,48),(0x1070aa,12,50),(28366,13,16),(50124,13,22),(1628,13,31),(0xd1b96,14,36),(5475,14,37),(1288,14,43),(1841,14,47),(61948,15,36),(19326,15,50),(0x18faa,16,29),(0x70c49,16,37),(4487,16,50),(0x4165c,17,36),(25698,18,18),(0x2af24,18,36),(11106,18,46),(80096,19,36),(1807,20,45),(46459,23,36),(0x49cc6,24,36),(39755,24,48),(0x4050c,25,36),(0x66617,26,36),(1510,27,37),(680,29,31),(0x1ba27b,29,36),(0x291ab,29,37),(26141,31,37),(0x10643c,31,46),(0x6f00d,32,49),(74471,32,50),(0x16b45b,34,36),(0xe16657,35,36),(11375,35,47),(0x227167,36,37),(0x60ba6,36,40),(4419,36,42),(0x1ce11b,36,47),(0xb8738a,36,50),(1295,38,48),(1395,39,50),(0x1f01d,42,46),(3770,43,49),(628,44,45),(3302,44,50),(33395,45,46),(39910,45,47),(0x39ee28,46,50),(15360,47,48)]
def sqs : List (SquareTerm 13) := [(86565,![1,-2,11,12,-6,-9,-7,10,4,-16,16,10,-11]),(0x2801e,![1,2,-6,1,2,3,2,-5,-6,8,-3,-2,0]),(0x1a764c,![4,8,-1,-4,-4,-3,0,1,-5,1,4,2,0]),(340,![6,-146,-31,146,35,172,-177,241,-255,150,-35,-256,181]),(6690,![6,-10,-9,-32,17,14,7,31,-29,31,-47,-64,32]),(0x5a9bf,![6,4,-5,-4,0,0,0,1,-8,6,0,-2,5]),(565,![22,-118,-36,-209,114,-95,273,41,-1,219,-143,-247,-36]),(24765,![29,25,21,-21,-32,-12,-41,51,-21,-31,33,6,17]),(460,![169,-81,-249,-44,128,-54,148,-207,118,1,114,224,-113]),(285,![184,55,-9,-22,-58,-170,-19,84,-7,-145,254,167,-52]),(210,![98,184,51,-173,-96,-178,31,-8,26,26,133,-23,-256]),(265,![111,-267,-152,-1,141,22,15,-56,56,56,119,139,-183]),(0x6c21e,![-1,1,0,0,0,0,0,0,0,0,0,0,0]),(41655,![0,0,-1,0,0,1,0,0,0,0,0,0,0]),(0x115c6a,![0,-1,1,0,0,0,-1,0,0,0,0,0,0]),(0x965a5,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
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
theorem conclusion : AffineWireTree.Solves t47 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N47

namespace W22Vega13.C12.N48
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t48
local instance : NeZero t48.length := ⟨by decide +kernel⟩
def p : Fin 18 → CachedRows.Data := ![⟨2,0x40898ec,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨2,0x97436d8,0x1101211000,[.raw 2 0x3f5dd7f 10 0x12e0201310223020c06]⟩,⟨2,0x32f4514,0x1001010200110,[.raw 2 0x1f77fd7 10 0x12d02012f0224022306]⟩,⟨2,0x15609cc,0x1111031000211,[.raw 2 0x1579ff5 38 0x12c01210b200b1d0c1601130a1201112e0e370c73151930192e192d012b012619253224320f,.diag 1]⟩,⟨2,0x4d95340,0x1000430121100,[.raw 2 0x1fab75f 42 0x1930192e192d012b01261925640c320f2c2b032901261e2103c21e03b81d0a1c0a1b141a03cc0d11fc15,.diag 1,.raw 2 0x2afaaaa 8 0x124020109010804]⟩,⟨286,0xe825e8,0x114101311002,[.raw 9 0xdf64cddbec99bb7dbedf6fcde6fe7 19 0xb31161204582b212a03b81f03b8166e15190b,.raw 9 0x1906416b20c89c2cb20b2594e270c8 42 0x9fb3206c3300c8e2e01842b29a02441bc2306cc1f03dc1e02ce1d04e41c4be40a41170b316f2d161206,.raw 7 0x604083020c0830204183020 9 0x18f2f6f2d04202d02]⟩,⟨2,0x1f4ff60,0x111031020011,[.raw 2 0x3579ff5 36 0x530052e05250a23031d011b010e050d0f111930192e192d012b012619253224640c3211,.diag 1]⟩,⟨102,0x254c01c,0x4110310000112,[.raw 8 0x788080808080808080808080e6 30 0x80c023230322e322d242b102a322301be1f141d01aa1601aa120a0e1917,.raw 7 0x731a379f31bcf9f3e63468d 8 0x333102332e660c04,.diag 8]⟩,⟨30,0x5abb134,0x1100101321000,[.raw 6 0x1c72491c91c73a724924 38 0x4320206a02e019c2c02982b1d29189c2702952602a22109d81d0bfa1a02c00f0c980d068717,.raw 6 0x1556bad5ad5cd556baeb 32 0xb320203903001962e03902d112b022a192702de23321f01a01d6e1664153217]⟩,⟨580,0x62cfb40,0x8701601514032,[.raw 11 0x3f77ef02e00bf7816fddfbbf77ef02e05e45 39 0x532021204058a2f07e52b04992a642127921f321c02e81a3217279216238a12320f320d018219,.raw 4 0x8883d88888888 36 0xf2e0f2d1d2c0191253a1e02a21d029c19061634143a1302a210400d0baa03061b052402,.diag 10,.raw 10 0x219866a56498da9506d1592ceea5a94fc 39 0x18c3202932e112b142a018c231a0e020d46304b2e462d462501962339101c0d018c0a018c0312,.raw 10 0x1e178672543999c9e17995579a729c9e1 22 0x1d1d1d181d12010e080531052e04c424381b3a14020b,.diag 305,.diag 305]⟩,⟨8,0x5580240,0x141301010021,[.raw 4 0x7793d9797f997 23 0x5320f2d05250a23061d020e020d050f01270424060306,.raw 4 0xd5597b5b55bb5 16 0x131032f012e042408032d0224020c06,.diag 6]⟩,⟨4,0x9831990,0x1000410131200,[.raw 4 0x7888888888c88 29 0x10c024b30032c032b0326462502211e1b021a1e151e11019602019617,.raw 3 0x3dab5964b6 39 0x1930192e01af2d072b0726192501fa24320702ac036413053205250a23061d020e020d0a0a0a0f,.raw 3 0x492f924924 8 0x124020109030804]⟩,⟨2,0x21c3694,0x1110210000111,[.raw 2 0x15f7fd5 8 0x131020c04012e02]⟩,⟨2,0x4e0dc60,0x1110010200111,[.raw 2 0x15f7fd5 10 0x1310223020c06012e02]⟩,⟨16,0x5b9b400,0x110110301200,[.raw 5 0x117be2f7c5f17fe31 32 0x130021d2c212b092a17260a2101821f0a175a163215321401be113c0e019619,.raw 5 0x174a6e94df374a6f7 23 0x73002642e042a0129642501c8231e1d1e1902de0c1911]⟩,⟨8840,0x4a86840,0x1007650111432,[.raw 11 0x398b41680c85a0b41680c8398730e62d05a0 37 0xa94300a942e04bc2b02b82a0a942510a01f18b01618b01204880e0513048824681f680d06,.raw 7 0x40810027c81020408102040 43 0x21902e01962d03b72c11932506b21f3c1e1bf41d1bb81906ee1606ee1228d8100ddc0d49a403051b3c2402,.raw 14 0x29d1b056c157abc98da746c1552bcbd12f4752fcbaec15 49 0x69d5302cab2f69d52e04972c03e32b3a2a0baa2504c41d1ae61801d3aa0c0515232c02a22516a22416a22374200de80e0c,.diag 2390,.raw 15 0x28be80490091ff462707fd10091ff43fe87fd0ffa20124024 32 0xc182eaa0c042eaa312eaa2e16de2402a31d02a31b028b1802a31402a3120211,.raw 14 0x1c958dae36bd56636b725636b725636b8dadc95725636b 14 0x9e22f10cd2d0418e22f11f72d04]⟩,⟨2,0x2f41b70,0x1111301020011,[.raw 2 0x15adff5 36 0x53205250a240a23061d020e020d1e0c0a0a14131930192e192d012b012619253207320f,.raw 2 0x2a7aaaa 8 0x109010804012402]⟩,⟨22,0x1136930,0x1000310101120,[.raw 5 0x8c630846118123d8 27 0x82d1024160306062c0126192503902301a01d0a0e460d32033211,.raw 6 0x1d8e38f37637638dd763 10 0x32d062404032f100804]⟩]
def pts : List (ProductTerm t48.length) := [(0x2530eac,3,38),(0x78bf818,3,43),(0x356f0038,10,49),(0x116604c7d,11,12),(0x3a7d7f8e,11,37),(0x9209964b,12,37),(0x54a6c148,12,45),(0x1cfce29a,13,37),(0x8ce96e,13,42),(0x1a832d2e,14,36),(0x16913fd,14,48),(0x913e2a6,16,37),(0x411b538,18,32),(0xc024836,18,37),(0x952572,18,38),(0x1a0ec30,18,43),(0x47725e9c,24,35),(0x14f7a74c,24,37),(0xc755b1e,24,48),(0x1d4d301a,29,36),(0xb04207d8,35,49),(0xbe3199,36,38),(0x1a781733,36,49),(0xd688bd6,37,45),(0x3fbf9b14,37,49),(0x1df7bb7,43,45),(0xf6976de,48,49),(0x3e8961f4,3,10),(0xd1c400,3,14),(0x1125943a,3,37),(0xee9170,10,18),(0x143eca56,10,45),(0x222c4d22,12,13),(0x33b9c67,12,16),(0x6aad7752,12,48),(0x1f1a3,12,49),(0x23d3b206,12,50),(79084,13,22),(0xa02608,14,23),(0x3f0a5c0,14,50),(0x7e890e,18,44),(0x253344,23,43),(0x1f46bb2,36,36),(0x1012dcd,36,43),(0x4c2ff2,36,47),(0x2108d08,44,45),(0x88fde16,10,36),(0x1cd630a,11,50),(0x125876,12,31),(0x2364cb2,13,36),(0x289c6f8,13,48),(0xae187c,14,18),(0x1a36776,14,45),(0x375f5e6,29,37),(0x1969be,29,48),(0x659da7a,29,50),(0x7c43c,31,43),(0x76e73f5,31,48),(0xb674ca,32,45),(0x10831174,36,48),(0x3eb1f,42,45),(0x122261e7,3,12),(0x9175a8,3,32),(0x1ff54,3,35),(0xac3e4,3,44),(0x6b72ae5,3,48),(0x3937620,10,23),(0x1a67254,12,14),(0x97820f,12,18),(0x64368b7,12,35),(0xd7104,12,43),(0x1d2a08,14,16),(0xf0044,14,24),(0x39490,14,46),(0x1c6f6,14,49),(0x35a4e68,18,35),(0x38662,18,50),(35590,20,37),(33840,20,43),(0x46fe42,20,48),(0x1762078,27,36),(0x1337894,29,35),(0x2d205c2,31,36),(0x8b3ee,34,45),(0x198923,36,37),(0x273607,36,39),(0xe63a2,36,44),(0xf091ae,37,50),(0x42a9d5,38,45),(0x1035d8,38,50),(0x1a2115,43,46),(0x36229d,44,49),(0x2772ed,45,45),(0x113fde8,45,48),(0xb576b,46,46),(0xc27491,47,50),(0x9800ce2,50,50)]
def sqs : List (SquareTerm 13) := [(0x90ff88,![0,4,1,-5,-1,-5,5,-8,8,-5,1,8,-6]),(0x1549aec,![4,2,-1,2,-3,0,-4,1,-2,-2,6,5,1]),(0x5d9a80,![7,7,5,-5,-8,-3,-10,13,-5,-8,8,2,4]),(32100,![12,-56,-33,-256,120,-82,221,22,-48,224,-187,-214,-4]),(13400,![22,-118,-36,-209,114,-95,273,41,-1,219,-143,-247,-36]),(60100,![40,1,-99,-22,24,-67,143,-170,78,37,100,191,-256]),(0x1a9190,![46,32,-37,-36,-2,-2,1,7,-64,45,3,-13,41]),(0x93b48,![47,13,-2,-6,-15,-42,-5,21,-2,-36,63,42,-13]),(34000,![164,122,-151,-90,6,-111,113,-164,-21,41,113,177,-62]),(29400,![169,-81,-249,-44,128,-54,148,-207,118,1,114,224,-113]),(0x1117384,![1,-7,1,-2,-1,2,-1,8,1,0,3,0,0]),(58800,![130,93,-6,51,-57,-105,-88,6,-2,-95,201,84,-75]),(0x13549fd,![0,0,0,0,0,0,0,0,0,0,0,0,1])]
def scale : ℕ := 1
def width : ℕ := 51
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
theorem conclusion : AffineWireTree.Solves t48 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N48

namespace W22Vega13.C12.N44
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t44
local instance : NeZero t44.length := ⟨by decide +kernel⟩
def p : Fin 10 → CachedRows.Data := ![⟨2,0xa5b85c310,0x112101011001,[.raw 2 0x35ddd7d 6 0x12f02012d02]⟩,⟨33060,0xaf143f1b0,0x6510410301120,[.raw 16 0x79c886897c9379c879c87c93868979c88689353a7c93fdb78689 55 0x58d14018f1201898e0306029ef5317dd12c50fe2903fe942572e21f59a61e04b1a01d04b1a0192cce1304b1a01059a60d04bdea0b2819,.raw 16 0x424855d04248a5eea5ee4248b976b782cb0a7aec42484248b976 62 0x7fde2d602c019a2b03ae8a230c842001bfe61007c00f36d80e13c40d01c3a80a051504f13103edae2e13f72b0ca82a01b9c62327881f01fa1b2788120511,.raw 15 0x4f488127024f06e60dc8127024e7a42eff9e91024e049c093 24 0x18192240cf51d05f11b0cf5180807841b0cf5140cf51206,.diag 25510,.diag 30010]⟩,⟨104780,0x14731f7480,0x6101501413002,[.raw 18 0x1c108704225e7470421c108979d1c10870421c108704225e74979d35a54 27 0x3efc120238d62b19982a019db62701fbf01f01fbf0163efc0e050d,.diag 23535,.raw 18 0x2171e6a01a3d9379f91e7e485c79a806c05d1ce7ba9616171e8f64da806 96 0xb90833102e4eb300ab18d2e0798c12d01c7932b01bb9d2a06872910bf260681922402aab82003aaf01e01edf2192ede840b141b02f8823102e92b552903e6912732852503cdaa2342c8224af41c0db01958f01629c21302c4120196bc10041b,.raw 18 0x20a2a72932309f629bb23ba95c51ca4c828a9a3d7828aa57148c27dca4c 27 0x28f71d0a951b19c61828f712080399a6241ee21b0fb11828f71408,.diag 59990]⟩,⟨4560,0x1288679400,0x1807650141302,[.raw 10 0x330cc3308754bcc3300e0380e330cc330 32 0x7b62e02b02b722a048d240eec220bf01f0bf0160bf012051102932401980e04,.raw 13 0x123da68d345520a9091ed68d6a6a81540e0deb475a3 80 0x28a823102c9f13003b8852f31c32c0fe02b0cf82a06952634de2201a1dc1c03c3961819c61619c6116e1924f53101bd2c02912b2a2a30862502defd2401c2c42319e4200ee21f06c8100185ea0e1917,.raw 14 0x161e80020008002000800200080031d080020008002000 39 0x13e20c0201ecf530038bc12e0fe92c16942b06ab263fae1e3fae1d3fae1a3fb80f019e9a0d2815,.diag 1530,.raw 13 0xdf68d649f99a9ea47f546b1becdf66fb3faa4fd1ac 28 0x3a1d01be183a1464120811e82401aa1d01e41b261801aa140180120c,.raw 14 0x1f9781a6069c59e0697e5e0697e5e06981a5f977e5e069 10 0x692d0211e82f10ff2d04,.diag 210]⟩,⟨798,0x19fa2a1714,0x1000410131200,[.raw 11 0x3ac8a9151d6454759151d64548a9b29d6454 34 0x542d0205ca2c0aea2b0e8e2a13c32601d9b12534c02136921f36921636921101c813,.raw 10 0xd0cc330c28f63433034330048d0fbb30 65 0x67f431309f2d01852c04942b4a9c2429c81f29c8180ab21733fa0f4b1303db3101be3001ab2c0ab22557ca2301e420721e27981d01e41c721003a20e13a60d2d19,.raw 11 0x3f581702e6ce457eb02dfac0b816fd5fac0b 15 0xb2d01e424040b2f01ce0904ba0806]⟩,⟨16,0x66b941d00,0x110110301200,[.raw 5 0x117be2f7c5f17fe31 32 0x130021d2c212b092a17260a2101821f0a175a163215321401be113c0e019619,.raw 5 0x174a6e94df374a6f7 31 0x73002109b31332c402b182a332901be1f01821e02c016501503901302c515]⟩,⟨54520,0x2c4aec100,0x7610510401132,[.raw 14 0x2000800200037832208002000800200080020008002000 42 0x16d43116d4305ad02d1d802b0af02a0191801f09881d1b981c019180160191801224a00e051724a02402,.raw 17 0x1000080004000200010000800040002000100006897c0003a9f10000 16 0x5dd1030212dd2c12dd2919fb86010a07,.raw 16 0x269726972697e848b1342697e848ccbee848269726972697e848 69 0x6e8893106e889302186260da29f253febe12301a59e1e01a59e1601a59e121eefa7100482880e05a7a60d3317039d8b310bf3ea2e4dbd2b3cfa2a0293b22301a59e1b0a0d,.raw 15 0x5dbe8468bbb6a2a67285ddb08d2edf4234bb7cbbb5776c234 30 0x1c2922415a61d15a61b15a6180aa41402c9120c12ea240b821412dd1206,.diag 49585,.diag 42535]⟩,⟨2,0xac3d28b14,0x1111031000211,[.raw 2 0x1579ff5 47 0x3231082c032b012a0a215020501d461614145a12141002e80e02ac0c06d21b1930192e192d012b012619253224320f,.diag 1]⟩,⟨2,0x3f79ef0f8,0x1111041030211,[.raw 2 0x15a9ff5 32 0x12a052506210220021f021d0a0e3c0c32111930192e192d012b01261925320d,.raw 2 0x2a7aaaa 23 0x192e022c012b0326192532220a1c0a1a1e0d6413012402,.diag 1]⟩,⟨130,0xbbbabaf60,0x6101501410032,[.raw 8 0x7a7a897a7a897a7a7a7a8989fc 31 0x3120204c92b02ab2a0d290d2601822117ae1f01821a17ae160fb21202d413,.raw 8 0x808080808080808080c1808080 12 0xd2c0d29058a010a07410302,.raw 7 0x3145f18bbbc8b9229f7af22 36 0x7d31642e01962d0e2b092a01c82401c823321e5a1203c20b0a150f2d2d2728235a0a0209,.raw 8 0x95637c54cc9a639563779a9a63 26 0xf2f0524041d041b041805120c0f2d4b24011d011b011805140c,.diag 65]⟩]
def pts : List (ProductTerm t44.length) := [(0x12230e78bc,3,43),(0x17b8791e25f,3,48),(0x30b02cd2926,3,49),(0x49e83e73a44,11,36),(0x1709081ab1c,11,37),(0x9d150174a,11,42),(0x129d282fd55,11,48),(0x83af94de4,12,13),(0x767eba2e54,12,31),(0xcc2acfd04,12,43),(0xc8179f6cf,13,37),(0x2183941f98,14,18),(0x5a353fcc,14,23),(0xae410df58,14,31),(0x12dfe3c17c,14,46),(0x16e48c90aa,16,37),(0x17e16e12ab,16,48),(0x23fd68f1fc,18,29),(0x15b097179e,18,37),(0x23b834c86,18,43),(0x19071380,18,44),(0x14a791581b,18,48),(0x749a101395,18,49),(0xf5002eb30,20,45),(0x2376c4d08,22,24),(0x1264f1402,23,43),(0x5c24b38e6,23,49),(0x5d90c2e28,24,31),(0x53c03e2308,24,36),(0x37e68f7ade,24,37),(0x2331442e9,24,43),(0x37fd6bc37d,24,45),(0x615258bfc0,24,48),(0x8f7b271df0,24,49),(0x1444ab5bf0,27,46),(0x2946215e75,29,37),(0x5b6f879428,29,46),(0x112037008d,29,48),(0x3578c262d1,29,49),(0xaf83d3a1d,31,37),(0x143ae734bc,31,49),(0x25bbbfd818a,36,36),(0x959043fe6,36,44),(0xe385ac632c,36,45),(0x129f56d2836,36,46),(0x1e0fd1ca09a,36,48),(0x1b43f36672c,36,49),(0x3516e6b612,37,47),(0xbcade34d,42,45),(0x9b3107ce3,43,45),(0x1b2124748,44,45),(0x539d1948bc,45,45),(0x1a5b3bc890,45,46),(0x17b793bd459,45,49),(0x78504eb824,46,48),(0x5f21856a35,47,48),(0x494805e13e,48,49),(0x1493f2333c,3,12),(0x1495d83a930,7,12),(0x18bd3a66ac,10,18),(0x5c7a6a04,13,48),(0xa230e5170,14,37),(0x13c49f0126,14,45),(0x2cf98,18,42),(0x1af9c4e9f,20,49),(0x20acbfb22,24,35),(0x78fa4c1a,24,42),(0x1d402c1ab,27,37),(0x28d4ed9cf0,29,36),(0x583f66b2,29,42),(0xdaffaa01b,31,48),(0xc37fd2613d,36,37),(0x3786f512d,3,37),(0x1caaa858b,7,37),(0x2bfd4dc,7,43),(0x2a2607dad2,8,37),(0x60657f51e,8,48),(0x1083493ffc,8,49),(0x1fb4ff3ec,11,22),(0x65669745b1,12,37),(0x640fd11a,12,41),(0x18c965b4a0,12,48),(0x501787a,15,48),(0x10b1c4998,16,16),(0xce5528f4,16,36),(0x15baadac0,17,48),(0x7211b490,20,37),(0xee392768,23,37),(0x101a8cab2,24,39),(0x883046d0a,27,45),(0x38540a2d,27,49),(0x1c55b250,29,44),(0x1110fec236,37,48),(0x109ccdbc,38,45),(0x2be2a3d0,38,48),(0xa187c49,44,48),(0x3650ee6f7,48,48)]
def sqs : List (SquareTerm 13) := [(0xff4555c770,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0x4d969ed750,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(0x2fe9feb906,![0,0,0,1,0,0,0,0,-1,0,0,0,0]),(0x40bd3d0ae2,![0,0,0,1,0,0,0,0,0,-1,0,0,0]),(0x3c5bb561ec,![0,1,0,0,0,0,0,-1,0,0,-1,0,0]),(0xe6c22b53dc,![1,-1,0,0,0,0,1,0,0,0,-1,0,0]),(0xa4e64f9eea,![0,0,1,0,-1,0,0,1,0,0,0,0,0])]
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
theorem conclusion : AffineWireTree.Solves t44 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N44

namespace W22Vega13.C12.N27
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t27
local instance : NeZero t27.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨1140,0x115bbcd470543760,0x1000410131120,[.raw 4 0x7ccc77c2727cc 39 0x9832e712c04ce2501e21f07881d07921901e21601e2120ae01003c40d11d4030a17011d010e04,.raw 11 0x1edbfb7f69fb0a3db7f4f96613e47b6fedfd 79 0x7d3004c5d22f18812c222b17b02604c3d825641f019ec21803d6bc17321103d6ee0f01be0e02a20d04921b03db30132c132612c725258e2302fc2001be1e17cc1d04ba1c01aa0e0dae0d07b60b1419,.raw 11 0x3da8730e67bf317b50e5ed3da7b4f6a1cc39 20 0x29d24131804029d24391d391b2618391439120c]⟩,⟨2,0xe4e2fdede3e2508,0x101101211001,[.raw 2 0x375dd7d 10 0x128020b04012f020a04]⟩,⟨2,0x8184a47b0a17810,0x1110010201110,[.raw 2 0x15f7f57 17 0x12f020b020a020308192e012b012a1907]⟩,⟨18,0x48515f44a412b10,0x6514031000211,[.raw 5 0x1149d7979f39ce4e7 43 0x1e1302b2c112b01fa235a1f501e03ae1c321b281507de0e02c515052f0a2514240a2206200c180212050f,.diag 10,.diag 14,.diag 16,.diag 8]⟩]
def pts : List (ProductTerm t27.length) := [(0xc357b8747ecce180,3,12),(0x378e059a91bb59a8,3,14),(0x2d01a00fad0a30d0,3,15),(0x1bbf05f154188410,3,24),(0x24df5592b762720,3,43),(0x264232c05334414,7,43),(0x335be8204d99e62c,8,47),(0x3d27b13c61525978,11,16),(0xb0251b82af0d0ae8,11,18),(0x1bb511712e54a8b8,11,29),(0x53c4ff9666e40330,11,31),(0x3c4a9e14c0f4020,11,43),(0x95b8b8f31d994f7c,11,48),(0x65189516ce3a320,12,31),(0x82288e3d7b1538ac,12,47),(0x2b5cf64e89c8450,13,18),(0x3d60459d701978,14,23),(0x1a3c8ec493fe7f8,14,43),(0x263f9f7c0d041df0,14,46),(0x1731a896a3bce154,14,47),(0x31b5e96c2b50fb0,15,16),(0x18ae492446562244,16,37),(0xeb54688479e114,16,38),(0x41e8b365446118,16,43),(0x29a657fb5147a94,18,43),(0x3dbfe2bb2d02b728,18,46),(0x149c1a74e5a55288,18,48),(0xf960950e3b5760,20,38),(0x1bcefb57a2f7f7f8,20,47),(0xa62b4e0bc71c5d2,24,28),(0x1e1b202e2cfab8f,24,38),(0x24df93e233f373c,24,43),(0x4c75b3433c909f1c,24,47),(0x13e299586865a3b5,24,48),(0xbf5fa6f1bd1a19c,27,48),(0x18f737bada84904,29,37),(0x49302040367f0c,29,46),(0x1e5194d91842694,29,47),(0x2015f1aaa3e2a9e4,29,48),(0xbfb275fbcecbdb0,36,37),(0x578b67ca53ecd9bc,36,46),(0x849a29ba5250d1ce,11,11),(0x5fb27b41d970780,3,13),(0x3b1e6e94276cfa10,3,16),(0x1b1e13d90893a3e0,3,29),(0x58ba9f76eb34a20,7,18),(0x7a034124664238,7,34),(0x5c337a2e7191560,11,34),(0x8bb04131006c92e8,11,36),(0x3583cd173679d0,11,42),(0x5e2c0a7164f60a8,13,34),(0x98e8a1a9e02d980,14,14),(0x42fdd549142fbc0,14,18),(0x1bdf886aa84d0a8,14,22),(0x14afb986ce04880,14,45),(0x6cd1d77b9fd008,15,31),(0x611618990557fe8,16,47),(0x2566609f188c35e,18,24),(0xd071df3228cf6a8,18,27),(0x3748cc93f2c6f98,18,37),(0x111bf69b4ee9f90,22,24),(0x136eca0020cdf02,23,24),(0x264232c05334414,23,48),(0xa3a1d788c36fb58,24,31),(0x9946413508274d0,24,46),(0x14a40e0e4b0f5f8,27,28),(0x2a2e2b06ebec98,27,37),(0xbbd6d0a5152d78,29,31),(0x174d47c3033493c0,29,34),(0x126c4d443baeec00,31,36),(0xad24c027fba0f4,31,38),(0x3726e185b0cc54,31,43),(0x188aa58ed0ced158,36,47),(0x45ad452aedda384c,36,48)]
def sqs : List (SquareTerm 13) := [(0x5356e80ceebfcd30,![0,0,0,0,0,0,0,0,0,1,0,-1,0]),(0xb0d148adb857d7a4,![0,0,0,0,0,0,0,0,1,0,0,0,-1]),(0x79b564430f19f7cc,![0,0,1,0,-1,0,0,1,0,0,0,0,0]),(0x17e95fb83400a8c8,![0,1,-1,0,0,0,0,0,0,-1,1,0,0]),(0x643bd8f1bb78958a,![1,-1,0,0,0,0,1,0,0,0,-1,0,0])]
def scale : ℕ := 5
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
theorem conclusion : AffineWireTree.Solves t27 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N27

namespace W22Vega13.C12.N28
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t28
local instance : NeZero t28.length := ⟨by decide +kernel⟩
def p : Fin 14 → CachedRows.Data := ![⟨2,0x1e825ea88bfeaf0,0x1110010200111,[.raw 2 0x15f7fd5 31 0x492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117012e02]⟩,⟨2,0x85042e47d9d6320,0x1101310002,[.raw 3 0x4924924d24 9 0x12b012a1905020302,.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨2,0x221de075452e6a0,0x1101211000,[.raw 2 0x3f5dd7f 31 0x12e02492b242a02290dd62314200a1e141a0a160a1205da1002fc0e0ea117]⟩,⟨1140,0x1a2fcf2c48951cc0,0x1000410131120,[.raw 4 0x7ccc77c2727cc 39 0x9832e712c04ce2501e21f07881d07921901e21601e2120ae01003c40d11d4030a17011d010e04,.raw 11 0x1edbfb7f69fb0a3db7f4f96613e47b6fedfd 57 0x29dad2f0be72c122b0bc226029cb025321f4dca1801e6e41701e6e40f500e01820d01fa0c0284195f25029d23262001aa1d120e4c0d5f030e,.raw 11 0x3da8730e67bf317b50e5ed3da7b4f6a1cc39 20 0x29d24131804029d24391d391b2618391439120c]⟩,⟨2,0x36572bea8cde528,0x111101010021,[.raw 2 0x355ddfd 25 0x1290a21201d051c051b051a05140511050d6913012f020304]⟩,⟨46,0x906bbb9f436fd34,0x1040310101120,[.raw 6 0xdc5bc5737137b34dc71 53 0x3952f03952e642501dc240221781f261d7a162c1401a2102a0d04d80c320a281b192f372e012b1e250a23181d0c0e0c0d6e0b0513,.raw 7 0x3c8d1a3607919e3c78f2346 20 0xa24021804018224171d171b0318171417120a0d,.diag 22]⟩,⟨2,0x670dcb8318ba6f4,0x1010010201110,[.raw 2 0x1df7f57 17 0x12f020a020306192e012b012a320b1909]⟩,⟨450,0xc7351a07e042a00,0x7610510403112,[.raw 6 0x20820820e60820820820 23 0xb2b062a19253224321f0a1c3c163c120a0e0213190702,.diag 395,.raw 9 0x18188c7abd50c757abd5250c463d5 36 0x1aa2f37231010050f050e050d02bb0b02bb0a02d4031210b42e4f2b542a7d25321c0a0b,.raw 6 0x2cb0eb2c3acb2cb0e3ac 18 0x3c2242d1d2d1b2d182d142112020d061202,.diag 420,.diag 445]⟩,⟨120,0x81fc60f3c03e880,0x6511041000312,[.raw 8 0x7a7a7a7a897a7a8989897a7af2 32 0x30e0201c92b512a02f72801e12705ee2405ee2207c01f07c016089a12018213,.raw 8 0x95634a4ab37c4ab3b3b3c24a4a 41 0x192f192e012c1925141c0a1b2a0e320a02117d2f032a112602c52503f42401fa220a203c1832120a13,.diag 70,.diag 95,.diag 45]⟩,⟨20,0xcac95b17d533b80,0x111401310021,[.raw 5 0x1a318c6d1b46d6b46 25 0x2291421401d0a1c0a1b0a1a0a140a110a0d15130a2f140304,.raw 3 0x6276c76d89 29 0x1962f012b01290196230a210a1f0a1e501c1415141314101e17011802,.raw 6 0x1e8e37b27a379e79e8e3 14 0x118020a24011d011b011401120a]⟩,⟨4200,0x10d75d8e380c7e00,0x6001540111302,[.raw 12 0x5d0b48b485d088cb48b4831431488cb48b48b48 27 0x1af2e382b152a02de2402de220298160298120e02981f018c0e04,.raw 12 0x925a2eaa63d0114a1aa2e68c614114ec0aa6a2e 62 0x2fa2a05a02601b79a2502de2414e42003c71d27d31b1cdb182bc7142fa712141515ff2f672b03862407b62308862001c41f701d0d8a0e4e0d03e00a0415,.diag 1190,.raw 13 0xe2c95f4919c59e947164af9c58ea471638b248d2be 22 0x1d21818140410b42401d21d01d21b01ba1401d2120a,.diag 2835]⟩,⟨6300,0xc85c63c320861c0,0x8716514000312,[.raw 13 0x10598f741660b360882cc7ba8e6a1ea39c1660b3d0b 32 0x3d2b511601d20e06048d2e2e2b3f2a089a24089a2206c81f05a61606c8120211,.raw 14 0x15e17a8544c51325a45131ea19ce718e9ce6ce85131ea1 49 0x511b04911406f80e063bc92f41d02e05812b04832a03cd26018aa4252be0242b902008e01f13a6180f8a120183a00b0a19,.diag 2845,.raw 9 0x1a2d103745a206e8b45a2d10341ba2 22 0x18ce2402bb1d02bb1b02bb1802bb1401ea120c511202,.diag 5895,.diag 2845,.diag 5490]⟩,⟨160,0xff1747088d68800,0x101401311002,[.raw 9 0xf18040201008040201008040201a0 27 0xf0c021930192f192e152b0b2a19256e1f141c64165a120a0e0a17,.raw 8 0xe724c43838d824d83838d8c424 52 0x687300def2f12952e1f2b0b2a06872503fe1f01c81d07fc1c059e1203fe0e189c0b321903902f022b022614144b0c05bc0a050d,.raw 9 0xf886431f1987c431f0f87c3e2190c 16 0x418025024081d081b0418081408120c]⟩,⟨10,0x103103acb113cc0,0x1013010200110,[.raw 4 0x3d37d3dddd33d 27 0x22f032d0a0a06142f192e012b0a240a230a1f081c0a12320b0a13,.diag 6]⟩]
def pts : List (ProductTerm t28.length) := [(0x7c177591666cdf8,3,20),(0x12209248f4050bc0,3,38),(0x1ad7aed243ce5520,3,47),(0x19b268c51bd0b1130,9,47),(0x9e08112ab11b2928,10,11),(0x410c201a6b07b730,10,48),(0x1244ecfd9f845df10,11,12),(0x1d783d8ff9904078,11,32),(0x82d16a04c1dec798,11,37),(0x3f89150ad3dec95,11,43),(0x5e6bbe2f6e67c16,12,14),(0x26b0172153d3f18c,12,31),(0x59ee885972d839c4,12,35),(0x1a49cb0de08903885,12,37),(0x1e5dc2bbcb8e8ba0c,12,47),(0x980a55a8bc3e24ae,12,48),(0x134484c373b30110,13,18),(0x6911a7f607a5058,14,18),(0x11d97be90e5001a0,14,46),(0x13110052652d012e,14,47),(0x483fbbf67b7124,16,38),(0x2abbac7743e4627,16,43),(0xb279b007cdb7330,16,47),(0xc31a5bf6f49164,18,43),(0x2c7b2ce060ebabd0,18,46),(0x31920326f3e0c78,20,38),(0x543ea3f905b8c08a,20,47),(0x38790885be852e8,24,32),(0x103d6ba785badd4,24,38),(0x22aaea84c771c48,24,43),(0x30ec4830ee43d648,24,46),(0x328c74f51eca5762,24,47),(0x309a63564764480,29,32),(0xa4b6f0ebbd2b48,29,37),(0xbf655f2d687fc8c,29,46),(0xedad5e6c767ce4,31,38),(0x55b41079469122f4,32,36),(0xa79e059f7c2e394,32,48),(0x4917a6ad5f6fcba,36,38),(0x37f9bab5841df4f4,37,48),(0xaf8fed633c8a12,43,48),(0x19224fb0e43b2822,3,12),(0x16dae555ad5e136b8,7,12),(0x15fe6a0b11d668d0,3,22),(0x507af83e48d4e3c,3,42),(0x1dc3b58ed32e0c90,10,16),(0x83ed4a4636fd484,11,14),(0x18275c7315430818,11,36),(0x1d1000e837fe14,13,43),(0x4d3b1091b8cd6a8,14,36),(0x852ba0876477c8,18,38),(0x2c4058556b38ee6,29,47),(0xbaf6d522601ec,31,47),(0x1720fd0f41a54d14,36,46),(0x2bd06389ccd1f96,47,48),(0xcdfce8b0a84b1b,9,43),(0x1b6a9b1baf442f,12,38),(0xb0160bbec6b354,12,43),(0x40daa2ae1ffeea8,12,46),(0x762154713b8dc0,13,14),(0xba6765f3340,14,14),(0x96ceba5b6070af4,28,36),(0x1b802b998581c,29,43),(0x1a3de8de48525398,35,36),(0xb056f6263ec96,8,47),(0x68c36bae5aace4,9,36),(0x4cc0a3016d79cf9c,11,47),(0xe011741dfbd1e,12,13),(0xe2be55756e28,14,38),(0x13c396f43c5750,16,32),(0x47687a69bcb644,18,37),(0x5d9929fabf94a2,18,47),(0x10dd4e57839419,20,43),(0x19be0bdf41609a,36,44),(0x265e13e940610,43,46)]
def sqs : List (SquareTerm 13) := [(0x21608d642c345cc,![1,-1,-1,-4,3,-5,7,-3,0,8,-1,-5,-1]),(0x244bbfff73b3e50,![2,-7,1,5,-1,5,2,1,-6,7,-7,5,8]),(0xb9f8af3399e4,![130,-67,24,85,-160,184,-92,256,-224,201,-67,-161,-10]),(0x3c177d2cc4ebc50,![3,-8,-2,-7,4,2,5,-3,2,5,-8,-2,-1]),(0x8871633a92a8,![82,-256,-87,-239,143,76,166,-89,77,168,-256,-50,-26]),(0x170a7f091368d64,![3,8,-7,-4,0,-3,1,-4,-1,8,8,-8,-3]),(0x2c06d8bd1987c58,![1,2,0,-8,-3,1,-1,2,-2,-1,2,4,1]),(0x91794bc065e12cc,![2,0,0,-1,1,-2,0,2,-3,4,0,-4,1]),(0x112895287c1a25c,![7,-1,-1,-2,4,-6,1,8,-14,16,-1,-15,3]),(0x5e710f03a8ab308,![2,0,-5,-1,4,-3,6,-8,1,5,0,4,1])]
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
theorem conclusion : AffineWireTree.Solves t28 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C12.N28

namespace W22Vega13.C12
open FlatCases
theorem solve15 : AffineWireTree.Solves t15 goal := N15.conclusion
theorem solve16 : AffineWireTree.Solves t16 goal := N16.conclusion
theorem solve7 : AffineWireTree.Solves t7 goal := AffineWireTree.combine t7 l7 goal solve15 solve16
theorem solve31 : AffineWireTree.Solves t31 goal := N31.conclusion
theorem solve32 : AffineWireTree.Solves t32 goal := N32.conclusion
theorem solve17 : AffineWireTree.Solves t17 goal := AffineWireTree.combine t17 l17 goal solve31 solve32
theorem solve33 : AffineWireTree.Solves t33 goal := N33.conclusion
theorem solve34 : AffineWireTree.Solves t34 goal := N34.conclusion
theorem solve18 : AffineWireTree.Solves t18 goal := AffineWireTree.combine t18 l18 goal solve33 solve34
theorem solve8 : AffineWireTree.Solves t8 goal := AffineWireTree.combine t8 l8 goal solve17 solve18
theorem solve3 : AffineWireTree.Solves t3 goal := AffineWireTree.combine t3 l3 goal solve7 solve8
theorem solve35 : AffineWireTree.Solves t35 goal := N35.conclusion
theorem solve36 : AffineWireTree.Solves t36 goal := N36.conclusion
theorem solve19 : AffineWireTree.Solves t19 goal := AffineWireTree.combine t19 l19 goal solve35 solve36
theorem solve37 : AffineWireTree.Solves t37 goal := N37.conclusion
theorem solve38 : AffineWireTree.Solves t38 goal := N38.conclusion
theorem solve20 : AffineWireTree.Solves t20 goal := AffineWireTree.combine t20 l20 goal solve37 solve38
theorem solve9 : AffineWireTree.Solves t9 goal := AffineWireTree.combine t9 l9 goal solve19 solve20
theorem solve21 : AffineWireTree.Solves t21 goal := N21.conclusion
theorem solve39 : AffineWireTree.Solves t39 goal := N39.conclusion
theorem solve40 : AffineWireTree.Solves t40 goal := N40.conclusion
theorem solve22 : AffineWireTree.Solves t22 goal := AffineWireTree.combine t22 l22 goal solve39 solve40
theorem solve10 : AffineWireTree.Solves t10 goal := AffineWireTree.combine t10 l10 goal solve21 solve22
theorem solve4 : AffineWireTree.Solves t4 goal := AffineWireTree.combine t4 l4 goal solve9 solve10
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve11 : AffineWireTree.Solves t11 goal := N11.conclusion
theorem solve29 : AffineWireTree.Solves t29 goal := N29.conclusion
theorem solve45 : AffineWireTree.Solves t45 goal := N45.conclusion
theorem solve46 : AffineWireTree.Solves t46 goal := N46.conclusion
theorem solve30 : AffineWireTree.Solves t30 goal := AffineWireTree.combine t30 l30 goal solve45 solve46
theorem solve12 : AffineWireTree.Solves t12 goal := AffineWireTree.combine t12 l12 goal solve29 solve30
theorem solve5 : AffineWireTree.Solves t5 goal := AffineWireTree.combine t5 l5 goal solve11 solve12
theorem solve41 : AffineWireTree.Solves t41 goal := N41.conclusion
theorem solve42 : AffineWireTree.Solves t42 goal := N42.conclusion
theorem solve25 : AffineWireTree.Solves t25 goal := AffineWireTree.combine t25 l25 goal solve41 solve42
theorem solve47 : AffineWireTree.Solves t47 goal := N47.conclusion
theorem solve48 : AffineWireTree.Solves t48 goal := N48.conclusion
theorem solve43 : AffineWireTree.Solves t43 goal := AffineWireTree.combine t43 l43 goal solve47 solve48
theorem solve44 : AffineWireTree.Solves t44 goal := N44.conclusion
theorem solve26 : AffineWireTree.Solves t26 goal := AffineWireTree.combine t26 l26 goal solve43 solve44
theorem solve13 : AffineWireTree.Solves t13 goal := AffineWireTree.combine t13 l13 goal solve25 solve26
theorem solve27 : AffineWireTree.Solves t27 goal := N27.conclusion
theorem solve28 : AffineWireTree.Solves t28 goal := N28.conclusion
theorem solve14 : AffineWireTree.Solves t14 goal := AffineWireTree.combine t14 l14 goal solve27 solve28
theorem solve6 : AffineWireTree.Solves t6 goal := AffineWireTree.combine t6 l6 goal solve13 solve14
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C12

namespace W22Vega13.C13
open QuadraticCertificate FlatCases
def t0 := roots 13 true
def l0 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,1,1,-1,-1]
def t1 := AffineClosure.positive t0 l0
def t2 := AffineClosure.negative t0 l0
def l1 : Linear 13 := ![-1,-1,-1,1,1,1,1,-1,1,1,-1,1,-1]
def t3 := AffineClosure.positive t1 l1
def t4 := AffineClosure.negative t1 l1
def l2 : Linear 13 := ![1,1,1,-1,-1,-1,-1,1,-1,-1,1,1,1]
def t5 := AffineClosure.positive t2 l2
def t6 := AffineClosure.negative t2 l2
end W22Vega13.C13

namespace W22Vega13.C13.N3
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t3
local instance : NeZero t3.length := ⟨by decide +kernel⟩
def p : Fin 16 → CachedRows.Data := ![⟨2,0x13197aa,0x1012010000111,[.raw 2 0x1df7fd5 8 0x12e020c04012f02]⟩,⟨400,0xdf357b,0x4111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 32 0x642e0c2c052b0196240196227820281f7818281550120a1001960e0319012d02,.raw 9 0x1832190c87d3e990fa7a1d0f4c8643 49 0x172d022c078423142002fc1d1416141201b40e280d02ac0c0515032d082601c8250cc02406a02302c018500e0390070511,.diag 80]⟩,⟨2,0x1294b26,0x1100101111200,[.raw 2 0x17dd57f 34 0xd2d022c09e22404d82314200a190a17141201fa110a100a0f018c0e05a319012e02]⟩,⟨2,0x6eef08,0x1100101111002,[.raw 2 0x17dd57f 32 0x172d022b119824089a2314200a1f14190a1503e0121e1001e60e099717012e02]⟩,⟨176600,0x29ed61,0x7610510401320,[.raw 18 0x1d96076581a922b2a59a9226a48aca966a48aca96062f8fe3cec052fad4 42 0x1f72d06eb2c13a61e13a61460be1005c0a6030c07a02c06af29309f2560be1d60be1913a61313a60e0e,.raw 19 0x40bbb8177702eee05ddc0bbb8177702eee05ddbd6697acd3af64e05ddc0bbb 51 0x2912d0202d8f62e29b22c15992b02bff62402bff622039df4200189fc1f039df4180189fc150293f81249fe1003ddf20e0319,.raw 18 0x1c9cd69e7d3945790ae33774e516bf4fcfa9e528594a15e42b790ae8f11 52 0x6ead2e06eb2906eb260297d823029df8220dd61e36d8100e06eb2c01c5a22802d5e6240393f4230dd61539e8120ac60e60be0610,.raw 18 0x2656870d31b8f2a79c370986e3c9c34c995a26568995a1b8f26e3c9c34c 34 0x3dfd82404921d44fe1b0492180492140a01d2942440ec1d40ec1840ec1444fe120a,.diag 0x208e6,.diag 83100]⟩,⟨29000,0x5778ae,0x6501401310021,[.raw 15 0x31c47789171180b3bc48b88c059de22a62feb195a32b43016 44 0x1922d06aa2c04d42950801d50801914801338d21064800c05110a802e162d01a22c04801e04d6107ec8030c,.raw 15 0x562fb64b658de60c0bdb2c6d9b7fdabc217842e6fdcdf9a1b 48 0x5f2f1d882e01a22c1f822846e42450802302a4150cf4121002b12f01a22901a22636882311e82201a41e20140b901010,.raw 15 0x3d2b41b365f4d42fc23b2fa8365e95a0d97a5765f6cbebd2b 29 0x1ca92f2bfe240baa1d0baa180baa120baa0e0c1ca92e7df8240baa1406,.diag 16610,.diag 13190]⟩,⟨396200,0x8058bc,0x7610510401320,[.raw 20 0x7667a7667a6cbfc9869e7667a6cbfca211c7667a943d2689306cbfccd7a49869e 53 0x19abf2e08ed2d0297ba10061efa2c08f41f46da1e02b5c41d02b5c41908f41608f4144fce121e8a1008f40e02b4fe0c08a4c60318,.raw 20 0x8854a8854a8854a8854a8854a8854a8854a8854a6276e6276ee90f28854a8854a 49 0x189e2d025afbae2e2ddb2c2ddb2b01a48996244eefda2303c98e1f04eb881527faba1103c98e0f0fe3920e06a9e20b0917,.raw 19 0x3daad99c12e7f8e6704a227173fc6d425f059cd08d36756ee7f8dcff1d6dff 54 0x3e2cf2f0babfa2406fbb42317c21e0198ca1501a1aa140c03e6dc2f22cf2b02ad2609d6d6230bf5e42217c21317c21202ab920e0211,.raw 20 0x78bed90ed76090382be3cf79f6090390ed790ed7a91c190ed7609036090378bed 38 0x382f52e08c5e024019ae214019ae20e080382f52f09cbde24019ae21d019ae218019ae2120a,.diag 81200,.diag 0x3b376]⟩,⟨2,0x7178f6,0x102101111000,[.raw 2 0x37dd57f 8 0x12f02012e020c04]⟩,⟨1320,0x959f52,0x1706540111302,[.raw 11 0x4d89b13626c1e0a0b360f03706e13626c4d8 44 0x181a62e712d1b2b09c92805a32502a0a4240181a623139222028e1c028e1635ea121e17082d01980e2d0706,.raw 11 0x4d8a514a0284d89b17c2082805015e294528 31 0x4c42e0c2d01c822101801e8110a282509882403e023102001980e01c8060c,.diag 115,.raw 12 0x7e08308308a8c407e08307e07e07e07e0830830 20 0x1c82410180403cc24421d421b3218421442120c,.raw 12 0x3dc79c864cc479c86479c79c79c79c864864864 16 0x642f09880c0403e02f04c42e01a00906,.diag 200]⟩,⟨276850,0x7dd592,0x9870610501432,[.raw 16 0x5fc65fc65fc65fc65fc65fc65fc65fc6f242f2425fc65fc65fc6 36 0x1eab02e03f2862401eab0231da62205ee1b05ee1563ce1234de0e0d80ec001205ee2d02,.raw 19 0x341c8911790aa6245a3459aa683913a5a9895b4e96a33190b86c319294e96a 46 0xd942c5e92235d901925d4140183e6100aa3d0030c0d942c07be2901bca42401a9ba1d4caa1912ea0d01bca40b0e,.raw 20 0x7f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d07f9d0c3342815f0815f0 49 0x1902602089da92e01b2d42c2a912b09effe2003a5aa1f09effe1803a5aa1506cad41103a5aa0f09effe0e35aa96000917,.raw 19 0x3374766e8ecdd1f00f698e4766e8f3811f74afc58ed72ebee5d7e2c76d7a93 52 0x3ec290bcb2606d28024028eda2273ee100a028eda2f04c3a62e0fb72c0381df2813a7be234db61d4db6196ca41501e7dc120213,.raw 20 0x8470e8797279bc47b5f0c5b32790a2879728470e86e508470e790a279bc47c306 43 0x1b6b62e4ace2404ba180fda140801b6b62f03bfa2240fda1d0ba0180fda120fda0e029eaa0c0c9ac00810,.diag 0x34580,.diag 0x209ae,.diag 0x38306]⟩,⟨43400,0x4951c8,0x7601501410321,[.raw 15 0x53de774d4f7933853dea7bc38e29ef328cf0654f7a9ef0e38 38 0x3b22c189c2309d81f21f41d21f41909d8120fde1004ec0e48d4031201ba2d09d81412961006,.raw 15 0x36556caad955b2ab6556caad955b2ae247c48ed955b2ab655 55 0x7f5ef2e4acc2c0e992b128694240592fe2307e0982205e9f820018dfa1f38be1b05e9f81801c6b81504dbfe1208b4960e161b01e12d02,.raw 16 0x79155e8fab294fb78441ab2971a9cf4b45857f05ab29ab2971a9 49 0x184cf2f4a9c2e05812b06bf2902f8fa2301bf822240f61240f611051119852e0184e8247aac230a821e07d2150cfe140c,.raw 16 0x750675069f687ec0c6509f6875067b4650e47b469f689f687506 32 0x689c2410fa1d10fa1810fa1202c00e0a06a02f06a02e4de8240eba1b10fa140a,.diag 36660,.diag 23670]⟩,⟨21800,0x63a6b3,0x7610510401320,[.raw 16 0x7c65784b711192db76bb71118ec1820f8ec14ee37111c6398ec1 43 0x572d04c41f02f21408fe1002a20e2dda030c01cb2c0baa230fee1d0fee1901d21402ac1302981206f01010,.raw 16 0x827e827e827e827e827e827e827e827e772a772ad7a6827e827e 48 0x3a2d0203cdaa2e08be2c08be2b05bf902402dfc82328f82040b01f28f81814bc162bf41501f8f4112bf40f6fa00e0b1b,.raw 15 0x32e551decb96048d2ed65cb544f0e2cb1d963acb95972d513 42 0x6eb2f01af2c01af2901af2663ce235284220dd61008b80e1a960b021322972829822419b22303fe1508,.raw 14 0x24429108ef8d2abe6e3be2442910b98c9108ef83be2442 23 0x4bb22408c21b08c2140609e22408c21d08c21808c21208,.diag 17050,.diag 13450]⟩,⟨136400,0x67be9e,0x1807650141302,[.raw 14 0x27909e427909cb27f49e427909e4279014c05309e42790 41 0x483d02e09d02d01b02622b0250886bc240483d02306f01f06f01601d5901267900e1401b029642404,.raw 18 0x1fe07996f6881d7f81d3c158819f0bf34f1e5819d68ff6efd3a2076881d 56 0x1a6cd2e01b02c01b02b02e5263ed92502cd9a2402ccb6220af82034b61850b2111467db25322329be200de01f0de01576fe0e0287d6060e,.raw 18 0x20f3683cda0f3683cda0f3683cda0f3683cdbdee27284a0f3683cda0f36 36 0x2e22d0202ae2d2ad02c0ad42b069f9c280ad4266ac81d6ac81903aaa00f02bfd80d0313,.diag 44300,.raw 18 0x1e4448a66a299a79113f91479112299a79111e44479111e4448a66a299a 24 0x1bde18020494e82435a41d35a41b19c61835a41435a4120c,.raw 18 0xfc876f85641ebc46edbe15907adbe156f855be156f85641eb907ae41eb 25 0x2c5802f01c1952e088d8e0c0601cfe82f02d3d32e1cc20c06,.diag 42550]⟩,⟨90800,0x446193,0x7610510401320,[.raw 18 0x1d1a474691a54e9a409d1a46953a955874692690269539a54ec1ffa6902 36 0x2cab2e01e32d4ea41006078c2c0ab21e46f81d46f81911de1233fa0c24dc06028a820310,.raw 18 0x21c0f8703e1c0f8703e1c0f8703e1c0f8703d9c85672177ebf8703e1c0f 36 0x58d2d0201cc882e03b1d12401cc882319c122058d1b058d1556dd112df50e0293df0212,.raw 17 0xb140bb102c50162815d2058a032903cd41762097e82c5016280f790 36 0x5ad02332d0151c90145ad006087ec82f02e82b01fd902401a2c02301cb9022018cd00b0c,.raw 16 0x9739b5b15c0bfb07e6855c0bb5b15d05b5b15d055c0b5c0bb4b7 35 0x3a9a2f3b972e03b2b02423bc14087d2f26d62423bc1d0be61b23bc1823bc1217d60e0e,.diag 6100,.diag 64300]⟩,⟨570400,0x526653,0x1117061540312,[.raw 21 0xfe0607f0303f8181fc0c0fe0607f0303f8181fc0c0fe0608381041c081fc0c189480 41 0x5e0290210eca02e28a02d05e026018fe02521d8c02410eca0231ce01f1ce01606fba01203afa00e14,.raw 20 0xa56655c7035c7035bdd5eeef5a56655c703a5665a5665a5665a56653718d3718d 44 0x3d8bb2e2f882c04cca4250998c82301b9a8200299d21c01bcfe1205bea20e1017f32612b1902403d2fa1806,.raw 19 0x33e153fd1a7fa359f0a858df67c2a7fa3711a5e234bb271764e2e2a01c5403 64 0x1d2cc2d01d2cc2c01d2cc2b09e6f8290897852601a288f62461a7f82120b4fe1d5ee3be185188fa0d231505e02d05e02c05e02b03c5db250bcab6237fe8180c,.raw 18 0x200008000200003389331dc800020000800020000800020000800020000 40 0x9c7b8230a9ec62245f12001c09d1e7aac1c45f1197aac1801c09d157aac1345f1121404e3dc2402,.diag 0x2e536,.raw 21 0xa31168000040000315f4500000800004000020000100000800004000020000100000 24 0x4bf2f04bf2e17a6e80c0611afd12f11afd12e0bc1b80c06]⟩,⟨1530,0x24cd09,0x1400110131200,[.raw 12 0x8c68c68c68c68c68c68c68c6542542ec08c68c6 25 0x122d0205d02e0bfa2405d0235a22121b121502b21101a20e10,.raw 12 0x43d98da37a3743d43da3743ddbb7c143da37a37 46 0x2d2f032631d824198a2301f0223c1b09c8181e131e121e1005c40e02a20b0419232d05a82302b21d221501880e0a,.diag 170]⟩]
def pts : List (ProductTerm t3.length) := [(0xdeb4ac5,6,11),(0x4860f1,6,41),(0x3269d1,7,32),(0xf4b9ba6,11,36),(0x9c9a6a,11,45),(0x322f026,12,25),(0x9448a3,12,31),(0x3778f367,12,35),(0x11a424d,12,37),(0xddba97,12,44),(0x7b27cd,12,45),(0x1872dac8,12,46),(0x28f6f,14,44),(0x48bd1c4,16,36),(0x1a10ce,16,45),(0x49853,17,45),(0x8ddc3c1,18,36),(0x5351a8,18,45),(0xf717ba,20,34),(0x746620,20,35),(0xe1b38,20,43),(0x13d6223,23,34),(0x3c06801,24,35),(0x62e37,24,45),(0x73942,25,38),(0xa03a03,29,35),(0x1554622,31,36),(0xc1ef3,31,38),(0x86540fb,32,36),(0x77f8b,32,41),(0x1e046d2,35,36),(0x666f90,35,45),(0xf66d635,35,46),(0x472eb6,36,38),(0x124697,37,41),(55618,38,44),(0x37cda,38,45),(0xd1dfd,40,41),(0x3142b,44,46),(34754,45,45),(0x12c8786,47,47),(0x24eb195,3,11),(0xfc3d88,7,12),(0x822fc64,5,36),(0x7bbf4,7,45),(0x825087,11,18),(0x15275d2,12,36),(0x34e84,15,45),(0x226da8,17,36),(0x48911,18,41),(0x1aa1c38,22,36),(27936,25,45),(1486,29,44),(0x23fc829,30,36),(0x4f98cf,32,46),(0x28085,35,41),(0x4353c4,36,45),(0x41b99,38,46),(18155,41,44)]
def sqs : List (SquareTerm 13) := [(1083,![79,-198,-166,-64,74,90,256,-38,116,116,-114,130,-234]),(6791,![77,140,-181,-150,99,-81,118,-111,-5,-5,59,65,-256]),(24701,![56,11,-46,-12,19,-4,-8,5,-23,-23,4,-12,64]),(0x1f7d25,![1,0,0,2,-2,2,-4,1,-1,-1,3,1,0]),(0x1dfb4,![16,-1,-4,5,-4,0,-9,7,-4,-4,6,-4,2]),(3784,![101,-185,-107,3,29,246,33,-35,119,119,-256,-105,183]),(15621,![28,27,-8,21,-11,-1,-1,-48,-10,-10,-23,64,18]),(0x3848c5,![2,0,-2,4,-2,2,-3,2,-1,-1,4,0,-2]),(79191,![25,11,4,7,1,-62,32,-17,-19,-19,27,64,-25]),(40793,![3,9,-1,-62,45,-64,45,18,-19,-19,-14,-22,40]),(6323,![45,3,18,45,-8,-6,-36,5,-25,-24,-48,2,64]),(0x114bb6,![7,10,3,0,-4,-10,-12,6,-7,-7,16,-7,-8]),(11564,![54,14,-41,4,2,-22,23,-35,-2,-6,13,64,-13]),(19840,![28,-24,1,13,3,-11,-8,57,-31,-32,16,-45,64]),(7524,![43,-6,-51,3,10,-7,33,-12,-11,-31,24,64,10]),(3296,![33,209,73,-256,-147,-160,17,100,-35,-34,256,-21,-108])]
def scale : ℕ := 0xacf3902be72dee7bd2216f554be7466aebdebc00
def width : ℕ := 208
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
end W22Vega13.C13.N3

namespace W22Vega13.C13.N4
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t4
local instance : NeZero t4.length := ⟨by decide +kernel⟩
def p : Fin 12 → CachedRows.Data := ![⟨16,0x4333c6c,0x5114031020011,[.raw 5 0x13421389a318c6108 39 0x126372501b4230820041e4c1d041c04160411120e4a0d46032819012619256424322316180a0b,.diag 5,.diag 15,.diag 5]⟩,⟨2,0x604211a,0x1000110121100,[.raw 2 0x1fd775f 48 0x1e12f092d042607842403c223321f321901e61832110a0f01c80b05bc17042d012c01c823501d0a1c280e0a0d01e10f]⟩,⟨81900,0xe2b365a,0x8710610501432,[.raw 14 0x269058a162835b7fb39a416289a426909a4269058a1628 51 0x285b92f02a8af2e13d82b01c6fe2302c6822201c4ba1f1aa01c1ad616419a151aa01302a0e0121ad60e041932a32406c81804,.raw 18 0x1f8bd72c25cb099c769ce5672c2644267f02a309962721cb09c2bd64426 42 0x2df2d12a41f30b91001a90e0806b32c2dda233ffe1d3ffe1912a41412a4120fc51007e90e01898e0312,.raw 18 0x211e08478211e08478211e08478211e084781c0a07028351cc8478211e0 44 0x3a02d026b842f06b32c01b92b33c82348a2223ffe2006dc1f07de1e2ae81b3ffe180eba1539a21235d60e1a,.raw 17 0x101118867b0c75aacb46a3618ece7c7041b4ec382d1b0c75863b39f1 52 0x752c752975260287862352a22207a81e11bc1b1f8a141007a82b07a82901cdd52807edbc2406eec2231fbe1b52a2124990110511,.raw 16 0x896f99d749dcd96ad96a397499d7896fd96a896f397449dc99d7 24 0x2bff6241fff1b06c8181fff14081fff1d19b7181fff1206,.diag 41535,.diag 33865]⟩,⟨385200,0x398405a,0x7610510401320,[.raw 20 0x79e5679e566d8ae9359073b826d8ae935908012a93590471726d8aecb95e93590 46 0xbee2d4f881f4f881401a2f21027c40e06c394030c1bd62c01c5d4230294dc1d0294dc1930b8131ed01271ea100e,.raw 20 0x823f7823f7823f7823f7823f7823f7823f7823f77807d7807de04a7823f7823f7 58 0x6c52d0231c7f92f07ff982c03baab2b638ff2224ff7f02019c6f81f178cd21b4ff7f01805ddae16178cd21530d3ca1203a388104ff7f00e221b,.raw 19 0x358d550846c6d3ec145bd50d6369f60a2f2dabcadd995bb2c6d3d8da7d828b 50 0xca72c0ca7290ca72604e79e24069cf02305e2a42218ce1e62b81025fc0e02aeac0b1404a9db2803b1cc23558a1518ce1208,.raw 19 0x46fe08288cbded20a237bbd25ef690511a37f058c728dfc0bded17bda41446 32 0x4b992240196bc1b71ea140607a7c6240196bc1d0196bc1824d2140196bc120a,.diag 0x495a2,.diag 0x36556]⟩,⟨2,0x2cae1da,0x1100101111200,[.raw 2 0x17dd57f 33 0x192f092d012c06d2240390230a200a1e0a19141201b4110a0f5a0e03db19012e02]⟩,⟨144500,0x6eb46c4,0x7601501410321,[.raw 18 0x204cf8133e3d416f6163d418f505bd858f505bd85c1ff63d418f5058513 42 0x9842c38b92570f21d70f21916ca1254b01016ca0e2e8c031002a12d16ca1e16ca141cc21002a4ca030a,.raw 14 0x1a496925a496925a496925a496927443d10da496925a49 57 0x5ec862f01bff52c67bc2b0bd88c220eff922004c99e1f03ced41b0eff9218029e821603ced4150897f21201a3b8100eff920e111b01852d02,.raw 17 0x89dd44eeea8f8bc6d418ed51f20a8f547c68a962c46a8fb547cbb15 61 0x14f32e07b72942b42806e3ca2367f42201a4e2124aa611020f02b7912e05ed2c05ed2901c79c2705ed26069cf02404d1ae231cf4221ac81e1ac8140215,.raw 17 0x1387255aace1c99f85a1229c392ad5670e4ab559c394e1ca70e4ab55 25 0x2e38a2438b91d38b91b38b91838b9120a01d1b02438b91404,.diag 0x1e5f0,.diag 88275]⟩,⟨3680,0xf2ef44,0x6115041030211,[.raw 13 0x13e1653b29d823bb19f0b29e7c33e19f0cf85052829 33 0x39f2e282c03f42507e82301882001ea1c01a61204ba0e1017260fd02402f21806,.raw 12 0x6d14294295a537f6d1429b4fb4fb4fb4f8a78a7 54 0x68f12f0b872d06ee2c06ee2b25b4291bc32601ddc82129fa1f5fee1d01c39e1829fa1101a4d80d731904bf2502ac2408fe2301881808,.diag 1150,.diag 3450,.diag 1150]⟩,⟨2,0x6c74790,0x1100101111002,[.raw 2 0x17dd57f 31 0x192f092d012b06d2240390230a200a1e0a1901c8120a105a0e03db17012e02]⟩,⟨3160,0x30e3f9d,0x1601504131002,[.raw 12 0x373698cb54137ddcb5878373472503cb5cb5cb5 49 0x1fb92f19992e512d1d2b19b22325c0222f8e120a0f21fe2f08b32e332d01ae2b12e02a19b22402a21f0dcc1e0aa81b0a13,.raw 13 0x105882c41620b105882c41620b1b2076441620b1058 30 0x82d02082c082b682101b82001b81d681a01b81901b81801b80f01b80d14,.diag 1085,.raw 12 0x60991f91f569df791f91f60969a60991f91f91f 27 0x3e52401811d018118019e14019e120a08c7241d1d019e1b1d1808,.diag 1565]⟩,⟨2,0x9717023,0x1010010000112,[.raw 2 0x1df7fd7 8 0x12f020128020b04]⟩,⟨2,0x5c3248,0x101101111002,[.raw 2 0x375d57f 8 0x128020b04012f02]⟩,⟨109050,0x5b8ea4b,0x1807160541302,[.raw 17 0x116df8b6fcd0ae6856c121cc47c5b7d8242c121593dc96166857342b 50 0x1eafb2f02fe842e192b01c8e42505f2a624039baa230bdc200dd61f44cc1c028e9e1202151da62e4b2922a60e01c8e40708,.raw 17 0x30e55ce7e81e62f1eb295a8fae48150d467f695ce7f30e6fb6b51f5 57 0x2e8ad2f03bb2d02e42c04d62b01c9fa2402f9de223ee818108c1201d7941103e78e0b02150eba2e01e02c01d89b2a0eba231fb42017ae1f0c,.raw 18 0x1f6897da25f689938edca977da2622497da27a7bd7480df6897da262249 44 0x1bb2d57f22411c0100603aa2d06c52c06c52b06fe292be0280abf2615fa2111ca2011ca1d398e1a238a0d16,.raw 18 0x1ecb68274209d07b2d9ecb67b2da09d0e5ac1ecb67b2d9ecb68b2522c94 59 0x1b2260bd2180436cd290d9f8f2808ea8a271abe9e245bfada234aa6c62204a2822009c8881e398e1809c8881508ea8a1304a2821211d494002a1b,.diag 1850,.diag 20050,.diag 66550]⟩]
def pts : List (ProductTerm t4.length) := [(0x14c72e3af,6,11),(0x12051fdd,6,24),(0xce65fd51,7,47),(0x9677ff2d,11,12),(0x9f653f3,11,36),(0x4fb4cfa,11,45),(0x197fd4b2,11,47),(0x14f3cd5f8,12,35),(0x2548f2b,12,44),(0xe4485817,12,46),(0x56c14bc,14,34),(0x195fcf,14,35),(0x781355,14,44),(0x40d3ba5,14,47),(0x416a7ed,16,36),(0xdc328b,16,38),(0x815a10,16,44),(0x15725fe,16,45),(0x2e52eb7,17,36),(0xedc78,17,45),(0x2913579,18,18),(0x483ca97a,18,36),(0x619447,18,38),(0x2d96f26,18,45),(0x12d3b02d,20,35),(0x4ccc57,20,43),(0x1103237,23,38),(0x35eda155,24,35),(0x206ccd13,24,36),(0xa7bf3,24,44),(0xb73632,24,45),(0xcca060,29,29),(0xc25e352,29,35),(0x18ff0166,30,36),(0x2cee9c,31,38),(0x7a6d8f,31,45),(0x6aeb77,32,41),(0x78071f86,35,36),(0x123b826,35,45),(0x4788c5,36,45),(0x12347f,38,44),(0x1154d7,38,45),(0x211b702,38,46),(0xc7bd6,40,41),(0x1b5857,41,42),(0x173332,41,44),(0x3c51fe7,44,47),(0x37fcbb9,45,47),(0x192c475e,7,12),(0x1fca940,3,38),(0x72d8b95,7,32),(0x4ff780c,11,20),(0x636da67,11,29),(0x3e10155,11,40),(0x4c6de9,15,45),(0x7a2e79,16,29),(0x19d3726,16,46),(0x62daa0,18,23),(0x70ad12,23,35),(0xbc7957,24,47),(0x2107c0,29,41),(0x4e3127,32,45),(0x66a2e3,36,38),(0x66e2a3,37,38),(0xd07e5,37,45),(0x53180,38,47),(0x9484d6,41,46)]
def sqs : List (SquareTerm 13) := [(11098,![252,-180,-24,256,-177,90,-98,33,-9,-42,95,139,22]),(0x10bc28,![7,-12,-14,0,3,45,-22,21,-6,22,-39,-53,64]),(0xe4d599,![13,5,-9,-5,4,-7,3,-3,-16,4,1,3,4]),(5761,![43,198,176,20,-97,-163,-256,126,-114,-207,113,-208,19]),(0x22ab19,![3,-2,-15,3,-1,0,12,14,-4,-3,16,-1,-11]),(0x41793,![1,32,-22,-64,41,-24,11,-38,1,15,1,-24,-36]),(0x4994b,![18,-28,-15,-21,24,1,38,34,-47,27,-38,-45,64]),(0x214aa2,![6,-2,-4,-2,3,-2,8,-2,11,-16,-5,5,6]),(0x234cd8,![6,-8,14,13,-9,5,-11,-7,4,2,-14,7,16]),(0x1cbb1e,![13,-6,-11,5,-2,0,2,-10,16,-9,10,13,-9]),(0x480bd,![25,31,-64,14,-10,25,-16,0,-9,14,43,36,-55]),(0x1143150,![4,-1,-2,2,-1,4,-2,0,1,-3,-4,1,4])]
def scale : ℕ := 0x380e95638e94bb31123f915d700
def width : ℕ := 157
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
end W22Vega13.C13.N4

namespace W22Vega13.C13.N5
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t5
local instance : NeZero t5.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0x3b0d637,0x1110010000112,[.raw 2 0x15f7fd7 6 0x12f02012802]⟩,⟨400,0xc5cccc,0x4111001030211,[.raw 7 0x356ad5ab56ad5ae7ced5ab5 23 0x192f042c28200a1b28180a150a121e0e01960012012d02,.raw 9 0x1832190c87d3e990fa7a1d0f4c8643 53 0x322e172d012c012b0784230a2003861d1e160a1101be0e1e0d01fa0c0519032d082601c8250cc02406a02302c018500e0390070511,.diag 80]⟩,⟨2,0x2669889,0x1100102111000,[.raw 2 0x17df57f 6 0x12e02012a02]⟩,⟨2,0xdd1124,0x1100101211000,[.raw 2 0x17ddd7f 8 0x12e02012a022204]⟩,⟨10,0xe95f5d,0x1100103111200,[.raw 3 0x13f9fc93ff 19 0xa2f05250a240a22022002180611050f032a02,.raw 3 0x25b2d925b6 8 0x22e060604022a02]⟩,⟨36000,0xa4c4e4,0x6151401030021,[.raw 15 0x5ca94422f5a5b17b62fbbaa700f287a725f25b7757f209c03 55 0x8b32f0bdc2e01b12c03a92505e41f1c901d0f941901c81204d81017b80b14392d01a62c0196270eba230cfc190abc140fb21061a20310,.raw 16 0x8f99721b7f637829782996d378298f99f0ab7b7b96d37f637829 58 0x672d09b01d02f2120c8e0b080e892d41992c13a22b0189a72a0bc62907f2f82813a2262e822101b290192e82182e821504fdb60f0394b00d131b,.raw 16 0x91a8658488ac4b58d7f891a8658491a86e8091a891a888ac6584 24 0xe881d0e881b0abc180e881208018cd02403cc180e881406,.diag 16600,.diag 2150]⟩,⟨4471600,0x1a182fd,0x7610510401320,[.raw 23 0x322b2877d4f0c8aca29854b322b28645651732799915944e2aee471860c8aca3b332c5cc9e6 49 0x195dc2d07e690141aa696100602ddac2c13bfa82307e6901f1ba5b81d1ba5b81907e690127fa21003f3880e3abdf80312,.raw 24 0x81e05981e05981e05981e05981e05981e05981e05981e0597958f37958f3c61b8981e05981e059 37 0x57ab2d02449dcc2f02ddac2c3396992a1ba5b82006e9ae1b1ba5b81806e9ae151ba5b81210,.raw 23 0x463805ac7292c07a65a09f0d4f34f603d32e2b0ffa2ce4d289bb8e89eec07a6580f4cb8ac3f 66 0x9f82d1eed832a05b78f280dacb32732ebe8230990ae1503d6c6140e4c9ad82e26c82c4cea2b26c82909d1812826c82603b7ba241be5b6230189bc8c220ce6f41b14,.raw 22 0x19b84eab1c699b84ee47b2391ec866e13aac71a66e13a80ffc66e1399b84e66e13aac71a 35 0x188bb98240296861d029686180dd2dc14080bbcd61d0dd2dc1b0bbcd6180dd2dc1208,.diag 0x35264,.diag 0x2e21c4]⟩,⟨30800,0x175e9ae,0xba01908765432,[.raw 16 0x797a797a797a86868686797a8686868686868686797a797af1ca 11 0xd862f026ba22f78a82804,.raw 15 0x52de835d4b7935ad2dea5bc561696f2f4dd94d4b7a96f1585 38 0x2b42c11982306f01f18881d18881906f01206b31003b80e33c8031201842d06f01411d51006,.raw 13 0xcb1658b2c5962cb1658b2c5963bbbdddb2c5962cb1 31 0x3c942f02b42c2d8f2818882006821b18881806821506821212860e124d2d02,.diag 395,.raw 16 0x7f627f6280ed7f627f6280ed7f627f62f7b27f6280ed80ed7f62 51 0x4f120205c72d05c72c018aef2a12c4a72503c9e6210afedc200bb6a21d03c9e61a0bb6a2190afedc180bede80f0afedc0d5a19,.raw 15 0x2a2054415780f983673abc0ea237eaaa208af15782af03a88 38 0x5bc28018c2623cb2336d82202981b0298150af81308e0121010b42a1bac2736d82454dd2308,.raw 16 0x797a797a86868686797a8686f1ca797a797a797a868686868686 12 0xd862e020d862a01d6c40604,.raw 15 0x3d626f715731a6a76c4ab98dee1eb11f4e7ac55732ae637b8 26 0x36b0240c841d02a21b0c84180c84120a41f82409e21b0c841406,.diag 27035,.diag 21185]⟩,⟨1750,0xafda4e,0x111401030211,[.raw 11 0x6ae604c09d153cd5c1e22b4568adab9812d0 36 0x5f2f212c05e928732501e62302c420341c03ba0e021102ac2f01b4240a1d01c6180a100a,.raw 11 0x4bd32664e5ea6597b0778af15e2b2f4c99c5 59 0x19b22f058c2c068f2b0198de2410dc2162901d10dc1b06be1a03a81810dc1410dc134a920f43d40d531b0b2d0c2c0d26192504d82320180182170e,.raw 11 0x4008010001b7ca8010020040080100200400 11 0x7ca09068c080407ca2402]⟩,⟨400,0x12c2d1e,0x1000110131200,[.raw 10 0x20b82e0b82e0b82e0b82dd97679b82e0b 20 0x12d02642f042c4b2a28200a1b28180a15281210,.raw 9 0x2ddeef77a2d16ef45bef2f8b77bbd 44 0x6a02f132d282c20261980240cc023058018039017500f0d13292d082c0cc02305801d501c02c00e500d090f]⟩,⟨3500,0x1c41af8,0x1908760151432,[.raw 10 0x32ccb32c350d4cb0d4350d43532ccb32c 11 0x2ac2816d4000402ac2f02,.raw 8 0x8080801ce48080808080808080 28 0x12d092c32235a1d5a19141446100a0e640b03c20314a80116642402,.raw 12 0x1d758dc638ad58da0bc6342f42f58debbc63a0b 36 0x5bc2f102c072b02de2201a02002981801d212018c1102de0c120c2c06eb2a7820461f08,.raw 13 0x100785b42da00f007803c2da00fc55754c01e16d0b6 39 0x72d2318045b2d03ea2c01d22b01d22926a42015f01d15f01a0be11815f01715f00f26a40d1117,.diag 1200,.raw 13 0xe20974c2458bda0a7744ba5c40f7e7103ba21232e9 25 0x5a1d01af1801a0142812080dd624551d01af1b0f140187120a,.diag 2900,.diag 1150]⟩]
def pts : List (ProductTerm t5.length) := [(0xd0e8f18,7,10),(0x1af5722,7,32),(0x14ea6f,7,38),(0x3d4419c,9,36),(0x3b793f0,10,11),(0x1317c5ec,11,32),(0x520334d,11,37),(0x5e42247,11,40),(0xd93098b,12,25),(0x3a2cd638,12,34),(0x1962001e,12,35),(0xc972c7,12,44),(0x18ad81a,16,37),(0x2024461,16,40),(0x155a9f,16,45),(0xa9e317,18,45),(0xb0cde3,18,46),(0x12c1041,20,34),(0x7a20fb9,20,35),(0x13caf3,20,45),(0x106f61f,20,46),(0x4bdf31,22,45),(46700,23,45),(0x4156b84,24,35),(0x2729bbc,24,37),(0xb9bb4,24,40),(0xaef56,24,44),(0xa7c89,25,38),(0x105dfe,28,45),(0x3b36b9,29,31),(0x4773f37,29,35),(0x1830691,29,37),(0x28fce9,29,44),(0x8807d5e,30,36),(0x22876,32,45),(0x26aa7c65,35,36),(0x72b16c,35,45),(0x1706bdd,36,38),(0x19d3531,36,42),(0xc3de83,36,45),(0x730de8,37,41),(0x6b8f48f,37,46),(0x98d2371,37,47),(99267,38,44),(96117,38,45),(0xf1b9c5,40,41),(0x151dc50,40,46),(0xe1942,41,42),(0x145d96,42,47),(0x65e232,44,47),(0x5fdf47,45,46),(0x102e56e,3,46),(0x4bdfc2,12,45),(0x80f2ac,14,34),(0x107b40,14,36),(0x1cac3,16,44),(0x4d027e,20,36),(22832,32,41),(0x2d6d6,34,45),(9651,41,44),(43484,44,46)]
def sqs : List (SquareTerm 13) := [(1783,![64,16,-30,-40,32,-45,20,-27,-60,28,-11,26,-10]),(802,![23,14,-22,41,-26,29,2,-64,20,4,-11,58,2]),(2215,![4,-67,-212,-74,71,168,40,-20,256,193,36,-173,-235]),(0x1a35d8,![2,1,-4,-1,1,0,1,0,-4,1,2,0,1]),(0x5ace2,![11,23,-15,-5,2,-27,6,-22,11,3,38,27,-64]),(4022,![75,61,-99,-186,130,-128,-31,172,-256,132,108,-230,-2]),(7466,![8,-7,-45,25,-14,64,-13,-7,6,-3,14,4,19]),(5694,![103,51,48,-32,14,-256,58,-60,6,-220,119,250,-163]),(0x1beae4,![7,2,-16,-6,7,0,13,-13,-10,12,-3,7,3]),(0x1fdb9,![5,-2,2,5,-3,1,-6,4,-15,-5,0,8,16]),(1872,![147,160,-167,-256,89,-255,176,-14,-41,-104,187,-4,-149]),(0x1b9d3,![30,-21,-64,6,1,49,23,-19,38,-10,-2,14,9]),(497,![256,-115,-69,47,91,-27,-186,63,-246,-2,34,12,113]),(5006,![16,-4,24,-17,-32,-78,17,44,146,-44,134,18,-256]),(6684,![5,5,-3,-25,-1,-9,-23,59,-64,-13,51,-29,4]),(0x43cfb,![12,-9,-11,9,-1,16,-14,2,5,7,4,-3,-3]),(2356,![161,-117,-98,174,-41,256,-114,-177,242,-39,-185,137,114]),(73879,![31,18,-36,-31,0,-21,42,-38,43,7,25,31,-64]),(3427,![50,-7,-31,-193,-127,157,25,71,30,256,3,-90,65])]
def scale : ℕ := 0x78dfd2cbe5f4100
def width : ℕ := 108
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
end W22Vega13.C13.N5

namespace W22Vega13.C13.N6
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t6
local instance : NeZero t6.length := ⟨by decide +kernel⟩
def p : Fin 11 → CachedRows.Data := ![⟨2,0xb24ded904,0x1000110121100,[.raw 2 0x1fd775f 51 0x322e112d012c022b0cf22406a023141f0a1902f21814150a10140f01a00e07b61b042d012c01c823501d0a1c280e0a0d01e10f]⟩,⟨2,0x9a39f6c74,0x1100102111000,[.raw 2 0x17df57f 6 0x12e02012a02]⟩,⟨26,0x648319310,0x111301020011,[.raw 5 0x1d18cbbe8fbdef463 55 0x12d3c230221181d0a0e020d050d058a2e01dd2d0d2c1a2b0198de2451a02302841f01821925ca1802841501821002840f10a00e07b61b,.raw 3 0x4916924924 17 0x6e240d1d0d1b0d180d140d120a0d022402]⟩,⟨2,0xb649802b4,0x1110012000111,[.raw 2 0x15f7fd5 27 0x192e082d022b05ee2402de230a1e0a150a1001fa0e03a913012f02]⟩,⟨18,0xafc4569a4,0x3001102111000,[.raw 5 0x17ce4e7ce4e73e739 22 0x92f020c04042d012b03902401c8230a1e01820e190d,.diag 2]⟩,⟨200,0x4dcbc580,0x7650410301120,[.raw 8 0x549f6d9f863bb854d13b3bd19f 29 0x12c051f0a19051605140f1032030e192e012d022c281d1419320b020d,.raw 9 0xeb75bae08eb75c77350475bae3b36 39 0x1261922051006322f0b2c0b2905d5284b270cc02419e42301fa2201a01b7816281501be131e19,.raw 8 0x768f76c1f3768f768f7676768f 19 0x4b240514040f1d0f1b0f1805140f126408020d,.diag 150,.diag 75,.diag 175]⟩,⟨1800,0x20e3fd940,0x1650410131120,[.raw 11 0x1f277cc3ed93be2ff6c8f976a3e45ff7bdb2 37 0x6e2f1e2e082c2c1f50193816091201e0102c0e01b403140a2d0a2c01b41d0c1b641923120c,.raw 8 0xecccccccc81cc0e590e81cccc 43 0x2c8b2d1fc12c1fc12b34b82938c52601faa82101faa81a2982193ef2153ef21367f40f02de170f1d171b04,.raw 11 0x2fcb0d106c377a5f96197e4415f8bf220d86 18 0x58a244118411406411d411b411203f40808,.diag 1000,.diag 500]⟩,⟨400,0x18e969300,0x6510410301120,[.raw 10 0x19e6799eb299e67aca67a664e99ecbaca 24 0x22d3c1004322f032c19250a1f281d28190a160a12140e12,.raw 10 0x1e8a35e3702b078de3c3e0678de378de3 46 0x232f042d052a018c230e163415020d03f42f0da42e072c072b072907260da42409e22322b02205941b01960e1417,.raw 8 0x9b9b37befa379b9bdc9b37379b 21 0x1aa24071d141b071814140a1e240d1d0d18141208,.diag 130,.diag 295]⟩,⟨600,0x2d3da6580,0x7610510403120,[.raw 11 0x40a81502a2fc0a81517e0539768502b3145f 24 0x42d111004322f062c141f3c1d3c19141614123f10140e12,.diag 460,.raw 10 0x11e4791ea56ea47a95bab5d7991e47a95 30 0x142f282402ac2328224b10300e0c04fb2f0f2b04882404882201ae0e020b,.raw 8 0xb8b82cb8b82cb8b8b8b82c2cb8 17 0x2ac241e1d1e1b1e181e1402120c1c1202,.diag 460,.diag 460]⟩,⟨26400,0x507cdbc00,0x8701605413021,[.raw 15 0x47f78fef1fdd221c7f78fee910e3fbc0f9c95b1fde3fba443 39 0x1cdb2f03b92c0bbe1f22ba1d22ba190bbe160bbe1211b0100bbe0e43fc01021501932d0ea41004,.diag 1760,.raw 15 0x235946b34b65cf1b623a5b2c0579c0ad279fd74b6696cb015 39 0x34e32f2fc02e01b22b37d0240488230183822226f80e0e09e72f0cde2a22e22733c82313ce220a,.raw 16 0x7d407d4084207d407d408420e4607d407d407d40842084207d40 41 0x2e0120203e1a02f0aa82d582c11982a582607e4f02403e1a02306f01e06f01502a0e00e06f00d0517,.raw 15 0x3ad875b152818857836a940eb61d6c211075b15282a503ad8 23 0x1ffa240aa81d0aa8180aa812084796240aa81b0aa81406,.diag 20520,.diag 20520]⟩,⟨50,0x228b75c80,0x4111001030211,[.raw 6 0x2c38eb2cb0eb2cb2c38e 21 0x12c052514240a230820041c0e0e1e000211061802,.raw 7 0x4372e4dcd9ae66cd9b35cb9 50 0x212d212c212b06292b2606d22303b81d64166413028e0d04d80c15f0096e19012d0126192501c82464230a180a0e32070511,.diag 10]⟩]
def pts : List (ProductTerm t6.length) := [(0x5133ccd970,7,10),(0x2bd0ea82,7,43),(0x6152abec04,11,12),(0x25a6273898,11,22),(0x32c58ed6fc,11,32),(0x1e6d2267ea,11,37),(0x26251c1d80,12,25),(0xa842ed9c3,12,37),(0x407c87a43,12,44),(0x4cca14d644,14,34),(0x1f34aa30c,14,45),(0x38fe1a98c,16,32),(0x19caa5fdd2,16,37),(0x2212543d,16,43),(0xce58609ce,18,34),(0x4f703588,18,44),(0x35cd7f9b,18,45),(0x4535dbfc2,18,46),(0x1b5c75fff4,20,35),(0x10b8d4234,22,41),(0x63a9c106,22,45),(0x29ca45530,23,34),(0x93c5eb38,23,43),(0x4f704d7dfc,24,35),(0x16ae5fc340,24,37),(0xce9cc4e,24,44),(0x2e099dd467,27,36),(0x7ff92a18,27,38),(0xfa7ea7e4,28,45),(0x35c86d62c8,29,35),(0x7e3fdd8c0,29,37),(0xf7b1cda4,29,44),(0x3b7396565,29,47),(0xc411ac3ac,30,36),(0x10f0a3dbc0,31,34),(0x10446ff9330,34,36),(0x2645fbd4,34,38),(0x1327512a22,34,47),(0x44e558b77,36,38),(0x517e753cd,36,45),(0x53b462cc,37,38),(0x70c61f68,37,41),(0xabd526,41,43),(0x1c2a65a,43,45),(0x3a146e5c,10,11),(0xd72bb9ca,0,45),(0x3a6f3e6c6,3,36),(0x85ed177168,11,36),(0x57abe8,11,44),(0x453128d9,11,47),(0x291ea0f18,16,35),(0x29baf008,16,47),(0x92d1a4a11,18,36),(0x1108b9839,20,46),(0xba8a0184,22,36),(0xd286b6b9,23,36),(0x98d26,23,38),(0xebe03e,23,45),(0x14000ea729,24,36),(0x1e46897d12,31,36),(0x148a9288,34,45),(0x1f5fd25b03,36,47),(0x1f0b8d1ec,7,12),(0x7d21d20c0,7,36),(0x14cba548,7,38),(0x306ec767a,9,36),(0x2e201f65,9,46),(0x135e0a98,11,14),(0xc5b89a0,11,18),(0x1d931beb2,12,34),(0x16ed03c,13,43),(0x539886e0,14,36),(0x1d03e38,14,41),(0xdbaace,14,43),(0x5905acc0,16,36),(0x57ee0f26,17,36),(0x63be525,20,36),(0x14e4b3,20,43),(0x67d9aa,20,44),(0xd5736ba,24,46),(0x115194cbb,24,47),(0x9fb4cc7,25,36),(0x4f54ac5,27,46),(0x156e0f58f1,28,36),(0x7072d38,31,38),(0x200fb7c,31,45),(0xe9f471d2,34,46),(0x1161adffd5,35,36),(0x10b3e7577,36,39),(0x221988366,36,40),(0x59de33,36,41),(0x3f0b43,36,43),(71071,41,45)]
def sqs : List (SquareTerm 13) := [(0x270e0c,![195,204,-112,-268,-55,-206,173,-103,-1,26,205,181,-197]),(0x4a18c,![141,52,48,-113,43,-228,66,53,-141,-99,-45,47,256]),(0xb3fbca58,![1,3,17,-6,-6,-12,-3,16,-7,-7,0,0,11]),(0xeb671f6,![4,6,14,-15,-9,-12,1,16,-2,-2,3,-8,4]),(0x15e1806,![19,39,14,-70,-20,-46,15,43,-2,-2,49,-38,-44]),(0x6fbb2a28,![12,5,-15,-2,9,-13,13,-15,-2,-2,4,11,-7]),(0x2641f2,![62,-162,54,-48,67,12,32,65,-2,-2,-212,23,256]),(0x41be91,![47,143,201,-240,-160,-254,71,205,-50,-50,117,11,78]),(0x2c81bce,![10,4,-9,-7,2,2,1,7,-16,-4,2,-12,14]),(0x45223e,![98,163,24,-178,-35,-272,112,4,-42,-1,175,51,-221]),(0xd2f000,![103,4,-8,-3,30,-25,-15,58,-132,-132,-52,-10,256]),(0x3205aa,![166,-90,-235,-1,196,-38,163,-256,28,28,-109,182,-17]),(0x13ce8e8,![144,150,40,-274,-114,-222,152,55,-1,-1,131,85,-45]),(0x159370,![139,53,-249,26,94,84,11,-133,-192,20,27,-1,112]),(0xb136748,![33,36,11,-70,-28,-58,41,9,-36,46,34,29,-22]),(0x11b2078,![14,16,30,2,-8,-8,-36,52,-48,-47,-1,-40,64]),(0x59542a,![105,115,-193,30,60,-81,86,-256,-27,-69,109,253,-98]),(0xcad451,![42,-28,-268,1,145,105,58,-218,87,87,26,-30,-205])]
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
theorem conclusion : AffineWireTree.Solves t6 goal := by
  intro x hx hs hc
  exact sound graph width scale f p pts sqs pos caps bound energy x hs hx (form_nonneg x hc)
end W22Vega13.C13.N6

namespace W22Vega13.C13
open FlatCases
theorem solve3 : AffineWireTree.Solves t3 goal := N3.conclusion
theorem solve4 : AffineWireTree.Solves t4 goal := N4.conclusion
theorem solve1 : AffineWireTree.Solves t1 goal := AffineWireTree.combine t1 l1 goal solve3 solve4
theorem solve5 : AffineWireTree.Solves t5 goal := N5.conclusion
theorem solve6 : AffineWireTree.Solves t6 goal := N6.conclusion
theorem solve2 : AffineWireTree.Solves t2 goal := AffineWireTree.combine t2 l2 goal solve5 solve6
theorem solve0 : AffineWireTree.Solves t0 goal := AffineWireTree.combine t0 l0 goal solve1 solve2
end W22Vega13.C13

namespace W22Vega13.C14
open QuadraticCertificate FlatCases
def t0 := roots 14 true
end W22Vega13.C14

namespace W22Vega13.C14.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 4 → CachedRows.Data := ![⟨2,0x2a4e01cf15844,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨27300,0x1e1959cfc7c80,0x1111511400312,[.raw 16 0x7a167ae888df7a167a16880d7a167a167a167a1688df88dfe4ba 32 0x2a1705cb120402e52b01bd2a54210e8e1f2a1c541a0e8e1608c3122a0f2a0d14,.raw 15 0x10981f8c3f18ea56e8a21304263d9e7b3cc3b184187e31098 52 0x14a82114a81f0f9e1a048c170a94150a9414058a120f9e110f9e0f7ffc0e031503a02d6ad22904a22601bbf22401d5a4222a170c,.raw 14 0x1d7675d95d875d9d765761d7675d9d76db6af3c5761d76 38 0x1a92a0ddb271bb62335ea220ae2200a941c14f61902b81307dc1002b80f1401822d03861204,.raw 13 0x128a94530c4bb1f3c618ca2a51528a94530c586328a 24 0x2c51d02c51b02c51802c51401a2c0080a19b22402c51204]⟩,⟨2,0x1b3ca4a94cd9c,0x1100110121100,[.raw 2 0x17d775f 25 0x12d3724011a0a190a1801110b0f690b050737130129020a04]⟩,⟨2,0x3dab0000abc50,0x1110110101120,[.raw 2 0x15d775f 29 0x121021e021c031a011501111010010f010e020d050c0f082819012902]⟩]
def pts : List (ProductTerm t0.length) := [(0x4be22cea966b4,7,21),(0x16ecd08d3b978,7,22),(0x3c61cadfe66228,7,35),(0xa09f192ce79c0,10,16),(0xef0bcd814f64c,11,32),(0x3a95137c6243f0,11,41),(0x999982891fdf8,12,23),(0x30dd826ec4f50,12,25),(0xb42d58623d4e78,12,34),(0x702667a7f14f50,12,41),(0x9edfbcc93b88,12,43),(0x6ae5beb5d7c34,13,13),(0xa0c159330886,13,45),(0xa45dd06d5114,14,45),(0xcee17b079a00,15,23),(0x8f5caf5dd5c2,15,45),(0x4e28d5642b934,16,16),(0x20f7bb482d408,16,23),(0x2f450c3196ad0,16,28),(0x2ba91d3ee0f0,16,42),(0xb9085721fe08,16,45),(0x7760d963425f8,18,36),(0x3484b51ea28a,18,38),(0x485d68aae52a,18,45),(0x4cbfe41059c8,19,45),(0x4807bec020a20,22,23),(0x36e554151e20,23,23),(0x46ea7e944440,23,25),(0x7f0e6f9c18c10,23,35),(0x430fcd8b4186,23,38),(0x2c7f82bab598,23,45),(0x2902336284a24,24,34),(0x5bbaf954aa0,24,38),(0x1d46e1d60a44,26,42),(0x1d5cda629388,26,45),(0x659230e6fc94,28,28),(0x2312d22b3f650,28,29),(0x251062a190888,28,31),(0xa971232e4328,28,36),(0x1be01d50d5e4,30,42),(0x19e1d1f33b234,34,36),(0x10e0d484304c2,36,43),(0x13e9047169c2c,12,12),(0x3fb6749e1f3c,7,18),(0x84a0c1ab3aeac,7,20),(0x14cce73518b34,7,26),(0x649e55defd70,7,43),(0x6126ce2d46838,11,29),(0x53356687f23c,11,30),(0x369f41e93487c0,11,34),(0x4812601d19e948,11,36),(0x1590e411ea326,11,43),(0x91cb97d100020,12,24),(0xe5536f53a900,13,20),(0xd102bca85058,13,23),(0xc10a2dbc6033c,13,36),(0x5f36843ee8d8,13,42),(0x412514ac0c18,14,16),(0xc76947c87b804,16,36),(0xb362429a300,16,43),(0x2e4f6bb88a54,19,42),(0x3e55a7cc4d3c,20,42),(0x259c763e593a,20,45),(0xf903dcbc6ac,21,42),(0x8a65a22adfec8,23,36),(0x12ab4bd135c,23,42),(0x28556d6b126,24,45),(0x2c949e02015c,25,34),(0xd299d1a660c,25,42),(0x5bbaf954aa0,25,43),(0x187b2c7939f10,27,28),(0x303e7e1be104,31,42),(0x40e63ec1b3c0,31,45),(0x5f9b0494d5b4,34,35),(0x800a96ebdeaa,34,38),(0x310cde362920,34,43),(0x179b56ee32f6c,36,38),(0xe8d8f214f730,36,42),(0x1946f36d58d,38,38),(0x45047de638ce,38,41),(0x3acdbf0c4e1,38,45),(0x257c38311e5e,41,43),(0x119092d3dab,42,42),(0x2b82a32eecb,42,45)]
def sqs : List (SquareTerm 13) := [(0x19cec53e21110,![0,0,0,0,0,0,0,0,0,0,1,0,-1])]
def scale : ℕ := 1
def width : ℕ := 74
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
end W22Vega13.C14.N0

namespace W22Vega13.C14
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C14

namespace W22Vega13.C15
open QuadraticCertificate FlatCases
def t0 := roots 15 true
end W22Vega13.C15

namespace W22Vega13.C15.N0
open QuadraticCertificate FlatCases CachedLeaf
abbrev f := form t0
local instance : NeZero t0.length := ⟨by decide +kernel⟩
def p : Fin 5 → CachedRows.Data := ![⟨2,24868,0x1101001010021,[.raw 2 0x177ddfd 10 0x129020c020b06012702]⟩,⟨100,40000,0x1100310121100,[.raw 7 0x1021bfa1017d0874202f7f4 29 0x92d012c03c2240a1f641964186e0f07b60b0a113229011c050c5f0a08,.raw 8 0x7e7e837ee2837e7e7e7e83837e 16 0x112023224051d051b0518051404120c]⟩,⟨2,0x194d4,0x1110110101120,[.raw 2 0x15d775f 31 0x321011e021c021b031a021702150114011302111a10020f030d3c1b012902]⟩,⟨60,75600,0x8701601543021,[.raw 4 0xccc2cc2c2ccc2 20 0x14290221021e021a021402130610020d10021002,.diag 20,.raw 7 0x3c7919e3c8cf1e78791a33c 34 0x21202092c092b01e12701f525162101d220781d161a781901d218780f02ac0d2d19,.raw 6 0x177305d7c17e8d9b0c17 29 0x1929012632241423322202150a12040e02110a271423011b0110010e0a,.raw 7 0x446b11ae788d623f8912235 20 0x524011d031b011803120a1924021d0218031408,.diag 45,.diag 35]⟩,⟨2,51360,0x111011000211,[.raw 2 0x3575ff5 19 0x12a020b04012d1929012632243222320c190d]⟩]
def pts : List (ProductTerm t0.length) := [(0x175f5c,7,10),(0x26c30c,7,12),(0x1e839,7,22),(52315,7,34),(79870,10,16),(25086,10,46),(27271,11,29),(32994,11,43),(1998,13,43),(68905,14,22),(29889,14,23),(15183,14,31),(0x5b20c,14,41),(2904,14,45),(7757,15,45),(18949,16,34),(0x5b6f4,16,36),(18132,16,45),(0x2e19c,17,36),(4261,18,35),(20146,18,36),(912,18,38),(3006,18,43),(7328,18,45),(366,19,45),(0x5a37c,20,34),(5723,20,38),(3949,22,23),(0x4f8f9,23,34),(3309,23,38),(24542,24,25),(0x7669c,24,35),(81560,24,41),(9255,24,45),(0x370c3,27,36),(4808,27,38),(7346,27,45),(63413,28,31),(111,28,38),(32931,29,29),(21179,29,36),(67747,30,36),(12,31,38),(0x1ee709,34,36),(4204,34,38),(8,34,45),(17005,36,38),(268,38,45),(116,43,43),(52905,10,11),(11275,12,12),(9535,7,14),(2295,7,28),(37555,7,35),(6819,7,45),(56315,11,28),(26710,11,35),(0x4ed9f,11,36),(26485,11,41),(0x608e2,11,42),(5713,11,45),(2760,12,20),(5393,13,45),(74,13,46),(8612,14,28),(96895,14,35),(1550,14,43),(88,14,46),(7400,16,22),(37597,16,35),(964,21,24),(12620,24,34),(35557,27,27),(87348,27,34),(44680,27,35),(3610,29,38),(78,29,43),(22651,30,34),(11612,32,36),(35230,35,36),(7501,36,45),(2959,38,41),(4332,41,43),(2335,0,14),(105,0,45),(15,1,45),(76,2,45),(40,4,45),(13620,5,36),(620,7,21),(3165,7,23),(17300,7,36),(118,7,38),(375,7,43),(3970,8,34),(2635,8,35),(24467,8,36),(8587,8,38),(1771,8,45),(8063,9,36),(1519,9,38),(443,10,18),(29427,10,23),(845,10,31),(825,11,14),(36054,11,27),(0x2d163,11,32),(350,12,16),(3655,12,22),(81255,12,23),(0x25c56,12,25),(10,12,34),(2050,12,41),(1379,12,45),(1238,12,46),(91,13,13),(60,13,14),(3921,14,14),(194,14,18),(166,14,25),(1498,14,27),(4713,14,34),(15,14,40),(3860,14,42),(17682,15,36),(8975,16,16),(3606,16,20),(96,16,21),(38,16,38),(58,17,45),(1915,18,41),(32735,18,42),(14388,19,36),(20923,20,35),(224,20,36),(62,20,45),(905,21,34),(9,23,23),(64549,23,35),(291,23,43),(1443,23,45),(4851,24,24),(89405,24,36),(323,24,38),(5536,25,34),(51,25,45),(44,26,45),(50,27,28),(10414,27,32),(6575,28,28),(91714,28,36),(16,28,45),(10465,29,41),(635,29,45),(69,30,38),(28,30,45),(802,31,34),(182,31,36),(132,31,45),(9,33,45),(495,34,39),(3790,34,41),(1175,34,42),(130,34,44),(2988,36,36),(33020,36,39),(3675,36,40),(56,36,43),(6327,36,44),(5708,36,46),(182,38,39),(3727,38,40),(89,43,45),(55,43,46),(2,44,45),(1,45,46),(11,46,46)]
def sqs : List (SquareTerm 13) := [(6625,![0,0,0,0,0,0,0,0,0,0,1,0,-1]),(0x1d9cdc,![0,0,0,0,0,0,0,1,0,0,0,-1,0]),(125,![4,18,-6,30,-64,39,15,19,39,39,13,-24,-12]),(1025,![-1,0,0,1,0,0,0,0,0,0,0,0,0]),(55,![1,-1,0,0,0,1,0,0,0,0,0,0,0]),(93970,![1,-1,0,0,0,0,1,0,0,0,0,0,0])]
def scale : ℕ := 1
def width : ℕ := 40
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
end W22Vega13.C15.N0

namespace W22Vega13.C15
open FlatCases
theorem solve0 : AffineWireTree.Solves t0 goal := N0.conclusion
end W22Vega13.C15

namespace W22Vega13.Dispatch4
theorem solve (c : Fin 32) (hi : 12 ≤ c.val ∧ c.val < 16) (w : Vertex → ℝ) (hw : Admissible w)
    (hc : InStrongCell (OuterForms.bits c.val) w) : SparseHalf w := by
  fin_cases c
  · exact False.elim ((by decide : ¬ (12 ≤ 0 ∧ 0 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 1 ∧ 1 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 2 ∧ 2 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 3 ∧ 3 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 4 ∧ 4 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 5 ∧ 5 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 6 ∧ 6 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 7 ∧ 7 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 8 ∧ 8 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 9 ∧ 9 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 10 ∧ 10 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 11 ∧ 11 < 16)) hi)
  · exact CanonicalCaseTable.transfer 12 true C12.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 13 true C13.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 14 true C14.solve0 w hw hc
  · exact CanonicalCaseTable.transfer 15 true C15.solve0 w hw hc
  · exact False.elim ((by decide : ¬ (12 ≤ 16 ∧ 16 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 17 ∧ 17 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 18 ∧ 18 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 19 ∧ 19 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 20 ∧ 20 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 21 ∧ 21 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 22 ∧ 22 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 23 ∧ 23 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 24 ∧ 24 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 25 ∧ 25 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 26 ∧ 26 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 27 ∧ 27 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 28 ∧ 28 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 29 ∧ 29 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 30 ∧ 30 < 16)) hi)
  · exact False.elim ((by decide : ¬ (12 ≤ 31 ∧ 31 < 16)) hi)
end W22Vega13.Dispatch4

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
theorem child4 (solve : ∀ c : Fin 32, 12 ≤ c.val ∧ c.val < 16 → SolvesCell c) :
    OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H4 := by
  intro w h0 h1 h2 hn hm hp h10 h30 h43 hP hQ hI
  have hQ' : 4 < 25 * (∑ x, ∑ y, if Adj x y then w x * w y else 0) := by
    rw [quadratic_eq_classical]
    exact hQ
  have hw : Admissible w := ⟨hn, hm, hp, h10, h30, h43, hP, hQ', hI⟩
  have hs : SparseHalf w := by
    apply route (P := fun c => 12 ≤ c.val ∧ c.val < 16) solve w hw
    apply stratum4
    · rw [reconstruct]
      simp only [chosen, pair0, decide_eq_false (not_le.mpr h0)]
    · rw [reconstruct]
      simp only [chosen, pair1, decide_eq_true h1]
    · rw [reconstruct]
      simp only [chosen, pair2, decide_eq_true h2]
  obtain ⟨s, hs0, hsm, hcost⟩ := hs
  refine ⟨s, hs0, hsm, ?_⟩
  rw [quadratic_eq_classical] at hcost
  exact hcost
end W22Vega13.ChildRouter

theorem OMA.solution : OMA.R_Erdos128_erdos_128_R2_H2_R2_H2_R1_H1_R1_H2_R1.H4 :=
  W22Vega13.ChildRouter.child4 W22Vega13.Dispatch4.solve

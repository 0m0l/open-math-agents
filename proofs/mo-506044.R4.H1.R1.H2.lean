import OMAReductions.R_mo_506044_R4_H1_R1
import Mathlib

/-!
# Bilinear estimate on a sparse uniform slice

Source: https://mathoverflow.net/questions/506044, and the proposed two-class
ansatz of Brendan McKay. Credit: @a458312.
Normalize the counting measure by the size of one pair star and set
q=(v-2)/(k-2). Write a product of two pair scores as its diagonal, a sum
over triples and a sum over quadruples. The incidence Gram matrix controls
each piece by a weighted sum of squares of its upper sums.
The upper sums of the union product obey an inequality proved by adding
one vertex at a time (mass_cover). For the overlap term first mark the
common vertex and apply it with that vertex removed. This saves one power
of q. The bound is uniform for q ≥ 1024, even as the block size tends to
infinity.
-/

open Finset
noncomputable section
namespace PairProduct
variable {α : Type*} [DecidableEq α]

/-- Sum of coefficients on all supports that contain a given set. -/
def up (E : Finset (Finset α)) (x : Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ e ∈ E, if s ⊆ e then x e else 0

def joint (E : Finset (Finset α)) (w : Finset α → Finset α → ℝ) (s : Finset α) : ℝ :=
  ∑ e ∈ E, ∑ f ∈ E, if s ⊆ e ∪ f then w e f else 0

def cover (E : Finset (Finset α)) (x y : Finset α → ℝ) :=
  joint E (fun e f => x e * y f)

def mass (q : ℝ) (R : Finset α) (F : Finset α → ℝ) :=
  ∑ s ∈ R.powerset, q ^ s.card * F s ^ 2

def cut (i : α) (x : Finset α → ℝ) (e : Finset α) := if i ∈ e then x e else 0

lemma up_ins (E : Finset (Finset α)) (x : Finset α → ℝ) (s : Finset α) (i : α) :
    up E x (insert i s) = up E (cut i x) s := by
  refine sum_congr rfl fun e _ => ?_
  by_cases h : s ⊆ e <;> simp [cut, insert_subset_iff, h]

lemma cover_ins (E : Finset (Finset α)) (x y : Finset α → ℝ) (s : Finset α) (i : α) :
    cover E x y (insert i s) =
      cover E (cut i x) y s + cover E x (cut i y) s - cover E (cut i x) (cut i y) s := by
  simp only [cover, joint, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e _ => sum_congr rfl fun f _ => ?_
  by_cases h : s ⊆ e ∪ f <;> by_cases he : i ∈ e <;> by_cases hf : i ∈ f <;>
    simp [cut, insert_subset_iff, h, he, hf]

lemma mass_ins (q : ℝ) {R : Finset α} {i : α} (hi : i ∉ R) (F : Finset α → ℝ) :
    mass q (insert i R) F = mass q R F + q * mass q R (fun s => F (insert i s)) := by
  unfold mass
  rw [sum_powerset_insert hi, mul_sum]
  congr 1
  refine sum_congr rfl fun s hs => ?_
  have h : i ∉ s := fun he => hi (mem_powerset.mp hs he)
  rw [card_insert_of_notMem h, pow_succ]
  ring

lemma three_sq {q : ℝ} (hq : 10 ≤ q) (a b c : ℝ) :
    (a+b-c)^2 ≤ (21/10) * (a^2+b^2+q*c^2) := by
  nlinarith only [sq_nonneg (a-b), sq_nonneg (a+b+20*c),
    mul_le_mul_of_nonneg_right hq (sq_nonneg c)]

/-- A product estimate in the upper sums. Only the coordinates of the
tested sets have to lie in R. The original supports need not lie there. -/
theorem mass_cover {q : ℝ} (hq : 10 ≤ q) (E : Finset (Finset α)) (R : Finset α)
    (x y : Finset α → ℝ) :
    mass (q/(21/10)) R (cover E x y) ≤ mass q R (up E x) * mass q R (up E y) := by
  have hn : 0 ≤ q := by linarith
  induction R using Finset.induction_on generalizing x y with
  | empty =>
    simp [mass, cover, joint, up, ← mul_sum, ← sum_mul, mul_pow]
  | @insert i R hi ih =>
    let F := cover E (cut i x) y
    let G := cover E x (cut i y)
    let H := cover E (cut i x) (cut i y)
    have hcross : mass (q/(21/10)) R (fun s => cover E x y (insert i s)) ≤
        (21/10) * (mass (q/(21/10)) R F + mass (q/(21/10)) R G +
          q * mass (q/(21/10)) R H) := by
      unfold mass
      simp only [mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun s _ => ?_
      rw [cover_ins]
      have h := mul_le_mul_of_nonneg_left (three_sq hq (F s) (G s) (H s))
        (show 0 ≤ (q/(21/10))^s.card by positivity)
      change (q/(21/10))^s.card * (F s + G s - H s)^2 ≤ _
      linarith only [h]
    rw [mass_ins _ hi, mass_ins q hi, mass_ins q hi]
    simp only [up_ins]
    have hsum : mass (q/(21/10)) R F + mass (q/(21/10)) R G + q * mass (q/(21/10)) R H ≤
        mass q R (up E (cut i x)) * mass q R (up E y) +
        mass q R (up E x) * mass q R (up E (cut i y)) +
        q * (mass q R (up E (cut i x)) * mass q R (up E (cut i y))) :=
      add_le_add (add_le_add (ih _ _) (ih _ _)) (mul_le_mul_of_nonneg_left (ih _ _) hn)
    linarith only [ih x y, mul_le_mul_of_nonneg_left hsum hn,
      mul_le_mul_of_nonneg_left hcross hn]

omit [DecidableEq α] in
lemma mass_nonneg {q : ℝ} (hq : 0 ≤ q) (R : Finset α) (F : Finset α → ℝ) :
    0 ≤ mass q R F :=
  sum_nonneg fun _ _ => mul_nonneg (pow_nonneg hq _) (sq_nonneg _)

lemma low_degree {q : ℝ} (hq : 10 ≤ q) (E : Finset (Finset α)) (R : Finset α)
    (x y : Finset α → ℝ) (d : ℕ) (C : ℝ) (hc : (21/10:ℝ)^d ≤ C)
    (hd : ∀ s ⊆ R, d < s.card → cover E x y s = 0) :
    mass q R (cover E x y) ≤ C * (mass q R (up E x) * mass q R (up E y)) := by
  have hn : 0 ≤ q := by linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mass_cover hq E R x y)
    (le_trans (by positivity) hc))
  unfold mass
  rw [mul_sum]
  refine sum_le_sum fun s hs => ?_
  by_cases h : d < s.card
  · simp [hd s (mem_powerset.mp hs) h]
  have he : (21/10:ℝ)^s.card ≤ C := le_trans
    (pow_le_pow_right₀ (by norm_num) (le_of_not_gt h)) hc
  calc
    _ = (21/10:ℝ)^s.card * ((q/(21/10)) ^ s.card * cover E x y s ^ 2) := by
      rw [← mul_assoc, ← mul_pow]
      ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_right he (by positivity)

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {α β : Type*}

lemma cs_sqrt (E : Finset α) (x y : α → ℝ)
    (hx : ∀ i ∈ E, 0 ≤ x i) (hy : ∀ i ∈ E, 0 ≤ y i) :
    (∑ i ∈ E, Real.sqrt (x i * y i)) ≤ Real.sqrt ((∑ i ∈ E, x i) * (∑ i ∈ E, y i)) := by
  apply Real.le_sqrt_of_sq_le
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul E hx hy
  intro i hi
  exact (Real.sq_sqrt (mul_nonneg (hx i hi) (hy i hi))).le

/-- Weighted Euclidean triangle inequality on a finite set. -/
lemma norm_add (E : Finset α) (w : α → ℝ) (hw : ∀ i ∈ E, 0 ≤ w i) (x y : α → ℝ) :
    Real.sqrt (∑ i ∈ E, w i * (x i + y i)^2) ≤
      Real.sqrt (∑ i ∈ E, w i * (x i)^2) + Real.sqrt (∑ i ∈ E, w i * (y i)^2) := by
  let X := fun i => w i * x i ^ 2
  let Y := fun i => w i * y i ^ 2
  have hx : ∀ i ∈ E, 0 ≤ X i := fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have hy : ∀ i ∈ E, 0 ≤ Y i := fun i hi => mul_nonneg (hw i hi) (sq_nonneg _)
  have h := cs_sqrt E X Y hx hy
  rw [Real.sqrt_mul (sum_nonneg hx)] at h
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  calc
    _ ≤ ∑ i ∈ E, (X i + Y i + 2 * Real.sqrt (X i * Y i)) := by
      refine sum_le_sum fun i _ => ?_
      have he : X i * Y i = (w i * x i * y i)^2 := by dsimp [X, Y]; ring
      rw [he, Real.sqrt_sq_eq_abs]
      dsimp only [X, Y]
      linarith only [le_abs_self (w i * x i * y i)]
    _ ≤ (Real.sqrt (∑ i ∈ E, X i) + Real.sqrt (∑ i ∈ E, Y i)) ^ 2 := by
      rw [sum_add_distrib, sum_add_distrib, ← mul_sum, add_sq, Real.sq_sqrt (sum_nonneg hx),
        Real.sq_sqrt (sum_nonneg hy)]
      linarith only [h]

def size (q : ℝ) (R : Finset α) (x : Finset α → ℝ) := Real.sqrt (mass q R x)

lemma size_nonneg (q : ℝ) (R : Finset α) (x : Finset α → ℝ) : 0 ≤ size q R x :=
  Real.sqrt_nonneg _

lemma size_add {q : ℝ} (hq : 0 ≤ q) (R : Finset α) (x y : Finset α → ℝ) :
    size q R (fun s => x s + y s) ≤ size q R x + size q R y :=
  norm_add R.powerset (fun s => q ^ s.card) (fun _ _ => pow_nonneg hq _) x y

lemma size_sub {q : ℝ} (hq : 0 ≤ q) (R : Finset α) (x y : Finset α → ℝ) :
    size q R (fun s => x s - y s) ≤ size q R x + size q R y := by
  simpa only [size, mass, neg_sq, sub_eq_add_neg] using size_add hq R x (fun s => -y s)

lemma size_sum {q : ℝ} (hq : 0 ≤ q) (R : Finset α)
    (E : Finset β) (F : β → Finset α → ℝ) :
    size q R (fun s => ∑ i ∈ E, F i s) ≤ ∑ i ∈ E, size q R (F i) := by
  classical
  induction E using Finset.induction_on with
  | empty => simp [size, mass]
  | @insert i E hi ih =>
    simp only [sum_insert hi]
    exact (size_add hq R (F i) (fun s => ∑ j ∈ E, F j s)).trans (by gcongr)

lemma mass_cut (q : ℝ) (R : Finset α) (x : Finset α → ℝ)
    (d : ℕ) (hd : ∀ s ⊆ R, d < s.card → x s = 0) :
    mass q R x = ∑ j ∈ range (d+1), q^j * ∑ s ∈ R.powersetCard j, x s ^ 2 := by
  rw [mass, sum_powerset]
  have hz (j : ℕ) (h : R.card < j ∨ d < j) : (∑ s ∈ R.powersetCard j, x s ^ 2) = 0 := by
    refine sum_eq_zero fun s hs => ?_
    obtain ⟨hsub, hcard⟩ := mem_powersetCard.mp hs
    have := card_le_card hsub
    rw [hd s hsub (by omega)]
    norm_num
  have he (j : ℕ) : (∑ s ∈ R.powersetCard j, q^s.card * x s ^ 2) =
      q^j * ∑ s ∈ R.powersetCard j, x s ^ 2 := by
    rw [mul_sum]
    exact sum_congr rfl fun s hs => by rw [(mem_powersetCard.mp hs).2]
  simp_rw [he]
  rcases le_total R.card d with h | h
  · apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [hz j (Or.inl (not_lt.mp (mt mem_range.mpr hj))), mul_zero]
  · symm
    apply sum_subset (range_mono (Nat.succ_le_succ h))
    intro j _ hj
    rw [hz j (Or.inr (not_lt.mp (mt mem_range.mpr hj))), mul_zero]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {α : Type*} [Fintype α] [DecidableEq α]

def edges (α : Type*) [Fintype α] := (univ : Finset α).powersetCard 2

def W (x : Finset α → ℝ) := ∑ e ∈ edges α, x e ^ 2
def L (x : Finset α → ℝ) := ∑ i : α, up (edges α) x {i} ^ 2
def total (x : Finset α → ℝ) := ∑ e ∈ edges α, x e

omit [DecidableEq α] in
lemma card_edge {e : Finset α} (he : e ∈ edges α) : e.card = 2 := (mem_powersetCard.mp he).2

lemma up_edge (x : Finset α → ℝ) {e : Finset α} (he : e ∈ edges α) :
    up (edges α) x e = x e := by
  rw [up, sum_eq_single_of_mem e he]
  · simp
  intro f hf hne
  exact if_neg fun h => hne (eq_of_subset_of_card_le h ((card_edge he).trans (card_edge hf).symm).ge).symm

lemma up_empty (x : Finset α → ℝ) : up (edges α) x ∅ = total x := by simp [total, up]

lemma up_large (x : Finset α → ℝ) {s : Finset α} (hs : 2 < s.card) :
    up (edges α) x s = 0 := by
  refine sum_eq_zero fun e he => if_neg fun h => ?_
  exact hs.not_ge ((card_le_card h).trans_eq (card_edge he))

lemma sum_mass (q : ℝ) (x : Finset α → ℝ) :
    mass q univ (up (edges α) x) = total x ^ 2 + q * L x + q ^ 2 * W x := by
  have he : (∑ e ∈ edges α, up (edges α) x e ^ 2) = W x :=
    sum_congr rfl fun e h => by rw [up_edge x h]
  rw [mass_cut q univ _ 2 (fun _ _ h => up_large x h)]
  simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one, one_mul,
    powersetCard_zero, sum_singleton, powersetCard_one, sum_map, Function.Embedding.coeFn_mk,
    up_empty]
  change total x ^ 2 + q * L x + q ^ 2 * (∑ e ∈ edges α, up (edges α) x e ^ 2) = _
  rw [he]

lemma total_CS (x : Finset α → ℝ) : 4 * total x ^ 2 ≤ Fintype.card α * L x := by
  have he : ∑ i : α, up (edges α) x {i} = 2 * total x := by
    simp only [up, singleton_subset_iff, total]
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun e he => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, card_edge he, nsmul_eq_mul]
    norm_num
  have h := sum_mul_sq_le_sq_mul_sq (univ : Finset α) (fun _ => (1:ℝ))
    (fun i => up (edges α) x {i})
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one, card_univ, he] at h
  unfold L
  linarith only [h]

def localMass (q : ℝ) (x : Finset α → ℝ) (i : α) :=
  mass q (univ.erase i) (up (edges α) (cut i x))

lemma local_identity (q : ℝ) (x : Finset α → ℝ) (i : α) :
    q * localMass q x i = ∑ s ∈ (univ : Finset α).powerset,
      if i ∈ s then q ^ s.card * up (edges α) x s ^ 2 else 0 := by
  let R : Finset α := univ.erase i
  have hi : i ∉ R := notMem_erase _ _
  have hins : (univ : Finset α) = insert i R := (insert_erase (mem_univ i)).symm
  have hh (s : Finset α) (hs : s ∈ R.powerset) : i ∉ s :=
    fun his => hi (mem_powerset.mp hs his)
  conv_rhs => lhs; rw [hins]
  rw [sum_powerset_insert hi, sum_eq_zero (s := R.powerset)
    (fun s hs => if_neg (hh s hs)), zero_add]
  unfold localMass mass
  rw [mul_sum]
  refine sum_congr rfl fun s hs => ?_
  rw [if_pos (mem_insert_self _ _), card_insert_of_notMem (hh s hs), up_ins, pow_succ]
  ring

lemma bound_local {q : ℝ} (hq : 0 ≤ q) (x : Finset α → ℝ) :
    q * (∑ i : α, localMass q x i) ≤ 2 * (q * L x + q ^ 2 * W x) := by
  have he : q * (∑ i : α, localMass q x i) = ∑ s ∈ (univ : Finset α).powerset,
      (s.card : ℝ) * (q ^ s.card * up (edges α) x s ^ 2) := by
    simp_rw [mul_sum, local_identity]
    rw [sum_comm]
    refine sum_congr rfl fun s _ => ?_
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  have hfit : q * (∑ i : α, localMass q x i) + 2 * total x ^ 2 ≤
      2 * mass q univ (up (edges α) x) := by
    have h0 : 2 * total x ^ 2 = ∑ s ∈ (univ : Finset α).powerset,
        if s = ∅ then 2 * total x ^ 2 else 0 := by simp
    rw [he, h0, ← sum_add_distrib, mass, mul_sum]
    refine sum_le_sum fun s _ => ?_
    by_cases hz : s = ∅
    · simp [hz, up_empty]
    rw [if_neg hz, add_zero]
    by_cases hh : s.card ≤ 2
    · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hh) (by positivity)
    · simp [up_large x (lt_of_not_ge hh)]
  rw [sum_mass] at hfit
  linarith only [hfit]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {α : Type*} [Fintype α] [DecidableEq α]

/-- Three controls on the weight, the full and restricted upper sums. -/
structure Good (q : ℝ) (x : Finset α → ℝ) (g : ℝ) : Prop where
  nn : 0 ≤ g
  weight : W x ≤ 3/2 * g
  full : mass q univ (up (edges α) x) ≤ 3 * q ^ 2 * g
  localBound : (∑ i : α, localMass q x i) ≤ 21/10 * q * g

def shared (x y : Finset α → ℝ) (s : Finset α) :=
  ∑ i : α, cover (edges α) (cut i x) (cut i y) s

def diagonal (x y : Finset α → ℝ) := up (edges α) (fun e => x e * y e)

variable {q a b : ℝ} {x y : Finset α → ℝ}

lemma cover_full (hq : 1024 ≤ q) (hx : Good q x a) (hy : Good q y b) :
    size q univ (cover (edges α) x y) ≤ 14 * q ^ 2 * Real.sqrt (a*b) := by
  have hn : 0 ≤ q := by linarith
  have hg := mul_nonneg hx.nn hy.nn
  have hd (s : Finset α) (_ : s ⊆ univ) (hs : 4 < s.card) : cover (edges α) x y s = 0 := by
    refine sum_eq_zero fun e he => sum_eq_zero fun f hf => if_neg fun h => ?_
    have h' := (card_le_card h).trans (card_union_le e f)
    rw [card_edge he, card_edge hf] at h'
    omega
  have h := low_degree (by linarith : 10 ≤ q) _ _ _ _ 4 20 (by norm_num) hd
  refine (Real.sqrt_le_left (by positivity)).mpr ?_
  have hxy := mul_le_mul hx.full hy.full (mass_nonneg hn _ _) (by have := hx.nn; positivity)
  rw [mul_pow, Real.sq_sqrt hg]
  linarith only [h, hxy, mul_nonneg (pow_nonneg hn 4) hg]

lemma diagonal_one (hq : 0 ≤ q) {e : Finset α} (he : e ∈ edges α) (u : ℝ) :
    size q univ (fun s => if s ⊆ e then u else 0) = (q+1) * |u| := by
  have hh : (univ : Finset α).powerset.filter (· ⊆ e) = e.powerset := by ext; simp
  unfold size mass
  simp only [ite_pow, zero_pow (by decide : 2 ≠ 0), mul_ite, mul_zero, ← sum_filter, hh,
    ← sum_mul]
  have hsum : (∑ s ∈ e.powerset, q^s.card) = (q+1)^2 := by
    simpa [card_edge he] using sum_pow_mul_eq_add_pow q 1 e
  rw [hsum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity), Real.sqrt_sq_eq_abs]

lemma diagonal_bound (hq : 1024 ≤ q) (hx : Good q x a) (hy : Good q y b) :
    size q univ (diagonal x y) ≤ 2 * q * Real.sqrt (a*b) := by
  have hn : 0 ≤ q := by linarith
  let F : Finset α → Finset α → ℝ := fun e s => if s ⊆ e then x e*y e else 0
  refine (size_sum hn univ (edges α) F).trans ?_
  have hh : (∑ e ∈ edges α, size q univ (F e)) = (q+1) * ∑ e ∈ edges α, |x e*y e| := by
    rw [mul_sum]
    exact sum_congr rfl fun e he => diagonal_one hn he _
  rw [hh]
  have hcs := cs_sqrt (edges α) (fun e => x e^2) (fun e => y e^2)
    (fun _ _ => sq_nonneg _) (fun _ _ => sq_nonneg _)
  simp only [← mul_pow, Real.sqrt_sq_eq_abs] at hcs
  have hxy := mul_le_mul hx.weight hy.weight
    (show 0 ≤ W y from sum_nonneg fun _ _ => sq_nonneg _) (by have := hx.nn; positivity)
  have he : Real.sqrt (W x * W y) ≤ 3/2 * Real.sqrt (a*b) := by
    refine (Real.sqrt_le_left (by positivity)).mpr ?_
    rw [mul_pow, Real.sq_sqrt (mul_nonneg hx.nn hy.nn)]
    linarith only [hxy]
  have ht := mul_le_mul_of_nonneg_left (hcs.trans he) (show 0 ≤ q+1 by positivity)
  linarith only [ht, mul_le_mul_of_nonneg_right (show 3 ≤ q by linarith) (Real.sqrt_nonneg (a*b))]

lemma fixed_vertex (hq : 1024 ≤ q) (i : α) (x y : Finset α → ℝ) :
    mass q univ (cover (edges α) (cut i x) (cut i y)) ≤
      5 * (1+q) * (localMass q x i * localMass q y i) := by
  let R : Finset α := univ.erase i
  have hi : i ∉ R := notMem_erase _ _
  let F := cover (edges α) (cut i x) (cut i y)
  have he (z : Finset α → ℝ) : cut i (cut i z) = cut i z := by funext e; by_cases h : i ∈ e <;> simp [cut,h]
  have hf : (fun s => F (insert i s)) = F := by
    funext s
    simp only [F, cover_ins, he]
    ring
  have hd (s : Finset α) (hs : s ⊆ R) (hh : 2 < s.card) : F s = 0 := by
    refine sum_eq_zero fun e he' => sum_eq_zero fun f hf' => ?_
    by_cases hie : i ∈ e
    · by_cases hif : i ∈ f
      · refine if_neg fun h => ?_
        have hsub : insert i s ⊆ e ∪ f := insert_subset (mem_union_left _ hie) h
        have h1 := card_le_card hsub
        rw [card_insert_of_notMem (fun him => hi (hs him))] at h1
        have h2 := card_union_add_card_inter e f
        rw [card_edge he', card_edge hf'] at h2
        have h3 := Finset.card_pos.mpr (show (e ∩ f).Nonempty from ⟨i, mem_inter.mpr ⟨hie,hif⟩⟩)
        omega
      · simp [cut, hif]
    · simp [cut, hie]
  have hh := low_degree (by linarith : 10 ≤ q) (edges α) R (cut i x) (cut i y)
    2 5 (by norm_num) hd
  change mass q univ F ≤ _
  rw [show (univ : Finset α) = insert i R from (insert_erase (mem_univ i)).symm,
    mass_ins q hi, hf]
  change mass q R F ≤ 5 * (localMass q x i * localMass q y i) at hh
  linarith only [hh, mul_le_mul_of_nonneg_left hh (show 0 ≤ q by linarith)]

lemma shared_bound (hq : 1024 ≤ q) (hx : Good q x a) (hy : Good q y b) :
    size q univ (shared x y) ≤ 3/20 * q ^ 2 * Real.sqrt (a*b) := by
  have hn : 0 ≤ q := by linarith
  have h0 (z : Finset α → ℝ) (i : α) : 0 ≤ localMass q z i := mass_nonneg hn _ _
  refine (size_sum hn univ univ (fun i => cover (edges α) (cut i x) (cut i y))).trans ?_
  let U := ∑ i : α, localMass q x i
  let V := ∑ i : α, localMass q y i
  have hcs := cs_sqrt univ (localMass q x) (localMass q y) (fun i _ => h0 x i) (fun i _ => h0 y i)
  calc
    _ ≤ Real.sqrt (5*(1+q)) * ∑ i : α, Real.sqrt (localMass q x i * localMass q y i) := by
      rw [mul_sum]
      refine sum_le_sum fun i _ => ?_
      rw [← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (fixed_vertex hq i x y)
    _ ≤ Real.sqrt (5*(1+q)) * Real.sqrt (U*V) := mul_le_mul_of_nonneg_left hcs (by positivity)
    _ ≤ _ := by
      rw [← Real.sqrt_mul (by positivity)]
      refine (Real.sqrt_le_left (by positivity)).mpr ?_
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hx.nn hy.nn)]
      have hxy : U*V ≤ _ := mul_le_mul hx.localBound hy.localBound
        (sum_nonneg fun i _ => h0 y i) (by have := hx.nn; positivity)
      apply le_trans (mul_le_mul_of_nonneg_left hxy (show 0 ≤ 5*(1+q) by positivity))
      have hc : 5 * (1+q) * (21/10)^2 ≤ (3/20)^2 * q^2 := by
        nlinarith only [hq, mul_le_mul_of_nonneg_right hq hn]
      linarith only [mul_le_mul_of_nonneg_right hc
        (mul_nonneg (sq_nonneg q) (mul_nonneg hx.nn hy.nn))]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct

def extCount (v k m : ℕ) : ℝ := (v-m).choose (v-k)
def coeff (v k d j : ℕ) : ℝ := (v-2*d).choose (v-k-j)
def ratio (v k : ℕ) : ℝ := ((v-2 : ℕ) : ℝ) / ((k-2 : ℕ) : ℝ)

variable {v k : ℕ}

lemma ext_nn (v k m : ℕ) : 0 ≤ extCount v k m := by unfold extCount; positivity

lemma denom_eq (hk : 3 ≤ k) (hv : k ≤ v) :
    extCount v k 2 = ((v-2).choose (k-2) : ℝ) := by
  unfold extCount
  exact_mod_cast Nat.choose_symm_of_eq_add (show v-2 = v-k + (k-2) by omega)

lemma ext_pos (hk : 3 ≤ k) (hv : k ≤ v) :
    0 < extCount v k 2 := by
  rw [denom_eq hk hv]
  exact_mod_cast Nat.choose_pos (show k-2 ≤ v-2 by omega)

lemma ratio_ge (hk : 3 ≤ k) (hs : 1024 * (k-2) ≤ v-2) : 1024 ≤ ratio v k := by
  have hp : (0 : ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-2 by omega)
  exact (le_div_iff₀ hp).mpr (by exact_mod_cast hs)

lemma ext_rule (hv : k ≤ v) (m : ℕ) (hm : m < v) :
    extCount v k (m+1) * ((v-m : ℕ) : ℝ) = extCount v k m * ((k-m : ℕ) : ℝ) := by
  unfold extCount
  have he := Nat.choose_mul_succ_eq (v-(m+1)) (v-k)
  rw [show v-(m+1)+1 = v-m by omega, show v-m-(v-k) = k-m by omega] at he
  exact_mod_cast he

lemma ext_three (hk : 3 ≤ k) (hv : k ≤ v) :
    ratio v k * extCount v k 3 = extCount v k 2 := by
  have hp : (0 : ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-2 by omega)
  rw [ratio, div_mul_eq_mul_div, div_eq_iff hp.ne', mul_comm]
  exact ext_rule hv 2 (by omega)

lemma ext_step (hk : 3 ≤ k) (hv : k ≤ v) {m : ℕ} (hm : 2 ≤ m) (hmv : m < v) :
    ratio v k * extCount v k (m+1) ≤ extCount v k m := by
  have hp : (0 : ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-2 by omega)
  have hvm : (0 : ℝ) < ((v-m : ℕ) : ℝ) := by exact_mod_cast (show 0 < v-m by omega)
  have hc : ((v-2 : ℕ) : ℝ) * ((k-m : ℕ) : ℝ) ≤
      ((v-m : ℕ) : ℝ) * ((k-2 : ℕ) : ℝ) := by
    by_cases h : k < m
    · simp [Nat.sub_eq_zero_of_le h.le]
      positivity
    push_cast [Nat.cast_sub (show m ≤ k by omega), Nat.cast_sub hmv.le, Nat.cast_sub (show 2 ≤ v by omega),
      Nat.cast_sub (show 2 ≤ k by omega)]
    have h1 : (k : ℝ) ≤ v := by exact_mod_cast hv
    have h2 : (2 : ℝ) ≤ m := by exact_mod_cast hm
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  rw [ratio, div_mul_eq_mul_div, div_le_iff₀ hp]
  apply (mul_le_mul_iff_left₀ hvm).mp
  rw [mul_assoc, ext_rule hv m hmv]
  linarith only [mul_le_mul_of_nonneg_left hc (ext_nn v k m)]

lemma ext_decay (hk : 3 ≤ k) (hv : k ≤ v) (n : ℕ) (hn : n+2 ≤ v) :
    ratio v k ^ n * extCount v k (n+2) ≤ extCount v k 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, mul_assoc]
    have hr : 0 ≤ ratio v k := by unfold ratio; positivity
    exact (mul_le_mul_of_nonneg_left (ext_step hk hv (m := n+2) (by omega) (by omega))
      (pow_nonneg hr n)).trans (ih (by omega))

lemma coeff_bound (hk : 3 ≤ k) (hv : k ≤ v) {d j : ℕ}
    (hd : 2 ≤ d) (hdv : 2*d ≤ v) (hdj : j ≤ d) (hvk : d ≤ v-k) :
    (ratio v k ^ (d-1))^2 * coeff v k d j ≤ ratio v k ^ j * extCount v k 2 := by
  have hle : coeff v k d j ≤ extCount v k (2*d-j) := by
    have hm : (v-2*d).choose (v-k-j) ≤ (v-(2*d-j)).choose (v-k) := by
      have hh (n r t : ℕ) : n.choose r ≤ (n+t).choose (r+t) := by
        induction t with
        | zero => simp
        | succ t ih =>
          rw [← Nat.add_assoc, ← Nat.add_assoc, Nat.choose_succ_succ']
          omega
      simpa only [show v-2*d+j = v-(2*d-j) by omega, show v-k-j+j = v-k by omega]
        using hh (v-2*d) (v-k-j) j
    unfold coeff extCount
    exact_mod_cast hm
  have hr : 0 ≤ ratio v k := by unfold ratio; positivity
  have he := ext_decay hk hv (2*d-j-2) (by omega)
  rw [show 2*d-j-2+2=2*d-j by omega] at he
  apply le_trans (mul_le_mul_of_nonneg_left hle (sq_nonneg _))
  rw [← pow_mul, show (d-1)*2 = j+(2*d-j-2) by omega, pow_add, mul_assoc]
  exact mul_le_mul_of_nonneg_left he (pow_nonneg hr _)

lemma pascal_sum {α : Type*} [DecidableEq α] (s : Finset α) (m r : ℕ)
    (hs : s.card ≤ r) :
    (∑ t ∈ s.powerset, m.choose (r-t.card)) = (m+s.card).choose r := by
  induction s using Finset.induction_on generalizing r with
  | empty => simp
  | @insert i s hi ih =>
    rw [card_insert_of_notMem hi] at hs
    rw [sum_powerset_insert hi, ih r (by omega), card_insert_of_notMem hi]
    have he : (∑ t ∈ s.powerset, m.choose (r-(insert i t).card)) =
        ∑ t ∈ s.powerset, m.choose (r-1-t.card) := by
      refine sum_congr rfl fun t ht => ?_
      rw [card_insert_of_notMem (fun hit => hi (mem_powerset.mp ht hit)), show r-(t.card+1)=r-1-t.card by omega]
    rw [he, ih (r-1) (by omega), ← Nat.add_assoc]
    cases r with
    | zero => omega
    | succ r => simp [Nat.choose_succ_succ', add_comm]

lemma ext_card (hv : k ≤ v) (s : Finset (Fin v)) :
    ((((univ : Finset (Fin v)).powersetCard k).filter (s ⊆ ·)).card : ℝ) =
      extCount v k s.card := by
  by_cases h : s.card ≤ k
  · rw [card_filter_powersetCard_subset s univ k (subset_univ s) h, card_univ, Fintype.card_fin]
    unfold extCount
    exact_mod_cast Nat.choose_symm_of_eq_add (show v-s.card = k-s.card+(v-k) by omega)
  have hz : (((univ : Finset (Fin v)).powersetCard k).filter (s ⊆ ·)) = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr fun t ht => ?_
    obtain ⟨ht, hs⟩ := mem_filter.mp ht
    exact h ((card_le_card hs).trans_eq (mem_powersetCard.mp ht).2)
  have h' : s.card ≤ v := by simpa using card_le_univ s
  rw [hz, card_empty, Nat.cast_zero, extCount, Nat.choose_eq_zero_of_lt (by omega), Nat.cast_zero]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {v k d : ℕ} {ι κ : Type*}

def blocks (v k : ℕ) := (univ : Finset (Fin v)).powersetCard k

def inScore (D : Finset ι) (m : ι → Finset (Fin v)) (w : ι → ℝ)
    (t : Finset (Fin v)) := ∑ e ∈ D, if m e ⊆ t then w e else 0

def upper (D : Finset ι) (m : ι → Finset (Fin v)) (w : ι → ℝ)
    (s : Finset (Fin v)) := ∑ e ∈ D, if s ⊆ m e then w e else 0

lemma overlap (hv : k ≤ v) (hdv : 2*d ≤ v) (hvk : d ≤ v-k) (e f : Finset (Fin v))
    (he : e.card = d) (hf : f.card = d) :
    (((blocks v k).filter (e ∪ f ⊆ ·)).card : ℝ) =
      ∑ s ∈ (e ∩ f).powerset, coeff v k d s.card := by
  have hh : (e ∩ f).card ≤ v-k :=
    (card_le_card inter_subset_left).trans (he.le.trans hvk)
  have hc := card_union_add_card_inter e f
  rw [he, hf] at hc
  rw [blocks, ext_card hv, extCount, show v-(e ∪ f).card=v-2*d+(e ∩ f).card by omega,
    ← pascal_sum _ _ _ hh, Nat.cast_sum]
  rfl

lemma gram_swap (E : Finset ι) (T : Finset κ) (w : ι → ℝ)
    (P : ι → κ → Prop) [∀ i t, Decidable (P i t)] (c : κ → ℝ) :
    (∑ t ∈ T, c t * (∑ i ∈ E, if P i t then w i else 0)^2) =
      ∑ i ∈ E, ∑ j ∈ E, (∑ t ∈ T.filter (fun t => P i t ∧ P j t), c t) * (w i*w j) := by
  simp only [pow_two, sum_mul_sum]
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_filter, sum_mul]
  refine sum_congr rfl fun t _ => ?_
  by_cases h : P i t <;> by_cases g : P j t <;> simp [h,g]

/-- The incidence Gram matrix on d-subsets, as a positive sum of upper-sum
squares. Zero coefficients on supports of other sizes are allowed. -/
theorem gram (hv : k ≤ v) (hdv : 2*d ≤ v) (hvk : d ≤ v-k)
    (D : Finset ι) (m : ι → Finset (Fin v)) (w : ι → ℝ)
    (hd : ∀ i ∈ D, w i ≠ 0 → (m i).card = d) :
    (∑ t ∈ blocks v k, inScore D m w t ^ 2) =
      ∑ s ∈ (univ : Finset (Fin v)).powerset, coeff v k d s.card * upper D m w s ^ 2 := by
  have h := gram_swap D (blocks v k) w (fun i t => m i ⊆ t) (fun _ => 1)
  simp only [one_mul, sum_const, nsmul_eq_mul, mul_one] at h
  unfold inScore upper
  rw [h, gram_swap D _ w (fun i s => s ⊆ m i) (fun s => coeff v k d s.card)]
  refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
  by_cases wi : w i = 0
  · simp [wi]
  by_cases wj : w j = 0
  · simp [wj]
  have h1 : (blocks v k).filter (fun t => m i ⊆ t ∧ m j ⊆ t) =
      (blocks v k).filter (m i ∪ m j ⊆ ·) := by ext; simp [union_subset_iff]
  have h2 : (univ : Finset (Fin v)).powerset.filter (fun s => s ⊆ m i ∧ s ⊆ m j) =
      (m i ∩ m j).powerset := by ext; simp only [mem_filter, mem_powerset, subset_univ, true_and, subset_inter_iff]
  rw [h1,h2,overlap hv hdv hvk _ _ (hd i hi wi) (hd j hj wj)]

lemma lift_bound (hk : 3 ≤ k) (hv : k ≤ v)
    (hd' : 2 ≤ d) (hdv : 2*d ≤ v) (hvk : d ≤ v-k)
    (D : Finset ι) (m : ι → Finset (Fin v)) (w : ι → ℝ)
    (hd : ∀ i ∈ D, w i ≠ 0 → (m i).card = d) :
    (ratio v k ^ (d-1))^2 * ((∑ t ∈ blocks v k, inScore D m w t ^ 2) / extCount v k 2) ≤
      mass (ratio v k) univ (upper D m w) := by
  rw [gram hv hdv hvk D m w hd, ← mul_div_assoc, div_le_iff₀ (ext_pos hk hv), mass,
    mul_sum, sum_mul]
  refine sum_le_sum fun s _ => ?_
  by_cases h : s.card ≤ d
  · have hc := mul_le_mul_of_nonneg_right (coeff_bound hk hv hd' hdv h hvk)
      (sq_nonneg (upper D m w s))
    linarith only [hc]
  · have hz : upper D m w s = 0 := by
      refine sum_eq_zero fun i hi => ?_
      split
      · rename_i hsi
        by_contra hne
        exact h ((card_le_card hsi).trans_eq (hd i hi hne))
      · rfl
    simp [hz]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {v k : ℕ}

def score (x : Finset (Fin v) → ℝ) (t : Finset (Fin v)) :=
  ∑ e ∈ t.powersetCard 2, x e

def energy (k : ℕ) (x : Finset (Fin v) → ℝ) :=
  (∑ t ∈ blocks v k, score x t ^ 2) / extCount v k 2

lemma score_eq (x : Finset (Fin v) → ℝ) (t : Finset (Fin v)) :
    score x t = inScore (edges (Fin v)) id x t := by
  have he : (edges (Fin v)).filter (· ⊆ t) = t.powersetCard 2 := by ext; simp [edges, and_comm]
  simp only [inScore, id_eq, ← sum_filter, he, score]

lemma coeff_pair (hv : 4 ≤ v) (hvk : 2 ≤ v-k) :
    coeff v k 2 0 = extCount v k 4 ∧
    coeff v k 2 1 = extCount v k 3 - extCount v k 4 ∧
    coeff v k 2 2 = extCount v k 2 - 2*extCount v k 3 + extCount v k 4 := by
  have he (m : ℕ) (hm : 1 ≤ m) (r : ℕ) (hr : 1 ≤ r) :
      (m.choose r : ℝ) = (m-1).choose r + ((m-1).choose (r-1) : ℝ) := by
    have hh := Nat.choose_succ_succ' (m-1) (r-1)
    rw [show m-1+1=m by omega, show r-1+1=r by omega] at hh
    rw [add_comm] at hh
    exact_mod_cast hh
  have h2 := he (v-2) (by omega) (v-k) (by omega)
  have h3 := he (v-3) (by omega) (v-k) (by omega)
  have h4 := he (v-3) (by omega) (v-k-1) (by omega)
  rw [show v-2-1 = v-3 by omega] at h2
  rw [show v-3-1 = v-4 by omega] at h3 h4
  rw [show v-k-1-1 = v-k-2 by omega] at h4
  unfold coeff extCount
  rw [show (2:ℕ)*2=4 by decide]
  exact ⟨rfl, by linarith only [h3], by linarith only [h2,h3,h4]⟩

lemma energy_gram (hv : k ≤ v) (hv' : 4 ≤ v) (hvk : 2 ≤ v-k)
    (x : Finset (Fin v) → ℝ) :
    let N := extCount v k 2
    let P := extCount v k 3
    let Q := extCount v k 4
    (∑ t ∈ blocks v k, score x t ^ 2) =
      Q * total x ^ 2 + (P-Q) * L x + (N-2*P+Q) * W x := by
  intro N P Q
  let E := edges (Fin v)
  have hg := gram hv (d := 2) hv' hvk E id x (fun _ he _ => card_edge he)
  simp_rw [score_eq]
  rw [hg]
  let F := fun s => coeff v k 2 (Finset.card s) * up E x s ^ 2
  change (∑ s ∈ (univ : Finset (Fin v)).powerset, F s) = _
  rw [sum_powerset]
  have hz : (∑ j ∈ range (v+1), ∑ t ∈ (univ : Finset (Fin v)).powersetCard j, F t) =
      ∑ j ∈ range (2+1), ∑ t ∈ (univ : Finset (Fin v)).powersetCard j, F t := by
    symm
    apply sum_subset (range_mono (by omega))
    intro j _ hj
    refine sum_eq_zero fun t ht => ?_
    have h : 2 < t.card := by
      rw [(mem_powersetCard.mp ht).2]
      simp at hj
      omega
    simp only [F, E, up_large x h, zero_pow (by decide : 2 ≠ 0), mul_zero]
  rw [card_univ, Fintype.card_fin, hz]
  obtain ⟨h0,h1,h2⟩ := coeff_pair hv' hvk
  have hlast : (∑ s ∈ E, F s) = (N-2*P+Q) * W x := by
    unfold W
    rw [mul_sum]
    refine sum_congr rfl fun s hs => ?_
    dsimp only [F, E]
    rw [card_edge hs, h2, up_edge x hs]
  simp only [sum_range_succ, sum_range_zero, zero_add, powersetCard_zero, sum_singleton,
    powersetCard_one, sum_map, Function.Embedding.coeFn_mk]
  change F ∅ + (∑ i : Fin v, F {i}) + (∑ s ∈ E, F s) = _
  rw [hlast]
  simp only [F, card_empty, card_singleton, h0, h1, E, up_empty, L, ← mul_sum]
  rfl

def rem (v k : ℕ) := ratio v k ^ 2 * extCount v k 4 / extCount v k 2

lemma energy_exact (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (x : Finset (Fin v) → ℝ) :
    let q := ratio v k
    let r := rem v k
    q ^ 2 * energy k x =
      r * total x ^ 2 + (q-r) * L x + (q^2 - 2*q + r) * W x := by
  intro q r
  have hp := ext_pos hk hv
  unfold energy
  rw [energy_gram hv (by omega) (by omega) x]
  dsimp only [q, r, rem]
  field_simp
  have he := ext_three hk hv
  linarith only [congrArg (fun z => z * ratio v k * L x) he,
    congrArg (fun z => z * ratio v k * W x) he]

lemma rem_bounds (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2) :
    0 ≤ rem v k ∧ rem v k ≤ 1 ∧ (1/2 ≤ rem v k ∨ (v:ℝ) = ratio v k + 2) := by
  have hp := ext_pos hk hv
  have hr := ratio_ge hk hs
  have h2 := ext_three hk hv
  have h3 := ext_step hk hv (m := 3) (by omega) (by omega)
  unfold rem
  refine ⟨div_nonneg (mul_nonneg (sq_nonneg _) (ext_nn _ _ _)) hp.le,
    (div_le_iff₀ hp).mpr ?_, ?_⟩
  · linarith only [h2, mul_le_mul_of_nonneg_left h3 (show 0 ≤ ratio v k by linarith)]
  by_cases hh : k = 3
  · right
    subst k
    simp [ratio, Nat.cast_sub (show 2 ≤ v by omega)]
  left
  rw [le_div_iff₀ hp]
  have h4 := ext_rule hv 3 (by omega)
  have h5 : ((v-3 : ℕ) : ℝ) ≤ 2 * ratio v k * ((k-3 : ℕ) : ℝ) := by
    have hd : (0:ℝ) < ((k-2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k-2 by omega)
    rw [ratio, ← mul_div_assoc, div_mul_eq_mul_div, le_div_iff₀ hd]
    have h6 : ((v-3 : ℕ) : ℝ) ≤ ((v-2 : ℕ) : ℝ) := by exact_mod_cast (show v-3 ≤ v-2 by omega)
    have h7 : ((k-2 : ℕ) : ℝ) ≤ 2 * ((k-3 : ℕ) : ℝ) := by
      exact_mod_cast (show k-2 ≤ 2*(k-3) by omega)
    linarith only [mul_le_mul h6 h7 hd.le (by positivity)]
  have hd : (0:ℝ) < ((v-3 : ℕ) : ℝ) := by exact_mod_cast (show 0 < v-3 by omega)
  apply (mul_le_mul_iff_left₀ hd).mp
  have he := congrArg (fun z => z * (ratio v k)^2) h4
  have he' := congrArg (fun z => z * ((v-3 : ℕ) : ℝ)) h2
  linarith only [he, he', mul_le_mul_of_nonneg_left h5 hp.le,
    congrArg (fun z => z * ratio v k * ((k-3 : ℕ) : ℝ)) h2]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {v k : ℕ}

lemma energy_control (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (x : Finset (Fin v) → ℝ) : Good (ratio v k) x (energy k x) := by
  let q := ratio v k
  let r := rem v k
  let g := energy k x
  have he : q ^ 2 * g =
      r * total x ^ 2 + (q-r) * L x + (q^2 - 2*q + r) * W x := energy_exact hk hv hs x
  have hq : 1024 ≤ q := ratio_ge hk hs
  have hp : 0 < q := by linarith
  have hg : 0 ≤ g :=
    div_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (ext_nn _ _ _)
  have hw : 0 ≤ W x := sum_nonneg fun _ _ => sq_nonneg _
  have hl : 0 ≤ L x := sum_nonneg fun _ _ => sq_nonneg _
  have ht := sq_nonneg (total x)
  obtain ⟨hr, hr', hcase⟩ := rem_bounds hk hv hs
  change 0 ≤ r at hr
  change r ≤ 1 at hr'
  have hb : r * total x ^ 2 + 99/100 * (q * L x + q^2 * W x) ≤ q ^ 2 * g := by
    have h1 : 99/100 * q ≤ q-r := by linarith
    have h2 : 99/100 * q^2 ≤ q^2 - 2*q + r := by
      nlinarith only [mul_le_mul_of_nonneg_right hq hp.le, hr, hp]
    linarith only [he, mul_le_mul_of_nonneg_right h1 hl, mul_le_mul_of_nonneg_right h2 hw]
  have hsmall : 99/100 * (q * L x + q^2 * W x) ≤ q ^ 2 * g :=
    (le_add_of_nonneg_left (mul_nonneg hr ht)).trans hb
  have hbudget := mul_nonneg (sq_nonneg q) hg
  refine ⟨hg, ?_, ?_, ?_⟩
  · apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hp)).mp
    change q ^ 2 * W x ≤ q ^ 2 * (3/2 * g)
    linarith only [hsmall, hbudget, mul_nonneg hp.le hl]
  · change mass q univ (up (edges (Fin v)) x) ≤ 3 * q ^ 2 * g
    rw [sum_mass]
    rcases hcase with h|h
    · change 1/2 ≤ r at h
      linarith only [hb, mul_le_mul_of_nonneg_right h ht, hbudget, ht, mul_nonneg hp.le hl, mul_nonneg (sq_nonneg q) hw]
    · have hcs := total_CS x
      rw [Fintype.card_fin, h] at hcs
      change 4 * total x ^ 2 ≤ (q+2) * L x at hcs
      linarith only [hcs, hsmall, mul_nonneg (sq_nonneg q) hw,
        mul_le_mul_of_nonneg_right hq hl, hl, hbudget]
  · apply (mul_le_mul_iff_right₀ hp).mp
    change q * ∑ i : Fin v, localMass q x i ≤ q * (21/10 * q * g)
    linarith only [bound_local hp.le x, hsmall, hbudget]

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {v : ℕ}

def weight (d : ℕ) (x y : Finset (Fin v) → ℝ) (e f : Finset (Fin v)) :=
  if (e ∪ f).card = d then x e * y f else 0

def part (d : ℕ) (x y : Finset (Fin v) → ℝ) := joint (edges (Fin v)) (weight d x y)

def piece (d : ℕ) (x y : Finset (Fin v) → ℝ) (t : Finset (Fin v)) :=
  ∑ e ∈ edges (Fin v), ∑ f ∈ edges (Fin v),
    if e ∪ f ⊆ t then weight d x y e f else 0

lemma pair_range {e f : Finset (Fin v)} (he : e ∈ edges (Fin v)) (hf : f ∈ edges (Fin v)) :
    2 ≤ (e ∪ f).card ∧ (e ∪ f).card ≤ 4 ∧ (e ∪ f).card + (e ∩ f).card = 4 := by
  have hh := card_union_add_card_inter e f
  have h := card_le_card (subset_union_left (s₁ := e) (s₂ := f))
  rw [card_edge he, card_edge hf] at hh
  rw [card_edge he] at h
  omega

lemma sum_two (x y : Finset (Fin v) → ℝ) (P : Finset (Fin v) → Prop) [DecidablePred P] :
    (∑ e ∈ edges (Fin v), ∑ f ∈ edges (Fin v),
        if P (e ∪ f) then weight 2 x y e f else 0) =
      ∑ e ∈ edges (Fin v), if P e then x e*y e else 0 := by
  refine sum_congr rfl fun e he => ?_
  rw [sum_eq_single_of_mem e he]
  · simp [weight, card_edge he]
  intro f hf hne
  have h : (e ∪ f).card ≠ 2 := by
    intro hh
    have d1 := eq_of_subset_of_card_le (show e ⊆ e ∪ f from subset_union_left)
      (hh.trans (card_edge he).symm).le
    have d2 := eq_of_subset_of_card_le (show f ⊆ e ∪ f from subset_union_right)
      (hh.trans (card_edge hf).symm).le
    exact hne (d2.trans d1.symm)
  simp [weight,h]

lemma shared_formula (x y : Finset (Fin v) → ℝ) (s : Finset (Fin v)) :
    shared x y s = ∑ e ∈ edges (Fin v), ∑ f ∈ edges (Fin v),
      if s ⊆ e ∪ f then ((e ∩ f).card : ℝ) * (x e * y f) else 0 := by
  unfold shared cover joint
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun f _ => ?_
  by_cases hs : s ⊆ e ∪ f
  · rw [if_pos hs]
    calc
      _ = ∑ i : Fin v, if i ∈ e ∩ f then x e * y f else 0 := by
        refine sum_congr rfl fun i _ => ?_
        by_cases he : i ∈ e <;> by_cases hf : i ∈ f <;> simp [cut, hs, he, hf]
      _ = _ := by rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_const, nsmul_eq_mul]
  · simp [hs]

lemma part_three (x y : Finset (Fin v) → ℝ) :
    part 3 x y = fun s => shared x y s - (diagonal x y s + diagonal x y s) := by
  funext s
  have he : diagonal x y s = part 2 x y s :=
    (sum_two x y (fun z => s ⊆ z)).symm
  rw [shared_formula, he]
  simp only [part, joint, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e h => sum_congr rfl fun f g => ?_
  obtain ⟨hl,hu,hi⟩ := pair_range h g
  by_cases hh : s ⊆ e ∪ f
  · simp only [if_pos hh, weight]
    interval_cases hcard : (e ∪ f).card <;>
      have hc : (e ∩ f).card = 4 - (e ∪ f).card := by omega
    all_goals rw [hc, hcard]; norm_num <;> ring
  · simp [hh]

lemma part_four (x y : Finset (Fin v) → ℝ) :
    part 4 x y = fun s => cover (edges (Fin v)) x y s - shared x y s + diagonal x y s := by
  funext s
  have he : diagonal x y s = part 2 x y s :=
    (sum_two x y (fun z => s ⊆ z)).symm
  rw [shared_formula, he]
  simp only [part, cover, joint, ← sum_add_distrib, ← sum_sub_distrib]
  refine sum_congr rfl fun e h => sum_congr rfl fun f g => ?_
  obtain ⟨hl,hu,hi⟩ := pair_range h g
  by_cases hh : s ⊆ e ∪ f
  · simp only [if_pos hh, weight]
    have hc : (e ∩ f).card = 4 - (e ∪ f).card := by omega
    rw [hc]
    interval_cases hcard : (e ∪ f).card <;> norm_num; ring
  · simp [hh]

lemma pieces (x y : Finset (Fin v) → ℝ) (t : Finset (Fin v)) :
    score x t * score y t - score (fun e => x e * y e) t =
      piece 3 x y t + piece 4 x y t := by
  rw [sub_eq_iff_eq_add, score_eq, score_eq, score_eq]
  have he : inScore (edges (Fin v)) id (fun e => x e * y e) t = piece 2 x y t :=
    (sum_two x y (fun z => z ⊆ t)).symm
  rw [he]
  simp only [piece, inScore, id_eq, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun e h => sum_congr rfl fun f g => ?_
  obtain ⟨hl,hu,hi⟩ := pair_range h g
  by_cases he : e ⊆ t <;> by_cases hf : f ⊆ t <;>
    simp [he, hf, union_subset_iff, weight]
  interval_cases hcard : (e ∪ f).card <;> simp

end PairProduct
end

open Finset
noncomputable section
namespace PairProduct
variable {v k d : ℕ}

def length (k : ℕ) (f : Finset (Fin v) → ℝ) :=
  Real.sqrt ((∑ t ∈ blocks v k, f t ^ 2) / extCount v k 2)

lemma length_add (k : ℕ) (x y : Finset (Fin v) → ℝ) :
    length k (fun t => x t + y t) ≤ length k x + length k y := by
  have hh := norm_add (blocks v k) (fun _ => (extCount v k 2)⁻¹)
    (fun _ _ => inv_nonneg.mpr (ext_nn _ _ _)) x y
  simpa only [length, ← div_eq_inv_mul, Finset.sum_div] using hh

lemma length_piece (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (hd : 2 ≤ d) (hd' : d ≤ 4) (x y : Finset (Fin v) → ℝ) :
    ratio v k ^ (d-1) * length k (piece d x y) ≤ size (ratio v k) univ (part d x y) := by
  let E := edges (Fin v)
  let m := fun ef : Finset (Fin v) × Finset (Fin v) => ef.1 ∪ ef.2
  let w := fun ef : Finset (Fin v) × Finset (Fin v) => weight d x y ef.1 ef.2
  have hw (p) (_ : p ∈ E ×ˢ E) (hp : w p ≠ 0) : (m p).card = d := by
    by_contra h
    exact hp (if_neg h)
  have he := lift_bound hk hv hd (by omega) (by omega) (E ×ˢ E) m w hw
  have hp : inScore (E ×ˢ E) m w = piece d x y := by
    funext t; simp only [inScore, sum_product, m, w, piece, E]
  have hu : upper (E ×ˢ E) m w = part d x y := by
    funext s; simp only [upper, sum_product, m, w, part, joint, E]
  rw [hp, hu] at he
  have h := Real.sqrt_le_sqrt he
  have hq : 0 ≤ ratio v k := by unfold ratio; positivity
  rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (pow_nonneg hq _)] at h

lemma size_three (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (x y : Finset (Fin v) → ℝ) :
    length k (piece 3 x y) ≤ 31/200 * Real.sqrt (energy k x * energy k y) := by
  have hq := ratio_ge hk hs
  have hn : 0 < ratio v k := by linarith
  have hx := energy_control hk hv hs x
  have hy := energy_control hk hv hs y
  have h1 := length_piece (d:=3) hk hv hs (by decide) (by decide) x y
  rw [part_three] at h1
  have h2 := h1.trans (size_sub hn.le univ (shared x y)
    (fun s => diagonal x y s + diagonal x y s))
  have h3 := size_add hn.le univ (diagonal x y) (diagonal x y)
  have h4 := diagonal_bound hq hx hy
  have h5 := shared_bound hq hx hy
  have hc := mul_le_mul_of_nonneg_right hq (mul_nonneg hn.le
    (Real.sqrt_nonneg (energy k x * energy k y)))
  apply (mul_le_mul_iff_right₀ (sq_pos_of_pos hn)).mp
  change ratio v k ^ 2 * length k (piece 3 x y) ≤ _ at h2
  linarith only [h2, h3, h4, h5, hc, mul_nonneg hn.le (Real.sqrt_nonneg (energy k x * energy k y))]

lemma size_four (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (x y : Finset (Fin v) → ℝ) :
    length k (piece 4 x y) ≤ 3/200 * Real.sqrt (energy k x * energy k y) := by
  have hq := ratio_ge hk hs
  have hn : 0 < ratio v k := by linarith
  have hx := energy_control hk hv hs x
  have hy := energy_control hk hv hs y
  have h1 := length_piece (d:=4) hk hv hs (by decide) (by decide) x y
  rw [part_four] at h1
  have h2 := h1.trans (size_add hn.le univ
    (fun s => cover (edges (Fin v)) x y s - shared x y s) (diagonal x y))
  have h3 := size_sub hn.le univ (cover (edges (Fin v)) x y) (shared x y)
  have h4 := diagonal_bound hq hx hy
  have h5 := shared_bound hq hx hy
  have h6 := cover_full hq hx hy
  have hp := Real.sqrt_nonneg (energy k x * energy k y)
  have hc := mul_le_mul_of_nonneg_right hq (mul_nonneg (sq_nonneg (ratio v k)) hp)
  have hc' := mul_le_mul_of_nonneg_right hq (mul_nonneg hn.le hp)
  apply (mul_le_mul_iff_right₀ (pow_pos hn 3)).mp
  change ratio v k ^ 3 * length k (piece 4 x y) ≤ _ at h2
  linarith only [h2,h3,h4,h5,h6,hc,hc',mul_nonneg hn.le hp]

theorem mixed (hk : 3 ≤ k) (hv : k ≤ v) (hs : 1024 * (k-2) ≤ v-2)
    (x y : Finset (Fin v) → ℝ) :
    32 * ((∑ t ∈ blocks v k,
      (score x t * score y t - score (fun e => x e * y e) t)^2) / extCount v k 2) ≤
      energy k x * energy k y := by
  have hg := mul_nonneg (energy_control hk hv hs x).nn (energy_control hk hv hs y).nn
  have hh := (length_add k (piece 3 x y) (piece 4 x y)).trans
    (add_le_add (size_three hk hv hs x y) (size_four hk hv hs x y))
  unfold length at hh
  rw [Real.sqrt_le_iff] at hh
  simp_rw [pieces]
  nlinarith only [hh.2, hg, Real.sq_sqrt hg]

end PairProduct
end

open PairProduct OMA.S_mo_506044

theorem OMA.solution : OMA.R_mo_506044_R4_H1_R1.H2 := by
  intro v k hk hv hs x y
  have h := PairProduct.mixed hk hv hs x y
  unfold energy at h
  rw [denom_eq hk hv] at h
  exact h

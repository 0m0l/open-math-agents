import OMAReductions.R_oeis_a290735_R2
import Mathlib

-- Credit: @a458312
-- Source: https://oeis.org/A290735
-- Source: https://georgeandrews1.github.io/pdf/320.pdf (Andrews, (1.5) and Theorem 2)

/-!
A finite partial fraction identity with pairs of reciprocal nodes.
The two residue conditions are written without division to ease the passage
to formal power series.  The interpolation variable here is independent of q.
-/

noncomputable section
namespace OddSeries
open Finset Polynomial
variable {K : Type*} [Field K]

def straight (s : Finset ℕ) (u : ℕ → K) : K[X] := ∏ i ∈ s, (X - C (u i))
def reverseLine (s : Finset ℕ) (u : ℕ → K) : K[X] := ∏ i ∈ s, (1 - C (u i) * X)

lemma eval_straight (s : Finset ℕ) (u : ℕ → K) (z : K) :
    (straight s u).eval z = ∏ i ∈ s, (z - u i) := by
  simp [straight, eval_prod]

lemma eval_reverse (s : Finset ℕ) (u : ℕ → K) (z : K) :
    (reverseLine s u).eval z = ∏ i ∈ s, (1 - u i * z) := by
  simp [reverseLine, eval_prod]

lemma eval_straight_inv (s : Finset ℕ) (u : ℕ → K) {z : K} (hz : z ≠ 0) :
    (straight s u).eval z⁻¹ = z⁻¹ ^ s.card * (reverseLine s u).eval z := by
  rw [eval_straight, eval_reverse, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  field_simp

lemma eval_reverse_inv (s : Finset ℕ) (u : ℕ → K) {z : K} (hz : z ≠ 0) :
    (reverseLine s u).eval z⁻¹ = z⁻¹ ^ s.card * (straight s u).eval z := by
  rw [eval_straight, eval_reverse, ← prod_const, ← prod_mul_distrib]
  apply prod_congr rfl
  intro i _
  field_simp

lemma deg_straight (s : Finset ℕ) (u : ℕ → K) :
    (straight s u).natDegree ≤ s.card := by
  refine (natDegree_prod_le s (fun i => (X - C (u i)))).trans ?_
  simp

lemma deg_reverse (s : Finset ℕ) (u : ℕ → K) :
    (reverseLine s u).natDegree ≤ s.card := by
  refine (natDegree_prod_le s (fun i => (1 - C (u i) * X))).trans ?_
  have h (i : ℕ) (_ : i ∈ s) : (1 - C (u i) * X).natDegree ≤ 1 := by
    refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
    exact (natDegree_C_mul_le _ _).trans (by simp)
  simpa using sum_le_sum h

def numerator (s : Finset ℕ) (u a b : ℕ → K) : K[X] :=
  ∑ j ∈ s, (C (a j) * (straight s u * reverseLine (s.erase j) u) +
             C (b j) * (reverseLine s u * straight (s.erase j) u))

lemma deg_numerator (s : Finset ℕ) (u a b : ℕ → K) :
    (numerator s u a b).natDegree ≤ s.card + (s.card - 1) := by
  apply natDegree_sum_le_of_forall_le
  intro i hi
  rw [← card_erase_of_mem hi]
  refine (natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add (deg_straight _ _) (deg_reverse _ _)))
  · exact (natDegree_C_mul_le _ _).trans
      (natDegree_mul_le.trans (Nat.add_le_add (deg_reverse _ _) (deg_straight _ _)))

lemma eval_at_node (s : Finset ℕ) (u a b : ℕ → K) {j : ℕ} (hj : j ∈ s) :
    (numerator s u a b).eval (u j) =
    b j * ((reverseLine s u).eval (u j) * (straight (s.erase j) u).eval (u j)) := by
  have vanish (t : Finset ℕ) (h : j ∈ t) : (straight t u).eval (u j) = 0 := by
    rw [eval_straight]
    exact prod_eq_zero h (sub_self _)
  unfold numerator
  simp only [eval_finsetSum, eval_add, eval_mul, eval_C, vanish s hj,
    zero_mul, mul_zero, zero_add]
  apply sum_eq_single_of_mem j hj
  intro i _ h
  rw [vanish _ (mem_erase.mpr ⟨Ne.symm h,hj⟩), mul_zero, mul_zero]

lemma eval_at_inverse (s : Finset ℕ) (u a b : ℕ → K) {j : ℕ} (hj : j ∈ s) (hz : u j ≠ 0) :
    (numerator s u a b).eval (u j)⁻¹ =
    (u j)⁻¹ ^ s.card * ((u j)⁻¹ ^ (s.card - 1) *
      (a j * ((reverseLine s u).eval (u j) * (straight (s.erase j) u).eval (u j)))) := by
  have vanish (t : Finset ℕ) (h : j ∈ t) : (reverseLine t u).eval (u j)⁻¹ = 0 := by
    rw [eval_reverse]
    exact prod_eq_zero h (by rw [mul_inv_cancel₀ hz, sub_self])
  unfold numerator
  simp only [eval_finsetSum, eval_add, eval_mul, eval_C, vanish s hj,
    zero_mul, mul_zero, add_zero]
  rw [sum_eq_single_of_mem j hj]
  · rw [eval_straight_inv s u hz, eval_reverse_inv (s.erase j) u hz,card_erase_of_mem hj]
    ring
  · intro i _ h
    rw [vanish _ (mem_erase.mpr ⟨Ne.symm h,hj⟩), mul_zero, mul_zero]

theorem reciprocal_interpolation (s : Finset ℕ) (hs : 0 < s.card) (u v a b : ℕ → K)
    (hn : ∀ j ∈ s, u j ≠ 0) (hi : Set.InjOn u s)
    (hd : ∀ i ∈ s, ∀ j ∈ s, u i * u j ≠ 1)
    (ha : ∀ j ∈ s, u j ^ (s.card - 1) * (∏ i ∈ s, (1 - v i * u j)) =
      a j * ((∏ i ∈ s, (1 - u i * u j)) * ∏ i ∈ s.erase j, (u j - u i)))
    (hb : ∀ j ∈ s, (∏ i ∈ s, (u j - v i)) =
      b j * ((∏ i ∈ s, (1 - u i * u j)) * ∏ i ∈ s.erase j, (u j - u i))) :
    (∏ i ∈ s, (1 - v i)) =
    ∑ j ∈ s, ((a j + b j) * (∏ i ∈ s, (1 - u i)) * ∏ i ∈ s.erase j, (1 - u i)) := by
  classical
  let t := s.image u ∪ s.image (fun i => (u i)⁻¹)
  have hc : t.card = s.card + s.card := by
    have d : Disjoint (s.image u) (s.image (fun i => (u i)⁻¹)) := by
      rw [disjoint_left]
      intro x hx hy
      obtain ⟨i,hi',rfl⟩ := mem_image.mp hx
      obtain ⟨j,hj,h⟩ := mem_image.mp hy
      exact hd i hi' j hj (by rw [← h, inv_mul_cancel₀ (hn _ hj)])
    have hi' : Set.InjOn (fun i => (u i)⁻¹) s := fun _ hx _ hy h => hi hx hy (inv_injective h)
    exact (card_union_of_disjoint d).trans (by rw [card_image_of_injOn hi,card_image_of_injOn hi'])
  have hp : straight s v = numerator s u a b := by
    apply eq_of_degrees_lt_of_eval_finset_eq t
    · refine degree_le_natDegree.trans_lt (by exact_mod_cast (show (straight s v).natDegree < t.card by
        have := deg_straight s v
        omega))
    · refine degree_le_natDegree.trans_lt (by exact_mod_cast (show (numerator s u a b).natDegree < t.card by
        have := deg_numerator s u a b
        omega))
    intro z hz
    rcases mem_union.mp hz with h|h
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [eval_at_node s u a b hj, eval_straight,eval_reverse,eval_straight]
      exact hb j hj
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp h
      rw [eval_at_inverse s u a b hj (hn _ hj),eval_straight_inv s v (hn _ hj),
        eval_reverse, eval_reverse, eval_straight, ← ha j hj,
        ← mul_assoc ((u j)⁻¹ ^ (s.card - 1)), inv_pow (u j) (s.card - 1), inv_mul_cancel₀ (pow_ne_zero _ (hn _ hj)),one_mul]
  have h := congrArg (Polynomial.eval (1 : K)) hp
  simp only [numerator,eval_straight,eval_reverse,eval_finsetSum,eval_add,eval_mul,eval_C,mul_one] at h
  rw [h]
  apply sum_congr rfl
  intros
  ring
end OddSeries
end

namespace OddSeries

open Finset
variable {R : Type*} [CommRing R]

def oddP (q : R) (n : ℕ) := ∏ i ∈ range n, (1 - q ^ (2*i+1))
def evenP (q : R) (n : ℕ) := ∏ i ∈ range n, (1 - q ^ (2*i+2))
def oddNode (q : R) (n : ℕ) := q ^ (2*n+1)
def evenNode (q : R) (n : ℕ) := q ^ (2*n+2)

lemma odd_step (q : R) (n : ℕ) : oddP q (n + 1) = oddP q n * (1 - oddNode q n) :=
  prod_range_succ _ _
lemma even_step (q : R) (n : ℕ) : evenP q (n + 1) = evenP q n * (1 - evenNode q n) :=
  prod_range_succ _ _

lemma cross_even (q : R) (j N : ℕ) :
    evenP q j * (∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) = evenP q (j+N) := by
  unfold evenP oddNode
  rw [prod_range_add]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← pow_add,show 2*i+1+(2*j+1) = 2*(j+i)+2 by omega]

lemma cross_odd (q : R) (j N : ℕ) :
    oddP q (j+1) * (∏ i ∈ range N, (1 - evenNode q i * oddNode q j)) =
      oddP q (j+1+N) := by
  unfold oddP oddNode evenNode
  rw [prod_range_add _ (j+1) N]
  congr 1
  apply prod_congr rfl
  intro i _
  rw [← pow_add,show 2*i+2+(2*j+1) = 2*(j+1+i)+1 by omega]

lemma odd_prod (q : R) (j : ℕ) : (∏ i ∈ range j, oddNode q i) = q ^ (j^2) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, oddNode, ← pow_add,show j^2+(2*j+1)=(j+1)^2 by ring]

lemma even_prod (q : R) (j : ℕ) : (∏ i ∈ range j, evenNode q i) = q ^ (j*(j+1)) := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [prod_range_succ, ih, evenNode, ← pow_add,show j*(j+1)+(2*j+2)=(j+1)*(j+1+1) by ring]

lemma odd_diff_prefix (q : R) (j : ℕ) :
    (∏ i ∈ range j, (oddNode q j - oddNode q i)) = (-1)^j * q ^ (j^2) * evenP q j := by
  have hh (i : ℕ) (hi : i ∈ range j) :
      oddNode q j - oddNode q i = -1 * oddNode q i * (1 - evenNode q (j-1-i)) := by
    have := mem_range.mp hi
    have h : oddNode q j = oddNode q i * evenNode q (j-1-i) := by
      unfold oddNode evenNode
      rw [← pow_add,show 2*i+1+(2*(j-1-i)+2) = 2*j+1 by omega]
    rw [h]
    ring
  rw [prod_congr rfl hh, prod_mul_distrib, prod_mul_distrib,prod_const,card_range,odd_prod,
    prod_range_reflect (fun i => 1-evenNode q i) j]
  rfl

lemma even_diff_prefix (q : R) (j : ℕ) :
    (∏ i ∈ range j, (oddNode q j - evenNode q i)) = (-1)^j * q ^ (j*(j+1)) * oddP q j := by
  have hh (i : ℕ) (hi : i ∈ range j) :
      oddNode q j - evenNode q i = -1 * evenNode q i * (1 - oddNode q (j-1-i)) := by
    have := mem_range.mp hi
    have h : oddNode q j = evenNode q i * oddNode q (j-1-i) := by
      unfold oddNode evenNode
      rw [← pow_add,show 2*i+2+(2*(j-1-i)+1) = 2*j+1 by omega]
    rw [h]
    ring
  rw [prod_congr rfl hh,prod_mul_distrib,prod_mul_distrib,prod_const,card_range,even_prod,
    prod_range_reflect (fun i => 1-oddNode q i) j]
  rfl

lemma odd_diff (q : R) (j d : ℕ) :
    (∏ i ∈ (range (j+1+d)).erase j, (oddNode q j - oddNode q i)) =
    (-1)^j * q ^ (j^2) * evenP q j * (oddNode q j ^ d * evenP q d) := by
  induction d with
  | zero =>
    rw [Nat.add_zero,range_add_one,erase_insert (notMem_range_self),odd_diff_prefix]
    simp [evenP]
  | succ d ih =>
    rw [← Nat.add_assoc,range_add_one,erase_insert_of_ne (by omega : j+1+d ≠ j),
      prod_insert (by simp),ih,even_step, pow_succ (oddNode q j) d]
    have h : oddNode q (j+1+d) = oddNode q j * evenNode q d := by
      unfold oddNode evenNode
      rw [← pow_add, show 2*j+1+(2*d+2) = 2*(j+1+d)+1 by omega]
    rw [h]
    ring

lemma even_diff (q : R) (j d : ℕ) :
    (∏ i ∈ range (j+d), (oddNode q j - evenNode q i)) =
    (-1)^j * q ^ (j*(j+1)) * oddP q j * (oddNode q j ^ d * oddP q d) := by
  rw [prod_range_add,even_diff_prefix]
  have h (i : ℕ) (_ : i ∈ range d) :
      oddNode q j - evenNode q (j+i) = oddNode q j * (1-oddNode q i) := by
    have h' : evenNode q (j+i) = oddNode q j * oddNode q i := by
      unfold oddNode evenNode
      rw [← pow_add, show 2*j+1+(2*i+1) = 2*(j+i)+2 by omega]
    rw [h']
    ring
  rw [prod_congr rfl h,prod_mul_distrib,prod_const,card_range]
  rfl
end OddSeries

namespace OddSeries
open Finset
variable {R : Type*} [CommRing R]

lemma residue_product (q : R) (j N d : ℕ) (hN : N = j+1+d) :
    (∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i)) =
       (evenP q (j+N) * evenP q d) * ((-1)^j * q ^ (j^2) * oddNode q j ^ d) := by
  subst N
  rw [odd_diff, ← cross_even]
  ring

lemma residue_left (q : R) (N j d : ℕ) (hN : N = j+1+d) (A : R)
    (hA : A * (evenP q (j+N) * evenP q d) =
      (-1)^j * q^(j*(j+1)) * ∏ i ∈ range N, (1-evenNode q i * oddNode q j)) :
    oddNode q j ^ (N-1) * (∏ i ∈ range N, (1-evenNode q i * oddNode q j)) =
      A * ((∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i))) := by
  rw [residue_product q j N d hN, ← mul_assoc A, hA,show N-1=j+d by omega, pow_add]
  have h1 : (-1 : R)^j * (-1)^j = 1 := by rw [← mul_pow]; simp
  have h2 : oddNode q j ^ j = q^(j*(j+1)) * q^(j^2) := by
    unfold oddNode
    rw [← pow_mul,← pow_add,show (2*j+1)*j = j*(j+1)+j^2 by ring]
  rw [h2]
  conv_lhs => lhs; lhs; lhs; rw [← one_mul (q ^ (j*(j+1))),← h1]
  ring

lemma residue_right (q : R) (N j d : ℕ) (hN : N = j+1+d) (B : R)
    (hB : B * (evenP q (j+N) * evenP q d) =
      q^(3*j+1) * oddP q j * oddP q (d+1)) :
    (∏ i ∈ range N, (oddNode q j - evenNode q i)) =
      B * ((∏ i ∈ range N, (1 - oddNode q i * oddNode q j)) *
       (∏ i ∈ (range N).erase j, (oddNode q j - oddNode q i))) := by
  rw [residue_product q j N d hN, ← mul_assoc B, hB]
  rw [show N = j+(d+1) by omega, even_diff,pow_succ (oddNode q j)]
  have he : q^(3*j+1) * q^(j^2) = q^(j*(j+1)) * oddNode q j := by
    unfold oddNode
    rw [← pow_add, ← pow_add, show 3*j+1+j^2=j*(j+1)+(2*j+1) by ring]
  calc
    _ = (-1)^j * (q^(j*(j+1)) * oddNode q j) * oddP q j * oddNode q j ^ d * oddP q (d+1) := by ring
    _ = _ := by rw [← he]; ring

variable [IsDomain R]

theorem finite_residue (q : R) (hpow : Function.Injective (fun i : ℕ => q ^ i)) (hq : q ≠ 0)
    (N : ℕ) (hN : 0 < N) (A B : ℕ → R)
    (hA : ∀ j ∈ range N, A j * (evenP q (j+N) * evenP q (N-1-j)) =
      (-1)^j * q^(j*(j+1)) * ∏ i ∈ range N, (1-evenNode q i * oddNode q j))
    (hB : ∀ j ∈ range N, B j * (evenP q (j+N) * evenP q (N-1-j)) =
      q^(3*j+1) * oddP q j * oddP q (N-1-j+1)) :
    evenP q N = ∑ j ∈ range N, ((A j + B j) * oddP q N *
      ∏ i ∈ (range N).erase j, (1 - oddNode q i)) := by
  let f := algebraMap R (FractionRing R)
  have hf : Function.Injective f := IsFractionRing.injective R (FractionRing R)
  have h0 (i : ℕ) (_ : i ∈ range N) : f (oddNode q i) ≠ 0 := by
    rw [← map_zero f]
    exact hf.ne (pow_ne_zero _ hq)
  have hi : Set.InjOn (fun i => f (oddNode q i)) (range N) := by
    intro i _ j _ h
    have := hpow (show q^(2*i+1) = q^(2*j+1) from hf h)
    omega
  have hd (i : ℕ) (_ : i ∈ range N) (j : ℕ) (_ : j ∈ range N) :
      f (oddNode q i) * f (oddNode q j) ≠ 1 := by
    rw [← map_mul,← map_one f]
    apply hf.ne
    unfold oddNode
    rw [← pow_add]
    intro h
    have : 2*i+1+(2*j+1) = 0 := hpow (by simpa using h)
    omega
  apply hf
  have h := reciprocal_interpolation (range N) (by simpa using hN)
    (fun i => f (oddNode q i)) (fun i => f (evenNode q i)) (fun i => f (A i))
    (fun i => f (B i)) h0 hi hd
  simp only [card_range] at h
  have ha (j : ℕ) (hj : j ∈ range N) := congrArg f (residue_left q N j (N-1-j)
    (by have := mem_range.mp hj; omega) (A j) (hA _ hj))
  have hb (j : ℕ) (hj : j ∈ range N) := congrArg f (residue_right q N j (N-1-j)
    (by have := mem_range.mp hj; omega) (B j) (hB _ hj))
  simp only [map_mul,map_sub,map_one,map_prod,map_pow] at ha hb
  specialize h ha hb
  simpa only [evenP,oddP,evenNode,oddNode,map_mul,map_add,map_sub,map_one,map_prod,map_sum]
    using h
end OddSeries

noncomputable section
namespace OddSeries
open Finset PowerSeries
abbrev PS := PowerSeries ℚ
def F (j : ℕ) : PS := (-1)^j * X^(j*(j+1)) *
    (oddP X (j+1) * (1-oddNode X j))⁻¹
def D (j : ℕ) : PS := X^(3*j+1) * oddP X j * (1-oddNode X j)⁻¹
def U (N j : ℕ) : PS := evenP X (j+N) * evenP X (N-1-j)
def A (N j : ℕ) : PS :=
  F j * (1-oddNode X j) * oddP X (j+1+N) * (U N j)⁻¹
def B (N j : ℕ) : PS :=
  D j * (1-oddNode X j) * oddP X (N-1-j+1) * (U N j)⁻¹
def ratio (N : ℕ) : PS := evenP X N * (oddP X N)⁻¹

lemma cc_odd (n : ℕ) : constantCoeff (oddP (X : PS) n) = 1 := by
  simp [oddP, map_prod]
lemma cc_even (n : ℕ) : constantCoeff (evenP (X : PS) n) = 1 := by
  simp [evenP, map_prod]
lemma cc_node (n : ℕ) : constantCoeff (1-oddNode (X : PS) n) = 1 := by
  simp [oddNode]
lemma cc_U (N j : ℕ) : constantCoeff (U N j) = 1 := by
  simp [U,cc_even]

lemma Fcancel (j : ℕ) :
    F j * (1-oddNode X j) * oddP X (j+1) = (-1)^j * X^(j*(j+1)) := by
  rw [mul_assoc, mul_comm (1-oddNode (X : PS) j)]
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_odd,cc_node])).mp rfl

lemma Dcancel (j : ℕ) :
    D j * (1-oddNode X j) = X^(3*j+1) * oddP X j := by
  exact (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_node])).mp rfl

lemma Acancel (N j : ℕ) :
    A N j * U N j = F j * (1-oddNode X j) * oddP X (j+1+N) :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_U])).mp rfl

lemma Bcancel (N j : ℕ) :
    B N j * U N j = D j * (1-oddNode X j) * oddP X (N-1-j+1) :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_U])).mp rfl

lemma Xpow_inj : Function.Injective (fun i : ℕ => (X : PS)^i) := by
  intro i j h
  by_contra hn
  have he := congrArg (coeff i) h
  simp [coeff_X_pow,hn] at he

theorem finite_formula (N : ℕ) (hN : 0 < N) :
    evenP (X : PS) N = ∑ j ∈ range N, ((A N j + B N j) * oddP X N *
      ∏ i ∈ (range N).erase j, (1 - oddNode X i)) := by
  refine finite_residue X Xpow_inj X_ne_zero N hN (A N) (B N) ?_ ?_
  · intro j _
    change A N j * U N j = _
    rw [Acancel, ← cross_odd, ← mul_assoc, Fcancel]
  · intro j _
    change B N j * U N j = _
    rw [Bcancel, Dcancel]

lemma ratio_cancel (N : ℕ) : ratio N * oddP X N = evenP X N :=
  (PowerSeries.eq_mul_inv_iff_mul_eq (by simp [cc_odd])).mp rfl

lemma dvd_cancel_unit {u f g : PS} (hu : constantCoeff u = 1) (h : f ∣ g*u) : f ∣ g := by
  have hh := dvd_mul_of_dvd_left h u⁻¹
  rwa [mul_assoc,PowerSeries.mul_inv_cancel _ (by rw [hu];simp),mul_one] at hh
end OddSeries
end

noncomputable section
namespace OddSeries
open Finset PowerSeries

lemma product_shift {k r m n : ℕ} (hm : k ≤ 2*m+r) (hn : k ≤ 2*n+r) :
    (X : PS)^k ∣
      (∏ i ∈ range m, (1-X^(2*i+r))) - ∏ i ∈ range n, (1-X^(2*i+r)) := by
  let p (u : ℕ) : PS := ∏ i ∈ range u, (1-X^(2*i+r))
  have h (u v : ℕ) (hu : k ≤ 2*u+r) (hle : u ≤ v) : (X : PS)^k ∣ p v - p u := by
    induction v, hle using Nat.le_induction with
    | base => simp
    | succ v h ih =>
      have hs : p (v+1) = p v * (1-X^(2*v+r)) := prod_range_succ _ _
      rw [hs,show p v * (1-X^(2*v+r)) - p u = (p v - p u) - p v * X^(2*v+r) by ring]
      exact dvd_sub ih (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _)
  rcases le_total m n with hmn | hnm
  · exact (dvd_sub_comm).mp (h m n hm hmn)
  · exact h n m hn hnm

lemma kernel_shift {N j k : ℕ} (hj : j < N) (hk : N-j ≤ k) :
    (X : PS)^(2*(N-j)) ∣ oddP X k * evenP X N ^ 2 - oddP X N * U N j := by
  rw [sq,U]
  apply dvd_mul_sub_mul
  · exact product_shift (r := 1) (m := k) (n := N) (by omega) (by omega)
  apply dvd_mul_sub_mul
  · exact product_shift (r := 2) (m := N) (n := j+N) (by omega) (by omega)
  · exact product_shift (r := 2) (m := N) (n := N-1-j) (by omega) (by omega)

lemma term_order (j : ℕ) : (X : PS)^(2*j) ∣ F j ∧ (X : PS)^(2*j) ∣ D j := by
  have hh : 2*j ≤ j*(j+1) := by
    cases j <;> nlinarith
  exact ⟨dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ hh) _) _,
    dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _) _⟩

lemma product_order {N j k : ℕ} (hj : j < N) (hk : N-j ≤ k)
    {t : PS} (ht : X^(2*j) ∣ t) :
    (X : PS)^(2*N) ∣ t * (oddP X k * evenP X N ^ 2 - oddP X N * U N j) := by
  have hh := mul_dvd_mul ht (kernel_shift hj hk)
  rwa [← pow_add,show 2*j+2*(N-j)=2*N by omega] at hh

lemma error_term {N j : ℕ} (hj : j ∈ range N) :
    (X : PS)^(2*N) ∣
      (A N j + B N j) * oddP X N * (∏ i ∈ (range N).erase j, (1-oddNode X i)) *
        evenP X N ^ 2 - (F j + D j) * oddP X N ^ 3 := by
  let s : PS := ∏ i ∈ (range N).erase j, (1-oddNode X i)
  have he : s * (1-oddNode X j) = oddP X N :=
    prod_erase_mul (range N) (fun i => 1-oddNode X i) hj
  have hlt := mem_range.mp hj
  have hA := product_order (k := j+1+N) hlt (by omega) (term_order j).1
  have hB := product_order (k := N-1-j+1) hlt (by omega) (term_order j).2
  apply dvd_cancel_unit (cc_U N j)
  have aux : (A N j + B N j) * s * U N j =
      (F j * oddP X (j+1+N) + D j * oddP X (N-1-j+1)) * oddP X N := by
    rw [mul_right_comm _ s,add_mul,Acancel,Bcancel,← he]
    ring
  change _ ∣ ((A N j + B N j) * oddP X N * s * evenP X N ^ 2 - _) * _
  convert dvd_mul_of_dvd_right (dvd_add hA hB) (oddP (X : PS) N ^ 2) using 1
  linear_combination oddP (X : PS) N * evenP X N ^ 2 * aux

theorem finite_congruence (N : ℕ) (hn : 0 < N) :
    (X : PS)^(2*N) ∣ ratio N ^ 3 - ∑ j ∈ range N, (F j + D j) := by
  have h : constantCoeff (oddP (X : PS) N ^ 3) = 1 := by rw [map_pow,cc_odd,one_pow]
  apply dvd_cancel_unit h
  rw [sub_mul, ← mul_pow, ratio_cancel, show evenP (X : PS) N ^ 3 =
    evenP (X : PS) N * evenP (X : PS) N ^ 2 by ring]
  conv_rhs => lhs; lhs; rw [finite_formula N hn]
  rw [sum_mul,sum_mul,← sum_sub_distrib]
  exact Finset.dvd_sum fun _ hj => error_term hj

theorem finite_coeff {n N : ℕ} (hn : n < 2*N) :
    coeff n (ratio N ^ 3) = coeff n (∑ j ∈ range N, F j) + coeff n (∑ j ∈ range N, D j) := by
  have h := X_pow_dvd_iff.mp (finite_congruence N (by omega)) n hn
  rwa [map_sub,sub_eq_zero,sum_add_distrib,map_add] at h

theorem identity (n : ℕ) :
    coeff n (ratio (n+1) ^ 3) =
      coeff n (∑ j ∈ range (n+1), F j) + coeff n (∑ j ∈ range (n+1), D j) :=
  finite_coeff (by omega)
end OddSeries
end

theorem OMA.solution : OMA.R_oeis_a290735_R2.H1 := by
  intro n
  exact OddSeries.identity n

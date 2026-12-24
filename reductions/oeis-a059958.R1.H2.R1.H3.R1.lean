import OMAReductions.R_oeis_a059958_R1_H2_R1
import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic

/-! Uniform CRT cofactor restrictions and explicit upper witnesses for Wilson's high-record step.
The finite-rank residue construction and bucket argument were developed jointly by the fleet.
The original Record23 interface is imported from the registered parent reduction. -/

-- Source https://github.com/tharunekam/math-work/blob/5e45e2e9acd71d6aa23e309614269523713d2c08/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/PrimeCuts.lean
namespace WilsonCRT
open Finset

/-- Ordered cuts of the primes give n+1 representatives in [0,D), with adjacent cut
patterns differing by one coordinate.  The elementary endpoints avoid a CRT
uniqueness proof and are deliberately the ordinary residues D-1 and 0. -/
theorem prime_cut_family {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ) (card : S.card = n)
    (prime : ∀ p ∈ S, p.Prime) :
    ∃ rank x : ℕ → ℕ,
      (∀ p ∈ S, rank p < n) ∧
      (∀ k < n, ∃ p ∈ S, rank p = k) ∧
      (∀ j ≤ n, x j < ∏ p ∈ S, p) ∧
      x 0 = (∏ p ∈ S, p) - 1 ∧ x n = 0 ∧
      (∀ j ≤ n, ∀ p ∈ S, (rank p < j → p ∣ x j) ∧ (j ≤ rank p → p ∣ x j + 1)) := by
  classical
  let D := ∏ p ∈ S, p
  let e := Finset.equivFinOfCardEq card
  let rank (p : ℕ) : ℕ := if hp : p ∈ S then (e ⟨p,hp⟩).val else 0
  have rank_lt (p : ℕ) (hp : p ∈ S) : rank p < n := by
    simpa only [rank,dif_pos hp] using (e ⟨p,hp⟩).isLt
  have rank_onto (k : ℕ) (hk : k < n) : ∃ p ∈ S, rank p = k := by
    let u : Fin n := ⟨k,hk⟩
    let p : S := e.symm u
    refine ⟨p,p.property,?_⟩
    have he : e p = u := e.apply_symm_apply u
    simpa only [rank,dif_pos p.property] using congrArg Fin.val he
  have positive : 0 < D := Finset.prod_pos fun p hp => (prime p hp).pos
  have nz : ∀ p ∈ S, id p ≠ 0 := fun p hp => (prime p hp).ne_zero
  have cop : Set.Pairwise (S : Set ℕ) (fun p q => p.Coprime q) := by
    intro p hp q hq hne
    exact (Nat.coprime_primes (prime p hp) (prime q hq)).mpr hne
  let pick (j p : ℕ) : ℕ := if rank p < j then 0 else D-1
  let c (j : ℕ) := Nat.chineseRemainderOfFinset (pick j) id S nz cop
  let x (j : ℕ) : ℕ := if j=0 then D-1 else if j=n then 0 else (c j).val
  have xzero : x 0 = D-1 := by simp [x]
  have xn : x n = 0 := by simp [x,show n ≠ 0 by omega]
  have high (p : ℕ) (hp : p ∈ S) : p ∣ D-1+1 := by
    rw [Nat.sub_add_cancel (show 1 ≤ D by omega)]
    exact Finset.dvd_prod_of_mem id hp
  refine ⟨rank,x,rank_lt,rank_onto,?_,xzero,xn,?_⟩
  · intro j _
    by_cases hj : j=0
    · rw [hj,xzero]
      omega
    by_cases hlast : j=n
    · rw [hlast,xn]
      exact positive
    simpa only [x,c,D,if_neg hj,if_neg hlast,id_eq] using
      (Nat.chineseRemainderOfFinset_lt_prod (pick j) id nz cop)
  · intro j _ p hp
    by_cases hj : j=0
    · subst j
      refine ⟨by omega,fun _ => ?_⟩
      rw [xzero]
      exact high p hp
    by_cases hlast : j=n
    · subst j
      refine ⟨fun _ => ?_,?_⟩
      · rw [xn]
        exact dvd_zero p
      · have := rank_lt p hp
        omega
    have residue : x j ≡ pick j p [MOD p] := by
      simpa only [x,if_neg hj,if_neg hlast,id_eq] using (c j).property p hp
    constructor
    · intro lt
      apply Nat.modEq_zero_iff_dvd.mp
      simpa only [pick,if_pos lt] using residue
    · intro le
      have h : x j ≡ D-1 [MOD p] := by
        simpa only [pick,if_neg (Nat.not_lt.mpr le)] using residue
      exact Nat.modEq_zero_iff_dvd.mp ((h.add_right 1).trans (Nat.modEq_zero_iff_dvd.mpr (high p hp)))

end WilsonCRT

-- Source https://github.com/tharunekam/math-work/blob/644e83e4a19150c27b5838294d09ab6bb9675648/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/OrderedSteps.lean
namespace WilsonCRT
open Finset

private theorem conflict_on_consecutive {p z : ℕ} (hp : p.Prime)
    (h0 : p ∣ z) (h1 : p ∣ z+1) : False := by
  have h := Nat.dvd_sub h1 h0
  rw [show z+1-z=1 by omega] at h
  exact hp.not_dvd_one h

private theorem shared_excludes_one {p u v : ℕ} (hp : p.Prime)
    (h : (p ∣ u ∧ p ∣ v) ∨ (p ∣ u+1 ∧ p ∣ v+1)) :
    ¬ (u+1=v ∨ v+1=u) := by
  rintro (rfl | rfl)
  · rcases h with h | h <;> exact conflict_on_consecutive hp h.1 h.2
  · rcases h with h | h <;> exact conflict_on_consecutive hp h.2 h.1

/-- Increasing cut indices advance every prime coordinate by either zero or
one. All cut values lie in [0,D), and no two share a value or are neighbors. -/
theorem ordered_root_family {n : ℕ} (hn : 2 ≤ n) (S : Finset ℕ)
    (card : S.card=n) (prime : ∀ p ∈ S,p.Prime) :
    ∃ x : ℕ → ℕ, (∀ j ≤ n,x j<∏ p ∈ S,p) ∧
      ∀ i j : ℕ, i < j → j ≤ n → x i ≠ x j ∧ ¬(x i+1=x j ∨ x j+1=x i) ∧
        (∀ p ∈ S,x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) := by
  classical
  let D := ∏ p ∈ S,p
  obtain ⟨rank,x,_,onto,bounds,xzero,xlast,coords⟩ := prime_cut_family hn S card prime
  have Dfour : 4 ≤ D := by
    have hp : (2:ℕ)^S.card ≤ D := Finset.pow_card_le_prod S id 2 (fun p hp => (prime p hp).two_le)
    rw [card] at hp
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hn).trans hp
  have distinguish {i j : ℕ} (hij : i < j) (hj : j ≤ n) : x i ≠ x j := by
    obtain ⟨p,hp,hr⟩ := onto i (by omega)
    have hi := (coords i (by omega) p hp).2 (by omega)
    have hj' := (coords j hj p hp).1 (by omega)
    intro eq
    rw [←eq] at hj'
    exact conflict_on_consecutive (prime p hp) hj' hi
  have separated {u v : ℕ} (huv : u < v) (hv : v ≤ n) :
      ¬ (x u+1=x v ∨ x v+1=x u) := by
    by_cases zero : u=0
    · by_cases last : v=n
      · rw [zero,last,xzero,xlast]
        change ¬ (D-1+1=0 ∨ 0+1=D-1)
        omega
      · obtain ⟨p,hp,hr⟩ := onto v (by omega)
        exact shared_excludes_one (prime p hp) (Or.inr
          ⟨(coords u (by omega) p hp).2 (by omega),(coords v hv p hp).2 (by omega)⟩)
    · obtain ⟨p,hp,hr⟩ := onto 0 (by omega)
      exact shared_excludes_one (prime p hp) (Or.inl
        ⟨(coords u (by omega) p hp).1 (by omega),(coords v hv p hp).1 (by omega)⟩)
  refine ⟨x,bounds,?_⟩
  intro i j lt hj
  refine ⟨distinguish lt hj,separated lt hj,?_⟩
  intro p hp
  by_cases h : rank p < i
  · left
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).1 h)
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).1 (by omega))
    exact b.trans a.symm
  by_cases s : rank p < j
  · right
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).2 (by omega))
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).1 s)
    exact b.trans a.symm
  · left
    have a := Nat.modEq_zero_iff_dvd.mpr ((coords i (by omega) p hp).2 (by omega))
    have b := Nat.modEq_zero_iff_dvd.mpr ((coords j hj p hp).2 (by omega))
    exact Nat.ModEq.add_right_cancel' 1 (b.trans a.symm)

/-- A forward CRT step simultaneously good at the selected primes supplies
a positive consecutive-product witness no larger than its ordinary distance. -/
theorem witness_of_good_step (S : Finset ℕ) (prime : ∀ p ∈ S,p.Prime)
    {u v : ℕ} (ne : u ≠ v) (sep : ¬(u+1=v ∨ v+1=u))
    (good : ∀ p ∈ S, v ≡ u [MOD p] ∨ v ≡ u+1 [MOD p]) :
    ∃ r : ℕ, 1 ≤ r ∧ r ≤ max (v-u) (u-v) ∧ (∏ p ∈ S,p) ∣ r*(r+1) := by
  have primes : ∀ p ∈ S,Prime p := fun p hp => Nat.prime_iff.mp (prime p hp)
  rcases lt_or_gt_of_ne ne with lt | gt
  · have far : 2 ≤ v-u := by omega
    refine ⟨v-u-1,by omega,(show v-u-1 ≤ v-u by omega).trans (le_max_left _ _),?_⟩
    apply Finset.prod_primes_dvd _ primes
    intro p hp
    rcases good p hp with same | succ
    · apply dvd_mul_of_dvd_right
      rw [show v-u-1+1=v-u by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp same.symm
    · apply dvd_mul_of_dvd_left
      rw [show v-u-1=v-(u+1) by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp succ.symm
  · refine ⟨u-v,by omega,le_max_right _ _,?_⟩
    apply Finset.prod_primes_dvd _ primes
    intro p hp
    rcases good p hp with same | succ
    · exact dvd_mul_of_dvd_left ((Nat.modEq_iff_dvd' (by omega)).mp same) _
    · apply dvd_mul_of_dvd_right
      rw [show u-v+1=(u+1)-v by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp succ

end WilsonCRT

-- Source https://github.com/tharunekam/math-work/blob/644e83e4a19150c27b5838294d09ab6bb9675648/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/FixedPrimeSupport.lean
namespace WilsonCRT
open Finset

/-- An ordered short-pair theorem for the fixed primes B combines with the
ordinary CRT cuts on any disjoint support T. Every prime in T and B is then
present in the smaller consecutive product, including fixed primes absent
from the original alleged record. -/
theorem fixed_prime_witness {k b : ℕ} (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B)
    (pairs : ∀ x : ℕ → ℕ, (∀ i ≤ k,x i ≤ (∏ p ∈ T,p)-1) →
      ∃ i j : ℕ, i < j ∧ j ≤ k ∧
        (∀ p ∈ B,x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) ∧
        b*(x j-x i) ≤ (∏ p ∈ T,p)-1 ∧ b*(x i-x j) ≤ (∏ p ∈ T,p)-1) :
    ∃ r : ℕ, 1 ≤ r ∧ b*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧
        (∏ p ∈ T∪B,p) ∣ r*(r+1) := by
  classical
  obtain ⟨x,bounds,steps⟩ := ordered_root_family hk T size primeT
  obtain ⟨i,j,lt,hj,fixed,forward,backward⟩ := pairs x
    (fun i hi => Nat.le_pred_of_lt (bounds i hi))
  obtain ⟨ne,sep,cut⟩ := steps i j lt hj
  have allprime (p : ℕ) (hp : p ∈ T∪B) : p.Prime :=
    (mem_union.mp hp).elim (primeT p) (primeB p)
  have good (p : ℕ) (hp : p ∈ T∪B) : x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p] :=
    (mem_union.mp hp).elim (cut p) (fixed p)
  obtain ⟨r,pos,le,div⟩ := witness_of_good_step (T∪B) allprime ne sep good
  have bound : b*(max (x j-x i) (x i-x j)) ≤ (∏ p ∈ T,p)-1 := by
    rcases le_total (x j-x i) (x i-x j) with h | h
    · simpa only [max_eq_right h] using backward
    · simpa only [max_eq_left h] using forward
  exact ⟨r,pos,(Nat.mul_le_mul_left b le).trans bound,
    by rw [Finset.card_union_of_disjoint disjoint,size],allprime,div⟩

/-- The complementary quotient includes all prime powers which were not used
in the cut support. The set of fixed primes does not have to divide the
original consecutive product. -/
theorem cofactor_bound_of_short_witness {k b m q : ℕ} (hm : 1 ≤ m) (T B : Finset ℕ)
    (primeT : ∀ p ∈ T,p.Prime)
    (factor : m*(m+1)=(∏ p ∈ T,p)*q)
    (witness : ∃ r : ℕ, 1 ≤ r ∧ b*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧ (∏ p ∈ T∪B,p) ∣ r*(r+1))
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) : b*q ≤ m := by
  obtain ⟨r,pos,bound,size,prime,div⟩ := witness
  have min : m ≤ r := by
    by_contra! earlier
    exact first ⟨r,pos,earlier,T∪B,size,prime,div⟩
  have lower : b*m < ∏ p ∈ T,p := by
    have le := Nat.mul_le_mul_left b min
    have positive := Finset.prod_pos (fun p hp => (primeT p hp).pos)
    omega
  have hq : 0 < q := by
    by_contra! h
    have zero : q=0 := by omega
    rw [zero,Nat.mul_zero] at factor
    have positive : 0 < m*(m+1) := by positivity
    omega
  have strict : m*(b*q) < m*(m+1) := by
    calc
      m*(b*q) = (b*m)*q := by ring
      _ < (∏ p ∈ T,p)*q := Nat.mul_lt_mul_of_pos_right lower hq
      _ = m*(m+1) := factor.symm
  by_contra! h
  have impossible := Nat.mul_le_mul_left m (show m+1 ≤ b*q by omega)
  omega

end WilsonCRT

-- Source https://github.com/tharunekam/math-work/blob/644e83e4a19150c27b5838294d09ab6bb9675648/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/LocalCyclicRank.lean
namespace WilsonCRT

/-- If a rational kernel factors through fewer than m coordinates and has
unit diagonal on an ordered sequence, a forward off-diagonal entry survives. -/
theorem forward_of_factor_width {m : ℕ} {F : Type*} [Fintype F]
    (X : Matrix (Fin m) F ℚ) (Y : Matrix F (Fin m) ℚ)
    (long : Fintype.card F < m) (diag : ∀ i, (X*Y) i i=1) :
    ∃ i j : Fin m, i < j ∧ (X*Y) i j ≠ 0 := by
  classical
  by_contra! vanish
  have triangular : (X*Y).IsLowerTriangular := by
    intro i j hij
    exact vanish i j hij
  have det : (X*Y).det=1 := by rw [Matrix.det_of_isLowerTriangular _ triangular]; simp [diag]
  have unit : IsUnit (X*Y) := (Matrix.isUnit_iff_isUnit_det _).2 (det.symm ▸ isUnit_one)
  have full : (X*Y).rank=m := by simpa using Matrix.rank_of_isUnit (X*Y) unit
  have small := (Matrix.rank_mul_le_left X Y).trans (Matrix.rank_le_card_width X)
  omega

/-- The difference matrix of a cyclic step factors through n columns on
n+1 coordinates. All auxiliary values are local to this factorization. -/
theorem cyclic_entry_factorization {n : ℕ} (next : Fin (n+1) → Fin (n+1)) :
    ∃ E : Fin (n+1) → Fin (n+1) → ℚ, ∃ C : Fin n → Fin (n+1) → ℚ,
      (∀ x y, E x y = (if y=x then 1 else 0) - (if y=next x then 1 else 0)) ∧
      (∀ x y, E x y = ∑ i : Fin n,E x i.succ * C i y) := by
  classical
  let E (x y : Fin (n+1)) : ℚ := (if y=x then 1 else 0) - (if y=next x then 1 else 0)
  let C (i : Fin n) (y : Fin (n+1)) : ℚ := (if i.succ=y then 1 else 0) - (if y=0 then 1 else 0)
  refine ⟨E,C,fun _ _ => rfl,?_⟩
  intro x y
  refine Fin.cases ?_ (fun j => ?_) y
  · have zero : (∑ j : Fin (n+1), E x j)=0 := by
      simp [E, Finset.sum_sub_distrib]
    rw [Fin.sum_univ_succ] at zero
    calc
      E x 0 = -(∑ i : Fin n,E x i.succ) := by linarith
      _ = ∑ i : Fin n,E x i.succ * C i 0 := by simp [C]
  · simp [C,mul_ite]

/-- More than ∏(pᵢ−1) ordered residue tuples force a forward difference which
is zero or the specified successor in every coordinate, with its sign consistent.
For each modulus pᵢ take kᵢ=pᵢ−1 and next x=x+1. -/
theorem forward_product_step {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (next : (i : ι) → Fin (k i+1) → Fin (k i+1))
    (fixedFree : ∀ i x, next i x ≠ x)
    (v : Fin m → (i : ι) → Fin (k i+1)) (long : (∏ i, k i) < m) :
    ∃ a b : Fin m, a < b ∧ ∀ i, v b i=v a i ∨ v b i=next i (v a i) := by
  classical
  choose E P entryFormula expansion using fun i => cyclic_entry_factorization (next i)
  have product (x y : (i : ι) → Fin (k i+1)) :
      (∏ i,E i (x i) (y i)) = ∑ f : (i : ι) → Fin (k i),
        (∏ i,E i (x i) (f i).succ) * ∏ i,P i (f i) (y i) := by
    calc
      _ = ∏ i,∑ t : Fin (k i),E i (x i) t.succ * P i t (y i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact expansion i (x i) (y i)
      _ = ∑ f : (i : ι) → Fin (k i), ∏ i,E i (x i) (f i).succ * P i (f i) (y i) :=
        Fintype.prod_sum _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro f _
        exact Finset.prod_mul_distrib
  let X : Matrix (Fin m) ((i : ι) → Fin (k i)) ℚ :=
    Matrix.of fun a f => ∏ i, E i (v a i) (f i).succ
  let Y : Matrix ((i : ι) → Fin (k i)) (Fin m) ℚ :=
    Matrix.of fun f b => ∏ i, P i (f i) (v b i)
  have entry (a b : Fin m) : (X*Y) a b = ∏ i, E i (v a i) (v b i) := by
    simpa only [X,Y,Matrix.mul_apply,Matrix.of_apply] using
      (product (v a) (v b)).symm
  have diag (a : Fin m) : (X*Y) a a=1 := by
    rw [entry]
    apply Finset.prod_eq_one
    intro i _
    simp [entryFormula, Ne.symm (fixedFree i (v a i))]
  have bound : Fintype.card ((i : ι) → Fin (k i)) < m := by
    simpa [Fintype.card_pi] using long
  obtain ⟨a,b,hab,good⟩ := forward_of_factor_width X Y bound diag
  refine ⟨a,b,hab,?_⟩
  intro i
  by_contra! bad
  have zero : E i (v a i) (v b i)=0 := by simp [entryFormula,bad.1,bad.2]
  rw [entry] at good
  exact good (Finset.prod_eq_zero (Finset.mem_univ i) zero)

theorem cyclic_step_fixed_free {k : ℕ} (hk : 0 < k) (x : Fin (k+1)) : x+1 ≠ x := by
  intro fixed
  have one : (1 : Fin (k+1))=0 :=
    add_left_cancel (show x+1=x+0 by simpa using fixed)
  have reduced := congrArg Fin.val one
  change 1%(k+1) = 0 at reduced
  rw [Nat.mod_eq_of_lt (by omega : 1 < k+1)] at reduced
  omega

theorem forward_cyclic_residues {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (k : ι → ℕ) (positive : ∀ i, 0 < k i) (v : Fin m → (i : ι) → Fin (k i+1))
    (long : (∏ i, k i) < m) :
    ∃ a b : Fin m, a < b ∧ ∀ i, v b i=v a i ∨ v b i=v a i+1 :=
  forward_product_step k (fun _ x => x+1) (fun i x => cyclic_step_fixed_free (positive i) x) v long

end WilsonCRT

-- Source https://github.com/tharunekam/math-work/blob/644e83e4a19150c27b5838294d09ab6bb9675648/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/LocalCyclicBuckets.lean
namespace WilsonCRT

/-- Find a close pair in original chain order. Both natural differences are
bounded, and every prescribed prime sees the same orientation of a 0/1 step.
The moduli for this combinatorial statement need only be at least two. -/
theorem close_forward_moduli (B : Finset ℕ) (hB : ∀ p ∈ B, 2 ≤ p)
    (k H : ℕ) (x : ℕ → ℕ) (inside : ∀ j ≤ k, x j ≤ H) (enough : (∏ p ∈ B, (p - 1)) ≤ k) :
    ∃ i j : ℕ, i < j ∧ j ≤ k ∧
      (∀ p ∈ B, x j ≡ x i [MOD p] ∨ x j ≡ x i+1 [MOD p]) ∧
      (k/(∏ p ∈ B, (p - 1)))*(x j-x i) ≤ H ∧ (k/(∏ p ∈ B, (p - 1)))*(x i-x j) ≤ H := by
  classical
  let C := (∏ p ∈ B, (p - 1))
  let q := k/C
  let L := H/q+1
  have Cpos : 0 < C := by
    dsimp [C]
    apply Finset.prod_pos
    intro p hp
    have two := hB p hp
    omega
  have qpos : 0 < q := Nat.div_pos enough Cpos
  have Lpos : 0 < L := Nat.succ_pos _
  have cover : H < q*L := Nat.lt_mul_div_succ H qpos
  let bin := fun j : ℕ => x j/L
  have maps : ∀ j ∈ Finset.range (k+1), bin j ∈ Finset.range q := by
    intro j hj
    have hle := inside j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))
    exact Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul Lpos).2 (hle.trans_lt cover))
  have cap : (Finset.range q).card*C < (Finset.range (k+1)).card := by
    simp only [Finset.card_range]
    exact Nat.lt_succ_of_le (Nat.div_mul_le_self k C)
  obtain ⟨b,_,large⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps cap
  let cell := (Finset.range (k+1)).filter (fun j => bin j=b)
  have many : C < cell.card := large
  let idx := cell.orderEmbOfFin rfl
  have belongs (a : Fin cell.card) : idx a ∈ cell := cell.orderEmbOfFin_mem rfl a
  let width := fun p : B => p.val-1
  have widths : (∏ p : B, width p)=C := by
    simpa only [width, C] using Finset.prod_coe_sort B (fun p : ℕ => p-1)
  have pos (p : B) : 0 < width p := by
    have two := hB p p.property
    dsimp [width]
    omega
  let v (a : Fin cell.card) (p : B) : Fin (width p+1) :=
    ⟨x (idx a)%(width p+1),Nat.mod_lt _ (Nat.succ_pos _)⟩
  have dimension : (∏ p : B, width p) < cell.card := by
    rw [widths]
    exact many
  obtain ⟨a,z,haz,coordinates⟩ := forward_cyclic_residues width pos v dimension
  have ha := Finset.mem_filter.mp (belongs a)
  have hz := Finset.mem_filter.mp (belongs z)
  have same : x (idx a)/L=x (idx z)/L := ha.2.trans hz.2.symm
  have gap {t u : ℕ} (align : t/L=u/L) : q*(u-t) ≤ H := by
    have ht := Nat.mod_add_div t L
    have hu := Nat.mod_add_div u L
    rw [align] at ht
    have rem := Nat.mod_lt u Lpos
    have small : u-t < L := by omega
    exact (Nat.mul_le_mul_left q (Nat.le_of_lt_succ small)).trans (Nat.mul_div_le H q)
  refine ⟨idx a,idx z,idx.strictMono haz,Nat.le_of_lt_succ (Finset.mem_range.mp hz.1),
    ?_,gap same,gap same.symm⟩
  intro p hp
  let p' : B := ⟨p,hp⟩
  have m : width p'+1=p := by
    have two := hB p hp
    change p-1+1=p
    omega
  rcases coordinates p' with eq | eq
  · left
    have h := congrArg Fin.val eq
    change x (idx z)%(width p'+1)=x (idx a)%(width p'+1) at h
    simpa only [m, Nat.ModEq] using h
  · right
    have h := congrArg Fin.val eq
    change x (idx z)%(width p'+1) =
      (x (idx a)%(width p'+1)+1%(width p'+1))%(width p'+1) at h
    rw [← Nat.add_mod, m] at h
    exact h

end WilsonCRT

-- Source https://github.com/tharunekam/math-work/blob/644e83e4a19150c27b5838294d09ab6bb9675648/research/math-fleet/workers/w9061635/verification/record-upper-bounds/crt/LocalTotientSupport.lean
namespace WilsonCRT
open Finset OMA.S_oeis_a059958

theorem totient_support_witness {k : ℕ} (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k) :
    ∃ r : ℕ, 1 ≤ r ∧ (k/(∏ p ∈ B, (p - 1)))*r ≤ (∏ p ∈ T,p)-1 ∧
      (T∪B).card=k+B.card ∧ (∀ p ∈ T∪B,p.Prime) ∧ (∏ p ∈ T∪B,p) ∣ r*(r+1) := by
  apply fixed_prime_witness hk T B size primeT primeB disjoint
  exact fun x inside => close_forward_moduli B (fun p hp => (primeB p hp).two_le)
    k ((∏ p ∈ T,p)-1) x inside enough

theorem totient_cofactor_bound {k m q : ℕ} (hm : 1 ≤ m) (hk : 2 ≤ k) (T B : Finset ℕ)
    (size : T.card=k) (primeT : ∀ p ∈ T,p.Prime) (primeB : ∀ p ∈ B,p.Prime)
    (disjoint : Disjoint T B) (enough : (∏ p ∈ B, (p - 1)) ≤ k)
    (factor : m*(m+1)=(∏ p ∈ T,p)*q)
    (first : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card=k+B.card ∧
      (∀ p ∈ S,p.Prime) ∧ (∏ p ∈ S,p) ∣ r*(r+1)) : (k/(∏ p ∈ B, (p - 1)))*q ≤ m :=
  cofactor_bound_of_short_witness hm T B primeT factor
    (totient_support_witness hk T B size primeT primeB disjoint enough) first
end WilsonCRT

namespace WilsonCRT
open Finset OMA.S_oeis_a059958

/-- Explicit consecutive-product witnesses for all eleven levels 24 through 34. -/
theorem explicit_upper_witness (i : Fin 11) :
    let r : ℕ := ![11633946302454493380,
    63802619805897502530,
    1891859025782808017649,
    52947359934592422422045,
    497808175970941461312609,
    6764261324039879014442009,
    58230191320850426443427939,
    1918481460488968448250429329,
    10554943949396025018696859470,
    1110055959730226301023786976420,
    5242673645371019522913412196109] i
    1 ≤ r ∧ ∃ S : Finset ℕ, S.card = i.val + 24 ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1) := by
  let support : Fin 11 → Finset ℕ := ![{2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 79, 97, 131, 139, 157, 367, 3373},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 73, 83, 107, 163, 197, 547, 2411},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 47, 53, 59, 61, 67, 71, 73, 83, 157, 181, 199, 229, 307, 313},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 73, 103, 109, 137, 269, 373, 439, 1087, 3517},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 59, 61, 67, 71, 103, 107, 127, 149, 167, 173, 937, 1559, 2069},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 37, 41, 43, 47, 53, 59, 61, 67, 71, 79, 107, 113, 193, 197, 211, 593, 641, 787, 1109},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 67, 71, 97, 101, 109, 151, 163, 199, 311, 373, 499, 659, 929},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 43, 47, 53, 67, 71, 79, 97, 101, 103, 109, 113, 127, 193, 199, 251, 293, 347, 401, 19861},
    {2, 3, 5, 7, 13, 17, 19, 23, 29, 31, 37, 41, 43, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 137, 173, 191, 199, 283, 1399, 6733},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 71, 83, 97, 101, 107, 109, 149, 167, 211, 223, 281, 367, 419, 983, 1571, 6091},
    {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 59, 61, 67, 71, 73, 89, 97, 103, 113, 127, 167, 227, 277, 331, 397, 457, 673, 2467, 2677}]
  refine ⟨?_, support i, ?_, ?_, ?_⟩
  · fin_cases i <;> decide +kernel
  · fin_cases i <;> decide +kernel
  · exact Record23.prime_of_minFac_filter (support i) (by fin_cases i <;> decide +kernel)
  · fin_cases i <;> decide +kernel

theorem earlier_from_explicit_upper (i : Fin 11) {m : ℕ}
    (after : ![11633946302454493380,
    63802619805897502530,
    1891859025782808017649,
    52947359934592422422045,
    497808175970941461312609,
    6764261324039879014442009,
    58230191320850426443427939,
    1918481460488968448250429329,
    10554943949396025018696859470,
    1110055959730226301023786976420,
    5242673645371019522913412196109] i < m) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = i.val + 24 ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1) := by
  obtain ⟨positive, S, size, prime, divides⟩ := explicit_upper_witness i
  exact ⟨_, positive, after, S, size, prime, divides⟩

end WilsonCRT

namespace OMA.R_oeis_a059958_R1_H2_R1_H3_R1
open Finset OMA.S_oeis_a059958

/-- The remaining bounded intervals under the uniform CRT cofactor restrictions. -/
def H1 : Prop :=
  ∀ (i : Fin 11) (m : ℕ), 567969628457303709 < m →
    m ≤ ![11633946302454493380,
    63802619805897502530,
    1891859025782808017649,
    52947359934592422422045,
    497808175970941461312609,
    6764261324039879014442009,
    58230191320850426443427939,
    1918481460488968448250429329,
    10554943949396025018696859470,
    1110055959730226301023786976420,
    5242673645371019522913412196109] i →
    i.val + 25 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = i.val + 24 →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = i.val + 24 ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

/-- The higher levels under the restrictions for every disjoint pair of prime sets. -/
def H2 : Prop :=
  ∀ n m : ℕ, 35 ≤ n → 567969628457303709 < m →
    n + 1 ≤ (m * (m + 1)).primeFactors.card →
    (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) →
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ, S.card = n ∧
      (∀ p ∈ S, p.Prime) ∧ (∏ p ∈ S, p) ∣ r * (r + 1)

theorem main : H1 → H2 → OMA.R_oeis_a059958_R1_H2_R1.H3 := by
  classical
  intro finite higher n m level after overshoot _window
  change 567969628457303709 < m at after
  change n + 1 ≤ (m * (m + 1)).primeFactors.card at overshoot
  by_contra first
  have positive : 1 ≤ m := by omega
  have restriction : (∀ (k q : ℕ) (T B : Finset ℕ), 2 ≤ k → T.card = k → k + B.card = n →
      (∀ p ∈ T, p.Prime) → (∀ p ∈ B, p.Prime) → Disjoint T B →
      (∏ p ∈ B, (p - 1)) ≤ k → m * (m + 1) = (∏ p ∈ T, p) * q →
      (k / (∏ p ∈ B, (p - 1))) * q ≤ m) := by
    intro k q T B enoughPrimes size total primeT primeB disjoint enough factor
    have firstAt : ¬∃ r : ℕ, 1 ≤ r ∧ r < m ∧ ∃ S : Finset ℕ,
        S.card = k + B.card ∧ (∀ p ∈ S, p.Prime) ∧
        (∏ p ∈ S, p) ∣ r * (r + 1) := by
      simpa only [total] using first
    exact WilsonCRT.totient_cofactor_bound positive enoughPrimes T B size primeT primeB
      disjoint enough factor firstAt
  by_cases small : n ≤ 34
  · let i : Fin 11 := ⟨n - 24, by omega⟩
    have index : i.val + 24 = n := by dsimp [i]; omega
    have bounded : m ≤ ![11633946302454493380,
    63802619805897502530,
    1891859025782808017649,
    52947359934592422422045,
    497808175970941461312609,
    6764261324039879014442009,
    58230191320850426443427939,
    1918481460488968448250429329,
    10554943949396025018696859470,
    1110055959730226301023786976420,
    5242673645371019522913412196109] i := by
      by_contra! later
      exact first (by
        simpa only [index] using WilsonCRT.earlier_from_explicit_upper i later)
    have count : i.val + 25 ≤ (m * (m + 1)).primeFactors.card := by omega
    have earlier := finite i m after bounded count (by simpa only [index] using restriction)
    exact first (by simpa only [index] using earlier)
  · exact first (higher n m (by omega) after overshoot restriction)

end OMA.R_oeis_a059958_R1_H2_R1_H3_R1

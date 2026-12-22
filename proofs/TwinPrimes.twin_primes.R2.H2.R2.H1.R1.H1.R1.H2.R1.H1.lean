import OMAReductions.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1
import Mathlib

-- Adapted Apache-2.0 material from subfish-zhou/goldbach-lean, revision 9d4c3a4.
section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem cardFactors_div_prime_add_one {n p : ℕ} (hp : p ∈ n.primeFactors) :
    cardFactors n = 1 + cardFactors (n / p) := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hquot : n / p ≠ 0 :=
    (Nat.div_pos (Nat.le_of_mem_primeFactors hp) hprime.pos).ne'
  calc
    cardFactors n = cardFactors (p * (n / p)) :=
      congrArg cardFactors (Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)).symm
    _ = _ := by rw [cardFactors_mul hprime.ne_zero hquot, cardFactors_apply_prime hprime]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem real_natCast_pow (f : ArithmeticFunction ℕ) (k : ℕ) :
    (f : ArithmeticFunction ℝ) ^ k = (f ^ k : ArithmeticFunction ℕ) := by
  induction k with
  | zero => simp
  | succ k ih => simp only [pow_succ, ih, natCoe_mul]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem coprime_of_separated_primes {B C : Finset ℕ} (hBC : Disjoint B C)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) : m.Coprime n := by
  apply (Nat.disjoint_primeFactors hm hn).mp
  exact hBC.mono hmB hnC
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
theorem primeProduct_squarefree (B : Finset ℕ)
    (hB : ∀ p ∈ B, p.Prime) : Squarefree (B.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hB p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hB p hp) (hB q hq)).mpr hpq)
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
theorem sum_divisors_eq_sum_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  exact LinearSieve.Internal.sum_divisors_eq_sum_primeFactors_powerset hn f
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
theorem rounded_prefix_eq_take (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q) =
      ((s.sort (· ≥ ·)).take (i + 1)).toFinset := by
  exact (LinearSieve.sorted_prefix_toFinset_eq_filter_ge s i hi).symm
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
theorem rounded_prefix_card (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card = i + 1 := by
  exact LinearSieve.sorted_prefix_card_eq_filter_ge s i hi
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
theorem rounded_prefix_product (b : ℕ → ℝ) (s : Finset ℕ) (i : ℕ)
    (hi : i < (s.sort (· ≥ ·)).length) :
    (∏ q ∈ s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q), b q) *
        (b (s.sort (· ≥ ·))[i]) ^ 2 =
      (((s.sort (· ≥ ·)).take i).map b).prod *
        (b (s.sort (· ≥ ·))[i]) ^ 3 := by
  rw [rounded_prefix_eq_take s i hi,
    List.prod_toFinset b
      (List.Nodup.sublist (List.take_sublist _ _) (s.sort_nodup (· ≥ ·))),
    List.take_succ_eq_append_getElem hi]
  simp only [List.map_append, List.map_singleton, List.prod_append, List.prod_singleton]
  ring
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
theorem sum_powerset_partition (N B : Finset ℕ)
    (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ s ∈ N.powerset, f (s \ B) (s ∩ B)) =
      ∑ r ∈ (N \ B).powerset, ∑ a ∈ (N ∩ B).powerset, f r a := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun s _ => (s \ B, s ∩ B)) ?_ ?_ ?_ ?_
  · intro s hs
    have hsub := Finset.mem_powerset.mp hs
    exact Finset.mem_product.mpr ⟨Finset.mem_powerset.mpr (by
      intro p hp
      exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩),
      Finset.mem_powerset.mpr (by
        intro p hp
        exact mem_inter.mpr ⟨hsub (mem_inter.mp hp).1, (mem_inter.mp hp).2⟩)⟩
  · intro s _ t _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    have hu := congrArg₂ (fun (s t : Finset ℕ) => s ∪ t) h₁ h₂
    simpa only [sdiff_union_inter] using hu
  · rintro ⟨r, a⟩ h
    obtain ⟨hr, ha⟩ := Finset.mem_product.mp h
    have hr' := Finset.mem_powerset.mp hr
    have ha' := Finset.mem_powerset.mp ha
    refine ⟨r ∪ a, Finset.mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      rcases mem_union.mp hp with hp | hp
      · exact (mem_sdiff.mp (hr' hp)).1
      · exact (mem_inter.mp (ha' hp)).1
    · apply Prod.ext <;> ext p <;> simp only [Finset.mem_sdiff, Finset.mem_union, Finset.mem_inter]
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
      · have hx : p ∈ r → p ∉ B := fun hp => (mem_sdiff.mp (hr' hp)).2
        have hy : p ∈ a → p ∈ B := fun hp => (mem_inter.mp (ha' hp)).2
        tauto
  · intro s _
    rfl
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
section
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
theorem external_dilation_bounds {ε : ℝ} (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    1 < 1 + ε + ε ^ 9 ∧ 1 + ε + ε ^ 9 ≤ 1 + 2 * ε ∧
      1 + ε + ε ^ 9 < 3 / 2 := by
  have hp : ε ^ 9 ≤ ε := by
    have h8 : ε ^ 8 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    calc
      ε ^ 9 = ε ^ 8 * ε := by ring
      _ ≤ 1 * ε := mul_le_mul_of_nonneg_right h8 hε.le
      _ = ε := one_mul _
  have hp0 : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  constructor
  · linarith
  constructor <;> linarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
end
end

section
open Filter Finset Real
open scoped BigOperators Classical Topology

open scoped Interval

private noncomputable def canonicalJointWeight (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
  let D := Q^(1+e+e^9)⁻¹
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
  let t := d.primeFactors \ B
  let m := (d.primeFactors ∩ B).prod id
  let g (j : ℕ) := D^(e^2*(1+e^9)^j)
  let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
  let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
    let J := t.filter (p≤·)
    J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
  let large : ℝ := if Even t.card then (if cut b then 1 else 0)
    else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
  let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
    (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
  if d.primeFactors ⊆ A then large *
    (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0

end

section
/-! Factorization and majorization for the same canonical upper sieve weight. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 material from subfish-zhou/goldbach-lean, revision 9d4c3a4.
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
def OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
def WellFactorableOne (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
  OrderOneAt Q weight ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Q = A*B →
    ∃ f g : ArithmeticFunction ℂ, OrderOneAt A f ∧ OrderOneAt B g ∧ weight = f*g
end TwinH2
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
variable {α : Type*}
inductive BoxPartition : List α → List α → List α → Prop
  | nil : BoxPartition [] [] []
  | left {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition (left ++ [a]) right (input ++ [a])
  | right {left right input : List α} (a : α) :
      BoxPartition left right input →
      BoxPartition left (right ++ [a]) (input ++ [a])
theorem BoxPartition.sublists {left right input : List α}
    (h : BoxPartition left right input) : left.Sublist input ∧ right.Sublist input := by
  induction h with
  | nil => exact ⟨List.Sublist.refl [], List.Sublist.refl []⟩
  | @left left right input a h ih =>
      exact ⟨ih.1.append_right [a],
        ih.2.trans (List.sublist_append_left input [a])⟩
  | @right left right input a h ih =>
      exact ⟨ih.1.trans (List.sublist_append_left input [a]),
        ih.2.append_right [a]⟩
theorem BoxPartition.perm {left right input : List α}
    (h : BoxPartition left right input) : (left ++ right).Perm input := by
  induction h with
  | nil => exact List.Perm.refl []
  | @left left right input a h ih =>
      have hswap := (List.perm_append_comm (l₁ := [a]) (l₂ := right)).append_left left
      have htail := ih.append_right [a]
      have hswap' : ((left ++ [a]) ++ right).Perm ((left ++ right) ++ [a]) := by
        simpa only [List.append_assoc] using hswap
      exact hswap'.trans htail
  | @right left right input a h ih =>
      simpa only [List.append_assoc] using ih.append_right [a]
theorem BoxPartition.prod_eq {left right input : List α}
    (h : BoxPartition left right input) (weight : α → ℝ) :
    (left.map weight).prod * (right.map weight).prod = (input.map weight).prod := by
  induction h with
  | nil => simp
  | left a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc, mul_comm, mul_left_comm] using
        congrArg (fun p : ℝ => p * weight a) ih
  | right a h ih =>
      simpa only [List.map_append, List.map_singleton, List.prod_append,
        List.prod_singleton, mul_assoc] using
        congrArg (fun p : ℝ => p * weight a) ih
theorem append_fits_one_box {A B x M N : ℝ} (hM : 0 ≤ M) (hN : 0 ≤ N)
    (hbudget : (A * B) * x ^ 2 ≤ M * N) : A * x ≤ M ∨ B * x ≤ N := by
  by_contra h
  push Not at h
  have hstrict : M * N < (A * x) * (B * x) := calc
    M * N ≤ M * (B * x) := mul_le_mul_of_nonneg_left h.2.le hM
    _ < (A * x) * (B * x) :=
      mul_lt_mul_of_pos_right h.1 (lt_of_le_of_lt hN h.2)
  have heq : (A * x) * (B * x) = (A * B) * x ^ 2 := by ring
  rw [heq] at hstrict
  exact (not_lt_of_ge hbudget) hstrict
def PrefixSquareBound (weight : α → ℝ) (D : ℝ) (input : List α) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    ((input.take i).map weight).prod * weight input[i] ^ 2 ≤ D
theorem prefixSquareBound_append_singleton_iff (weight : α → ℝ) (D : ℝ)
    (input : List α) (a : α) :
    PrefixSquareBound weight D (input ++ [a]) ↔
      PrefixSquareBound weight D input ∧
        (input.map weight).prod * weight a ^ 2 ≤ D := by
  constructor
  · intro h
    constructor
    · intro i hi
      have h' := h i (by simpa using Nat.lt_succ_of_lt hi)
      simpa only [List.take_append_of_le_length hi.le, List.getElem_append_left hi] using h'
    · have h' := h input.length (by simp)
      simpa [List.getElem_append_right] using h'
  · rintro ⟨hprefix, hlast⟩ i hi
    by_cases hlt : i < input.length
    · simpa only [List.take_append_of_le_length hlt.le, List.getElem_append_left hlt] using
        hprefix i hlt
    · have heq : i = input.length := by
        simp only [List.length_append, List.length_singleton] at hi
        omega
      subst i
      simpa [List.getElem_append_right] using hlast
theorem exists_boxPartition_of_prefixSquareBound (weight : α → ℝ) {M N : ℝ}
    (hM : 1 ≤ M) (hN : 1 ≤ N) (input : List α)
    (hprefix : PrefixSquareBound weight (M * N) input) :
    ∃ left right : List α, BoxPartition left right input ∧
      (left.map weight).prod ≤ M ∧ (right.map weight).prod ≤ N := by
  induction input using List.reverseRecOn with
  | nil => exact ⟨[], [], BoxPartition.nil, by simpa using hM, by simpa using hN⟩
  | append_singleton input a ih =>
      obtain ⟨hprefix, hlast⟩ :=
        (prefixSquareBound_append_singleton_iff weight (M * N) input a).mp hprefix
      obtain ⟨left, right, hpart, hleft, hright⟩ := ih hprefix
      rw [← hpart.prod_eq weight] at hlast
      rcases append_fits_one_box (by linarith : 0 ≤ M) (by linarith : 0 ≤ N) hlast with
        hfits | hfits
      · exact ⟨left ++ [a], right, hpart.left a,
          by simpa using hfits, hright⟩
      · exact ⟨left, right ++ [a], hpart.right a,
          hleft, by simpa using hfits⟩
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def primeBox (B : Finset ℕ) : ArithmeticFunction ℕ :=
  ⟨fun n => if n ∈ B ∧ n.Prime then 1 else 0, by simp [Nat.not_prime_zero]⟩
@[simp] theorem primeBox_apply (B : Finset ℕ) (n : ℕ) :
    primeBox B n = if n ∈ B ∧ n.Prime then 1 else 0 := rfl
theorem primeBox_mul_apply (B : Finset ℕ) (g : ArithmeticFunction ℕ) (n : ℕ) :
    (primeBox B * g) n =
      ∑ p ∈ n.primeFactors, if p ∈ B then g (n / p) else 0 := by
  rw [mul_apply, Nat.sum_divisorsAntidiagonal (fun p q => primeBox B p * g q)]
  calc
    ∑ p ∈ n.divisors, primeBox B p * g (n / p) =
        ∑ p ∈ n.primeFactors, primeBox B p * g (n / p) := by
      symm
      apply Finset.sum_subset
      · intro p hp
        obtain ⟨_, hd, hn⟩ := Nat.mem_primeFactors.mp hp
        exact Nat.mem_divisors.mpr ⟨hd, hn⟩
      · intro p hp hnot
        have hnp : ¬ p.Prime := by
          intro hprime
          exact hnot (Nat.mem_primeFactors.mpr
            ⟨hprime, (Nat.mem_divisors.mp hp).1, (Nat.mem_divisors.mp hp).2⟩)
        simp [hnp]
    _ = _ := by
      apply Finset.sum_congr rfl
      intro p hp
      simp [Nat.prime_of_mem_primeFactors hp, ite_mul]
theorem primeBox_pow_eq_zero_of_cardFactors_ne (B : Finset ℕ) (k n : ℕ)
    (h : cardFactors n ≠ k) : (primeBox B ^ k) n = 0 := by
  induction k generalizing n with
  | zero =>
      have hn : n ≠ 1 := by
        rintro rfl
        exact h cardFactors_one
      simp [hn]
  | succ k ih =>
      rw [pow_succ', primeBox_mul_apply]
      apply Finset.sum_eq_zero
      intro p hp
      have hne : cardFactors (n / p) ≠ k := by
        intro heq
        apply h
        rw [cardFactors_div_prime_add_one hp, heq]
        omega
      simp [ih (n / p) hne]
theorem primeBox_pow_le_factorial (B : Finset ℕ) (k n : ℕ) :
    (primeBox B ^ k) n ≤ k.factorial := by
  induction k generalizing n with
  | zero =>
      by_cases hn : n = 1 <;> simp [hn]
  | succ k ih =>
      by_cases h : cardFactors n = k + 1
      · rw [pow_succ', primeBox_mul_apply]
        calc
          ∑ p ∈ n.primeFactors, (if p ∈ B then (primeBox B ^ k) (n / p) else 0) ≤
              ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_le_sum
            intro p _
            split_ifs
            · exact ih (n / p)
            · exact Nat.zero_le _
          _ = n.primeFactors.card * k.factorial := by simp
          _ ≤ (k + 1) * k.factorial := by
            apply Nat.mul_le_mul_right
            calc
              n.primeFactors.card ≤ cardFactors n := List.toFinset_card_le _
              _ = k + 1 := h
          _ = (k + 1).factorial := (Nat.factorial_succ k).symm
      · rw [primeBox_pow_eq_zero_of_cardFactors_ne B (k + 1) n h]
        exact Nat.zero_le _
noncomputable def dividedPower (f : ArithmeticFunction ℝ) (k : ℕ) :
    ArithmeticFunction ℝ :=
  (k.factorial : ℝ)⁻¹ • f ^ k
@[simp]
theorem dividedPower_apply (f : ArithmeticFunction ℝ) (k n : ℕ) :
    dividedPower f k n = (f ^ k) n / k.factorial := by
  simp [dividedPower, div_eq_mul_inv, mul_comm]
theorem smul_convolution (r s : ℝ) (f g : ArithmeticFunction ℝ) :
    (r • f) * (s • g) = (r * s) • (f * g) := by
  ext n
  simp only [mul_apply, smul_map, smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d _
  ring
theorem dividedPower_split (f : ArithmeticFunction ℝ) (a b : ℕ) :
    dividedPower f (a + b) =
      (((a.factorial : ℝ) * b.factorial / (a + b).factorial) • dividedPower f a) *
        dividedPower f b := by
  unfold dividedPower
  rw [smul_smul, smul_convolution, ← pow_add]
  congr 1
  have ha : (a.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero a
  have hb : (b.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero b
  field_simp
theorem factorial_ratio_pos (a b : ℕ) :
    0 < (a.factorial : ℝ) * b.factorial / (a + b).factorial := by
  positivity
theorem factorial_ratio_le_one (a b : ℕ) :
    (a.factorial : ℝ) * b.factorial / (a + b).factorial ≤ 1 := by
  have h : a.factorial * b.factorial ≤ (a + b).factorial :=
    Nat.le_of_dvd (Nat.factorial_pos _) (Nat.factorial_mul_factorial_dvd_factorial_add a b)
  apply (div_le_one (by positivity : (0 : ℝ) < (a + b).factorial)).mpr
  exact_mod_cast h
noncomputable def boxWeight (B : Finset ℕ) (k : ℕ) : ArithmeticFunction ℝ :=
  dividedPower (primeBox B : ArithmeticFunction ℝ) k
theorem boxWeight_apply (B : Finset ℕ) (k n : ℕ) :
    boxWeight B k n = ((primeBox B ^ k) n : ℝ) / k.factorial := by
  simp [boxWeight, dividedPower_apply, real_natCast_pow]
theorem boxWeight_nonneg (B : Finset ℕ) (k n : ℕ) : 0 ≤ boxWeight B k n := by
  rw [boxWeight_apply]
  positivity
theorem boxWeight_le_one (B : Finset ℕ) (k n : ℕ) : boxWeight B k n ≤ 1 := by
  rw [boxWeight_apply]
  apply (div_le_one (by positivity : (0 : ℝ) < k.factorial)).mpr
  exact_mod_cast primeBox_pow_le_factorial B k n
theorem boxWeight_abs_le_one (B : Finset ℕ) (k n : ℕ) : |boxWeight B k n| ≤ 1 := by
  rw [abs_of_nonneg (boxWeight_nonneg B k n)]
  exact boxWeight_le_one B k n
theorem boxWeight_bounded_split (B : Finset ℕ) (a b : ℕ) :
    let left := ((a.factorial : ℝ) * b.factorial / (a + b).factorial) • boxWeight B a
    let right := boxWeight B b
    boxWeight B (a + b) = left * right ∧
      (∀ n, |left n| ≤ 1) ∧ (∀ n, |right n| ≤ 1) := by
  dsimp
  refine ⟨dividedPower_split _ a b, ?_, boxWeight_abs_le_one B b⟩
  intro n
  rw [smul_map, smul_eq_mul, abs_mul, abs_of_pos (factorial_ratio_pos a b)]
  exact mul_le_one₀ (factorial_ratio_le_one a b)
    (abs_nonneg _) (boxWeight_abs_le_one B a n)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def SupportedAt (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  ∀ n : ℕ, f n ≠ 0 → (n : ℝ) ≤ Q
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
def WellFactorable (f : ArithmeticFunction ℝ) (Q : ℝ) : Prop :=
  1 ≤ Q ∧ BoundedOne f ∧ SupportedAt f Q ∧
    ∀ Q₁ Q₂ : ℝ, 1 ≤ Q₁ → 1 ≤ Q₂ → Q₁ * Q₂ = Q →
      ∃ a b : ArithmeticFunction ℝ,
        BoundedOne a ∧ SupportedAt a Q₁ ∧
        BoundedOne b ∧ SupportedAt b Q₂ ∧ f = a * b
theorem supportedAt_mono {f : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hQR : Q ≤ R) : SupportedAt f R :=
  fun n hn => (hf n hn).trans hQR
theorem supportedAt_smul (r : ℝ) {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : SupportedAt f Q) : SupportedAt (r • f) Q := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem supportedAt_mul {f g : ArithmeticFunction ℝ} {Q R : ℝ}
    (hf : SupportedAt f Q) (hg : SupportedAt g R) (hQ : 0 ≤ Q) :
    SupportedAt (f * g) (Q * R) := by
  intro n hn
  by_contra h
  apply hn
  rw [mul_apply]
  apply Finset.sum_eq_zero
  intro d hd
  by_cases hfz : f d.1 = 0
  · simp [hfz]
  by_cases hgz : g d.2 = 0
  · simp [hgz]
  have heq : d.1 * d.2 = n := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hle : (n : ℝ) ≤ Q * R := by
    rw [← heq, Nat.cast_mul]
    exact mul_le_mul (hf d.1 hfz) (hg d.2 hgz) (Nat.cast_nonneg _) hQ
  exact (h hle).elim
theorem supportedAt_one : SupportedAt (1 : ArithmeticFunction ℝ) 1 := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn
theorem supportedAt_pow {f : ArithmeticFunction ℝ} {U : ℝ}
    (hf : SupportedAt f U) (hU : 0 ≤ U) (k : ℕ) :
    SupportedAt (f ^ k) (U ^ k) := by
  induction k with
  | zero => simpa using supportedAt_one
  | succ k ih =>
      simpa only [pow_succ] using supportedAt_mul ih hf (pow_nonneg hU k)
theorem primeBox_supportedAt (B : Finset ℕ) {U : ℝ}
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) :
    SupportedAt (primeBox B : ArithmeticFunction ℝ) U := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · exact hB n h.1 h.2
  · simp [primeBox_apply, h] at hn
theorem boxWeight_supportedAt (B : Finset ℕ) {U : ℝ} (hU : 0 ≤ U)
    (hB : ∀ p ∈ B, p.Prime → (p : ℝ) ≤ U) (k : ℕ) :
    SupportedAt (boxWeight B k) (U ^ k) :=
  supportedAt_smul _ (supportedAt_pow (primeBox_supportedAt B hB) hU k)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace TwinH2.Iwaniec
open MathlibNt.SieveTheory.LiLiuPrereqWF
noncomputable def toComplex (f : ArithmeticFunction ℝ) : ArithmeticFunction ℂ :=
  ⟨fun n => (f n : ℂ), by simp⟩
@[simp] theorem toComplex_apply (f : ArithmeticFunction ℝ) (n : ℕ) :
    toComplex f n = (f n : ℂ) := rfl
theorem toComplex_mul (f g : ArithmeticFunction ℝ) :
    toComplex (f * g) = toComplex f * toComplex g := by
  ext n
  change (((f * g) n : ℝ) : ℂ) = (toComplex f * toComplex g) n
  simp [ArithmeticFunction.mul_apply]
theorem toComplex_orderOne {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hb : BoundedOne f) (hs : SupportedAt f Q) :
    OrderOneAt Q (toComplex f) := by
  constructor
  · intro n hn
    have hz : f n = 0 := by
      by_contra h
      exact (not_le_of_gt hn) (hs n h)
    simp only [toComplex_apply, hz, Complex.ofReal_zero]
  · intro n
    simpa only [toComplex_apply, Complex.norm_real, Real.norm_eq_abs] using hb n
theorem toComplex_wellFactorable {f : ArithmeticFunction ℝ} {Q : ℝ}
    (hf : WellFactorable f Q) : WellFactorableOne Q (toComplex f) := by
  refine ⟨toComplex_orderOne hf.2.1 hf.2.2.1, ?_⟩
  intro A B hA hB hAB
  obtain ⟨a, b, ha, haA, hb, hbB, hab⟩ := hf.2.2.2 A B hA hB hAB.symm
  refine ⟨toComplex a, toComplex b, toComplex_orderOne ha haA,
    toComplex_orderOne hb hbB, ?_⟩
  rw [hab, toComplex_mul]
end TwinH2.Iwaniec
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem primeBox_pow_squarefree (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    (primeBox B ^ k) n = k.factorial := by
  induction k generalizing n with
  | zero =>
      have hn1 : n = 1 :=
        (cardFactors_eq_zero_iff_eq_zero_or_one.mp hk).resolve_left hn.ne_zero
      simp [hn1]
  | succ k ih =>
      have hcard : n.primeFactors.card = k + 1 := by
        calc
          n.primeFactors.card = n.primeFactorsList.length :=
            List.toFinset_card_of_nodup
              ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)
          _ = k + 1 := hk
      rw [pow_succ', primeBox_mul_apply]
      calc
        (∑ p ∈ n.primeFactors,
            if p ∈ B then (primeBox B ^ k) (n / p) else 0) =
          ∑ _p ∈ n.primeFactors, k.factorial := by
            apply Finset.sum_congr rfl
            intro p hp
            rw [if_pos (hB hp)]
            have hd : n / p ∣ n :=
              ⟨p, (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors hp)).symm⟩
            apply ih (fun x hx => hn x (dvd_trans hx hd))
              ((Nat.primeFactors_mono hd hn.ne_zero).trans hB)
            have hcount := cardFactors_div_prime_add_one hp
            omega
        _ = (k + 1) * k.factorial := by simp [hcard]
        _ = (k + 1).factorial := (Nat.factorial_succ k).symm
theorem boxWeight_squarefree_eq_one (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) (hB : n.primeFactors ⊆ B)
    (hk : cardFactors n = k) :
    boxWeight B k n = 1 := by
  rw [boxWeight_apply, primeBox_pow_squarefree B k hn hB hk]
  exact div_self (by exact_mod_cast Nat.factorial_ne_zero k)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
def PrimeSupported (B : Finset ℕ) (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n, f n ≠ 0 → n.primeFactors ⊆ B
theorem primeSupported_mono {B C : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hBC : B ⊆ C) : PrimeSupported C f :=
  fun n hn => (hf n hn).trans hBC
theorem primeSupported_smul {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (r : ℝ) : PrimeSupported B (r • f) := by
  intro n hn
  apply hf n
  intro hz
  exact hn (by simp [hz])
theorem primeSupported_one (B : Finset ℕ) :
    PrimeSupported B (1 : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n = 1
  · simp [h]
  · simp [h] at hn
private theorem argument_ne_zero {f : ArithmeticFunction ℝ} {n : ℕ} (hn : f n ≠ 0) :
    n ≠ 0 := by
  rintro rfl
  exact hn (by simp)
theorem primeSupported_mul {B C : Finset ℕ} {f g : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (hg : PrimeSupported C g) :
    PrimeSupported (B ∪ C) (f * g) := by
  intro n hn
  rw [mul_apply] at hn
  obtain ⟨d, hd, hfg⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hfg
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  rw [← heq, Nat.primeFactors_mul (argument_ne_zero hfd) (argument_ne_zero hgd)]
  exact Finset.union_subset_union (hf _ hfd) (hg _ hgd)
theorem separated_factorization_unique {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {d e : ℕ × ℕ} (hd : f d.1 * g d.2 ≠ 0) (he : f e.1 * g e.2 ≠ 0)
    (hprod : d.1 * d.2 = e.1 * e.2) : d = e := by
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hd
  obtain ⟨hfe, hge⟩ := mul_ne_zero_iff.mp he
  have hde := coprime_of_separated_primes hBC
    (argument_ne_zero hfd) (argument_ne_zero hge) (hf _ hfd) (hg _ hge)
  have hed := coprime_of_separated_primes hBC
    (argument_ne_zero hfe) (argument_ne_zero hgd) (hf _ hfe) (hg _ hgd)
  have hfirst : d.1 = e.1 := by
    apply Nat.dvd_antisymm
    · apply hde.dvd_of_dvd_mul_right
      rw [← hprod]
      exact dvd_mul_right _ _
    · apply hed.dvd_of_dvd_mul_right
      rw [hprod]
      exact dvd_mul_right _ _
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (argument_ne_zero hfd))
  simpa only [hfirst] using hprod
theorem boundedOne_mul_of_disjoint {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    (hfb : BoundedOne f) (hgb : BoundedOne g) : BoundedOne (f * g) := by
  intro n
  by_cases hz : (f * g) n = 0
  · simp [hz]
  have hsum : (∑ d ∈ n.divisorsAntidiagonal, f d.1 * g d.2) ≠ 0 := hz
  obtain ⟨d, hd, hfd⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum
  rw [mul_apply, Finset.sum_eq_single_of_mem d hd, abs_mul]
  · exact mul_le_one₀ (hfb _) (abs_nonneg _) (hgb _)
  · intro e he hed
    by_contra hfe
    apply hed
    apply separated_factorization_unique hBC hf hg hfe hfd
    exact (Nat.mem_divisorsAntidiagonal.mp he).1.trans
      (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
theorem primeBox_primeSupported (B : Finset ℕ) :
    PrimeSupported B (primeBox B : ArithmeticFunction ℝ) := by
  intro n hn
  by_cases h : n ∈ B ∧ n.Prime
  · rw [h.2.primeFactors]
    exact Finset.singleton_subset_iff.mpr h.1
  · simp [primeBox_apply, h] at hn
theorem primeSupported_pow {B : Finset ℕ} {f : ArithmeticFunction ℝ}
    (hf : PrimeSupported B f) (k : ℕ) : PrimeSupported B (f ^ k) := by
  induction k with
  | zero => simpa using primeSupported_one B
  | succ k ih =>
      simpa only [pow_succ, Finset.union_self] using primeSupported_mul ih hf
theorem boxWeight_primeSupported (B : Finset ℕ) (k : ℕ) :
    PrimeSupported B (boxWeight B k) :=
  primeSupported_smul (primeSupported_pow (primeBox_primeSupported B) k) _
theorem primeSupported_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i)) :
    PrimeSupported (s.biUnion B) (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => simpa using primeSupported_one ∅
  | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.biUnion_insert]
      apply primeSupported_mul (hf i (Finset.mem_insert_self i s))
      exact ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
theorem boundedOne_prod_of_pairwise_disjoint {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (f : ι → ArithmeticFunction ℝ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (hf : ∀ i ∈ s, PrimeSupported (B i) (f i))
    (hb : ∀ i ∈ s, BoundedOne (f i)) : BoundedOne (∏ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty =>
      intro n
      by_cases hn : n = 1 <;> simp [hn]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      rw [Finset.prod_insert hi]
      apply boundedOne_mul_of_disjoint his
        (hf i (Finset.mem_insert_self i s))
        (primeSupported_prod s B f (fun j hj => hf j (Finset.mem_insert_of_mem hj)))
        (hb i (Finset.mem_insert_self i s))
      exact ih hpair (fun j hj => hf j (Finset.mem_insert_of_mem hj))
        (fun j hj => hb j (Finset.mem_insert_of_mem hj))
noncomputable def boxProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, boxWeight (B i) (k i)
noncomputable def boxLeftProduct {ι : Type*} (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) : ArithmeticFunction ℝ :=
  ∏ i ∈ s, (((a i).factorial : ℝ) * (b i).factorial / (a i + b i).factorial) •
    boxWeight (B i) (a i)
theorem boxProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxProduct s B k) :=
  primeSupported_prod s B _ (fun i _ => boxWeight_primeSupported (B i) (k i))
theorem boxProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxProduct s B k) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => boxWeight_primeSupported (B i) (k i))
    (fun i _ => boxWeight_abs_le_one (B i) (k i))
theorem boxLeftProduct_primeSupported {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) :
    PrimeSupported (s.biUnion B) (boxLeftProduct s B a b) :=
  primeSupported_prod s B _
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
theorem boxLeftProduct_boundedOne {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j)) :
    BoundedOne (boxLeftProduct s B a b) :=
  boundedOne_prod_of_pairwise_disjoint s B _ hdisj
    (fun i _ => primeSupported_smul (boxWeight_primeSupported (B i) (a i)) _)
    (fun i _ => (boxWeight_bounded_split (B i) (a i) (b i)).2.1)
theorem boxProduct_split {ι : Type*} (s : Finset ι) (B : ι → Finset ℕ)
    (k a b : ι → ℕ) (hab : ∀ i ∈ s, a i + b i = k i) :
    boxProduct s B k = boxLeftProduct s B a b * boxProduct s B b := by
  unfold boxProduct boxLeftProduct
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro i hi
  rw [← hab i hi]
  exact (boxWeight_bounded_split (B i) (a i) (b i)).1
theorem smallWeight_boxProduct_bounded_split {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k a b : ι → ℕ)
    (hab : ∀ i ∈ s, a i + b i = k i)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (hψb : BoundedOne ψ) :
    ψ * boxProduct s B k = (ψ * boxLeftProduct s B a b) * boxProduct s B b ∧
      BoundedOne (ψ * boxLeftProduct s B a b) ∧ BoundedOne (boxProduct s B b) := by
  refine ⟨?_, ?_, boxProduct_boundedOne s B b hdisj⟩
  · rw [boxProduct_split s B k a b hab, mul_assoc]
  · exact boundedOne_mul_of_disjoint hsep hψ
      (boxLeftProduct_primeSupported s B a b) hψb
      (boxLeftProduct_boundedOne s B a b hdisj)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
theorem mul_apply_of_primeSupported {B C : Finset ℕ} (hBC : Disjoint B C)
    {f g : ArithmeticFunction ℝ} (hf : PrimeSupported B f) (hg : PrimeSupported C g)
    {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0)
    (hmB : m.primeFactors ⊆ B) (hnC : n.primeFactors ⊆ C) :
    (f * g) (m * n) = f m * g n := by
  rw [mul_apply]
  apply Finset.sum_eq_single_of_mem (m, n)
    (Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, mul_ne_zero hm hn⟩)
  intro d hd hne
  by_contra hterm
  obtain ⟨hfd, hgd⟩ := mul_ne_zero_iff.mp hterm
  have hd0 : d.1 ≠ 0 := by
    rintro h
    exact hfd (by simp [h])
  have hd1 : d.2 ≠ 0 := by
    rintro h
    exact hgd (by simp [h])
  have heq := (Nat.mem_divisorsAntidiagonal.mp hd).1
  have hdn := coprime_of_separated_primes hBC hd0 hn (hf _ hfd) hnC
  have hmd := coprime_of_separated_primes hBC hm hd1 hmB (hg _ hgd)
  have hfirst : d.1 = m := by
    apply Nat.dvd_antisymm
    · apply hdn.dvd_of_dvd_mul_right
      rw [← heq]
      exact dvd_mul_right _ _
    · apply hmd.dvd_of_dvd_mul_right
      rw [heq]
      exact dvd_mul_right _ _
  apply hne
  apply Prod.ext hfirst
  apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm)
  simpa only [hfirst] using heq
theorem boxWeight_squarefree_eq_indicator (B : Finset ℕ) (k : ℕ) {n : ℕ}
    (hn : Squarefree n) :
    boxWeight B k n = if n.primeFactors ⊆ B ∧ n.primeFactors.card = k then 1 else 0 := by
  have hcard : cardFactors n = n.primeFactors.card := by
    exact (List.toFinset_card_of_nodup
      ((Nat.squarefree_iff_nodup_primeFactorsList hn.ne_zero).mp hn)).symm
  by_cases hB : n.primeFactors ⊆ B
  · by_cases hk : n.primeFactors.card = k
    · rw [if_pos ⟨hB, hk⟩]
      exact boxWeight_squarefree_eq_one B k hn hB (hcard.trans hk)
    · rw [if_neg (fun h => hk h.2), boxWeight_apply,
        primeBox_pow_eq_zero_of_cardFactors_ne B k n (by simpa [hcard] using hk)]
      simp
  · rw [if_neg (fun h => hB h.1)]
    by_contra hne
    exact hB (boxWeight_primeSupported B k n hne)
private theorem squarefree_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Squarefree (P.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime
    (fun p hp q hq hpq => ?_) (fun p hp => (hP p hp).squarefree)
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq)
private theorem split_prime_product (P B : Finset ℕ) :
    (P ∩ B).prod id * (P \ B).prod id = P.prod id := by
  rw [← Finset.prod_union]
  · congr 1
    ext p
    simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
    tauto
  · exact Finset.disjoint_left.mpr
      (fun p hp hq => (Finset.mem_sdiff.mp hq).2 (Finset.mem_inter.mp hp).2)
private theorem boxProduct_primeProduct_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (hsub : P ⊆ s.biUnion B) :
    boxProduct s B k (P.prod id) =
      if ∀ i ∈ s, (P ∩ B i).card = k i then 1 else 0 := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
      have hP0 : P = ∅ := Finset.subset_empty.mp (by simpa using hsub)
      simp [boxProduct, hP0]
  | @insert i s hi ih =>
      have hpair : ∀ ⦃j⦄, j ∈ s → ∀ ⦃l⦄, l ∈ s → j ≠ l → Disjoint (B j) (B l) :=
        fun _ hj _ hl hjl =>
          hdisj (Finset.mem_insert_of_mem hj) (Finset.mem_insert_of_mem hl) hjl
      have his : Disjoint (B i) (s.biUnion B) := by
        simp only [Finset.disjoint_biUnion_right]
        intro j hj
        exact hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
          (by intro heq; exact hi (heq ▸ hj))
      have hPL : ∀ p ∈ P ∩ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_inter.mp hp).1
      have hPR : ∀ p ∈ P \ B i, p.Prime :=
        fun p hp => hP p (Finset.mem_sdiff.mp hp).1
      have hRsub : P \ B i ⊆ s.biUnion B := by
        intro p hp
        have hm := hsub (Finset.mem_sdiff.mp hp).1
        rw [Finset.biUnion_insert, Finset.mem_union] at hm
        exact hm.resolve_left (Finset.mem_sdiff.mp hp).2
      have hpfL : ((P ∩ B i).prod id).primeFactors = P ∩ B i :=
        Nat.primeFactors_prod hPL
      have hpfR : ((P \ B i).prod id).primeFactors = P \ B i :=
        Nat.primeFactors_prod hPR
      have hcounts : (∀ j ∈ s, ((P \ B i) ∩ B j).card = k j) ↔
          ∀ j ∈ s, (P ∩ B j).card = k j := by
        have hsets : ∀ j ∈ s, (P \ B i) ∩ B j = P ∩ B j := by
          intro j hj
          have hd := Finset.disjoint_left.mp
            (hdisj (Finset.mem_insert_self i s) (Finset.mem_insert_of_mem hj)
              (by intro heq; exact hi (heq ▸ hj)))
          ext p
          simp only [Finset.mem_inter, Finset.mem_sdiff]
          constructor
          · exact fun h => ⟨h.1.1, h.2⟩
          · exact fun h => ⟨⟨h.1, fun hp => hd hp h.2⟩, h.2⟩
        exact ⟨fun h j hj => (hsets j hj) ▸ h j hj,
          fun h j hj => (hsets j hj).symm ▸ h j hj⟩
      have hprod : boxProduct (insert i s) B k = boxWeight (B i) (k i) * boxProduct s B k := by
        simp only [boxProduct, Finset.prod_insert hi]
      rw [hprod, ← split_prime_product P (B i),
        mul_apply_of_primeSupported his (boxWeight_primeSupported (B i) (k i))
          (boxProduct_primeSupported s B k)
          (squarefree_prime_product _ hPL).ne_zero (squarefree_prime_product _ hPR).ne_zero
          (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B i ⊆ B i))
          (by simpa only [hpfR] using hRsub),
        boxWeight_squarefree_eq_indicator (B i) (k i) (squarefree_prime_product _ hPL),
        ih hpair (P \ B i) hPR hRsub]
      simp only [hpfL, Finset.inter_subset_right, true_and, hcounts,
        Finset.forall_mem_insert]
      split_ifs <;> simp_all
theorem boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    boxProduct s B k (P.prod id) =
      if P ⊆ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i) then 1 else 0 := by
  by_cases hsub : P ⊆ s.biUnion B
  · simpa only [hsub, true_and] using
      boxProduct_primeProduct_of_subset s B k hdisj P hP hsub
  · rw [if_neg (fun h => hsub h.1)]
    by_contra hne
    have hs := boxProduct_primeSupported s B k (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)
theorem smallWeight_boxProduct_primeProduct_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (ψ * boxProduct s B k) (P.prod id) =
      if P ⊆ B₀ ∪ s.biUnion B ∧ (∀ i ∈ s, (P ∩ B i).card = k i)
      then ψ ((P ∩ B₀).prod id) else 0 := by
  by_cases hsub : P ⊆ B₀ ∪ s.biUnion B
  · have hPL : ∀ p ∈ P ∩ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_inter.mp hp).1
    have hPR : ∀ p ∈ P \ B₀, p.Prime :=
      fun p hp => hP p (Finset.mem_sdiff.mp hp).1
    have hRsub : P \ B₀ ⊆ s.biUnion B := by
      intro p hp
      exact (Finset.mem_union.mp (hsub (Finset.mem_sdiff.mp hp).1)).resolve_left
        (Finset.mem_sdiff.mp hp).2
    have hpfL : ((P ∩ B₀).prod id).primeFactors = P ∩ B₀ :=
      Nat.primeFactors_prod hPL
    have hpfR : ((P \ B₀).prod id).primeFactors = P \ B₀ :=
      Nat.primeFactors_prod hPR
    have hcounts : (∀ i ∈ s, ((P \ B₀) ∩ B i).card = k i) ↔
        ∀ i ∈ s, (P ∩ B i).card = k i := by
      have hsets : ∀ i ∈ s, (P \ B₀) ∩ B i = P ∩ B i := by
        intro i hi
        ext p
        simp only [Finset.mem_inter, Finset.mem_sdiff]
        constructor
        · exact fun h => ⟨h.1.1, h.2⟩
        · exact fun h => ⟨⟨h.1, fun hp => Finset.disjoint_left.mp hsep hp
            (Finset.mem_biUnion.mpr ⟨i, hi, h.2⟩)⟩, h.2⟩
      exact ⟨fun h i hi => (hsets i hi) ▸ h i hi,
        fun h i hi => (hsets i hi).symm ▸ h i hi⟩
    rw [← split_prime_product P B₀,
      mul_apply_of_primeSupported hsep hψ (boxProduct_primeSupported s B k)
        (squarefree_prime_product _ hPL).ne_zero (squarefree_prime_product _ hPR).ne_zero
        (by simpa only [hpfL] using (Finset.inter_subset_right : P ∩ B₀ ⊆ B₀))
        (by simpa only [hpfR] using hRsub),
      boxProduct_primeProduct_eq_indicator s B k hdisj (P \ B₀) hPR]
    simp only [hsub, hRsub, true_and, hcounts]
    split_ifs <;> simp
  · rw [if_neg (fun h => hsub h.1)]
    by_contra hne
    have hs := primeSupported_mul hψ (boxProduct_primeSupported s B k) (P.prod id) hne
    exact hsub (by simpa only [id_eq, Nat.primeFactors_prod hP] using hs)
theorem smallWeight_boxProduct_squarefree_eq_indicator {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (B : ι → Finset ℕ) (k : ι → ℕ)
    (hdisj : ∀ ⦃i⦄, i ∈ s → ∀ ⦃j⦄, j ∈ s → i ≠ j → Disjoint (B i) (B j))
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ)
    (hsep : Disjoint B₀ (s.biUnion B)) (hψ : PrimeSupported B₀ ψ)
    {n : ℕ} (hn : Squarefree n) :
    (ψ * boxProduct s B k) n =
      if n.primeFactors ⊆ B₀ ∪ s.biUnion B ∧
        (∀ i ∈ s, (n.primeFactors ∩ B i).card = k i)
      then ψ ((n.primeFactors ∩ B₀).prod id) else 0 := by
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hn] using
    smallWeight_boxProduct_primeProduct_eq_indicator s B k hdisj B₀ ψ hsep hψ
      n.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def IsUpperMoebiusOn (P : ℕ) (muPlus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, muPlus d
def IsLowerMoebiusOn (P : ℕ) (muMinus : ℕ → ℝ) : Prop :=
  ∀ n : ℕ, n ∣ P →
    ∑ d ∈ n.divisors, muMinus d ≤ if n = 1 then 1 else 0
def LowerRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def LowerRosserAdmissible (D d : ℕ) : Prop :=
  LowerRosserAdmissibleSet D d.primeFactors
noncomputable def lowerRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ LowerRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
private theorem lowerRosserAdmissibleSet_insert_min_of_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : LowerRosserAdmissibleSet D s)
    (heven : Even s.card) :
    LowerRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    rw [hfilter, Finset.card_insert_of_notMem hqs, Nat.even_add_one] at hcard
    exact (hcard heven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem lowerRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D (insert q s)) :
    LowerRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : LowerRosserAdmissibleSet D s) (heven : Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using heven)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
private theorem lowerRosserSetWeight_pair_nonpos
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    lowerRosserSetWeight D s + lowerRosserSetWeight D (insert q s) ≤ 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases heven : Even s.card
  · have hodd : ¬Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact not_not_intro heven
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · have hins :
          (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_lowerRosserAdmissibleSet_even
            hqs hqprime hqD hqmin hbase.2 heven,
          lowerRosserAdmissibleSet_insert_min_of_even
            hqs hqmin hbase.2 heven⟩
      unfold lowerRosserSetWeight
      rw [if_pos hbase, if_pos hins, if_pos heven, if_neg hodd]
      norm_num
    · unfold lowerRosserSetWeight
      rw [if_neg hbase]
      split <;> norm_num
  · have hinsEven : Even (insert q s).card := by
      rw [hcard, Nat.even_add_one]
      exact heven
    have hback :
        (insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s) →
          s.prod id < D ∧ LowerRosserAdmissibleSet D s := by
      intro hins
      refine ⟨?_, lowerRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    by_cases hbase :
        s.prod id < D ∧ LowerRosserAdmissibleSet D s
    · unfold lowerRosserSetWeight
      rw [if_pos hbase, if_neg heven]
      split <;> norm_num
    · have hins :
          ¬((insert q s).prod id < D ∧
            LowerRosserAdmissibleSet D (insert q s)) :=
        fun h ↦ hbase (hback h)
      unfold lowerRosserSetWeight
      rw [if_neg hbase, if_neg hins]
      norm_num
private theorem sum_lowerRosserSetWeight_nonpos
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    ∑ s ∈ S.powerset, lowerRosserSetWeight D s ≤ 0 := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  rw [← hST, Finset.sum_powerset_insert hqT, ← Finset.sum_add_distrib]
  apply Finset.sum_nonpos
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply lowerRosserSetWeight_pair_nonpos hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
noncomputable def lowerRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ LowerRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem lowerRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    lowerRosserWeight P D (s.prod id) = lowerRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold lowerRosserWeight lowerRosserSetWeight LowerRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
def IsLowerRosserCertificate (P D : ℕ) : Prop :=
  IsLowerMoebiusOn P (lowerRosserWeight P D)
theorem lowerRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsLowerRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp only [Nat.primeFactors_one, Finset.powerset_empty,
      Finset.sum_singleton, Finset.prod_empty]
    unfold lowerRosserWeight
    split <;> norm_num
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      ∑ s ∈ n.primeFactors.powerset, lowerRosserWeight P D (s.prod id) =
          ∑ s ∈ n.primeFactors.powerset, lowerRosserSetWeight D s := by
        apply Finset.sum_congr rfl
        intro s hs
        exact lowerRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
      _ ≤ 0 := sum_lowerRosserSetWeight_nonpos hnFactors
        (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
        (fun p hp ↦ hD p (hsub hp))
theorem lowerRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsLowerRosserCertificate P D) (hn : n ∣ P) :
    ∑ d ∈ n.divisors, lowerRosserWeight P D d ≤ if n = 1 then 1 else 0 :=
  hcert n hn
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
def UpperRosserAdmissibleSet (D : ℕ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (s.filter (fun q => p ≤ q)).prod id * p ^ 2 < D
def UpperRosserAdmissible (D d : ℕ) : Prop :=
  UpperRosserAdmissibleSet D d.primeFactors
noncomputable def upperRosserSetWeight (D : ℕ) (s : Finset ℕ) : ℝ :=
  if s.prod id < D ∧ UpperRosserAdmissibleSet D s then
    if Even s.card then 1 else -1
  else 0
def UpperRosserBoundarySet (D q : ℕ) (s : Finset ℕ) : Prop :=
  Even s.card ∧
    s.prod id < D ∧ UpperRosserAdmissibleSet D s ∧
    ¬((insert q s).prod id < D ∧
      UpperRosserAdmissibleSet D (insert q s))
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
private theorem upperRosserAdmissibleSet_insert_min_of_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p) (hs : UpperRosserAdmissibleSet D s)
    (hodd : ¬Even s.card) :
    UpperRosserAdmissibleSet D (insert q s) := by
  intro p hp hcard
  obtain hp_eq | hp_s := Finset.mem_insert.mp hp
  · subst p
    have hfilter : (insert q s).filter (fun r ↦ q ≤ r) = insert q s :=
      Finset.filter_eq_self.mpr fun r hr ↦ by
        obtain rfl | hr_s := Finset.mem_insert.mp hr
        · exact le_rfl
        · exact hqmin r hr_s
    have hinsEven : Even (insert q s).card := by
      rw [Finset.card_insert_of_notMem hqs, Nat.even_add_one]
      exact hodd
    rw [hfilter] at hcard
    exact (hcard hinsEven).elim
  · have hpq : ¬p ≤ q := by
      rw [not_le]
      exact lt_of_le_of_ne (hqmin p hp_s) (Ne.symm fun h ↦ hqs (h ▸ hp_s))
    have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
        s.filter (fun r ↦ p ≤ r) := by
      simp [Finset.filter_insert, hpq]
    rw [hfilter] at hcard ⊢
    exact hs p hp_s hcard
private theorem upperRosserAdmissibleSet_of_insert_min
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s)
    (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D (insert q s)) :
    UpperRosserAdmissibleSet D s := by
  intro p hp hcard
  have hpq : ¬p ≤ q := by
    rw [not_le]
    exact lt_of_le_of_ne (hqmin p hp) (Ne.symm fun h ↦ hqs (h ▸ hp))
  have hfilter : (insert q s).filter (fun r ↦ p ≤ r) =
      s.filter (fun r ↦ p ≤ r) := by
    simp [Finset.filter_insert, hpq]
  rw [← hfilter] at hcard ⊢
  exact hs p (Finset.mem_insert_of_mem hp) hcard
private theorem prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p)
    (hs : UpperRosserAdmissibleSet D s) (hodd : ¬Even s.card) :
    (insert q s).prod id < D := by
  by_cases hs0 : s = ∅
  · subst s
    simpa using hqD
  · have hsne : s.Nonempty := Finset.nonempty_iff_ne_empty.mpr hs0
    let p := s.min' hsne
    have hp : p ∈ s := Finset.min'_mem s hsne
    have hpmin : ∀ r ∈ s, p ≤ r := fun r hr ↦ Finset.min'_le s r hr
    have hfilter : s.filter (fun r ↦ p ≤ r) = s :=
      Finset.filter_eq_self.mpr hpmin
    have htest := hs p hp (by simpa [hfilter] using hodd)
    rw [hfilter] at htest
    have hqp2 : q ≤ p ^ 2 := by
      calc
        q ≤ p := hqmin p hp
        _ ≤ p * p := Nat.le_mul_of_pos_right p
          (lt_of_lt_of_le hqprime.pos (hqmin p hp))
        _ = p ^ 2 := by ring
    rw [Finset.prod_insert hqs]
    exact lt_of_le_of_lt (by
      simpa [mul_comm] using Nat.mul_le_mul_right (s.prod id) hqp2) htest
theorem upperRosserSetWeight_pair_eq_euler_add_boundary
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) (nuq : ℝ) :
    upperRosserSetWeight D s +
        nuq * upperRosserSetWeight D (insert q s) =
      (1 - nuq) * upperRosserSetWeight D s +
        if UpperRosserBoundarySet D q s then nuq else 0 := by
  have hcard : (insert q s).card = s.card + 1 :=
    Finset.card_insert_of_notMem hqs
  by_cases hbase :
      s.prod id < D ∧ UpperRosserAdmissibleSet D s
  · by_cases heven : Even s.card
    · have hodd : ¬Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact not_not_intro heven
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      by_cases hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s)
      · have hinsD : (∏ p ∈ insert q s, p) < D := by
          simpa only [id_eq] using hins.1
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hinsD, hins.2, hodd]
        ring
      · have hins' :
            ¬((∏ p ∈ insert q s, p) < D ∧
              UpperRosserAdmissibleSet D (insert q s)) := by
          simpa only [id_eq] using hins
        simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
          heven, hins']
    · have hinsEven : Even (insert q s).card := by
        rw [hcard, Nat.even_add_one]
        exact heven
      have hins :
          (insert q s).prod id < D ∧
            UpperRosserAdmissibleSet D (insert q s) :=
        ⟨prod_insert_min_lt_of_upperRosserAdmissibleSet_odd
            hqs hqprime hqD hqmin hbase.2 heven,
          upperRosserAdmissibleSet_insert_min_of_odd
            hqs hqmin hbase.2 heven⟩
      have hsD : (∏ p ∈ s, p) < D := by
        simpa only [id_eq] using hbase.1
      have hinsD : (∏ p ∈ insert q s, p) < D := by
        simpa only [id_eq] using hins.1
      simp [upperRosserSetWeight, UpperRosserBoundarySet, hsD, hbase.2,
        heven, hinsD, hins.2, hinsEven]
      ring
  · have hins :
        ¬((insert q s).prod id < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      intro hins
      apply hbase
      refine ⟨?_, upperRosserAdmissibleSet_of_insert_min hqs hqmin hins.2⟩
      exact lt_of_le_of_lt (by
        rw [Finset.prod_insert hqs]
        exact Nat.le_mul_of_pos_left (s.prod id) hqprime.pos) hins.1
    have hbase' :
        ¬((∏ p ∈ s, p) < D ∧ UpperRosserAdmissibleSet D s) := by
      simpa only [id_eq] using hbase
    have hins' :
        ¬((∏ p ∈ insert q s, p) < D ∧
          UpperRosserAdmissibleSet D (insert q s)) := by
      simpa only [id_eq] using hins
    simp [upperRosserSetWeight, UpperRosserBoundarySet, hbase', hins']
private theorem upperRosserSetWeight_pair_nonneg
    {D q : ℕ} {s : Finset ℕ} (hqs : q ∉ s) (hqprime : q.Prime)
    (hqD : q < D) (hqmin : ∀ p ∈ s, q ≤ p) :
    0 ≤ upperRosserSetWeight D s + upperRosserSetWeight D (insert q s) := by
  have hpair := upperRosserSetWeight_pair_eq_euler_add_boundary
    hqs hqprime hqD hqmin (1 : ℝ)
  simp only [one_mul, sub_self, zero_mul, zero_add] at hpair
  rw [hpair]
  split_ifs <;> norm_num
private theorem sum_upperRosserSetWeight_nonneg
    {D : ℕ} {S : Finset ℕ} (hS : S.Nonempty)
    (hprime : ∀ p ∈ S, p.Prime) (hD : ∀ p ∈ S, p < D) :
    0 ≤ ∑ s ∈ S.powerset, upperRosserSetWeight D s := by
  let q := S.min' hS
  let T := S.erase q
  have hqS : q ∈ S := Finset.min'_mem S hS
  have hqT : q ∉ T := by simp [T]
  have hST : insert q T = S := Finset.insert_erase hqS
  have hdis : Disjoint T.powerset (T.powerset.image (insert q)) := by
    rw [Finset.disjoint_left]
    intro s hs hsi
    have hqnot : q ∉ s :=
      fun hqs ↦ hqT (Finset.mem_powerset.mp hs hqs)
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hsi
    exact hqnot (Finset.mem_insert_self q u)
  have hinj :
      Set.InjOn (insert q) (↑T.powerset : Set (Finset ℕ)) := by
    intro s hs u hu hsu
    have hqs : q ∉ s :=
      fun h ↦ hqT (Finset.mem_powerset.mp hs h)
    have hqu : q ∉ u :=
      fun h ↦ hqT (Finset.mem_powerset.mp hu h)
    have heq := congrArg (fun v : Finset ℕ ↦ v.erase q) hsu
    simpa [Finset.erase_insert, hqs, hqu] using heq
  rw [← hST, Finset.powerset_insert, Finset.sum_union hdis,
    Finset.sum_image hinj, ← Finset.sum_add_distrib]
  apply Finset.sum_nonneg
  intro s hs
  have hsubT : s ⊆ T := Finset.mem_powerset.mp hs
  have hqs : q ∉ s := fun h ↦ hqT (hsubT h)
  apply upperRosserSetWeight_pair_nonneg hqs (hprime q hqS) (hD q hqS)
  intro p hp
  exact Finset.min'_le S p (Finset.erase_subset q S (hsubT hp))
noncomputable def upperRosserWeight (P D d : ℕ) : ℝ :=
  if d ∈ P.divisors ∧ d < D ∧ UpperRosserAdmissible D d then
    if Even d.primeFactors.card then 1 else -1
  else 0
private theorem upperRosserWeight_prod_eq_setWeight {P D : ℕ}
    (hP : Squarefree P) {s : Finset ℕ} (hsub : s ⊆ P.primeFactors) :
    upperRosserWeight P D (s.prod id) = upperRosserSetWeight D s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ P.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hP.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hP]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s P.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  unfold upperRosserWeight upperRosserSetWeight UpperRosserAdmissible
  rw [hpf]
  simp only [hdiv, true_and]
def IsUpperRosserCertificate (P D : ℕ) : Prop :=
  IsUpperMoebiusOn P (upperRosserWeight P D)
theorem upperRosserWeight_certificate {P D : ℕ} (hP : Squarefree P)
    (hP0 : P ≠ 0) (hD1 : 1 < D) (hD : ∀ p ∈ P.primeFactors, p < D) :
    IsUpperRosserCertificate P D := by
  intro n hn
  have hnSquarefree : Squarefree n := Squarefree.squarefree_of_dvd hn hP
  rw [Internal.sum_divisors_eq_sum_primeFactors_powerset hnSquarefree]
  by_cases hn1 : n = 1
  · subst n
    simp [upperRosserWeight, UpperRosserAdmissible,
      UpperRosserAdmissibleSet, hP0, hD1]
  · rw [if_neg hn1]
    have hnFactors : n.primeFactors.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rcases Nat.primeFactors_eq_empty.mp hempty with hn0 | hn_one
      · exact hnSquarefree.ne_zero hn0
      · exact hn1 hn_one
    have hsub : n.primeFactors ⊆ P.primeFactors :=
      Nat.primeFactors_mono hn hP0
    calc
      0 ≤ ∑ s ∈ n.primeFactors.powerset, upperRosserSetWeight D s :=
        sum_upperRosserSetWeight_nonneg hnFactors
          (fun p hp ↦ Nat.prime_of_mem_primeFactors hp)
          (fun p hp ↦ hD p (hsub hp))
      _ = ∑ s ∈ n.primeFactors.powerset,
          upperRosserWeight P D (s.prod id) := by
        apply Finset.sum_congr rfl
        intro s hs
        symm
        exact upperRosserWeight_prod_eq_setWeight hP
          ((Finset.mem_powerset.mp hs).trans hsub)
theorem upperRosserWeight_divisor_sum {P D n : ℕ}
    (hcert : IsUpperRosserCertificate P D) (hn : n ∣ P) :
    (if n = 1 then 1 else 0) ≤
      ∑ d ∈ n.divisors, upperRosserWeight P D d :=
  hcert n hn
end MathlibNt.SieveTheory.LinearSieve
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
open LiLiuPrereqWFBoxAllocation
variable {ι : Type*}
def CubicPrefixBound (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop :=
  ∀ (i : ℕ) (hi : i < input.length),
    i % 2 = (if upper then 0 else 1) →
      ((input.take i).map b).prod * b input[i] ^ 3 < D
structure Admissible (upper : Bool) (b : ι → ℝ) (D : ℝ) (input : List ι) : Prop where
  one_le : ∀ a ∈ input, 1 ≤ b a
  decreasing : ∀ (i j : ℕ) (hi : i < input.length) (hj : j < input.length),
    i ≤ j → b input[j] ≤ b input[i]
  head_lt_sqrt : ∀ (h : 0 < input.length), b input[0] < Real.sqrt D
  cubic : CubicPrefixBound upper b D input
variable {upper : Bool} {b : ι → ℝ} {D : ℝ} {input : List ι}
theorem head_lt_sqrt_iff_sq_lt (hone : ∀ a ∈ input, 1 ≤ b a)
    (h : 0 < input.length) :
    b input[0] < Real.sqrt D ↔ b input[0] ^ 2 < D :=
  Real.lt_sqrt (le_trans (by norm_num) (hone _ (List.getElem_mem h)))
theorem Admissible.head_sq_lt (h : Admissible upper b D input)
    (hinput : 0 < input.length) : b input[0] ^ 2 < D :=
  (head_lt_sqrt_iff_sq_lt h.one_le hinput).mp (h.head_lt_sqrt hinput)
theorem Admissible.prefix_prod_nonneg (h : Admissible upper b D input) (i : ℕ) :
    0 ≤ ((input.take i).map b).prod := by
  apply List.prod_nonneg
  intro x hx
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx
  exact le_trans (by norm_num) (h.one_le a (List.mem_of_mem_take ha))
theorem Admissible.prefix_square_lt (h : Admissible upper b D input)
    (i : ℕ) (hi : i < input.length) :
    ((input.take i).map b).prod * b input[i] ^ 2 < D := by
  by_cases hpar : i % 2 = (if upper then 0 else 1)
  · have hone := h.one_le _ (List.getElem_mem hi)
    exact lt_of_le_of_lt
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hone (by omega))
        (h.prefix_prod_nonneg i))
      (h.cubic i hi hpar)
  · cases i with
    | zero => simpa using h.head_sq_lt hi
    | succ j =>
        have hj : j < input.length := by omega
        have hprev : j % 2 = (if upper then 0 else 1) := by
          cases upper <;> simp_all <;> omega
        have hcur0 : 0 ≤ b input[j + 1] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hi))
        have hprev0 : 0 ≤ b input[j] :=
          le_trans (by norm_num) (h.one_le _ (List.getElem_mem hj))
        have hsq : b input[j + 1] ^ 2 ≤ b input[j] ^ 2 :=
          (sq_le_sq₀ hcur0 hprev0).mpr (h.decreasing j (j + 1) hj hi (by omega))
        calc
          ((input.take (j + 1)).map b).prod * b input[j + 1] ^ 2 =
              (((input.take j).map b).prod * b input[j]) * b input[j + 1] ^ 2 := by
            rw [List.take_succ_eq_append_getElem hj]
            simp only [List.map_append, List.map_singleton, List.prod_append,
              List.prod_singleton]
          _ ≤ (((input.take j).map b).prod * b input[j]) * b input[j] ^ 2 :=
            mul_le_mul_of_nonneg_left hsq
              (mul_nonneg (h.prefix_prod_nonneg j) hprev0)
          _ = ((input.take j).map b).prod * b input[j] ^ 3 := by ring
          _ < D := h.cubic j hj hprev
theorem Admissible.prefixSquareBound (h : Admissible upper b D input) :
    PrefixSquareBound b D input :=
  fun i hi => (h.prefix_square_lt i hi).le
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
theorem supportedAt_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ArithmeticFunction ℝ) (U : ι → ℝ)
    (hf : ∀ i ∈ s, SupportedAt (f i) (U i)) (hU : ∀ i ∈ s, 0 ≤ U i) :
    SupportedAt (∏ i ∈ s, f i) (∏ i ∈ s, U i) := by
  induction s using Finset.induction_on with
  | empty => simpa using supportedAt_one
  | @insert i s hi ih =>
      simp only [Finset.prod_insert hi]
      exact supportedAt_mul (hf i (Finset.mem_insert_self i s))
        (ih (fun j hj => hf j (Finset.mem_insert_of_mem hj))
          (fun j hj => hU j (Finset.mem_insert_of_mem hj)))
        (hU i (Finset.mem_insert_self i s))
theorem boxProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (k : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxProduct s B k) (∏ i ∈ s, U i ^ k i) :=
  supportedAt_prod s _ _ (fun i hi => boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _)
    (fun i hi => pow_nonneg (hU i hi) _)
theorem boxLeftProduct_supportedAt {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (B : ι → Finset ℕ) (a b : ι → ℕ) (U : ι → ℝ)
    (hU : ∀ i ∈ s, 0 ≤ U i)
    (hB : ∀ i ∈ s, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i) :
    SupportedAt (boxLeftProduct s B a b) (∏ i ∈ s, U i ^ a i) :=
  supportedAt_prod s _ _
    (fun i hi => supportedAt_smul _
      (boxWeight_supportedAt (B i) (hU i hi) (hB i hi) _))
    (fun i hi => pow_nonneg (hU i hi) _)
theorem prod_pow_list_count_of_subset {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (l : List ι) (U : ι → ℝ) (hl : l.toFinset ⊆ s) :
    (∏ i ∈ s, U i ^ l.count i) = (l.map U).prod := by
  rw [Finset.prod_list_map_count]
  symm
  apply Finset.prod_subset hl
  intro i _ hi
  have hni : i ∉ l := fun h => hi (List.mem_toFinset.mpr h)
  simp [List.count_eq_zero.mpr hni]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFBoxAllocation
open LiLiuPrereqWFAdmissibility
theorem prefixSquareBound_rpow {ι : Type*} (input : List ι) (b : ι → ℝ)
    {D t : ℝ} (hb : ∀ i ∈ input, 0 ≤ b i) (ht : 0 ≤ t)
    (hprefix : PrefixSquareBound b D input) :
    PrefixSquareBound (fun i => b i ^ t) (D ^ t) input := by
  intro i hi
  have hbi := hb _ (List.getElem_mem hi)
  have hp : 0 ≤ ((input.take i).map b).prod := by
    apply List.prod_nonneg
    intro x hx
    obtain ⟨j, hj, rfl⟩ := List.mem_map.mp hx
    exact hb j (List.mem_of_mem_take hj)
  have hpow : (b input[i] ^ t) ^ 2 = (b input[i] ^ 2) ^ t := by
    rw [← Real.rpow_natCast (b input[i] ^ t) 2, ← Real.rpow_mul hbi,
      mul_comm t, Real.rpow_natCast_mul hbi]
  change ((input.take i).map (fun j => b j ^ t)).prod *
    (b input[i] ^ t) ^ 2 ≤ D ^ t
  rw [Real.list_prod_map_rpow' _ b (fun j hj => hb j (List.mem_of_mem_take hj)), hpow,
    ← Real.mul_rpow hp (sq_nonneg _)]
  exact Real.rpow_le_rpow (mul_nonneg hp (sq_nonneg _)) (hprefix i hi) ht
theorem admissible_dilated_prefix {ι : Type*} {upper : Bool} {input : List ι}
    {b : ι → ℝ} {D θ : ℝ} (h : Admissible upper b D input) (hθ : 0 ≤ θ) :
    PrefixSquareBound (fun i => b i ^ (1 + θ)) (D ^ (1 + θ)) input :=
  prefixSquareBound_rpow input b (fun i hi => (h.one_le i hi).trans' zero_le_one)
    (by linarith) h.prefixSquareBound
theorem list_smallWeight_boxProduct_factors {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S M N : ℝ}
    (hS : 0 ≤ S) (hM : 1 ≤ M) (hN : 1 ≤ N)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U (M * N) input) :
    ∃ f g : ArithmeticFunction ℝ,
      BoundedOne f ∧ SupportedAt f (S * M) ∧ BoundedOne g ∧ SupportedAt g N ∧
      ψ * boxProduct input.toFinset B input.count = f * g := by
  obtain ⟨left, right, hpart, hleft, hright⟩ :=
    exists_boxPartition_of_prefixSquareBound U hM hN input hprefix
  have hleftsub : left.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.1.subset (List.mem_toFinset.mp hi))
  have hrightsub : right.toFinset ⊆ input.toFinset := by
    intro i hi
    exact List.mem_toFinset.mpr (hpart.sublists.2.subset (List.mem_toFinset.mp hi))
  have hcounts : ∀ i ∈ input.toFinset, left.count i + right.count i = input.count i := by
    intro i _
    simpa only [List.count_append] using hpart.perm.count_eq i
  obtain ⟨heq, hfb, hgb⟩ := smallWeight_boxProduct_bounded_split
    input.toFinset B input.count left.count right.count hcounts hdisj B₀ ψ hsep hψ hψb
  refine ⟨_, _, hfb, ?_, hgb, ?_, heq⟩
  · apply supportedAt_mul hψs _ hS
    apply supportedAt_mono (boxLeftProduct_supportedAt _ _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ left U hleftsub]
    exact hleft
  · apply supportedAt_mono (boxProduct_supportedAt _ _ _ U hU hB)
    rw [prod_pow_list_count_of_subset _ right U hrightsub]
    exact hright
theorem small_level_le_large_factor {S T A B : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T) (hA : 1 ≤ A) (hBA : B ≤ A)
    (hsplit : A * B = S * T) : S ≤ A := by
  by_contra h
  have hAS : A < S := lt_of_not_ge h
  have hAA : A * B ≤ A * A :=
    mul_le_mul_of_nonneg_left hBA (le_trans zero_le_one hA)
  have hSS : S * S ≤ S * T :=
    mul_le_mul_of_nonneg_left hST (le_trans zero_le_one hS)
  nlinarith
theorem list_smallWeight_boxProduct_wellFactorable {ι : Type*} [DecidableEq ι]
    (input : List ι) (B : ι → Finset ℕ) (U : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {S T : ℝ}
    (hS : 1 ≤ S) (hST : S ≤ T)
    (hU : ∀ i ∈ input.toFinset, 0 ≤ U i)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ U i)
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ) (hψs : SupportedAt ψ S)
    (hprefix : PrefixSquareBound U T input) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (S * T) := by
  have hS₀ : 0 < S := lt_of_lt_of_le zero_lt_one hS
  have hQ : 1 ≤ S * T := by
    simpa using mul_le_mul hS (hS.trans hST) zero_le_one hS₀.le
  have hordered : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → C ≤ A → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hCA hsplit
    have hSA := small_level_le_large_factor hS hST hA hCA hsplit
    have hM : 1 ≤ A / S := (le_div_iff₀ hS₀).mpr (by simpa using hSA)
    have hMN : A / S * C = T := by
      rw [div_mul_eq_mul_div]
      apply (div_eq_iff hS₀.ne').mpr
      simpa only [mul_comm S T] using hsplit
    have hp : PrefixSquareBound U (A / S * C) input := by
      simpa only [hMN] using hprefix
    obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ := list_smallWeight_boxProduct_factors
      input B U B₀ ψ hS₀.le hM hC hU hB hdisj hsep hψ hψb hψs hp
    have hcancel : S * (A / S) = A := by field_simp
    exact ⟨f, g, hf, by simpa only [hcancel] using hfs, hg, hgs, heq⟩
  have hall : ∀ A C : ℝ, 1 ≤ A → 1 ≤ C → A * C = S * T →
      ∃ f g : ArithmeticFunction ℝ,
        BoundedOne f ∧ SupportedAt f A ∧ BoundedOne g ∧ SupportedAt g C ∧
        ψ * boxProduct input.toFinset B input.count = f * g := by
    intro A C hA hC hsplit
    rcases le_total C A with hCA | hAC
    · exact hordered A C hA hC hCA hsplit
    · obtain ⟨f, g, hf, hfs, hg, hgs, heq⟩ :=
        hordered C A hC hA hAC (by simpa only [mul_comm] using hsplit)
      exact ⟨g, f, hg, hgs, hf, hfs, heq.trans (mul_comm f g)⟩
  refine ⟨hQ, boundedOne_mul_of_disjoint hsep hψ
    (boxProduct_primeSupported _ _ _) hψb (boxProduct_boundedOne _ _ _ hdisj), ?_, hall⟩
  obtain ⟨f, g, _, hf, _, hg, heq⟩ := hall (S * T) 1 hQ le_rfl (mul_one _)
  rw [heq]
  simpa only [mul_one] using supportedAt_mul hf hg (le_trans zero_le_one hQ)
theorem admissible_smallWeight_wellFactorable {ι : Type*} [DecidableEq ι]
    {upper : Bool} (input : List ι) (B : ι → Finset ℕ) (b : ι → ℝ)
    (B₀ : Finset ℕ) (ψ : ArithmeticFunction ℝ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper b D input)
    (hB : ∀ i ∈ input.toFinset, ∀ p ∈ B i, p.Prime → (p : ℝ) ≤ b i ^ (1 + θ))
    (hdisj : ∀ ⦃i⦄, i ∈ input.toFinset → ∀ ⦃j⦄, j ∈ input.toFinset →
      i ≠ j → Disjoint (B i) (B j))
    (hsep : Disjoint B₀ (input.toFinset.biUnion B))
    (hψ : PrimeSupported B₀ ψ) (hψb : BoundedOne ψ)
    (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (ψ * boxProduct input.toFinset B input.count) (D ^ (1 + ε + θ)) := by
  have hD₀ : 0 < D := lt_of_lt_of_le zero_lt_one hD
  have heq : D ^ (1 + ε + θ) = D ^ ε * D ^ (1 + θ) := by
    rw [← Real.rpow_add hD₀]
    congr 1
    ring
  rw [heq]
  exact list_smallWeight_boxProduct_wellFactorable input B (fun i => b i ^ (1 + θ)) B₀ ψ
    (Real.one_le_rpow hD hε) (Real.rpow_le_rpow_of_exponent_le hD hεθ)
    (fun i hi => Real.rpow_nonneg (le_trans zero_le_one
      (hadm.one_le i (List.mem_toFinset.mp hi))) _) hB hdisj hsep hψ hψb hψs
    (admissible_dilated_prefix hadm hθ)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
noncomputable def geometricLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
  D ^ (ε ^ 2 * (1 + θ) ^ j)
theorem geometricLower_one_le {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) (j : ℕ) :
    1 ≤ geometricLower D ε θ j :=
  Real.one_le_rpow hD (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
theorem geometricLower_monotone {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) :
    Monotone (geometricLower D ε θ) := by
  intro i j hij
  exact Real.rpow_le_rpow_of_exponent_le hD
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) (sq_nonneg ε))
theorem geometricLower_succ {D ε θ : ℝ} (hD : 0 ≤ D) (j : ℕ) :
    geometricLower D ε θ (j + 1) = geometricLower D ε θ j ^ (1 + θ) := by
  unfold geometricLower
  rw [← Real.rpow_mul hD, pow_succ (1 + θ) j, mul_assoc]
noncomputable def geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j : ℕ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ geometricLower D ε θ j ≤ (p : ℝ) ∧
    (p : ℝ) < geometricLower D ε θ (j + 1))
@[simp]
theorem mem_geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j p : ℕ) :
    p ∈ geometricPrimeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
      geometricLower D ε θ j ≤ (p : ℝ) ∧
      (p : ℝ) < geometricLower D ε θ (j + 1) := by
  classical
  simp only [geometricPrimeBox, Finset.mem_filter]
theorem geometricPrimeBox_upper (P : Finset ℕ) {D ε θ : ℝ} (hD : 0 ≤ D)
    (j p : ℕ) (hp : p ∈ geometricPrimeBox P D ε θ j) :
    (p : ℝ) < geometricLower D ε θ j ^ (1 + θ) := by
  rw [← geometricLower_succ hD]
  exact (mem_geometricPrimeBox _ _ _ _ _ _).mp hp |>.2.2.2
theorem geometricPrimeBox_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) {i j : ℕ} (hij : i ≠ j) :
    Disjoint (geometricPrimeBox P D ε θ i) (geometricPrimeBox P D ε θ j) := by
  apply Finset.disjoint_left.mpr
  intro p hpi hpj
  obtain ⟨_, _, hil, hiu⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpi
  obtain ⟨_, _, hjl, hju⟩ := (mem_geometricPrimeBox _ _ _ _ _ _).mp hpj
  rcases lt_or_gt_of_ne hij with h | h
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hjl)) hiu
  · have hm := geometricLower_monotone (ε := ε) hD hθ (Nat.succ_le_of_lt h)
    exact (not_lt_of_ge (hm.trans hil)) hju
noncomputable def geometricSmallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
  P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
theorem geometricSmallPrimes_disjoint (P : Finset ℕ) {D ε θ : ℝ}
    (hD : 1 ≤ D) (hθ : 0 ≤ θ) (s : Finset ℕ) :
    Disjoint (geometricSmallPrimes P D ε) (s.biUnion (geometricPrimeBox P D ε θ)) := by
  classical
  simp only [Finset.disjoint_biUnion_right]
  intro j _
  apply Finset.disjoint_left.mpr
  intro p hp hpb
  have hsmall : (p : ℝ) < D ^ (ε ^ 2) := (Finset.mem_filter.mp hp).2.2
  have hlarge := ((mem_geometricPrimeBox _ _ _ _ _ _).mp hpb).2.2.1
  have hzero := geometricLower_monotone (ε := ε) hD hθ (Nat.zero_le j)
  have hbase : D ^ (ε ^ 2) ≤ geometricLower D ε θ j := by
    simpa only [geometricLower, pow_zero, mul_one] using hzero
  exact (not_lt_of_ge (hbase.trans hlarge)) hsmall
noncomputable def geometricBoxTerm (P : Finset ℕ) (D ε θ : ℝ)
    (input : List ℕ) (ψ : ArithmeticFunction ℝ) : ArithmeticFunction ℝ :=
  ψ * boxProduct input.toFinset (geometricPrimeBox P D ε θ) input.count
theorem geometricBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε θ : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (hεθ : ε ≤ 1 + θ)
    (hadm : Admissible upper (geometricLower D ε θ) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε θ input ψ) (D ^ (1 + ε + θ)) := by
  apply admissible_smallWeight_wellFactorable input (geometricPrimeBox P D ε θ)
    (geometricLower D ε θ) (geometricSmallPrimes P D ε) ψ hD hε hθ hεθ hadm
  · intro j _ p hp _
    exact (geometricPrimeBox_upper P (le_trans zero_le_one hD) j p hp).le
  · intro i _ j _ hij
    exact geometricPrimeBox_disjoint P hD hθ hij
  · exact geometricSmallPrimes_disjoint P hD hθ _
  · exact hψp
  · exact hψb
  · exact hψs
theorem iwaniec_boxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ) (ψ : ArithmeticFunction ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input)
    (hψp : PrimeSupported (geometricSmallPrimes P D ε) ψ)
    (hψb : BoundedOne ψ) (hψs : SupportedAt ψ (D ^ ε)) :
    WellFactorable (geometricBoxTerm P D ε (ε ^ 9) input ψ) (D ^ (1 + ε + ε ^ 9)) :=
  geometricBoxTerm_wellFactorable P input ψ (by linarith) hε.le
    (pow_nonneg hε.le _) (by nlinarith [pow_nonneg hε.le 9]) hadm hψp hψb hψs
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
def LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
noncomputable def lowerWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      LowerAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem lowerWeight_apply (M n : ℕ) (L : ℝ) :
    lowerWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl
theorem lowerWeight_eq_producer (M : ℕ) (L : ℝ) :
    (lowerWeight M L : ℕ → ℝ) = LinearSieve.lowerRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [lowerWeight_apply, LinearSieve.lowerRosserWeight,
    LinearSieve.LowerRosserAdmissible, LinearSieve.LowerRosserAdmissibleSet,
    LowerAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]
theorem lowerWeight_active {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ LowerAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [lowerWeight_apply, if_neg hn] at h
  exact h rfl
theorem lowerWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (lowerWeight M L) := by
  intro n
  rw [lowerWeight_apply]
  split <;> simp
theorem lowerWeight_lt_level {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (lowerWeight_active h).2.1
theorem lowerWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (lowerWeight M L) L :=
  fun _ hn => (lowerWeight_lt_level hn).le
theorem lowerWeight_dvd {M n : ℕ} {L : ℝ} (h : lowerWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (lowerWeight_active h).1).1
@[simp]
theorem lowerWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    lowerWeight M L 1 = 1 := by
  simp [lowerWeight_apply, Nat.mem_divisors, hM, hL, LowerAdmissibleSet]
theorem lowerWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (lowerWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (lowerWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub
noncomputable def lowerSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  lowerWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem smallPrimes_prime (P : Finset ℕ) (D ε : ℝ) :
    ∀ p ∈ geometricSmallPrimes P D ε, p.Prime :=
  fun _ hp => (Finset.mem_filter.mp hp).2.1
theorem lowerSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (lowerSmallWeight P D ε) :=
  lowerWeight_boundedOne _ _
theorem lowerSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (lowerSmallWeight P D ε) :=
  lowerWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem lowerSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (lowerSmallWeight P D ε) (D ^ ε) :=
  lowerWeight_supportedAt _ _
@[simp]
theorem lowerSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : lowerSmallWeight P D ε 1 = 1 := by
  apply lowerWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε
theorem smallPrime_lt_level (P : Finset ℕ) {D ε : ℝ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1) {p : ℕ}
    (hp : p ∈ geometricSmallPrimes P D ε) : (p : ℝ) < D ^ ε := by
  apply lt_of_lt_of_le (Finset.mem_filter.mp hp).2.2
  exact Real.rpow_le_rpow_of_exponent_le hD (by nlinarith)
noncomputable def lowerBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (lowerSmallWeight P D ε)
theorem iwaniec_lowerBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (lowerBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (lowerSmallWeight P D ε)
    hD hε hεsmall hadm (lowerSmallWeight_primeSupported P D ε)
    (lowerSmallWeight_boundedOne P D ε) (lowerSmallWeight_supportedAt P D ε)
noncomputable def setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0
theorem lowerWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    lowerWeight M L (s.prod id) = setWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [lowerWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, setWeight]
theorem lowerWeight_divisor_sum {M n : ℕ} {L : ℝ}
    (hM : Squarefree M) (hL : ∀ p ∈ M.primeFactors, (p : ℝ) < L) (hn : n ∣ M) :
    ∑ d ∈ n.divisors, lowerWeight M L d ≤ if n = 1 then 1 else 0 := by
  simp_rw [lowerWeight_eq_producer]
  exact LinearSieve.lowerRosserWeight_divisor_sum
    (LinearSieve.lowerRosserWeight_certificate hM hM.ne_zero
      (fun p hp => Nat.lt_ceil.mpr (hL p hp))) hn
theorem lowerSmallWeight_divisor_sum (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    ∑ d ∈ n.divisors, lowerSmallWeight P D ε d ≤ if n = 1 then 1 else 0 := by
  apply lowerWeight_divisor_sum
    (primeProduct_squarefree _ (smallPrimes_prime P D ε)) _ hn
  intro p hp
  have hmem : p ∈ geometricSmallPrimes P D ε := by
    simpa only [id_eq, Nat.primeFactors_prod (smallPrimes_prime P D ε)] using hp
  exact smallPrime_lt_level P hD hε hε1 hmem
def UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
    (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
noncomputable def upperWeight (M : ℕ) (L : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n => if n ∈ M.divisors ∧ (n : ℝ) < L ∧
      UpperAdmissibleSet L n.primeFactors then (-1 : ℝ) ^ n.primeFactors.card else 0,
    by simp⟩
@[simp]
theorem upperWeight_apply (M n : ℕ) (L : ℝ) :
    upperWeight M L n =
      if n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors
      then (-1 : ℝ) ^ n.primeFactors.card else 0 := rfl
theorem upperWeight_eq_producer (M : ℕ) (L : ℝ) :
    (upperWeight M L : ℕ → ℝ) = LinearSieve.upperRosserWeight M ⌈L⌉₊ := by
  funext n
  simp only [upperWeight_apply, LinearSieve.upperRosserWeight,
    LinearSieve.UpperRosserAdmissible, LinearSieve.UpperRosserAdmissibleSet,
    UpperAdmissibleSet, Nat.lt_ceil, Nat.cast_mul, Nat.cast_pow, neg_one_pow_eq_ite]
theorem upperWeight_active {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    n ∈ M.divisors ∧ (n : ℝ) < L ∧ UpperAdmissibleSet L n.primeFactors := by
  by_contra hn
  rw [upperWeight_apply, if_neg hn] at h
  exact h rfl
theorem upperWeight_boundedOne (M : ℕ) (L : ℝ) : BoundedOne (upperWeight M L) := by
  intro n
  rw [upperWeight_apply]
  split <;> simp
theorem upperWeight_lt_level {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) :
    (n : ℝ) < L :=
  (upperWeight_active h).2.1
theorem upperWeight_supportedAt (M : ℕ) (L : ℝ) :
    SupportedAt (upperWeight M L) L :=
  fun _ hn => (upperWeight_lt_level hn).le
theorem upperWeight_dvd {M n : ℕ} {L : ℝ} (h : upperWeight M L n ≠ 0) : n ∣ M :=
  (Nat.mem_divisors.mp (upperWeight_active h).1).1
@[simp]
theorem upperWeight_one {M : ℕ} {L : ℝ} (hM : M ≠ 0) (hL : 1 < L) :
    upperWeight M L 1 = 1 := by
  simp [upperWeight_apply, Nat.mem_divisors, hM, hL, UpperAdmissibleSet]
theorem upperWeight_primeSupported (B : Finset ℕ) (L : ℝ)
    (hB : ∀ p ∈ B, p.Prime) :
    PrimeSupported B (upperWeight (B.prod id) L) := by
  intro n hn
  have hprod : B.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hB p hp).ne_zero)
  have hsub := Nat.primeFactors_mono (upperWeight_dvd hn) hprod
  simpa only [id_eq, Nat.primeFactors_prod hB] using hsub
noncomputable def upperSmallWeight (P : Finset ℕ) (D ε : ℝ) : ArithmeticFunction ℝ :=
  upperWeight ((geometricSmallPrimes P D ε).prod id) (D ^ ε)
theorem upperSmallWeight_boundedOne (P : Finset ℕ) (D ε : ℝ) :
    BoundedOne (upperSmallWeight P D ε) :=
  upperWeight_boundedOne _ _
theorem upperSmallWeight_primeSupported (P : Finset ℕ) (D ε : ℝ) :
    PrimeSupported (geometricSmallPrimes P D ε) (upperSmallWeight P D ε) :=
  upperWeight_primeSupported _ _ (smallPrimes_prime P D ε)
theorem upperSmallWeight_supportedAt (P : Finset ℕ) (D ε : ℝ) :
    SupportedAt (upperSmallWeight P D ε) (D ^ ε) :=
  upperWeight_supportedAt _ _
@[simp]
theorem upperSmallWeight_one (P : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) : upperSmallWeight P D ε 1 = 1 := by
  apply upperWeight_one
  · exact Finset.prod_ne_zero_iff.mpr
      (fun p hp => (smallPrimes_prime P D ε p hp).ne_zero)
  · exact Real.one_lt_rpow (by linarith) hε
noncomputable def upperBoxTerm (P : Finset ℕ) (D ε : ℝ)
    (input : List ℕ) : ArithmeticFunction ℝ :=
  geometricBoxTerm P D ε (ε ^ 9) input (upperSmallWeight P D ε)
theorem iwaniec_upperBoxTerm_wellFactorable (P : Finset ℕ)
    {upper : Bool} {D ε : ℝ} (input : List ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D input) :
    WellFactorable (upperBoxTerm P D ε input) (D ^ (1 + ε + ε ^ 9)) :=
  iwaniec_boxTerm_wellFactorable P input (upperSmallWeight P D ε)
    hD hε hεsmall hadm (upperSmallWeight_primeSupported P D ε)
    (upperSmallWeight_boundedOne P D ε) (upperSmallWeight_supportedAt P D ε)
noncomputable def upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
  if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
    if Even s.card then 1 else -1
  else 0
theorem upperWeight_prod_eq_setWeight {M : ℕ} {L : ℝ}
    (hM : Squarefree M) {s : Finset ℕ} (hsub : s ⊆ M.primeFactors) :
    upperWeight M L (s.prod id) = upperSetWeight L s := by
  have hprime : ∀ p ∈ s, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hsub hp)
  have hdiv : s.prod id ∈ M.divisors := by
    rw [Nat.mem_divisors]
    refine ⟨?_, hM.ne_zero⟩
    rw [← Nat.prod_primeFactors_of_squarefree hM]
    simpa only [id_eq] using
      Finset.prod_dvd_prod_of_subset s M.primeFactors id hsub
  have hpf : (s.prod id).primeFactors = s := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  rw [upperWeight_apply, hpf]
  simp only [hdiv, true_and, neg_one_pow_eq_ite, upperSetWeight]
theorem upperSmallWeight_divisor_sum_of_le_one (P : Finset ℕ) {D ε : ℝ} {n : ℕ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hn : n ∣ (geometricSmallPrimes P D ε).prod id) :
    (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperSmallWeight P D ε d :=
by
  let B := geometricSmallPrimes P D ε
  have hB : Squarefree (B.prod id) := primeProduct_squarefree _ (smallPrimes_prime P D ε)
  have hpB : (B.prod id).primeFactors = B := by
    simpa only [id_eq] using Nat.primeFactors_prod (smallPrimes_prime P D ε)
  have hL : 1 < D ^ ε := Real.one_lt_rpow (by linarith) hε
  have hcut : ∀ p ∈ (B.prod id).primeFactors, p < ⌈D ^ ε⌉₊ := by
    intro p hp
    rw [hpB] at hp
    exact Nat.lt_ceil.mpr (smallPrime_lt_level P (by linarith) hε.le hε1 hp)
  change (if n = 1 then 1 else 0) ≤ ∑ d ∈ n.divisors, upperWeight (B.prod id) (D ^ ε) d
  simp_rw [upperWeight_eq_producer]
  exact LinearSieve.upperRosserWeight_divisor_sum
    (LinearSieve.upperRosserWeight_certificate hB hB.ne_zero
      (Nat.lt_ceil.mpr (by simpa using hL)) hcut) hn
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open LiLiuPrereqWFAdmissibility
def RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
    (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
theorem roundedSetAdmissible_iff_cubicPrefixBound
    (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible upper b D s ↔
      CubicPrefixBound upper b D (s.sort (· ≥ ·)) := by
  constructor
  · intro h i hi hpar
    have hp : (s.sort (· ≥ ·))[i] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    have hcard : (s.filter (fun q => (s.sort (· ≥ ·))[i] ≤ q)).card % 2 =
        (if upper then 1 else 0) := by
      rw [rounded_prefix_card s i hi]
      cases upper <;> simp_all <;> omega
    simpa only [rounded_prefix_product b s i hi] using h _ hp hcard
  · intro h p hp hpar
    obtain ⟨i, hi, rfl⟩ :=
      List.mem_iff_getElem.mp ((Finset.mem_sort (· ≥ ·)).mpr hp)
    rw [rounded_prefix_card s i hi] at hpar
    rw [rounded_prefix_product b s i hi]
    apply h i hi
    cases upper <;> simp_all <;> omega
theorem roundedSetAdmissible_to_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D)
    (h : RoundedSetAdmissible upper b D s) :
    Admissible upper b D (s.sort (· ≥ ·)) := by
  refine ⟨?_, ?_, ?_, (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mp h⟩
  · intro p hp
    exact hone p ((Finset.mem_sort (· ≥ ·)).mp hp)
  · intro i j hi hj hij
    apply hmono _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hj))
      _ ((Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi))
    exact s.sortedGT_sort.getElem_le_getElem_iff.mpr hij
  · intro hi
    have hp : (s.sort (· ≥ ·))[0] ∈ s :=
      (Finset.mem_sort (· ≥ ·)).mp (List.getElem_mem hi)
    exact (Real.lt_sqrt (le_trans (by norm_num) (hone _ hp))).mpr (hsq _ hp)
theorem roundedSetAdmissible_iff_admissible
    {upper : Bool} {b : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
    (hone : ∀ p ∈ s, 1 ≤ b p)
    (hmono : ∀ p ∈ s, ∀ q ∈ s, p ≤ q → b p ≤ b q)
    (hsq : ∀ p ∈ s, b p ^ 2 < D) :
    RoundedSetAdmissible upper b D s ↔
      Admissible upper b D (s.sort (· ≥ ·)) :=
  ⟨roundedSetAdmissible_to_admissible hone hmono hsq,
    fun h => (roundedSetAdmissible_iff_cubicPrefixBound upper b D s).mpr h.cubic⟩
theorem roundedSetAdmissible_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible false (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.LowerAdmissibleSet,
    Bool.false_eq_true, ↓reduceIte, Nat.even_iff, Nat.cast_prod, id_eq]
theorem roundedSetAdmissible_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSetAdmissible true (fun p : ℕ => (p : ℝ)) D s ↔
      SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSetAdmissible, SmallRosser.UpperAdmissibleSet,
    ↓reduceIte, Nat.not_even_iff_odd, Nat.odd_iff, Nat.cast_prod, id_eq]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
def RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
  (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
theorem roundedSupport_mono {upper : Bool} {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbc : ∀ p ∈ s, b p ≤ c p) (h : RoundedSupport upper c D s) :
    RoundedSupport upper b D s := by
  refine ⟨lt_of_le_of_lt (Finset.prod_le_prod hb hbc) h.1, ?_⟩
  intro p hp hpar
  apply lt_of_le_of_lt _ (h.2 p hp hpar)
  apply mul_le_mul
  · exact Finset.prod_le_prod
      (fun q hq => hb q (Finset.mem_filter.mp hq).1)
      (fun q hq => hbc q (Finset.mem_filter.mp hq).1)
  · exact pow_le_pow_left₀ (hb p hp) (hbc p hp) 2
  · exact sq_nonneg _
  · exact Finset.prod_nonneg
      (fun q hq => (hb q (Finset.mem_filter.mp hq).1).trans
        (hbc q (Finset.mem_filter.mp hq).1))
theorem roundedSupport_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport false (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_lower_iff, Nat.cast_prod, id_eq]
theorem roundedSupport_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
    RoundedSupport true (fun p : ℕ => (p : ℝ)) D s ↔
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s := by
  simp only [RoundedSupport, roundedSetAdmissible_cast_upper_iff, Nat.cast_prod, id_eq]
def TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : Prop :=
  Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
noncomputable def normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if RoundedSupport true b D s then 1 else 0
  else
    if TightRoundedSupport true b c D s then -1 else 0
noncomputable def normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
    (s : Finset ℕ) : ℝ :=
  if Even s.card then
    if TightRoundedSupport false b c D s then 1 else 0
  else
    if RoundedSupport false b D s then -1 else 0
theorem upperSetWeight_le_normalizedUpperSet {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    SmallRosser.upperSetWeight D s ≤ normalizedUpperSet b c D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s) →
        RoundedSupport true b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_upper_iff D s).mpr h)
  have hhi : TightRoundedSupport true b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.UpperAdmissibleSet D s :=
    fun h => (roundedSupport_cast_upper_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.upperSetWeight normalizedUpperSet
  split_ifs <;> simp_all
  linarith
theorem normalizedLowerSet_le_setWeight {b c : ℕ → ℝ} {D : ℝ}
    {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
    (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
    normalizedLowerSet b c D s ≤ SmallRosser.setWeight D s := by
  have hlo :
      (((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s) →
        RoundedSupport false b D s :=
    fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_lower_iff D s).mpr h)
  have hhi : TightRoundedSupport false b c D s →
      ((s.prod id : ℕ) : ℝ) < D ∧ SmallRosser.LowerAdmissibleSet D s :=
    fun h => (roundedSupport_cast_lower_iff D s).mp
      (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
  unfold SmallRosser.setWeight normalizedLowerSet
  split_ifs <;> simp_all
  linarith
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
noncomputable def boxProfile (label : ℕ → ℕ) (S : Finset ℕ) : List ℕ :=
  (S.val.map label).sort (· ≥ ·)
@[simp]
theorem boxProfile_length (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).length = S.card := by
  simp [boxProfile]
@[simp]
theorem mem_boxProfile (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    j ∈ boxProfile label S ↔ ∃ p ∈ S, label p = j := by
  simp [boxProfile]
theorem boxProfile_count (label : ℕ → ℕ) (S : Finset ℕ) (j : ℕ) :
    (boxProfile label S).count j = (S.filter (fun p => label p = j)).card := by
  have h := congrArg (Multiset.count j) (Multiset.sort_eq (S.val.map label) (· ≥ ·))
  simpa only [Multiset.coe_count, Multiset.count_map, Finset.card,
    Finset.filter_val, boxProfile, eq_comm] using h
theorem boxProfile_pairwise (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Pairwise (· ≥ ·) :=
  Multiset.pairwise_sort _ _
theorem boxProfile_eq_map_sort (label : ℕ → ℕ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    boxProfile label S = (S.sort (· ≥ ·)).map label := by
  apply List.Perm.eq_of_pairwise' (r := (· ≥ ·))
  · exact boxProfile_pairwise label S
  · rw [List.pairwise_map]
    apply (S.pairwise_sort (· ≥ ·)).imp_of_mem
    intro p q hp hq hpq
    exact hmono q ((Finset.mem_sort _).mp hq) p ((Finset.mem_sort _).mp hp) hpq
  · apply Multiset.coe_eq_coe.mp
    change ↑(boxProfile label S) = Multiset.map label (↑(S.sort (· ≥ ·)) : Multiset ℕ)
    rw [boxProfile, Multiset.sort_eq, Finset.sort_eq]
theorem boxProfile_nodup_iff (label : ℕ → ℕ) (S : Finset ℕ) :
    (boxProfile label S).Nodup ↔ Set.InjOn label (↑S : Set ℕ) := by
  change Multiset.Nodup (↑(boxProfile label S) : Multiset ℕ) ↔ _
  rw [boxProfile, Multiset.sort_eq, Finset.nodup_map_iff_injOn]
theorem boxProfile_prod (label : ℕ → ℕ) (b : ℕ → ℝ) (S : Finset ℕ) :
    ((boxProfile label S).map b).prod = ∏ p ∈ S, b (label p) := by
  change (Multiset.map b (↑(boxProfile label S) : Multiset ℕ)).prod = _
  rw [boxProfile, Multiset.sort_eq, Multiset.map_map]
  rfl
theorem cubicPrefixBound_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    CubicPrefixBound upper b D (l.map label) ↔
      CubicPrefixBound upper (fun p => b (label p)) D l := by
  simp only [CubicPrefixBound, List.length_map, ← List.map_take, List.map_map,
    List.getElem_map, Function.comp_def]
theorem admissible_map_iff (upper : Bool) (b : ℕ → ℝ) (D : ℝ)
    (label : ℕ → ℕ) (l : List ℕ) :
    Admissible upper b D (l.map label) ↔
      Admissible upper (fun p => b (label p)) D l := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mp h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt
  · intro h
    refine ⟨?_, ?_, ?_, (cubicPrefixBound_map_iff _ _ _ _ _).mpr h.cubic⟩
    · simpa using h.one_le
    · simpa using h.decreasing
    · simpa using h.head_lt_sqrt
theorem roundedSupport_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q) :
    RoundedSupport upper (fun p => b (label p)) D S ↔
      ((boxProfile label S).map b).prod < D ∧
        CubicPrefixBound upper b D (boxProfile label S) := by
  rw [RoundedSupport, boxProfile_prod, boxProfile_eq_map_sort label S hmono,
    cubicPrefixBound_map_iff, roundedSetAdmissible_iff_cubicPrefixBound]
theorem boxProfile_matches_iff (label : ℕ → ℕ) (B : ℕ → Finset ℕ)
    (B₀ N : Finset ℕ) (t : List ℕ)
    (ht : t.Pairwise (· ≥ ·))
    (hdisj : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (hsep : ∀ j, Disjoint B₀ (B j))
    (hcover : ∀ p ∈ N \ B₀, p ∈ B (label p)) :
    (N ⊆ B₀ ∪ t.toFinset.biUnion B ∧
      (∀ j ∈ t.toFinset, (N ∩ B j).card = t.count j)) ↔
        t = boxProfile label (N \ B₀) := by
  have hfilter (j : ℕ) :
      (N \ B₀).filter (fun p => label p = j) = N ∩ B j := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_inter]
    constructor
    · rintro ⟨hp, hj⟩
      exact ⟨hp.1, hj ▸ hcover p (Finset.mem_sdiff.mpr hp)⟩
    · rintro ⟨hp, hpj⟩
      have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
      refine ⟨⟨hp, hp0⟩, ?_⟩
      by_contra hne
      exact Finset.disjoint_left.mp (hdisj (label p) j hne)
        (hcover p (Finset.mem_sdiff.mpr ⟨hp, hp0⟩)) hpj
  have hcount (j : ℕ) :
      (boxProfile label (N \ B₀)).count j = (N ∩ B j).card := by
    rw [boxProfile_count, hfilter]
  constructor
  · rintro ⟨hsupport, hcounts⟩
    apply List.Perm.eq_of_pairwise' ht (boxProfile_pairwise _ _)
    apply List.perm_iff_count.mpr
    intro j
    rw [hcount]
    by_cases hj : j ∈ t.toFinset
    · exact (hcounts j hj).symm
    · have hz : N ∩ B j = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro p hp
        obtain ⟨hpN, hpj⟩ := Finset.mem_inter.mp hp
        have hp0 : p ∉ B₀ := fun h => Finset.disjoint_left.mp (hsep j) h hpj
        obtain ⟨i, hi, hpi⟩ := Finset.mem_biUnion.mp
          ((Finset.mem_union.mp (hsupport hpN)).resolve_left hp0)
        exact Finset.disjoint_left.mp (hdisj i j (by rintro rfl; exact hj hi)) hpi hpj
      rw [hz, Finset.card_empty]
      exact List.count_eq_zero.mpr (fun h => hj (List.mem_toFinset.mpr h))
  · rintro rfl
    refine ⟨?_, fun j _ => (hcount j).symm⟩
    intro p hp
    by_cases hp0 : p ∈ B₀
    · exact Finset.mem_union_left _ hp0
    · have hpS := Finset.mem_sdiff.mpr ⟨hp, hp0⟩
      exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
        ⟨label p, List.mem_toFinset.mpr ((mem_boxProfile _ _ _).mpr ⟨p, hpS, rfl⟩),
          hcover p hpS⟩)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction LiLiuPrereqWFAdmissibility
open scoped Classical
def LooseSign (upper : Bool) (r : ℕ) : Prop :=
  if upper then Even r else ¬ Even r
def SignedTagAccepted (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (t : List ℕ) : Prop :=
  Admissible upper b D t ∧
    if LooseSign upper t.length then (t.map b).prod < D
    else t.Nodup ∧ (t.map c).prod < D ∧ CubicPrefixBound upper c D t
noncomputable def signedTags (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : Finset (List ℕ) :=
  (((P \ geometricSmallPrimes P D ε).powerset).image (boxProfile label)).filter
    (SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D)
noncomputable def signedSmallWeight (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) : ArithmeticFunction ℝ :=
  if LooseSign upper r then SmallRosser.upperSmallWeight P D ε
  else SmallRosser.lowerSmallWeight P D ε
noncomputable def signedFamilyTerm (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  (-1 : ℝ) ^ t.length •
    geometricBoxTerm P D ε (ε ^ 9) t (signedSmallWeight upper P D ε t.length)
noncomputable def signedFamilyAggregate (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) : ArithmeticFunction ℝ :=
  ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t
theorem signedFamilyAggregate_apply (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (n : ℕ) :
    signedFamilyAggregate upper P D ε label n =
      ∑ t ∈ signedTags upper P D ε label, signedFamilyTerm upper P D ε t n := by
  unfold signedFamilyAggregate
  generalize signedTags upper P D ε label = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert t s ht ih => simp [Finset.sum_insert ht, ih, ArithmeticFunction.add_apply]
theorem wellFactorable_smul_of_abs_le_one {f : ArithmeticFunction ℝ} {Q r : ℝ}
    (hf : WellFactorable f Q) (hr : |r| ≤ 1) :
    WellFactorable (r • f) Q := by
  have hbound : ∀ g : ArithmeticFunction ℝ, BoundedOne g → BoundedOne (r • g) := by
    intro g hg n
    simpa only [smul_map, smul_eq_mul, abs_mul, one_mul] using
      mul_le_mul hr (hg n) (abs_nonneg _) zero_le_one
  refine ⟨hf.1, hbound f hf.2.1, supportedAt_smul _ hf.2.2.1, ?_⟩
  intro Q₁ Q₂ hQ₁ hQ₂ hsplit
  obtain ⟨a, b, ha, hsa, hb, hsb, heq⟩ := hf.2.2.2 Q₁ Q₂ hQ₁ hQ₂ hsplit
  exact ⟨r • a, b, hbound a ha, supportedAt_smul _ hsa, hb, hsb,
    by rw [heq, smul_mul_assoc]⟩
theorem signedSmallWeight_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (r : ℕ) :
    PrimeSupported (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε r) := by
  unfold signedSmallWeight
  split
  · exact SmallRosser.upperSmallWeight_primeSupported P D ε
  · exact SmallRosser.lowerSmallWeight_primeSupported P D ε
theorem signedFamilyTerm_primeSupported (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (t : List ℕ) :
    PrimeSupported P (signedFamilyTerm upper P D ε t) := by
  apply primeSupported_smul
  apply primeSupported_mono
    (primeSupported_mul (signedSmallWeight_primeSupported upper P D ε t.length)
      (boxProduct_primeSupported t.toFinset (geometricPrimeBox P D ε (ε ^ 9)) t.count))
  intro p hp
  rcases Finset.mem_union.mp hp with hs | hb
  · exact (Finset.mem_filter.mp hs).1
  · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
    exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp hj).1
theorem signedFamilyTerm_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hadm : Admissible upper (geometricLower D ε (ε ^ 9)) D t) :
    WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  apply wellFactorable_smul_of_abs_le_one
  · unfold signedSmallWeight
    split
    · exact SmallRosser.iwaniec_upperBoxTerm_wellFactorable P t hD hε hεsmall hadm
    · exact SmallRosser.iwaniec_lowerBoxTerm_wellFactorable P t hD hε hεsmall hadm
  · simp
theorem signedTags_common_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ∀ t ∈ signedTags upper P D ε label,
      WellFactorable (signedFamilyTerm upper P D ε t) (D ^ (1 + ε + ε ^ 9)) := by
  intro t ht
  exact signedFamilyTerm_wellFactorable upper P t hD hε hεsmall
    (Finset.mem_filter.mp ht).2.1
theorem signedFamilyTerm_squarefree (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (t : List ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    {n : ℕ} (hn : Squarefree n) :
    signedFamilyTerm upper P D ε t n =
      if n.primeFactors ⊆ geometricSmallPrimes P D ε ∪
          t.toFinset.biUnion (geometricPrimeBox P D ε (ε ^ 9)) ∧
        (∀ j ∈ t.toFinset,
          (n.primeFactors ∩ geometricPrimeBox P D ε (ε ^ 9) j).card = t.count j)
      then (-1 : ℝ) ^ t.length *
        signedSmallWeight upper P D ε t.length
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  rw [signedFamilyTerm, smul_map, smul_eq_mul, geometricBoxTerm,
    smallWeight_boxProduct_squarefree_eq_indicator t.toFinset
      (geometricPrimeBox P D ε (ε ^ 9)) t.count
      (fun _ _ _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
      (geometricSmallPrimes P D ε) (signedSmallWeight upper P D ε t.length)
      (geometricSmallPrimes_disjoint P hD (pow_nonneg hε _) _)
      (signedSmallWeight_primeSupported upper P D ε t.length) hn]
  split_ifs <;> simp
theorem geometricLower_strictMono {D ε θ : ℝ}
    (hD : 1 < D) (hε : 0 < ε) (hθ : 0 < θ) :
    StrictMono (geometricLower D ε θ) := by
  intro i j hij
  apply Real.rpow_lt_rpow_of_exponent_lt hD
  exact mul_lt_mul_of_pos_left (pow_lt_pow_right₀ (by linarith) hij) (sq_pos_of_pos hε)
theorem geometric_boxLabel_monotoneOn (P S : Finset ℕ) {D ε θ : ℝ}
    (label : ℕ → ℕ) (hD : 1 ≤ D) (hθ : 0 ≤ θ)
    (hlabel : ∀ p ∈ S, p ∈ geometricPrimeBox P D ε θ (label p)) :
    ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q := by
  intro p hp q hq hpq
  by_contra h
  have hqp : label q + 1 ≤ label p := by omega
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.1
  have hhi := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel q hq)).2.2.2
  have hm := geometricLower_monotone (ε := ε) hD hθ hqp
  have hpq' : (p : ℝ) ≤ q := by exact_mod_cast hpq
  linarith
theorem signedTagAccepted_boxProfile_iff (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    SignedTagAccepted upper b c D (boxProfile label S) ↔
      if LooseSign upper S.card then RoundedSupport upper (fun p => b (label p)) D S
      else TightRoundedSupport upper (fun p => b (label p)) (fun p => c (label p)) D S := by
  have hbase : Admissible upper b D (boxProfile label S) ↔
      RoundedSetAdmissible upper (fun p => b (label p)) D S := by
    rw [boxProfile_eq_map_sort label S hmono, admissible_map_iff]
    exact (roundedSetAdmissible_iff_admissible hone
      (fun p hp q hq hpq => hbmono (hmono p hp q hq hpq)) hhead).symm
  have hnodup : (boxProfile label S).Nodup ↔
      Set.InjOn (fun p => b (label p)) (↑S : Set ℕ) := by
    rw [boxProfile_nodup_iff]
    constructor
    · intro h p hp q hq heq
      exact h hp hq (hbinj heq)
    · intro h p hp q hq heq
      exact h hp hq (congrArg b heq)
  rw [SignedTagAccepted, boxProfile_length, hbase]
  by_cases hloose : LooseSign upper S.card
  · rw [if_pos hloose, if_pos hloose, boxProfile_prod, RoundedSupport]
    exact and_comm
  · rw [if_neg hloose, if_neg hloose, hnodup, TightRoundedSupport,
      ← roundedSupport_boxProfile_iff upper label c D S hmono]
    constructor
    · exact fun h => h.2
    · intro h
      exact ⟨(roundedSupport_mono (fun p hp => (by norm_num : (0 : ℝ) ≤ 1).trans
        (hone p hp)) hbc h.2).2, h⟩
noncomputable def normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
    (D : ℝ) (S : Finset ℕ) : ℝ :=
  if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
theorem normalizedSignedSet_eq_profile_indicator (upper : Bool) (label : ℕ → ℕ)
    (b c : ℕ → ℝ) (D : ℝ) (S : Finset ℕ)
    (hmono : ∀ p ∈ S, ∀ q ∈ S, p ≤ q → label p ≤ label q)
    (hbmono : Monotone b) (hbinj : Function.Injective b)
    (hone : ∀ p ∈ S, 1 ≤ b (label p))
    (hhead : ∀ p ∈ S, b (label p) ^ 2 < D)
    (hbc : ∀ p ∈ S, b (label p) ≤ c (label p)) :
    normalizedSignedSet upper (fun p => b (label p)) (fun p => c (label p)) D S =
      if SignedTagAccepted upper b c D (boxProfile label S)
      then (-1 : ℝ) ^ S.card else 0 := by
  rw [signedTagAccepted_boxProfile_iff upper label b c D S hmono hbmono hbinj
    hone hhead hbc]
  cases upper <;> by_cases heven : Even S.card <;>
    simp [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet, LooseSign,
      heven, neg_one_pow_eq_ite]
theorem signedFamilyAggregate_squarefree_profile (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      if SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
          (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D
          (boxProfile label (n.primeFactors \ geometricSmallPrimes P D ε))
      then (-1 : ℝ) ^ (n.primeFactors \ geometricSmallPrimes P D ε).card *
        signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
          ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
      else 0 := by
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  let t₀ := boxProfile label S
  let v := (-1 : ℝ) ^ S.card * signedSmallWeight upper P D ε S.card
    ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id)
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hterm : ∀ t ∈ signedTags upper P D ε label,
      signedFamilyTerm upper P D ε t n = if t = t₀ then v else 0 := by
    intro t ht
    have htimage := (Finset.mem_filter.mp ht).1
    obtain ⟨T, _, rfl⟩ := Finset.mem_image.mp htimage
    rw [signedFamilyTerm_squarefree upper P _ hD hε hn]
    simp only [boxProfile_matches_iff label (geometricPrimeBox P D ε (ε ^ 9))
        (geometricSmallPrimes P D ε) n.primeFactors _ (boxProfile_pairwise _ _)
        (fun _ _ hij => geometricPrimeBox_disjoint P hD (pow_nonneg hε _) hij)
        (fun j => by
          simpa using (geometricSmallPrimes_disjoint (ε := ε) P hD
            (pow_nonneg hε 9) {j}))
        (fun p hp => hlabel p (hS hp))]
    change (if boxProfile label T = t₀ then _ else 0) =
      if boxProfile label T = t₀ then v else 0
    split_ifs with heq
    · rw [heq]
      simp only [t₀, boxProfile_length, v]
    · rfl
  rw [signedFamilyAggregate_apply, Finset.sum_congr rfl hterm]
  have ht₀ : t₀ ∈ ((P \ geometricSmallPrimes P D ε).powerset.image (boxProfile label)) :=
    Finset.mem_image.mpr ⟨S, Finset.mem_powerset.mpr hS, rfl⟩
  simp only [Finset.sum_ite_eq', signedTags, Finset.mem_filter, ht₀, true_and]
  rfl
theorem signedFamilyAggregate_squarefree_normalized (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    signedFamilyAggregate upper P D ε label n =
      normalizedSignedSet upper (fun p => geometricLower D ε (ε ^ 9) (label p))
        (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
        (n.primeFactors \ geometricSmallPrimes P D ε) *
      signedSmallWeight upper P D ε (n.primeFactors \ geometricSmallPrimes P D ε).card
        ((n.primeFactors ∩ geometricSmallPrimes P D ε).prod id) := by
  have hD1 : 1 ≤ D := by linarith
  have hD0 : 0 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  let S := n.primeFactors \ geometricSmallPrimes P D ε
  have hS : S ⊆ P \ geometricSmallPrimes P D ε := by
    intro p hp
    exact Finset.mem_sdiff.mpr ⟨hsub (Finset.mem_sdiff.mp hp).1,
      (Finset.mem_sdiff.mp hp).2⟩
  have hnorm := normalizedSignedSet_eq_profile_indicator upper label
    (geometricLower D ε (ε ^ 9)) (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D S
    (geometric_boxLabel_monotoneOn P S label hD1 hθ (fun p hp => hlabel p (hS hp)))
    (geometricLower_monotone hD1 hθ)
    (geometricLower_strictMono (by linarith) hε (pow_pos hε _)).injective
    (fun _ _ => geometricLower_one_le hD1 hθ _)
    (fun p hp => hhead p (hS hp))
    (fun p _ => geometricLower_monotone (ε := ε) hD1 hθ (Nat.le_succ (label p)))
  simp only [geometricLower_succ hD0] at hnorm
  rw [signedFamilyAggregate_squarefree_profile upper P label hD1 hε.le hlabel hn hsub]
  change _ = normalizedSignedSet _ _ _ _ S * _
  rw [hnorm]
  simp only [← geometricLower_succ hD0]
  split_ifs <;> simp [S]
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
private theorem primeProduct_eq_one_iff (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) : S.prod id = 1 ↔ S = ∅ := by
  constructor
  · intro h
    have hf : (S.prod id).primeFactors = S := by
      simpa only [id_eq] using Nat.primeFactors_prod hS
    simpa only [h, Nat.primeFactors_one] using hf.symm
  · rintro rfl
    exact Finset.prod_empty
private theorem normalizedSet_powerset_bounds (R : Finset ℕ) (D : ℝ)
    (b c : ℕ → ℝ) (hR : ∀ p ∈ R, p.Prime) (hD : 1 < D)
    (hcut : ∀ p ∈ R, (p : ℝ) < D)
    (hb : ∀ p ∈ R, 0 ≤ b p)
    (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
    (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p) :
    (∑ r ∈ R.powerset, normalizedLowerSet b c D r) ≤
        (if R = ∅ then 1 else 0) ∧
      (if R = ∅ then 1 else 0) ≤
        ∑ r ∈ R.powerset, normalizedUpperSet b c D r := by
  have hsf := SmallRosser.primeProduct_squarefree R hR
  have hpf : (R.prod id).primeFactors = R := by
    simpa only [id_eq] using Nat.primeFactors_prod hR
  have hlo := SmallRosser.lowerWeight_divisor_sum hsf
    (fun p hp => hcut p (hpf ▸ hp)) (dvd_refl (R.prod id))
  have hhi : (if R.prod id = 1 then (1 : ℝ) else 0) ≤
      ∑ d ∈ (R.prod id).divisors, SmallRosser.upperWeight (R.prod id) D d := by
    simp_rw [SmallRosser.upperWeight_eq_producer]
    exact LinearSieve.upperRosserWeight_divisor_sum
      (LinearSieve.upperRosserWeight_certificate hsf hsf.ne_zero
        (Nat.lt_ceil.mpr (by simpa using hD))
        (fun p hp => Nat.lt_ceil.mpr (hcut p (hpf ▸ hp)))) (dvd_refl _)
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    primeProduct_eq_one_iff R hR] at hlo hhi
  constructor
  · refine (Finset.sum_le_sum (fun r hr => ?_)).trans hlo
    rw [SmallRosser.lowerWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact normalizedLowerSet_le_setWeight
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))
  · refine hhi.trans (Finset.sum_le_sum (fun r hr => ?_))
    rw [SmallRosser.upperWeight_prod_eq_setWeight hsf
      (by simpa only [hpf] using mem_powerset.mp hr)]
    exact upperSetWeight_le_normalizedUpperSet
      (fun p hp => hb p (mem_powerset.mp hr hp))
      (fun p hp => hbp p (mem_powerset.mp hr hp))
      (fun p hp => hpc p (mem_powerset.mp hr hp))
private theorem smallWeight_powerset_bounds (P A : Finset ℕ) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    (∑ a ∈ A.powerset, SmallRosser.lowerSmallWeight P D ε (a.prod id)) ≤
        (if A = ∅ then 1 else 0) ∧
      (if A = ∅ then 1 else 0) ≤
        ∑ a ∈ A.powerset, SmallRosser.upperSmallWeight P D ε (a.prod id) := by
  have hprime : ∀ p ∈ A, p.Prime := fun p hp =>
    SmallRosser.smallPrimes_prime P D ε p (hA hp)
  have hsf := SmallRosser.primeProduct_squarefree A hprime
  have hpf : (A.prod id).primeFactors = A := by
    simpa only [id_eq] using Nat.primeFactors_prod hprime
  have hdvd : A.prod id ∣ (geometricSmallPrimes P D ε).prod id :=
    Finset.prod_dvd_prod_of_subset A _ id hA
  have hlo := SmallRosser.lowerSmallWeight_divisor_sum P
    (by linarith : 1 ≤ D) hε.le hε1 hdvd
  have hhi := SmallRosser.upperSmallWeight_divisor_sum_of_le_one P hD hε hε1 hdvd
  simp only [SmallRosser.sum_divisors_eq_sum_powerset hsf, hpf,
    primeProduct_eq_one_iff A hprime] at hlo hhi
  exact ⟨hlo, hhi⟩
theorem normalizedSignedSet_small_sum_bounds (P A r : Finset ℕ)
    {D ε : ℝ} (b c : ℕ → ℝ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hA : A ⊆ geometricSmallPrimes P D ε) :
    normalizedLowerSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤
      normalizedLowerSet b c D r * (if A = ∅ then 1 else 0) ∧
    normalizedUpperSet b c D r * (if A = ∅ then 1 else 0) ≤
      normalizedUpperSet b c D r *
        (∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)) := by
  obtain ⟨hlo, hhi⟩ := smallWeight_powerset_bounds P A hD hε hε1 hA
  by_cases heven : Even r.card
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, if_false,
      if_true, heven, not_true_eq_false,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all
  · simp only [signedSmallWeight, LooseSign, Bool.false_eq_true, if_false,
      if_true, heven, not_false_eq_true,
      normalizedLowerSet, normalizedUpperSet]
    constructor <;> split_ifs <;> simp_all
theorem signedFamilyAggregate_divisor_sum_partition (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : Squarefree n) (hsub : n.primeFactors ⊆ P) :
    (∑ d ∈ n.divisors, signedFamilyAggregate upper P D ε label d) =
      ∑ r ∈ (n.primeFactors \ geometricSmallPrimes P D ε).powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
        ∑ a ∈ (n.primeFactors ∩ geometricSmallPrimes P D ε).powerset,
          signedSmallWeight upper P D ε r.card (a.prod id) := by
  rw [SmallRosser.sum_divisors_eq_sum_powerset hn]
  calc
    _ = ∑ s ∈ n.primeFactors.powerset,
        normalizedSignedSet upper
          (fun p => geometricLower D ε (ε ^ 9) (label p))
          (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D
          (s \ geometricSmallPrimes P D ε) *
        signedSmallWeight upper P D ε (s \ geometricSmallPrimes P D ε).card
          ((s ∩ geometricSmallPrimes P D ε).prod id) := by
      apply Finset.sum_congr rfl
      intro s hs
      have hs' := mem_powerset.mp hs
      have hprime : ∀ p ∈ s, p.Prime :=
        fun p hp => Nat.prime_of_mem_primeFactors (hs' hp)
      have hpf : (s.prod id).primeFactors = s := by
        simpa only [id_eq] using Nat.primeFactors_prod hprime
      simpa only [hpf] using signedFamilyAggregate_squarefree_normalized
        upper P label hD hε hlabel hhead
        (SmallRosser.primeProduct_squarefree s hprime)
        (by simpa only [hpf] using hs'.trans hsub)
    _ = _ := by
      simpa only [Finset.mul_sum] using
        sum_powerset_partition n.primeFactors (geometricSmallPrimes P D ε)
          (fun r a =>
            normalizedSignedSet upper
              (fun p => geometricLower D ε (ε ^ 9) (label p))
              (fun p => geometricLower D ε (ε ^ 9) (label p) ^ (1 + ε ^ 9)) D r *
            signedSmallWeight upper P D ε r.card (a.prod id))
private theorem partition_empty_indicator (N B : Finset ℕ) :
    (if N \ B = ∅ then (1 : ℝ) else 0) * (if N ∩ B = ∅ then 1 else 0) =
      if N = ∅ then 1 else 0 := by
  have h : N = ∅ ↔ N \ B = ∅ ∧ N ∩ B = ∅ := by
    constructor
    · rintro rfl
      simp
    · rintro ⟨hr, ha⟩
      rw [← sdiff_union_inter N B, hr, ha, union_empty]
  by_cases hr : N \ B = ∅ <;> by_cases ha : N ∩ B = ∅ <;> simp [h, hr, ha]
private theorem geometric_rough_cutoff (P : Finset ℕ) {D ε : ℝ}
    (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < D := by
  intro p hp
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hθ1 : ε ^ 9 ≤ 1 := pow_le_one₀ hε.le (by linarith)
  have htop := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p hp)).2.2.2
  rw [geometricLower_succ (by linarith : 0 ≤ D)] at htop
  have hpow := Real.rpow_le_rpow_of_exponent_le
    (geometricLower_one_le (ε := ε) hD1 hθ (label p))
    (show 1 + ε ^ 9 ≤ (2 : ℝ) by linarith)
  rw [Real.rpow_two] at hpow
  exact htop.trans_le hpow |>.trans (hhead p hp)
theorem signedFamilyAggregate_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D)
    {n : ℕ} (hn : n ∣ P.prod id) :
    (∑ d ∈ n.divisors, signedFamilyAggregate false P D ε label d) ≤
        (if n = 1 then 1 else 0) ∧
      (if n = 1 then 1 else 0) ≤
        ∑ d ∈ n.divisors, signedFamilyAggregate true P D ε label d := by
  have hM := SmallRosser.primeProduct_squarefree P hP
  have hsf := Squarefree.squarefree_of_dvd hn hM
  have hpf : (P.prod id).primeFactors = P := by
    simpa only [id_eq] using Nat.primeFactors_prod hP
  have hsub : n.primeFactors ⊆ P := hpf ▸ Nat.primeFactors_mono hn hM.ne_zero
  let B := geometricSmallPrimes P D ε
  let R := n.primeFactors \ B
  let A := n.primeFactors ∩ B
  let b := fun p => geometricLower D ε (ε ^ 9) (label p)
  let c := fun p => b p ^ (1 + ε ^ 9)
  have hR : R ⊆ P \ B := by
    intro p hp
    exact mem_sdiff.mpr ⟨hsub (mem_sdiff.mp hp).1, (mem_sdiff.mp hp).2⟩
  have hA : A ⊆ B := inter_subset_right
  have hD1 : 1 ≤ D := by linarith
  have hθ : 0 ≤ ε ^ 9 := pow_nonneg hε.le _
  have hbox : ∀ p ∈ R, b p ≤ (p : ℝ) ∧ (p : ℝ) ≤ c p := by
    intro p hp
    have h := ((mem_geometricPrimeBox _ _ _ _ _ _).mp (hlabel p (hR hp))).2.2
    rw [geometricLower_succ (by linarith : 0 ≤ D)] at h
    exact ⟨h.1, h.2.le⟩
  obtain ⟨hlo, hhi⟩ := normalizedSet_powerset_bounds R D b c
    (fun p hp => hP p (mem_sdiff.mp (hR hp)).1) (by linarith)
    (fun p hp => geometric_rough_cutoff P label hD hε hεsmall hlabel hhead p (hR hp))
    (fun p _ => (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD1 hθ (label p)))
    (fun p hp => (hbox p hp).1) (fun p hp => (hbox p hp).2)
  have hbranch := fun r => normalizedSignedSet_small_sum_bounds P A r b c
    hD hε (by linarith) hA
  have hn1 : n.primeFactors = ∅ ↔ n = 1 := by
    rw [Nat.primeFactors_eq_empty]
    simp only [hsf.ne_zero, false_or]
  have hind :
      (if R = ∅ then (1 : ℝ) else 0) * (if A = ∅ then 1 else 0) =
        if n = 1 then 1 else 0 := by
    simpa only [R, A, hn1] using partition_empty_indicator n.primeFactors B
  have hnonneg : (0 : ℝ) ≤ if A = ∅ then 1 else 0 := by split <;> norm_num
  rw [signedFamilyAggregate_divisor_sum_partition false P label hD hε hlabel hhead
      hsf hsub,
    signedFamilyAggregate_divisor_sum_partition true P label hD hε hlabel hhead
      hsf hsub]
  change (∑ r ∈ R.powerset, normalizedLowerSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight false P D ε r.card (a.prod id)) ≤ _ ∧
    _ ≤ ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
      ∑ a ∈ A.powerset, signedSmallWeight true P D ε r.card (a.prod id)
  constructor
  · calc
      _ ≤ ∑ r ∈ R.powerset, normalizedLowerSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_le_sum (fun r _ => (hbranch r).1)
      _ = (∑ r ∈ R.powerset, normalizedLowerSet b c D r) *
          (if A = ∅ then 1 else 0) := (Finset.sum_mul ..).symm
      _ ≤ (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) :=
        mul_le_mul_of_nonneg_right hlo hnonneg
      _ = _ := hind
  · calc
      _ = (if R = ∅ then 1 else 0) * (if A = ∅ then 1 else 0) := hind.symm
      _ ≤ (∑ r ∈ R.powerset, normalizedUpperSet b c D r) *
          (if A = ∅ then 1 else 0) := mul_le_mul_of_nonneg_right hhi hnonneg
      _ = ∑ r ∈ R.powerset, normalizedUpperSet b c D r *
          (if A = ∅ then 1 else 0) := Finset.sum_mul ..
      _ ≤ _ := Finset.sum_le_sum (fun r _ => (hbranch r).2)
theorem signedFamilyAggregate_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ} (label : ℕ → ℕ)
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hlabel : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (label p))
    (hhead : ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (label p) ^ 2 < D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε label d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε label d :=
  signedFamilyAggregate_divisor_sum_bounds P hP label hD hε hεsmall hlabel hhead
    (Nat.gcd_dvd_right n (P.prod id))
noncomputable def geometricSieveLabel (D ε : ℝ) (p : ℕ) : ℕ :=
  if h : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1)
  then Nat.find h else 0
private theorem exists_geometric_upper {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (p : ℕ) : ∃ j : ℕ, (p : ℝ) < geometricLower D ε (ε ^ 9) (j + 1) := by
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p : ℝ) hD
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / ε ^ 2)
    (show (1 : ℝ) < 1 + ε ^ 9 by linarith [pow_pos hε 9])
  have hexp : (m : ℝ) < ε ^ 2 * (1 + ε ^ 9) ^ j := by
    have h := (div_lt_iff₀ hε2).mp hj
    nlinarith
  have hpow := Real.rpow_lt_rpow_of_exponent_lt hD hexp
  rw [Real.rpow_natCast] at hpow
  exact ⟨j, (hm.trans hpow).trans_le
    (geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le _) (Nat.le_succ j))⟩
theorem geometricSieveLabel_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      p ∈ geometricPrimeBox P D ε (ε ^ 9) (geometricSieveLabel D ε p) := by
  intro p hp
  obtain ⟨hpP, hpB⟩ := mem_sdiff.mp hp
  have hprime := hP p hpP
  have hbase : geometricLower D ε (ε ^ 9) 0 ≤ (p : ℝ) := by
    have hnot : ¬ (p : ℝ) < D ^ (ε ^ 2) := by
      intro h
      exact hpB (mem_filter.mpr ⟨hpP, hprime, h⟩)
    simpa only [geometricLower, pow_zero, mul_one] using le_of_not_gt hnot
  have hex := exists_geometric_upper hD hε p
  rw [geometricSieveLabel, dif_pos hex, mem_geometricPrimeBox]
  refine ⟨hpP, hprime, ?_, Nat.find_spec hex⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hzero | hpos
  · simpa only [hzero] using hbase
  · have hmin := Nat.find_min hex (Nat.sub_one_lt_of_lt hpos)
    rw [Nat.sub_add_cancel hpos] at hmin
    exact le_of_not_gt hmin
theorem geometricSieveLabel_head_lt (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) :
    ∀ p ∈ P \ geometricSmallPrimes P D ε,
      geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) ^ 2 < D := by
  intro p hp
  have hlo := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
    (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
  have hnonneg : 0 ≤ geometricLower D ε (ε ^ 9) (geometricSieveLabel D ε p) :=
    (by norm_num : (0 : ℝ) ≤ 1).trans
      (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
  have hsq := pow_le_pow_left₀ hnonneg hlo 2
  have hpnonneg : (0 : ℝ) ≤ p := Nat.cast_nonneg p
  have hsqrt := Real.sq_sqrt (show 0 ≤ D by linarith)
  have hlt := hcut p hp
  nlinarith [Real.sqrt_nonneg D]
theorem signedFamilyAggregate_canonical_gcd_divisor_sum_bounds (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D) (n : ℕ) :
    (∑ d ∈ (n.gcd (P.prod id)).divisors,
      signedFamilyAggregate false P D ε (geometricSieveLabel D ε) d) ≤
        (if n.Coprime (P.prod id) then 1 else 0) ∧
      (if n.Coprime (P.prod id) then 1 else 0) ≤
        ∑ d ∈ (n.gcd (P.prod id)).divisors,
          signedFamilyAggregate true P D ε (geometricSieveLabel D ε) d :=
  signedFamilyAggregate_gcd_divisor_sum_bounds P hP (geometricSieveLabel D ε)
    hD hε hεsmall (geometricSieveLabel_mem P hP (by linarith) hε)
    (geometricSieveLabel_head_lt P hP (by linarith) hε hcut) n
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def signedFamilyDensity (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ d ∈ (P.prod id).divisors, signedFamilyAggregate upper P D ε label d * g d
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset LiLiuPrereqWFAdmissibility
open scoped Classical
namespace TagCardinality
def words (J : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | R + 1 => insert [] (((range J) ×ˢ words J R).image fun p => p.1 :: p.2)
theorem mem_words {J R : ℕ} {t : List ℕ}
    (hlen : t.length ≤ R) (hlabel : ∀ j ∈ t, j < J) : t ∈ words J R := by
  induction R generalizing t with
  | zero =>
      have ht : t = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hlen)
      simp [ht, words]
  | succ R ih =>
      cases t with
      | nil => simp [words]
      | cons j t =>
          apply mem_insert_of_mem
          apply mem_image.mpr
          refine ⟨(j, t), mem_product.mpr ⟨mem_range.mpr (hlabel j (by simp)), ?_⟩, rfl⟩
          exact ih (by simpa using hlen) (fun k hk => hlabel k (by simp [hk]))
theorem card_words_le (J R : ℕ) : (words J R).card ≤ (J + 1) ^ R := by
  induction R with
  | zero => simp [words]
  | succ R ih =>
      calc
        (words J (R + 1)).card ≤
            (((range J) ×ˢ words J R).image fun p => p.1 :: p.2).card + 1 :=
          card_insert_le _ _
        _ ≤ ((range J) ×ˢ words J R).card + 1 :=
          Nat.add_le_add_right (card_image_le) 1
        _ = J * (words J R).card + 1 := by rw [card_product, card_range]
        _ ≤ J * (J + 1) ^ R + 1 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left J ih) 1
        _ ≤ (J + 1) ^ (R + 1) := by
          have hone : 1 ≤ (J + 1) ^ R := Nat.one_le_pow R (J + 1) (by omega)
          rw [pow_succ]
          nlinarith
theorem accepted_prod_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 ≤ D) (hε : 0 ≤ ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    (t.map (geometricLower D ε (ε ^ 9))).prod < D := by
  rcases h with ⟨hadm, htest⟩
  split_ifs at htest with hloose
  · exact htest
  · refine lt_of_le_of_lt (List.prod_map_le_prod_map₀ _ _
        (fun j hj => (by norm_num : (0 : ℝ) ≤ 1).trans (hadm.one_le j hj))
        (fun j _ => geometricLower_monotone hD (pow_nonneg hε 9)
          (Nat.le_succ j))) htest.2.1
theorem accepted_length_le {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t) :
    t.length ≤ ⌊(ε⁻¹) ^ 2⌋₊ := by
  have hlo : ∀ j ∈ t, D ^ (ε ^ 2) ≤ geometricLower D ε (ε ^ 9) j := by
    intro j _
    simpa [geometricLower] using
      geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le 9) (Nat.zero_le j)
  have hp := List.prod_map_le_prod_map₀ (fun _ : ℕ => D ^ (ε ^ 2))
    (geometricLower D ε (ε ^ 9))
    (fun _ _ => Real.rpow_nonneg (by linarith) _) hlo
  have hpow : D ^ (ε ^ 2 * (t.length : ℝ)) < D ^ (1 : ℝ) := by
    rw [Real.rpow_one, Real.rpow_mul (by linarith : 0 ≤ D), Real.rpow_natCast]
    simpa using hp.trans_lt (accepted_prod_lt hD.le hε.le h)
  have hlen : ε ^ 2 * (t.length : ℝ) < 1 :=
    (Real.rpow_lt_rpow_left_iff hD).mp hpow
  apply (Nat.le_floor_iff (sq_nonneg ε⁻¹)).mpr
  have heq : ε ^ 2 * (ε⁻¹) ^ 2 = 1 := by field_simp
  nlinarith [sq_pos_of_pos hε]
theorem accepted_label_lt {upper : Bool} {D ε : ℝ} {t : List ℕ}
    (hD : 1 < D) (hε : 0 < ε)
    (h : SignedTagAccepted upper (geometricLower D ε (ε ^ 9))
      (fun j => geometricLower D ε (ε ^ 9) (j + 1)) D t)
    {j : ℕ} (hj : j ∈ t) :
    j < ⌊(ε⁻¹) ^ 11⌋₊ + 1 := by
  obtain ⟨i, hi, hij⟩ := List.mem_iff_getElem.mp hj
  have hhead := h.1.head_sq_lt (by omega)
  have hle := h.1.decreasing 0 i (by omega) hi (Nat.zero_le i)
  have hjone := h.1.one_le j hj
  have hheadone := h.1.one_le t[0] (List.getElem_mem (by omega))
  have hjlt : geometricLower D ε (ε ^ 9) j < D := by
    rw [hij] at hle
    nlinarith
  have hexp : ε ^ 2 * (1 + ε ^ 9) ^ j < 1 := by
    apply (Real.rpow_lt_rpow_left_iff hD).mp
    simpa [geometricLower] using hjlt
  have hbern := one_add_mul_le_pow (a := ε ^ 9)
    (by linarith [pow_pos hε 9] : -2 ≤ ε ^ 9) j
  have hmul : (j : ℝ) * ε ^ 11 < 1 := by
    have hm := mul_le_mul_of_nonneg_left hbern (sq_nonneg ε)
    nlinarith [sq_nonneg ε, show ε ^ 2 * ε ^ 9 = ε ^ 11 by ring]
  have heq : ε ^ 11 * (ε⁻¹) ^ 11 = 1 := by field_simp
  have hjbound : (j : ℝ) ≤ (ε⁻¹) ^ 11 := by
    nlinarith [pow_pos hε 11]
  exact Nat.lt_succ_of_le ((Nat.le_floor_iff (by positivity)).mpr hjbound)
end TagCardinality
theorem signedTags_card_le_uniform (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) :
    (signedTags upper P D ε label).card ≤
      (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
  calc
    (signedTags upper P D ε label).card ≤
        (TagCardinality.words (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊).card := by
      apply card_le_card
      intro t ht
      have h := (mem_filter.mp ht).2
      exact TagCardinality.mem_words (TagCardinality.accepted_length_le hD hε h)
        (fun _ hj => TagCardinality.accepted_label_lt hD hε h hj)
    _ ≤ (⌊(ε⁻¹) ^ 11⌋₊ + 2) ^ ⌊(ε⁻¹) ^ 2⌋₊ := by
      simpa only [Nat.add_assoc, Nat.reduceAdd] using
        TagCardinality.card_words_le (⌊(ε⁻¹) ^ 11⌋₊ + 1) ⌊(ε⁻¹) ^ 2⌋₊
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical
namespace TagCardinality
theorem log_le_half {t : ℝ} (ht : 0 < t) : Real.log t ≤ t / 2 := by
  have htwo := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
  have hhalf := Real.log_le_sub_one_of_pos (by positivity : 0 < t / 2)
  rw [Real.log_div (ne_of_gt ht) (by norm_num)] at hhalf
  linarith
theorem uniformBound_lt_exp {t : ℝ} (ht : 1 ≤ t) :
    (((⌊t ^ 11⌋₊ + 2) ^ ⌊t ^ 2⌋₊ : ℕ) : ℝ) < Real.exp (8 * t ^ 3) := by
  have htpos : 0 < t := by linarith
  have hone : 1 ≤ t ^ 11 := one_le_pow₀ ht
  have hbase : (⌊t ^ 11⌋₊ : ℝ) + 2 ≤ 3 * t ^ 11 := by
    have hf := Nat.floor_le (pow_nonneg htpos.le 11)
    linarith
  have hbasepos : 0 < (⌊t ^ 11⌋₊ : ℝ) + 2 := by positivity
  have hlogbase : Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤ 2 + 11 * (t / 2) := by
    have hm := Real.log_le_log hbasepos hbase
    rw [Real.log_mul (by norm_num : (3 : ℝ) ≠ 0) (ne_of_gt (pow_pos htpos 11)),
      Real.log_pow] at hm
    have hthree := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)
    have hhalf := log_le_half htpos
    norm_num only [Nat.cast_ofNat] at hm
    linarith
  have hlognonneg : 0 ≤ Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) := by
    apply Real.log_nonneg
    have hn : (0 : ℝ) ≤ ⌊t ^ 11⌋₊ := Nat.cast_nonneg _
    linarith
  have hR : (⌊t ^ 2⌋₊ : ℝ) ≤ t ^ 2 := Nat.floor_le (sq_nonneg t)
  have hlog :
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) < 8 * t ^ 3 := by
    calc
      (⌊t ^ 2⌋₊ : ℝ) * Real.log ((⌊t ^ 11⌋₊ : ℝ) + 2) ≤
          t ^ 2 * (2 + 11 * (t / 2)) :=
        mul_le_mul hR hlogbase hlognonneg (sq_nonneg t)
      _ < t ^ 2 * (8 * t) :=
        mul_lt_mul_of_pos_left (by linarith) (sq_pos_of_pos htpos)
      _ = 8 * t ^ 3 := by ring
  apply (Real.log_lt_iff_lt_exp (by positivity)).mp
  simpa only [Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat, Real.log_pow] using hlog
end TagCardinality
theorem signedTags_card_lt_exp (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 1 < D) (hε : 0 < ε) (hεone : ε ≤ 1) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) := by
  have ht : 1 ≤ ε⁻¹ := (one_le_inv₀ hε).mpr hεone
  exact lt_of_le_of_lt (by exact_mod_cast signedTags_card_le_uniform upper P label hD hε)
    (TagCardinality.uniformBound_lt_exp ht)
theorem signedTags_card_lt_exp_source (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (label : ℕ → ℕ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((signedTags upper P D ε label).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) :=
  signedTags_card_lt_exp upper P label (by linarith) hε (by linarith)
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
variable {ι : Type*}
noncomputable def sequenceDivisibility (I : Finset ι) (a : ι → ℕ) (d : ℕ) : ℝ :=
  ∑ i ∈ I, if d ∣ a i then 1 else 0
noncomputable def sequenceSifted (I : Finset ι) (a : ι → ℕ) (P : Finset ℕ) : ℝ :=
  ∑ i ∈ I, if (a i).Coprime (P.prod id) then 1 else 0
noncomputable def sequenceRemainder (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) (d : ℕ) : ℝ :=
  sequenceDivisibility I a d - X * g d
noncomputable def signedFamilyRemainder (upper : Bool) (P : Finset ℕ) (D ε : ℝ)
    (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
    signedFamilyTerm upper P D ε t d * sequenceRemainder I a X g d
theorem sum_gcd_divisors_eq_filtered {M : ℕ} (hM : M ≠ 0) (n : ℕ) (f : ℕ → ℝ) :
    (∑ d ∈ (n.gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, if d ∣ n then f d else 0 := by
  have hg : n.gcd M ≠ 0 := by
    intro hz
    have hd := Nat.gcd_dvd_right n M
    rw [hz, zero_dvd_iff] at hd
    exact hM hd
  have hs : (n.gcd M).divisors = M.divisors.filter (fun d => d ∣ n) := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
    tauto
  rw [hs, Finset.sum_filter]
theorem sequence_divisor_sum (I : Finset ι) (a : ι → ℕ) {M : ℕ}
    (hM : M ≠ 0) (f : ℕ → ℝ) :
    (∑ i ∈ I, ∑ d ∈ ((a i).gcd M).divisors, f d) =
      ∑ d ∈ M.divisors, f d * sequenceDivisibility I a d := by
  simp only [sum_gcd_divisors_eq_filtered hM, sequenceDivisibility, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro d _
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp
theorem signedFamily_main_remainder_identity (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (I : Finset ι) (a : ι → ℕ) (X : ℝ)
    (g : ArithmeticFunction ℝ) :
    X * signedFamilyDensity upper P D ε label g +
        signedFamilyRemainder upper P D ε label I a X g =
      ∑ d ∈ (P.prod id).divisors,
        signedFamilyAggregate upper P D ε label d * sequenceDivisibility I a d := by
  have hr :
      signedFamilyRemainder upper P D ε label I a X g =
        ∑ d ∈ (P.prod id).divisors,
          signedFamilyAggregate upper P D ε label d * sequenceRemainder I a X g d := by
    rw [signedFamilyRemainder, Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro d _
    rw [signedFamilyAggregate_apply, Finset.sum_mul]
  rw [hr, signedFamilyDensity, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro d _
  unfold sequenceRemainder
  ring
theorem signedFamily_sequence_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P \ geometricSmallPrimes P D ε, (p : ℝ) < Real.sqrt D)
    (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) :
    let label := geometricSieveLabel D ε
    X * signedFamilyDensity false P D ε label g +
        signedFamilyRemainder false P D ε label I a X g ≤ sequenceSifted I a P ∧
      sequenceSifted I a P ≤ X * signedFamilyDensity true P D ε label g +
        signedFamilyRemainder true P D ε label I a X g := by
  dsimp only
  rw [signedFamily_main_remainder_identity, signedFamily_main_remainder_identity]
  have hM : P.prod id ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [← sequence_divisor_sum I a hM, ← sequence_divisor_sum I a hM]
  exact ⟨Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).1),
    Finset.sum_le_sum (fun i _ =>
    (signedFamilyAggregate_canonical_gcd_divisor_sum_bounds P hP hD hε hεsmall hcut (a i)).2)⟩
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction
open scoped Classical
theorem signedFamilyTerm_squarefree_dvd_primorial (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (t : List ℕ) {n : ℕ}
    (hn : signedFamilyTerm upper P D ε t n ≠ 0) (hsf : Squarefree n) :
    n ∣ P.prod id := by
  have hsub := signedFamilyTerm_primeSupported upper P D ε t n hn
  simpa only [id_eq, Nat.prod_primeFactors_of_squarefree hsf] using
    Finset.prod_dvd_prod_of_subset n.primeFactors P id hsub
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
noncomputable def externalInternalLevel (Q ε : ℝ) : ℝ :=
  Q ^ (1 + ε + ε ^ 9)⁻¹
theorem externalInternalLevel_level {Q ε : ℝ} (hQ : 0 ≤ Q)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    externalInternalLevel Q ε ^ (1 + ε + ε ^ 9) = Q := by
  have hc : 1 + ε + ε ^ 9 ≠ 0 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  rw [externalInternalLevel, ← Real.rpow_mul hQ, inv_mul_cancel₀ hc, Real.rpow_one]
theorem externalInternalLevel_ge_threshold {D₀ Q ε : ℝ} (hD₀ : 0 ≤ D₀)
    (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hQ : D₀ ^ (1 + ε + ε ^ 9) ≤ Q) :
    D₀ ≤ externalInternalLevel Q ε := by
  have hc : 0 < 1 + ε + ε ^ 9 := by
    linarith [(external_dilation_bounds hε hεsmall).1]
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hD₀ _) hQ (inv_nonneg.mpr hc.le)
  rw [← Real.rpow_mul hD₀, mul_inv_cancel₀ hc.ne', Real.rpow_one] at hp
  exact hp
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open Finset ArithmeticFunction SmallRosser
open scoped Classical
noncomputable def externalEdgePrimes (P : Finset ℕ) (D : ℝ) : Finset ℕ :=
  P.filter (fun p => (p : ℝ) < Real.sqrt D)
noncomputable def externalTags (upper : Bool) (P : Finset ℕ) (D ε z : ℝ) :
    Finset (List ℕ) :=
  if z ≤ Real.sqrt D then signedTags upper P D ε (geometricSieveLabel D ε)
  else if upper then
    signedTags true (externalEdgePrimes P D) D ε (geometricSieveLabel D ε)
  else {[]}
noncomputable def externalTerm (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (t : List ℕ) : ArithmeticFunction ℝ :=
  if z ≤ Real.sqrt D then signedFamilyTerm upper P D ε t
  else if upper then signedFamilyTerm true (externalEdgePrimes P D) D ε t else 0
noncomputable def externalDensity (upper : Bool) (P : Finset ℕ) (D ε z : ℝ)
    (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * g d
noncomputable def externalRemainder {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ) (X : ℝ) (g : ArithmeticFunction ℝ) : ℝ :=
  ∑ t ∈ externalTags upper P D ε z, ∑ d ∈ (P.prod id).divisors,
    externalTerm upper P D ε z t d * sequenceRemainder I a X g d
theorem sequenceSifted_nonneg {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    (P : Finset ℕ) : 0 ≤ sequenceSifted I a P := by
  apply sum_nonneg
  intro i _
  split_ifs <;> norm_num
theorem sequenceSifted_antitone {ι : Type*} (I : Finset ι) (a : ι → ℕ)
    {B P : Finset ℕ} (hBP : B ⊆ P) :
    sequenceSifted I a P ≤ sequenceSifted I a B := by
  apply sum_le_sum
  intro i _
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  by_cases h : (a i).Coprime (P.prod id)
  · simp only [if_pos h, if_pos (Nat.Coprime.of_dvd_right hdiv h), le_refl]
  · simp only [if_neg h]
    split_ifs <;> norm_num
theorem signedFamilyTerm_sum_subcarrier (upper : Bool) {B P : Finset ℕ}
    (hBP : B ⊆ P) (hP : ∀ p ∈ P, p.Prime) (D ε : ℝ) (t : List ℕ) (r : ℕ → ℝ) :
    (∑ d ∈ (P.prod id).divisors, signedFamilyTerm upper B D ε t d * r d) =
      ∑ d ∈ (B.prod id).divisors, signedFamilyTerm upper B D ε t d * r d := by
  have hP0 : P.prod id ≠ 0 := prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  have hB0 : B.prod id ≠ 0 := prod_ne_zero_iff.mpr
    (fun p hp => (hP p (hBP hp)).ne_zero)
  have hdiv := prod_dvd_prod_of_subset B P id hBP
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.dvd_of_mem_divisors hd).trans hdiv, hP0⟩
  · intro d hd hnot
    have hz : signedFamilyTerm upper B D ε t d = 0 := by
      by_contra hn
      have hsf : Squarefree d := fun x hx =>
        primeProduct_squarefree P hP x (hx.trans (Nat.dvd_of_mem_divisors hd))
      exact hnot (Nat.mem_divisors.mpr
        ⟨signedFamilyTerm_squarefree_dvd_primorial upper B D ε t hn hsf, hB0⟩)
    simp only [hz, zero_mul]
theorem signedFamilyDensity_eq_member_sum (upper : Bool) (P : Finset ℕ)
    (D ε : ℝ) (label : ℕ → ℕ) (g : ArithmeticFunction ℝ) :
    signedFamilyDensity upper P D ε label g =
      ∑ t ∈ signedTags upper P D ε label, ∑ d ∈ (P.prod id).divisors,
        signedFamilyTerm upper P D ε t d * g d := by
  rw [signedFamilyDensity, sum_comm]
  apply sum_congr rfl
  intro d _
  rw [signedFamilyAggregate_apply, sum_mul]
theorem externalDensity_eq (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (g : ArithmeticFunction ℝ) :
    externalDensity upper P D ε z g =
      if z ≤ Real.sqrt D then
        signedFamilyDensity upper P D ε (geometricSieveLabel D ε) g
      else if upper then signedFamilyDensity true (externalEdgePrimes P D) D ε
        (geometricSieveLabel D ε) g else 0 := by
  unfold externalDensity externalTags externalTerm
  split_ifs with hz hu
  · simp only [signedFamilyDensity_eq_member_sum]
  · rw [signedFamilyDensity_eq_member_sum]
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t g
  · simp
theorem externalRemainder_eq {ι : Type*} (upper : Bool) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (D ε z : ℝ) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    externalRemainder upper P D ε z I a X g =
      if z ≤ Real.sqrt D then
        signedFamilyRemainder upper P D ε (geometricSieveLabel D ε) I a X g
      else if upper then signedFamilyRemainder true (externalEdgePrimes P D) D ε
        (geometricSieveLabel D ε) I a X g else 0 := by
  unfold externalRemainder externalTags externalTerm
  split_ifs with hz hu
  · rfl
  · unfold signedFamilyRemainder
    apply sum_congr rfl
    intro t _
    exact signedFamilyTerm_sum_subcarrier true (filter_subset _ _) hP D ε t _
  · simp
theorem zero_wellFactorable {Q : ℝ} (hQ : 1 ≤ Q) :
    WellFactorable (0 : ArithmeticFunction ℝ) Q := by
  refine ⟨hQ, ?_, ?_, ?_⟩
  · simp [BoundedOne]
  · simp [SupportedAt]
  · intro A B _ _ _
    exact ⟨0, 0, by simp [BoundedOne], by simp [SupportedAt],
      by simp [BoundedOne], by simp [SupportedAt], by simp⟩
theorem externalTags_card_and_wellFactorable (upper : Bool) (P : Finset ℕ)
    {D ε : ℝ} (z : ℝ) (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8) :
    ((externalTags upper P D ε z).card : ℝ) < Real.exp (8 * (ε⁻¹) ^ 3) ∧
      ∀ t ∈ externalTags upper P D ε z,
        WellFactorable (externalTerm upper P D ε z t) (D ^ (1 + ε + ε ^ 9)) := by
  unfold externalTags externalTerm
  split_ifs with hz hu
  · exact ⟨signedTags_card_lt_exp_source upper P _ hD hε hεsmall,
      signedTags_common_wellFactorable upper P _ hD hε hεsmall⟩
  · exact ⟨signedTags_card_lt_exp_source true _ _ hD hε hεsmall,
      signedTags_common_wellFactorable true _ _ hD hε hεsmall⟩
  · constructor
    · simp only [card_singleton, Nat.cast_one]
      exact Real.one_lt_exp_iff.mpr (by positivity)
    · intro t _
      apply zero_wellFactorable
      exact Real.one_le_rpow (by linarith) (by
        linarith [(external_dilation_bounds hε hεsmall).1])
theorem externalFamily_sequence_sieve {ι : Type*} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {D ε z : ℝ}
    (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
    (hcut : ∀ p ∈ P, (p : ℝ) < z) (I : Finset ι) (a : ι → ℕ)
    (X : ℝ) (g : ArithmeticFunction ℝ) :
    X * externalDensity false P D ε z g + externalRemainder false P D ε z I a X g ≤
        sequenceSifted I a P ∧
      sequenceSifted I a P ≤
        X * externalDensity true P D ε z g + externalRemainder true P D ε z I a X g := by
  rw [externalDensity_eq false P hP, externalDensity_eq true P hP,
    externalRemainder_eq false P hP, externalRemainder_eq true P hP]
  by_cases hz : z ≤ Real.sqrt D
  · simp only [hz, if_true]
    exact signedFamily_sequence_sieve P hP hD hε hεsmall
      (fun p hp => (hcut p (mem_sdiff.mp hp).1).trans_le hz) I a X g
  · simp only [hz, if_false, Bool.false_eq_true, if_true, mul_zero, add_zero]
    refine ⟨sequenceSifted_nonneg I a P, ?_⟩
    have hB : externalEdgePrimes P D ⊆ P := filter_subset _ _
    exact (sequenceSifted_antitone I a hB).trans
      (signedFamily_sequence_sieve _ (fun p hp => hP p (hB hp)) hD hε hεsmall
        (fun p hp => (mem_filter.mp (mem_sdiff.mp hp).1).2) I a X g).2
end MathlibNt.SieveTheory.LiLiuPrereqWF
end

open Filter Finset Real
open MathlibNt.SieveTheory MathlibNt.SieveTheory.LiLiuPrereqWF
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open TwinH2.Iwaniec
open scoped Classical BigOperators Topology
namespace H2CanonicalWeightsEvidence
noncomputable def coeff (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
    let t := d.primeFactors \ B
    let m := (d.primeFactors ∩ B).prod id
    let g (j : ℕ) := D^(e^2*(1+e^9)^j)
    let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
    let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
      let J := t.filter (p≤·)
      J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
    let large : ℝ := if Even t.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
    let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
      (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
    if d.primeFactors ⊆ A then large *
      (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0

private theorem large_levels {e : ℝ} (he : 0<e) (he8 : e<1/8) :
    ∀ᶠ Q : ℝ in atTop, 0≤Q ∧ 2≤externalInternalLevel Q e ∧ sqrt (externalInternalLevel Q e)<sqrt Q := by
  filter_upwards [eventually_ge_atTop ((4:ℝ)^(1+e+e^9)),eventually_ge_atTop (4:ℝ)] with Q hthreshold hQ
  have hD := externalInternalLevel_ge_threshold (by norm_num : (0:ℝ)≤4) he he8 hthreshold
  have hQ0 : 0≤Q := by linarith
  let D := externalInternalLevel Q e
  have hD1 : 1<D := by dsimp [D]; linarith
  have hless : D<Q := calc
    D = D^(1:ℝ) := (Real.rpow_one _).symm
    _ < D^(1+e+e^9) := Real.rpow_lt_rpow_of_exponent_lt hD1 (external_dilation_bounds he he8).1
    _ = Q := externalInternalLevel_level hQ0 he he8
  exact ⟨hQ0,by linarith,Real.sqrt_lt_sqrt (by dsimp [D] at *; linarith) hless⟩

private theorem explicit_large (D e : ℝ) (s : Finset ℕ) :
    let b (p : ℕ) := geometricLower D e (e^9) (geometricSieveLabel D e p)
    let cut (u : ℕ → ℝ) := (∏ p ∈ s, u p)<D ∧ ∀ p ∈ s,
      let J := s.filter (p≤·)
      J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
    normalizedSignedSet true b (fun p => (b p)^(1+e^9)) D s =
      if Even s.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑s : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0) := by
  dsimp only
  by_cases h : Even s.card
  · simp only [normalizedSignedSet,normalizedUpperSet,if_true,if_pos h] <;> split <;>
      first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm
  · simp only [normalizedSignedSet,normalizedUpperSet,if_true,if_neg h] <;> split <;>
      first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm

private theorem explicit_small (A : Finset ℕ) (D e : ℝ) (s : Finset ℕ) (m : ℕ) :
    let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
      (if Even s.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
    signedSmallWeight true A D e s.card m =
      if m ∈ ((geometricSmallPrimes A D e).prod id).divisors ∧ (m:ℝ)<D^e ∧ small
      then (-1:ℝ)^m.primeFactors.card else 0 := by
  dsimp only
  by_cases h : Even s.card
  · rw [signedSmallWeight,if_pos (show LooseSign true s.card from h),
      upperSmallWeight,upperWeight_apply]
    simp only [if_pos h,UpperAdmissibleSet] <;> split <;>
      first | exact if_pos (by assumption) | exact if_neg (by assumption)
  · rw [signedSmallWeight,if_neg (show ¬LooseSign true s.card from h),
      lowerSmallWeight,lowerWeight_apply]
    simp only [if_neg h,LowerAdmissibleSet] <;> split <;>
      first | exact if_pos (by assumption) | exact if_neg (by assumption)

private theorem coefficient_sum {Q e : ℝ} {S : Finset ℕ} (he : 0<e)
    (hS : ∀ p ∈ S, p.Prime) (hD : 2≤externalInternalLevel Q e)
    (hedge : sqrt (externalInternalLevel Q e)<sqrt Q) (d : ℕ) (hd : d∈(S.prod id).divisors) :
    (∑ i ∈ externalTags true S (externalInternalLevel Q e) e (sqrt Q),
      externalTerm true S (externalInternalLevel Q e) e (sqrt Q) i d) = coeff e Q S d := by
  let D := externalInternalLevel Q e
  let A := externalEdgePrimes S D
  let B := geometricSmallPrimes A D e
  let t := d.primeFactors \ B
  have hD1 : 1<D := by dsimp [D]; linarith
  have hA (p : ℕ) (hp : p∈A) : p.Prime := hS _ (mem_filter.mp hp).1
  have hcut : ∀ p ∈ A \ B, (p:ℝ)<sqrt D := by
    intro p hp
    have hpA : p ∈ S.filter (fun q : ℕ => (q:ℝ)<sqrt D) := (mem_sdiff.mp hp).1
    exact (mem_filter.mp hpA).2
  have hsquare : Squarefree (S.prod id) := by
    refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hn => ?_) (fun p hp => (hS p hp).squarefree)
    exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hn)
  have hd' := hsquare.squarefree_of_dvd (Nat.mem_divisors.mp hd).1
  change (∑ i ∈ externalTags true S D e (sqrt Q),
    externalTerm true S D e (sqrt Q) i d)=_
  have hlarge : ¬ sqrt Q ≤ sqrt D := not_le_of_gt hedge
  simp only [externalTags,externalTerm,if_neg hlarge,if_true]
  change (∑ i ∈ signedTags true A D e (geometricSieveLabel D e), signedFamilyTerm true A D e i d) = _
  rw [←signedFamilyAggregate_apply]
  by_cases hsub : d.primeFactors ⊆ A
  · rw [signedFamilyAggregate_squarefree_normalized true A (geometricSieveLabel D e) hD he
      (geometricSieveLabel_mem A hA hD1 he) (geometricSieveLabel_head_lt A hA hD1 he hcut) hd' hsub]
    change _ = if d.primeFactors ⊆ A then _ else _
    rw [if_pos hsub]
    exact congrArg₂ (·*·) (explicit_large D e t) (explicit_small A D e t _)
  · change _ = if d.primeFactors ⊆ A then _ else _
    rw [if_neg hsub,signedFamilyAggregate_apply]
    apply sum_eq_zero
    intro i _
    by_contra hn
    exact hsub (signedFamilyTerm_primeSupported true A D e i d hn)

theorem h1 :
    let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
      let D := Q^(1+e+e^9)⁻¹
      let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
      let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
      let t := d.primeFactors \ B
      let m := (d.primeFactors ∩ B).prod id
      let g (j : ℕ) := D^(e^2*(1+e^9)^j)
      let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
      let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
        let J := t.filter (p≤·)
        J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
      let large : ℝ := if Even t.card then (if cut b then 1 else 0)
        else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
      let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
        (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
      if d.primeFactors ⊆ A then large *
        (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
    let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
    let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
      ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
    ∀ e : ℝ, 0<e → e<1/8 → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) →
      ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
        (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ d ∈ (S.prod id).divisors,
          (∑ i ∈ s, ((w i) d).re) = W e Q S d := by
  dsimp only
  intro e he he8
  refine ⟨exp (8*(e⁻¹)^3),(exp_pos _).le,?_⟩
  filter_upwards [large_levels he he8] with Q hQ
  intro S hS
  let D := externalInternalLevel Q e
  let z := sqrt Q
  obtain ⟨hcard,hw⟩ := externalTags_card_and_wellFactorable true S z hQ.2.1 he he8
  rw [externalInternalLevel_level hQ.1 he he8] at hw
  refine ⟨externalTags true S D e z,fun i => toComplex (externalTerm true S D e z i),
    hcard.le,(fun i hi => toComplex_wellFactorable (hw i hi)),?_⟩
  intro d hd
  exact coefficient_sum he (fun p hp => (hS p hp).1) hQ.2.1 hQ.2.2 d hd

theorem h2 :
    let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
      let D := Q^(1+e+e^9)⁻¹
      let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
      let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
      let t := d.primeFactors \ B
      let m := (d.primeFactors ∩ B).prod id
      let g (j : ℕ) := D^(e^2*(1+e^9)^j)
      let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
      let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
        let J := t.filter (p≤·)
        J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
      let large : ℝ := if Even t.card then (if cut b then 1 else 0)
        else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
      let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
        (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
      if d.primeFactors ⊆ A then large *
        (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
    ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → ∀ n : ℕ,
      (if n.Coprime (S.prod id) then 1 else 0 : ℝ) ≤
        ∑ d ∈ (S.prod id).divisors, if d ∣ n then W e Q S d else 0 := by
  dsimp only
  intro e he he8
  filter_upwards [large_levels he he8] with Q hQ
  intro S hS n
  let D := externalInternalLevel Q e
  let z := sqrt Q
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => (hS p hp).1
  have h := (externalFamily_sequence_sieve S hprime hQ.2.1 he he8 (fun p hp => (hS p hp).2.2)
    ({n}:Finset ℕ) id 0 (0:ArithmeticFunction ℝ)).2
  simp only [zero_mul,zero_add,externalRemainder,sequenceSifted,sequenceRemainder,sequenceDivisibility,
    sum_singleton,id_eq,sub_zero] at h
  apply h.trans_eq
  rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  change (∑ i ∈ externalTags true S D e z, externalTerm true S D e z i d *
    (if d ∣ n then 1 else 0)) = if d ∣ n then coeff e Q S d else 0
  by_cases hdn : d ∣ n
  · simpa only [if_pos hdn,mul_one] using coefficient_sum he hprime hQ.2.1 hQ.2.2 d hd
  · simp [hdn]


end H2CanonicalWeightsEvidence

theorem OMA.h2SievePrimitivesUnion :
  let W (e Q : ℝ) (S : Finset ℕ) (d : ℕ) :=
    let D := Q^(1+e+e^9)⁻¹
    let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
    let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
    let t := d.primeFactors \ B
    let m := (d.primeFactors ∩ B).prod id
    let g (j : ℕ) := D^(e^2*(1+e^9)^j)
    let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
    let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
      let J := t.filter (p≤·)
      J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
    let large : ℝ := if Even t.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
    let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
      (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
    if d.primeFactors ⊆ A then large *
      (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  (
    ∀ e : ℝ, 0<e → e<1/8 → ∃ L : ℝ, 0≤L ∧ ∀ᶠ Q : ℝ in atTop,
      ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) →
      ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
        (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ d ∈ (S.prod id).divisors,
          (∑ i ∈ s, ((w i) d).re) = W e Q S d
  ) ∧ (
    ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → ∀ n : ℕ,
      (if n.Coprime (S.prod id) then 1 else 0 : ℝ) ≤
        ∑ d ∈ (S.prod id).divisors, if d ∣ n then W e Q S d else 0
  ) := ⟨H2CanonicalWeightsEvidence.h1, H2CanonicalWeightsEvidence.h2⟩

/-
Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright 2026 UyNewNas

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

section H2SieveDimension

/-! A uniform interval product bound for odd primes from the elementary Mertens estimate. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

-- The Euler–Maclaurin and elementary Mertens arguments were adapted from
-- PrimeNumberTheoremAnd (Apache-2.0), IEANTN/Mertens.lean at revision 0f15a38c619298b5cd786d39a84dd4bb8997324c.
-- The passage to the odd-prime Euler product is from the Apache-2.0 goldbach-lean project.

section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
theorem one_eq_o_log_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log (log x)) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
end Real
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem one_eq_o_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log x) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp tendsto_log_atTop
theorem sum_mangoldt_div_eq_log' :
    (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! E₁Λ.bounded using 1
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
theorem sum_log_prime_div_eq_log' : E₁p =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop, E₁p]
    exact ⟨ log 4 + 4, 1, fun _ ↦ sum_log_prime_div_eq_log ⟩
theorem sum_log_prime_div_eq_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! sum_log_prime_div_eq_log' using 1
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
end Mertens

namespace H2UpperWeightsInterval
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (n : ℕ) : ℝ :=
  ∑ p ∈ (range (n+1)).filter Nat.Prime, 1/(p:ℝ)
private theorem mertens_second_theorem : ∃ B C : ℝ, ∀ n : ℕ, 2≤n →
    |primeReciprocalSum n-(log (log n)+B)| ≤ C/log n := by
  refine ⟨Mertens.M,log 4+6+Mertens.E₁,?_⟩
  intro n hn
  have h := Mertens.E₂p.abs_le (x:=(n:ℝ)) (by exact_mod_cast hn)
  have hsets : (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := by
    ext p
    simp only [mem_filter,mem_Ioc,mem_range]
    constructor
    · rintro ⟨⟨_,hp⟩,hprime⟩
      exact ⟨by omega,hprime⟩
    · rintro ⟨hp,hprime⟩
      exact ⟨⟨hprime.pos,by omega⟩,hprime⟩
  simpa only [Mertens.E₂p,Nat.floor_natCast,hsets,primeReciprocalSum,sub_add_eq_sub_sub] using h
private theorem log_one_sub_bound {t : ℝ} (ht0 : 0 < t) (htle : t ≤ 1 / 2) :
    |log (1 - t) + t| ≤ 2 * t ^ 2 := by
  have hpos : 0 < 1 - t := by linarith
  have hne : 1 - t ≠ 0 := ne_of_gt hpos
  have hub : log (1 - t) ≤ -t := by
    have h := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlb : -t - 2 * t ^ 2 ≤ log (1 - t) := by
    have hrec2 : 1 / (1 - t) ≤ 1 + 2 * t := by
      rw [div_le_iff₀ hpos]
      nlinarith
    have hmul : t / (1 - t) ≤ t * (1 + 2 * t) := by
      simpa [div_eq_mul_inv] using
        mul_le_mul_of_nonneg_left hrec2 (le_of_lt ht0)
    calc
      -t - 2 * t ^ 2 = -(t * (1 + 2 * t)) := by ring
      _ ≤ -(t / (1 - t)) := neg_le_neg hmul
      _ = 1 - (1 - t)⁻¹ := by field_simp [hne]; ring
      _ ≤ log (1 - t) := Real.one_sub_inv_le_log_of_pos hpos
  rw [abs_le]
  constructor <;> nlinarith
private lemma goldbach_local_factor_pos {p : ℕ} (hp2 : 2 < p) :
    0 < 1 - 1 / ((p : ℝ) - 1) := by
  have hp3 : (3 : ℝ) ≤ p := by exact_mod_cast hp2
  have hrec : 1 / ((p : ℝ) - 1) ≤ 1 / 2 :=
    one_div_le_one_div_of_le (by norm_num) (by linarith)
  linarith
private lemma log_goldbach_inverse_factor_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
      1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
  have hp3 : 3 ≤ p := by omega
  have hpm1 : 0 < (p : ℝ) - 1 := by
    have : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    linarith
  have ht : 0 < 1 / ((p : ℝ) - 1) := div_pos one_pos hpm1
  have htle : 1 / ((p : ℝ) - 1) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num)
    have : (2 : ℝ) ≤ (p : ℝ) - 1 := by
      have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
      linarith
    linarith
  have hlocal := log_one_sub_bound ht htle
  have hlog :
      log (1 - 1 / ((p : ℝ) - 1))⁻¹ ≤
        1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 := by
    rw [Real.log_inv]
    have := (abs_le.mp hlocal).1
    nlinarith
  have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hpm1ne : (p : ℝ) - 1 ≠ 0 := ne_of_gt hpm1
  have hmain :
      1 / ((p : ℝ) - 1) + 2 * (1 / ((p : ℝ) - 1)) ^ 2 ≤
        1 / (p : ℝ) + 12 / (p : ℝ) ^ 2 := by
    have hp3r : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    field_simp [hp0, hpm1ne]
    nlinarith [sq_nonneg ((p : ℝ) - 3)]
  exact hlog.trans hmain
theorem exists_log_goldbach_inverse_interval_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k n : ℕ, 2 ≤ k → k ≤ n →
      ∀ s : Finset ℕ,
        (∀ p ∈ s, p.Prime ∧ k < p ∧ p ≤ n) →
        log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log n / log k) + (2 * C + 24) / log k := by
  obtain ⟨B, C, hM⟩ := mertens_second_theorem
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hC : 0 ≤ C := by
    have h := hM 2 (by norm_num)
    have : 0 ≤ C / log 2 := le_trans (abs_nonneg _) h
    simpa using (le_div_iff₀ hlog2).mp this
  refine ⟨C, hC, ?_⟩
  intro k n hk hkn s hs
  have hk1 : (1 : ℝ) < k := by exact_mod_cast (by omega : 1 < k)
  have hlogk : 0 < log k := Real.log_pos hk1
  have hn2 : 2 ≤ n := le_trans hk hkn
  have hn1 : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hlogn : 0 < log n := Real.log_pos hn1
  let T := (Finset.Ioo k (n + 1)).filter Nat.Prime
  have hsub : s ⊆ T := by
    intro p hp
    rcases hs p hp with ⟨hpp, hkp, hpn⟩
    simp only [T, Finset.mem_filter, Finset.mem_Ioo]
    exact ⟨⟨hkp, by omega⟩, hpp⟩
  have hlogprod :
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := by
    apply Real.log_prod
    intro p hp
    exact (inv_pos.mpr (goldbach_local_factor_pos
      (lt_of_le_of_lt hk (hs p hp).2.1))).ne'
  have hlocal :
      (∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
        (∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2)) := by
    apply Finset.sum_le_sum
    intro p hp
    exact log_goldbach_inverse_factor_le (hs p hp).1
      (lt_of_le_of_lt hk (hs p hp).2.1)
  have hrecip :
      (∑ p ∈ s, 1 / (p : ℝ)) ≤
        primeReciprocalSum n - primeReciprocalSum k := by
    have hT :
        (∑ p ∈ T, 1 / (p : ℝ)) =
          primeReciprocalSum n - primeReciprocalSum k := by
      let Pn := (Finset.range (n + 1)).filter Nat.Prime
      let Pk := (Finset.range (k + 1)).filter Nat.Prime
      have hPk : Pk ⊆ Pn := by
        intro p hp
        simp only [Pk, Pn, Finset.mem_filter, Finset.mem_range] at hp ⊢
        exact ⟨by omega, hp.2⟩
      have hTdiff : T = Pn \ Pk := by
        ext p
        simp only [T, Pn, Pk, Finset.mem_filter, Finset.mem_Ioo,
          Finset.mem_sdiff, Finset.mem_range]
        constructor
        · rintro ⟨⟨hkp, hpn⟩, hp⟩
          exact ⟨⟨hpn, hp⟩, by
            intro hpk
            omega⟩
        · rintro ⟨⟨hpn, hp⟩, hnot⟩
          refine ⟨⟨?_, hpn⟩, hp⟩
          by_contra hkp
          apply hnot
          exact ⟨Nat.lt_succ_iff.mpr (le_of_not_gt hkp), hp⟩
      rw [hTdiff, Finset.sum_sdiff_eq_sub hPk]
      rfl
    calc
      (∑ p ∈ s, 1 / (p : ℝ)) ≤ ∑ p ∈ T, 1 / (p : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub
          (fun p _ _ => div_nonneg zero_le_one (by positivity))
      _ = primeReciprocalSum n - primeReciprocalSum k := hT
  have hMrecip :
      primeReciprocalSum n - primeReciprocalSum k ≤
        log (log n / log k) + 2 * C / log k := by
    have hMn := hM n hn2
    have hMk := hM k hk
    have hupper :
        primeReciprocalSum n ≤ log (log n) + B + C / log n := by
      linarith [(abs_le.mp hMn).2]
    have hlower :
        log (log k) + B - C / log k ≤ primeReciprocalSum k := by
      linarith [(abs_le.mp hMk).1]
    have hCdiv : C / log n ≤ C / log k := by
      apply div_le_div_of_nonneg_left hC hlogk
      exact Real.log_le_log (by positivity) (by exact_mod_cast hkn)
    have hlogs :
        log (log n) - log (log k) = log (log n / log k) := by
      rw [← Real.log_div hlogn.ne' hlogk.ne']
    calc
      primeReciprocalSum n - primeReciprocalSum k ≤
          (log (log n) - log (log k)) + C / log n + C / log k := by
        linarith
      _ ≤ log (log n / log k) + 2 * C / log k := by
        rw [hlogs]
        have htwo : 2 * C / log k = C / log k + C / log k := by ring
        rw [htwo]
        linarith
  have hsq :
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤ 2 / (k : ℝ) := by
    calc
      (∑ p ∈ s, 1 / (p : ℝ) ^ 2) ≤
          ∑ p ∈ Finset.Ioo k (n + 1), 1 / (p : ℝ) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun p hp => (Finset.mem_filter.mp (hsub hp)).1)
          (fun p _ _ => by positivity)
      _ ≤ 2 / ((k : ℝ) + 1) := by
        simpa only [one_div] using (sum_Ioo_inv_sq_le (α := ℝ) k (n + 1))
      _ ≤ 2 / (k : ℝ) := by
        apply div_le_div_of_nonneg_left (by norm_num)
        positivity
        linarith
  have hloginv : 1 / (k : ℝ) ≤ 1 / log k := by
    apply one_div_le_one_div_of_le hlogk
    have := Real.log_le_sub_one_of_pos (by exact_mod_cast (Nat.zero_lt_of_lt hk) :
      0 < (k : ℝ))
    linarith
  calc
    log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) =
        ∑ p ∈ s, log (1 - 1 / ((p : ℝ) - 1))⁻¹ := hlogprod
    _ ≤ ∑ p ∈ s, (1 / (p : ℝ) + 12 / (p : ℝ) ^ 2) := hlocal
    _ = (∑ p ∈ s, 1 / (p : ℝ)) + 12 * (∑ p ∈ s, 1 / (p : ℝ) ^ 2) := by
      rw [Finset.sum_add_distrib]
      congr 1
      symm
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro p hp
      ring
    _ ≤ (primeReciprocalSum n - primeReciprocalSum k) +
        12 * (2 / (k : ℝ)) :=
      add_le_add (hrecip) (mul_le_mul_of_nonneg_left hsq (by norm_num))
    _ ≤ log (log n / log k) + (2 * C + 24) / log k := by
      have h24 : 24 / (k : ℝ) ≤ 24 / log k := by
        calc
          24 / (k : ℝ) = 24 * (1 / (k : ℝ)) := by ring
          _ ≤ 24 * (1 / log k) :=
            mul_le_mul_of_nonneg_left hloginv (by norm_num)
          _ = 24 / log k := by ring
      have htwentyfour : 12 * (2 / (k : ℝ)) = 24 / (k : ℝ) := by ring
      calc
        (primeReciprocalSum n - primeReciprocalSum k) + 12 * (2 / (k : ℝ)) ≤
            log (log n / log k) + 2 * C / log k + 24 / log k := by
              rw [htwentyfour]
              linarith
        _ = log (log n / log k) + (2 * C + 24) / log k := by ring
theorem exists_goldbach_inverse_interval_bound :
    ∃ K : ℝ, 1 < K ∧ ∀ s : Finset ℕ,
      (∀ p ∈ s, p.Prime ∧ 2 < p) →
      ∀ z₁ z₂ : ℝ, 2 ≤ z₁ → z₁ ≤ z₂ →
        (∀ p ∈ s, z₁ ≤ (p : ℝ) ∧ (p : ℝ) < z₂) →
        (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log z₂ / log z₁ * (1 + K / log z₁) := by
  obtain ⟨C, hC, hinterval⟩ := exists_log_goldbach_inverse_interval_bound
  let A : ℝ := 2 * C + 24
  let D : ℝ := 2 * A + 2 * log 2
  let K : ℝ := D * exp (D / log 2) + 2
  have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
  have hA : 0 ≤ A := by dsimp [A]; linarith only [hC]
  have hD : 0 < D := by dsimp [D]; positivity
  have hK : 1 < K := by
    have : 0 < D * exp (D / log 2) := mul_pos hD (Real.exp_pos _)
    dsimp [K]
    linarith only [this]
  refine ⟨K, hK, ?_⟩
  intro s hs z₁ z₂ hz₁ hz₁₂ hsinterval
  have hz₁pos : 0 < z₁ := by linarith only [hz₁]
  have hz₂pos : 0 < z₂ := hz₁pos.trans_le hz₁₂
  have hlogz₁ : 0 < log z₁ := Real.log_pos (by linarith only [hz₁])
  have hlogz₁₂ : log z₁ ≤ log z₂ := Real.log_le_log hz₁pos hz₁₂
  have hlogz₂ : 0 < log z₂ := hlogz₁.trans_le hlogz₁₂
  have hratio_pos : 0 < log z₂ / log z₁ := div_pos hlogz₂ hlogz₁
  let k : ℕ := max 2 (Nat.ceil z₁ - 1)
  let n : ℕ := max k (Nat.floor z₂)
  have hk2 : 2 ≤ k := le_max_left _ _
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hceil1 : 1 ≤ Nat.ceil z₁ := by
    have := Nat.le_ceil z₁
    by_contra h
    have : Nat.ceil z₁ = 0 := by omega
    simp only [this, Nat.cast_zero] at *
    linarith
  have hpredcast : ((Nat.ceil z₁ - 1 : ℕ) : ℝ) = (Nat.ceil z₁ : ℝ) - 1 := by
    rw [Nat.cast_sub hceil1, Nat.cast_one]
  have hklez₁ : (k : ℝ) ≤ z₁ := by
    dsimp [k]
    rw [Nat.cast_max, max_le_iff, hpredcast]
    exact ⟨hz₁, by linarith only [Nat.ceil_lt_add_one hz₁pos.le]⟩
  have hz₁lek : z₁ ≤ (k : ℝ) + 1 := by
    have hpred : (Nat.ceil z₁ : ℝ) - 1 ≤ (k : ℝ) := by
      rw [← hpredcast]
      exact_mod_cast (le_max_right 2 (Nat.ceil z₁ - 1))
    linarith [Nat.le_ceil z₁]
  have hkhalf : z₁ / 2 ≤ (k : ℝ) := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    linarith only [this, hz₁lek]
  have hnlez₂ : (n : ℝ) ≤ z₂ := by
    dsimp [n]
    rw [Nat.cast_max, max_le_iff]
    exact ⟨hklez₁.trans hz₁₂, Nat.floor_le hz₂pos.le⟩
  have hkn : k ≤ n := le_max_left _ _
  have hlogk : 0 < log (k : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < k by omega))
  have hlogn : 0 < log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hbound := hinterval k n hk2 hkn s (by
    intro p hp
    refine ⟨(hs p hp).1, ?_, ?_⟩
    · have hceil : Nat.ceil z₁ ≤ p := Nat.ceil_le.mpr (hsinterval p hp).1
      have hp2 := (hs p hp).2
      dsimp [k]
      omega
    · exact (Nat.le_floor (hsinterval p hp).2.le).trans (le_max_right _ _))
  have hlogk_half : log z₁ / 2 ≤ log (k : ℝ) := by
    have hk2r : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have hz₁sq : z₁ ≤ (k : ℝ) ^ 2 := by nlinarith only [hk2r, hz₁lek]
    have h := Real.log_le_log hz₁pos hz₁sq
    rw [Real.log_pow] at h
    norm_num only [Nat.cast_ofNat] at h
    linarith only [h]
  have hlogk_lower : log z₁ - log 2 ≤ log (k : ℝ) := by
    calc
      log z₁ - log 2 = log (z₁ / 2) :=
        (Real.log_div hz₁pos.ne' (by norm_num)).symm
      _ ≤ log (k : ℝ) := Real.log_le_log (by positivity) hkhalf
  have hAdiv : A / log (k : ℝ) ≤ 2 * A / log z₁ := by
    apply (div_le_div_iff₀ hlogk hlogz₁).mpr
    nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hA]
  have hlogratio : log (log z₁ / log (k : ℝ)) ≤ 2 * log 2 / log z₁ := by
    calc
      log (log z₁ / log (k : ℝ)) ≤ log z₁ / log (k : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (div_pos hlogz₁ hlogk)
      _ = (log z₁ - log (k : ℝ)) / log (k : ℝ) := by field_simp
      _ ≤ log 2 / log (k : ℝ) :=
        div_le_div_of_nonneg_right (by linarith only [hlogk_lower]) hlogk.le
      _ ≤ 2 * log 2 / log z₁ := by
        apply (div_le_div_iff₀ hlogk hlogz₁).mpr
        nlinarith only [mul_le_mul_of_nonneg_left hlogk_half hlog2.le]
  have hinner : log (log (n : ℝ) / log (k : ℝ)) ≤
      log (log z₂ / log (k : ℝ)) :=
    Real.log_le_log (div_pos hlogn hlogk)
      (div_le_div_of_nonneg_right
        (Real.log_le_log (by positivity) hnlez₂) hlogk.le)
  have hsplit : log (log z₂ / log (k : ℝ)) =
      log (log z₂ / log z₁) + log (log z₁ / log (k : ℝ)) := by
    rw [Real.log_div hlogz₂.ne' hlogk.ne',
      Real.log_div hlogz₂.ne' hlogz₁.ne', Real.log_div hlogz₁.ne' hlogk.ne']
    ring
  have hlogprod : log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
      log (log z₂ / log z₁) + D / log z₁ := by
    calc
      log (∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹) ≤
          log (log (n : ℝ) / log (k : ℝ)) + A / log (k : ℝ) := hbound
      _ ≤ log (log z₂ / log (k : ℝ)) + 2 * A / log z₁ :=
        add_le_add hinner hAdiv
      _ ≤ log (log z₂ / log z₁) +
          (2 * log 2 / log z₁ + 2 * A / log z₁) := by
        rw [hsplit]
        linarith only [hlogratio]
      _ = log (log z₂ / log z₁) + D / log z₁ := by dsimp [D]; ring
  have hx : 0 ≤ D / log z₁ := by positivity
  have hxupper : D / log z₁ ≤ D / log 2 :=
    div_le_div_of_nonneg_left hD.le hlog2
      (Real.log_le_log (by norm_num) hz₁)
  have hexp : exp (D / log z₁) ≤ 1 + K / log z₁ := by
    have htangent := mul_le_mul_of_nonneg_right
      (Real.add_one_le_exp (-(D / log z₁))) (Real.exp_pos (D / log z₁)).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at htangent
    have hmul := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hxupper) hx
    calc
      exp (D / log z₁) ≤ 1 + (D / log z₁) * exp (D / log 2) := by
        nlinarith only [htangent, hmul]
      _ ≤ 1 + K / log z₁ := by
        have hKdiv : K / log z₁ =
            (D / log z₁) * exp (D / log 2) + 2 / log z₁ := by
          dsimp only [K]
          ring
        rw [hKdiv]
        have hslack : 0 ≤ (2 : ℝ) / log z₁ := by positivity
        linarith only [hslack]
  have hprodpos : 0 < ∏ p ∈ s, (1 - 1 / ((p : ℝ) - 1))⁻¹ :=
    Finset.prod_pos (fun p hp => inv_pos.mpr (goldbach_local_factor_pos (hs p hp).2))
  have hprodexp := Real.exp_le_exp.mpr hlogprod
  rw [Real.exp_log hprodpos, Real.exp_add, Real.exp_log hratio_pos] at hprodexp
  exact hprodexp.trans (mul_le_mul_of_nonneg_left hexp hratio_pos.le)
end H2UpperWeightsInterval

open Filter Finset Real
open scoped Classical BigOperators Topology

theorem OMA.H2SieveDimension :
  let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
    (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
      log z/log x*(1+K/log x)
  ∃ K : ℝ, 0≤K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → interval S K := by
  obtain ⟨K,hK,hbound⟩ := H2UpperWeightsInterval.exists_goldbach_inverse_interval_bound
  refine ⟨K, by linarith, ?_⟩
  intro S hS x z hx hxz
  apply hbound _ (fun p hp => hS p (mem_filter.mp hp).1) x z hx hxz.le
  exact fun _ hp => (mem_filter.mp hp).2.2

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/

end H2SieveDimension

open Filter Finset Real
open scoped BigOperators Classical Topology

theorem OMA.h2SieveWeightsAndDimension :
  let W := canonicalJointWeight
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
    ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
  let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
    (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
      log z/log x*(1+K/log x)
  (∀ e : ℝ, 0<e → e<1/8 → ∃ L≥(0:ℝ), ∀ᶠ Q : ℝ in atTop,
    ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) →
    (∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
      (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ d ∈ (S.prod id).divisors,
        (∑ i ∈ s, ((w i) d).re) = W e Q S d) ∧ (∀ n : ℕ,
    (if n.Coprime (S.prod id) then 1 else 0 : ℝ) ≤
      ∑ d ∈ (S.prod id).divisors, if d ∣ n then W e Q S d else 0)) ∧ (∃ K : ℝ, 0≤K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → interval S K) := by
  dsimp only [canonicalJointWeight]
  obtain ⟨hFactor,hMajorant⟩ := OMA.h2SievePrimitivesUnion
  refine ⟨?_,OMA.H2SieveDimension⟩
  intro e he he8
  obtain ⟨L,hL,hQ⟩ := hFactor e he he8
  refine ⟨L,hL,?_⟩
  filter_upwards [hQ,hMajorant e he he8] with Q hf hm
  exact fun S hS => ⟨hf S hS,hm S hS⟩
end

section
section H2SieveRoundingHelpers
open Filter Finset Real
open scoped BigOperators Classical Topology

/- Compare the rounded and ordinary Rosser sums and control the change of cutoff. -/
-- Credit: @ZJU-LAPUTA
-- Adapted Apache-2.0 material from subfish-zhou/goldbach-lean, revision 9d4c3a4.

set_option maxHeartbeats 5000000 in
private theorem sum_powerset_superset_prod (R A : Finset ℕ) (hA : A ⊆ R)
    (g : ℕ → ℝ) :
    (∑ s ∈ R.powerset.filter (fun s => A ⊆ s), ∏ p ∈ s, g p) =
      (∏ p ∈ A, g p) * ∏ p ∈ R \ A, (1 + g p) := by
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply Finset.sum_bij (fun s _ => s \ A)
  · intro s hs
    exact mem_powerset.mpr
      (fun p hp => mem_sdiff.mpr
        ⟨mem_powerset.mp (mem_filter.mp hs).1 (mem_sdiff.mp hp).1,
          (mem_sdiff.mp hp).2⟩)
  · intro s hs t ht heq
    calc
      s = s \ A ∪ A := (sdiff_union_of_subset (mem_filter.mp hs).2).symm
      _ = t \ A ∪ A := congrArg (fun u => u ∪ A) heq
      _ = t := sdiff_union_of_subset (mem_filter.mp ht).2
  · intro t ht
    have hsub := mem_powerset.mp ht
    have hdis : Disjoint t A := disjoint_left.mpr
      (fun p hp hpa => (mem_sdiff.mp (hsub hp)).2 hpa)
    refine ⟨t ∪ A, mem_filter.mpr ⟨mem_powerset.mpr ?_, subset_union_right⟩, ?_⟩
    · exact union_subset
        (fun p hp => (mem_sdiff.mp (hsub hp)).1) hA
    · exact union_sdiff_cancel_right hdis
  · intro s hs
    simpa only [mul_comm] using (Finset.prod_sdiff (f := g) (mem_filter.mp hs).2).symm

set_option maxHeartbeats 5000000 in
private theorem sum_powerset_contains_pair_prod (R : Finset ℕ) (g : ℕ → ℝ)
    {p q : ℕ} (hp : p ∈ R) (hq : q ∈ R) (hpq : p ≠ q) :
    (∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r) =
      g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
  have hpair : ({p, q} : Finset ℕ) ⊆ R :=
    insert_subset_iff.mpr ⟨hp, singleton_subset_iff.mpr hq⟩
  simpa only [insert_subset_iff, singleton_subset_iff, Finset.prod_pair hpq] using
    sum_powerset_superset_prod R {p, q} hpair g

set_option maxHeartbeats 5000000 in
private theorem plusProduct_le_euler_mul_square {g : ℕ → ℝ}
    (R : Finset ℕ) {A : ℝ}
    (hg : ∀ p ∈ R, 0 ≤ g p ∧ g p < 1)
    (hA : (∏ p ∈ R, (1 - g p))⁻¹ ≤ A) :
    (∏ p ∈ R, (1 + g p)) ≤ (∏ p ∈ R, (1 - g p)) * A ^ 2 := by
  let V := ∏ p ∈ R, (1 - g p)
  have hV : 0 < V := Finset.prod_pos fun p hp => sub_pos.mpr (hg p hp).2
  have hprod : (∏ p ∈ R, (1 + g p)) * V ≤ 1 := by
    rw [show V = ∏ p ∈ R, (1 - g p) from rfl, ← Finset.prod_mul_distrib]
    exact Finset.prod_le_one
      (fun p hp => mul_nonneg (by linarith [(hg p hp).1])
        (sub_nonneg.mpr (hg p hp).2.le))
      (fun p _ => by nlinarith [sq_nonneg (g p)])
  have hAV : 1 ≤ A * V := (inv_le_iff_one_le_mul₀ hV).mp hA
  have hpow : 1 ≤ (A * V) ^ 2 := one_le_pow₀ hAV
  apply (mul_le_mul_iff_left₀ hV).mp
  nlinarith [show (A * V) ^ 2 = V * (V * A ^ 2) by ring]

set_option maxHeartbeats 5000000 in
private theorem sum_le_inverseProduct_sub_one (S : Finset ℕ) (g : ℕ → ℝ)
    (hg : ∀ p ∈ S, 0 ≤ g p ∧ g p < 1) :
    (∑ p ∈ S, g p) ≤ (∏ p ∈ S, (1 - g p)⁻¹) - 1 := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
      have hgp := hg p (mem_insert_self _ _)
      have hgS : ∀ q ∈ S, 0 ≤ g q ∧ g q < 1 :=
        fun q hq => hg q (mem_insert_of_mem hq)
      have hi := ih hgS
      have hsum : 0 ≤ ∑ q ∈ S, g q := sum_nonneg (fun q hq => (hgS q hq).1)
      have hfactor : 1 + g p ≤ (1 - g p)⁻¹ := by
        rw [inv_eq_one_div]
        apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
        nlinarith [sq_nonneg (g p)]
      rw [sum_insert hp, prod_insert hp]
      have hm := mul_le_mul_of_nonneg_left (show 1 + ∑ q ∈ S, g q ≤
          ∏ q ∈ S, (1 - g q)⁻¹ by linarith)
        (inv_nonneg.mpr (sub_nonneg.mpr hgp.2.le))
      have hn := mul_le_mul_of_nonneg_right hfactor (show 0 ≤ 1 + ∑ q ∈ S, g q by positivity)
      nlinarith [mul_nonneg hgp.1 hsum]

set_option maxHeartbeats 5000000 in
private theorem rough_parameters {D ε : ℝ} (hD : 2 ≤ D) (hε : 0 < ε)
    (hεsmall : ε < 1 / 8) (hlarge : 1 ≤ ε ^ 2 * Real.log D) :
    2 ≤ D ^ (ε ^ 2) ∧ D ^ (ε ^ 2) < D ∧
      0 < Real.log D ∧ Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D := by
  have hD0 : 0 < D := by linarith
  have hlog : Real.log (D ^ (ε ^ 2)) = ε ^ 2 * Real.log D :=
    Real.log_rpow hD0 _
  have hu : Real.exp 1 ≤ D ^ (ε ^ 2) := by
    apply (Real.log_le_log_iff (Real.exp_pos _) (Real.rpow_pos_of_pos hD0 _)).mp
    simpa only [Real.log_exp, hlog] using hlarge
  refine ⟨(by linarith [Real.add_one_le_exp (1 : ℝ)] : (2 : ℝ) ≤ Real.exp 1).trans hu,
    ?_, Real.log_pos (by linarith), hlog⟩
  calc
    D ^ (ε ^ 2) < D ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by nlinarith)
    _ = D := Real.rpow_one _

set_option maxHeartbeats 5000000 in
private theorem boundary_scalar {ε L K : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L) (hK : 0 ≤ K) (ht : 1 ≤ ε ^ 2 * L) :
    2 * ((1 + K / (ε ^ 2 * L)) / ε ^ 2) ^ 3 *
        (3 * ε ^ 7 + 2 * K / (ε ^ 2 * L)) ≤
      10 * (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) *
        L ^ (-(1 / 3 : ℝ))) := by
  let t := ε ^ 2 * L
  let x := t ^ (-(1 / 3 : ℝ))
  let H := Real.exp (6 * K + 2)
  have ht0 : 0 < t := by dsimp [t]; positivity
  have hx0 : 0 ≤ x := Real.rpow_nonneg ht0.le _
  have hi0 : 0 ≤ t⁻¹ := inv_nonneg.mpr ht0.le
  have hi1 : t⁻¹ ≤ 1 := (inv_le_one₀ ht0).mpr ht
  have hix : t⁻¹ ≤ x := by
    calc
      t⁻¹ = t ^ (-1 : ℝ) := (Real.rpow_neg_one _).symm
      _ ≤ x := Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
  have hi2 : t⁻¹ ^ 2 ≤ x := by nlinarith
  have hi3 : t⁻¹ ^ 3 ≤ x := by
    have hh : t⁻¹ ^ 2 ≤ 1 := pow_le_one₀ hi0 hi1
    have hm := mul_le_mul_of_nonneg_right hh hi0
    nlinarith
  have he : 1 + K ≤ Real.exp K := by linarith [Real.add_one_le_exp K]
  have he3 : (1 + K) ^ 3 ≤ Real.exp (3 * K) := by
    calc
      _ ≤ Real.exp K ^ 3 := pow_le_pow_left₀ (by linarith) he 3
      _ = _ := by
        rw [show 3 * K = K + K + K by ring, Real.exp_add, Real.exp_add]
        ring
  have hf : (1 + K / t) ^ 3 ≤ 1 + Real.exp (3 * K) * x := by
    have h1 := mul_le_mul_of_nonneg_left hix (show 0 ≤ 3 * K by positivity)
    have h2 := mul_le_mul_of_nonneg_left hi2 (show 0 ≤ 3 * K ^ 2 by positivity)
    have h3 := mul_le_mul_of_nonneg_left hi3 (pow_nonneg hK 3)
    have h4 := mul_le_mul_of_nonneg_right he3 hx0
    rw [div_eq_mul_inv]
    nlinarith
  have hf' : (1 + K / t) ^ 3 ≤ Real.exp (3 * K) := by
    apply le_trans _ he3
    apply pow_le_pow_left₀ (by positivity)
    have hm := mul_le_mul_of_nonneg_left hi1 hK
    rw [div_eq_mul_inv]
    linarith
  have htail : K / t * (1 + K / t) ^ 3 ≤ Real.exp (4 * K) * x := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hix hK) hf'
      (by positivity : 0 ≤ (1 + K / t) ^ 3) (mul_nonneg hK hx0)
    have hKexp : K ≤ Real.exp K := by linarith
    have hm := mul_le_mul_of_nonneg_right hKexp
      (mul_nonneg (Real.exp_pos (3 * K)).le hx0)
    have hid : Real.exp (4 * K) = Real.exp K * Real.exp (3 * K) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rw [hid, div_eq_mul_inv]
    simp only [div_eq_mul_inv] at hmul
    nlinarith
  have h3H : Real.exp (3 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have h4H : Real.exp (4 * K) ≤ H := Real.exp_le_exp.mpr (by linarith)
  have hH0 : 0 ≤ H := (Real.exp_pos _).le
  have hε6 : ε ^ 6 ≤ 1 := pow_le_one₀ hε.le hε1
  have hεinv : ε ≤ (ε ^ 6)⁻¹ := by
    rw [inv_eq_one_div]
    apply (le_div_iff₀ (pow_pos hε 6)).mpr
    nlinarith [mul_le_mul_of_nonneg_left hε6 hε.le]
  have hbudget : x / ε ^ 6 ≤ (ε ^ 8)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
    have he6 : ε ^ 6 ≤ ε ^ 2 := by
      have hh : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
      nlinarith [mul_le_mul_of_nonneg_left hh (sq_nonneg ε),
        show ε ^ 6 = ε ^ 2 * ε ^ 4 by ring]
    have hx : x ≤ (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity)
        (mul_le_mul_of_nonneg_right he6 hL.le) (by norm_num)
    have hid : (ε ^ 6 * L) ^ (-(1 / 3 : ℝ)) =
        (ε ^ 2)⁻¹ * L ^ (-(1 / 3 : ℝ)) := by
      rw [Real.mul_rpow (by positivity) hL.le, ← Real.rpow_natCast_mul hε.le]
      norm_num
    apply (div_le_iff₀ (pow_pos hε 6)).mpr
    rw [hid] at hx
    calc
      _ ≤ _ := hx
      _ = _ := by field_simp
  have hmain : 2 * ((1 + K / t) / ε ^ 2) ^ 3 *
      (3 * ε ^ 7 + 2 * K / t) ≤ 6 * ε + 10 * H * (x / ε ^ 6) := by
    have hfirst := mul_le_mul_of_nonneg_left hf (show 0 ≤ 6 * ε by positivity)
    have hsecond := mul_le_mul_of_nonneg_left htail
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hfirstH := mul_le_mul_of_nonneg_right h3H hx0
    have hsecondH := mul_le_mul_of_nonneg_right h4H hx0
    have hfirstH' := mul_le_mul_of_nonneg_left hfirstH (show 0 ≤ 6 * ε by positivity)
    have hsecondH' := mul_le_mul_of_nonneg_left hsecondH
      (show 0 ≤ 4 / ε ^ 6 by positivity)
    have hpay := mul_le_mul_of_nonneg_right hεinv (mul_nonneg hH0 hx0)
    have hid : 2 * ((1 + K / t) / ε ^ 2) ^ 3 * (3 * ε ^ 7 + 2 * K / t) =
        6 * ε * (1 + K / t) ^ 3 +
          (4 / ε ^ 6) * (K / t * (1 + K / t) ^ 3) := by
      field_simp
      ring
    rw [hid]
    simp only [div_eq_mul_inv] at *
    nlinarith
  have hp := mul_le_mul_of_nonneg_left hbudget (show 0 ≤ 10 * H by positivity)
  dsimp [t, H] at hmain hp
  nlinarith

set_option maxHeartbeats 5000000 in
private theorem geometry :
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let primeBox (P : Finset ℕ) (D ε θ : ℝ) (j : ℕ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ boxLower D ε θ j ≤ (p : ℝ) ∧
      (p : ℝ) < boxLower D ε θ (j + 1))
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
  let normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if RoundedSupport true b D s then 1 else 0
    else
      if TightRoundedSupport true b c D s then -1 else 0
  let normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if TightRoundedSupport false b c D s then 1 else 0
    else
      if RoundedSupport false b D s then -1 else 0
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  (∀ {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) (j : ℕ), 1 ≤ boxLower D ε θ j) ∧
  (∀ (P : Finset ℕ) (D ε θ : ℝ) (j p : ℕ), p ∈ primeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
        boxLower D ε θ j ≤ (p : ℝ) ∧
        (p : ℝ) < boxLower D ε θ (j + 1)) ∧
  (∀ (P : Finset ℕ) {D ε θ : ℝ} (hD : 0 ≤ D)
      (j p : ℕ) (hp : p ∈ primeBox P D ε θ j), (p : ℝ) < boxLower D ε θ j ^ (1 + θ)) ∧
  (∀ {upper : Bool} {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbc : ∀ p ∈ s, b p ≤ c p) (h : RoundedSupport upper c D s), RoundedSupport upper b D s) ∧
  (∀ (D : ℝ) (s : Finset ℕ), RoundedSupport false (fun p : ℕ => (p : ℝ)) D s ↔
        ((s.prod id : ℕ) : ℝ) < D ∧ LowerAdmissibleSet D s) ∧
  (∀ (D : ℝ) (s : Finset ℕ), RoundedSupport true (fun p : ℕ => (p : ℝ)) D s ↔
        ((s.prod id : ℕ) : ℝ) < D ∧ UpperAdmissibleSet D s) ∧
  (∀ {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p), upperSetWeight D s ≤ normalizedUpperSet b c D s) ∧
  (∀ {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p), normalizedLowerSet b c D s ≤ setWeight D s) ∧
  (∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε), ∀ p ∈ P \ smallPrimes P D ε,
        p ∈ primeBox P D ε (ε ^ 9) (boxIndex D ε p)) := by
  intro boxLower primeBox smallPrimes LowerAdmissibleSet setWeight UpperAdmissibleSet upperSetWeight RoundedSetAdmissible RoundedSupport TightRoundedSupport normalizedUpperSet normalizedLowerSet boxIndex
  have geometricLower_one_le {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) (j : ℕ) :
      1 ≤ boxLower D ε θ j :=
    Real.one_le_rpow hD (mul_nonneg (sq_nonneg _) (pow_nonneg (by linarith) _))
  have geometricLower_monotone {D ε θ : ℝ} (hD : 1 ≤ D) (hθ : 0 ≤ θ) :
      Monotone (boxLower D ε θ) := by
    intro i j hij
    exact Real.rpow_le_rpow_of_exponent_le hD
      (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith) hij) (sq_nonneg ε))
  have geometricLower_succ {D ε θ : ℝ} (hD : 0 ≤ D) (j : ℕ) :
      boxLower D ε θ (j + 1) = boxLower D ε θ j ^ (1 + θ) := by
    unfold boxLower
    rw [← Real.rpow_mul hD, pow_succ (1 + θ) j, mul_assoc]
  have mem_geometricPrimeBox (P : Finset ℕ) (D ε θ : ℝ) (j p : ℕ) :
      p ∈ primeBox P D ε θ j ↔ p ∈ P ∧ p.Prime ∧
        boxLower D ε θ j ≤ (p : ℝ) ∧
        (p : ℝ) < boxLower D ε θ (j + 1) := by
    classical
    simp only [primeBox, Finset.mem_filter]
  have geometricPrimeBox_upper (P : Finset ℕ) {D ε θ : ℝ} (hD : 0 ≤ D)
      (j p : ℕ) (hp : p ∈ primeBox P D ε θ j) :
      (p : ℝ) < boxLower D ε θ j ^ (1 + θ) := by
    rw [← geometricLower_succ hD]
    exact (mem_geometricPrimeBox _ _ _ _ _ _).mp hp |>.2.2.2
  have roundedSetAdmissible_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
      RoundedSetAdmissible false (fun p : ℕ => (p : ℝ)) D s ↔
        LowerAdmissibleSet D s := by
    simp only [RoundedSetAdmissible, LowerAdmissibleSet,
      Bool.false_eq_true, ↓reduceIte, Nat.even_iff, Nat.cast_prod, id_eq]
  have roundedSetAdmissible_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
      RoundedSetAdmissible true (fun p : ℕ => (p : ℝ)) D s ↔
        UpperAdmissibleSet D s := by
    simp only [RoundedSetAdmissible, UpperAdmissibleSet,
      ↓reduceIte, Nat.not_even_iff_odd, Nat.odd_iff, Nat.cast_prod, id_eq]
  have roundedSupport_mono {upper : Bool} {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbc : ∀ p ∈ s, b p ≤ c p) (h : RoundedSupport upper c D s) :
      RoundedSupport upper b D s := by
    refine ⟨lt_of_le_of_lt (Finset.prod_le_prod hb hbc) h.1, ?_⟩
    intro p hp hpar
    apply lt_of_le_of_lt _ (h.2 p hp hpar)
    apply mul_le_mul
    · exact Finset.prod_le_prod
        (fun q hq => hb q (Finset.mem_filter.mp hq).1)
        (fun q hq => hbc q (Finset.mem_filter.mp hq).1)
    · exact pow_le_pow_left₀ (hb p hp) (hbc p hp) 2
    · exact sq_nonneg _
    · exact Finset.prod_nonneg
        (fun q hq => (hb q (Finset.mem_filter.mp hq).1).trans
          (hbc q (Finset.mem_filter.mp hq).1))
  have roundedSupport_cast_lower_iff (D : ℝ) (s : Finset ℕ) :
      RoundedSupport false (fun p : ℕ => (p : ℝ)) D s ↔
        ((s.prod id : ℕ) : ℝ) < D ∧ LowerAdmissibleSet D s := by
    simp only [RoundedSupport, roundedSetAdmissible_cast_lower_iff, Nat.cast_prod, id_eq]
  have roundedSupport_cast_upper_iff (D : ℝ) (s : Finset ℕ) :
      RoundedSupport true (fun p : ℕ => (p : ℝ)) D s ↔
        ((s.prod id : ℕ) : ℝ) < D ∧ UpperAdmissibleSet D s := by
    simp only [RoundedSupport, roundedSetAdmissible_cast_upper_iff, Nat.cast_prod, id_eq]
  have upperSetWeight_le_normalizedUpperSet {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
      upperSetWeight D s ≤ normalizedUpperSet b c D s := by
    have hlo :
        (((s.prod id : ℕ) : ℝ) < D ∧ UpperAdmissibleSet D s) →
          RoundedSupport true b D s :=
      fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_upper_iff D s).mpr h)
    have hhi : TightRoundedSupport true b c D s →
        ((s.prod id : ℕ) : ℝ) < D ∧ UpperAdmissibleSet D s :=
      fun h => (roundedSupport_cast_upper_iff D s).mp
        (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
    unfold upperSetWeight normalizedUpperSet
    split_ifs <;> simp_all
    linarith
  have normalizedLowerSet_le_setWeight {b c : ℕ → ℝ} {D : ℝ}
      {s : Finset ℕ} (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ)) (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
      normalizedLowerSet b c D s ≤ setWeight D s := by
    have hlo :
        (((s.prod id : ℕ) : ℝ) < D ∧ LowerAdmissibleSet D s) →
          RoundedSupport false b D s :=
      fun h => roundedSupport_mono hb hbp ((roundedSupport_cast_lower_iff D s).mpr h)
    have hhi : TightRoundedSupport false b c D s →
        ((s.prod id : ℕ) : ℝ) < D ∧ LowerAdmissibleSet D s :=
      fun h => (roundedSupport_cast_lower_iff D s).mp
        (roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc h.2)
    unfold setWeight normalizedLowerSet
    split_ifs <;> simp_all
    linarith
  have exists_geometric_upper {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε)
      (p : ℕ) : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1) := by
    obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (p : ℝ) hD
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    obtain ⟨j, hj⟩ := pow_unbounded_of_one_lt ((m : ℝ) / ε ^ 2)
      (show (1 : ℝ) < 1 + ε ^ 9 by linarith [pow_pos hε 9])
    have hexp : (m : ℝ) < ε ^ 2 * (1 + ε ^ 9) ^ j := by
      have h := (div_lt_iff₀ hε2).mp hj
      nlinarith
    have hpow := Real.rpow_lt_rpow_of_exponent_lt hD hexp
    rw [Real.rpow_natCast] at hpow
    exact ⟨j, (hm.trans hpow).trans_le
      (geometricLower_monotone (ε := ε) hD.le (pow_nonneg hε.le _) (Nat.le_succ j))⟩
  have geometricSieveLabel_mem (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) :
      ∀ p ∈ P \ smallPrimes P D ε,
        p ∈ primeBox P D ε (ε ^ 9) (boxIndex D ε p) := by
    intro p hp
    obtain ⟨hpP, hpB⟩ := mem_sdiff.mp hp
    have hprime := hP p hpP
    have hbase : boxLower D ε (ε ^ 9) 0 ≤ (p : ℝ) := by
      have hnot : ¬ (p : ℝ) < D ^ (ε ^ 2) := by
        intro h
        exact hpB (mem_filter.mpr ⟨hpP, hprime, h⟩)
      simpa only [boxLower, pow_zero, mul_one] using le_of_not_gt hnot
    have hex := exists_geometric_upper hD hε p
    simp only [boxIndex, dif_pos hex, mem_geometricPrimeBox]
    refine ⟨hpP, hprime, ?_, Nat.find_spec hex⟩
    rcases Nat.eq_zero_or_pos (Nat.find hex) with hzero | hpos
    · simpa only [hzero] using hbase
    · have hmin := Nat.find_min hex (Nat.sub_one_lt_of_lt hpos)
      rw [Nat.sub_add_cancel hpos] at hmin
      exact le_of_not_gt hmin
  exact ⟨geometricLower_one_le,mem_geometricPrimeBox,geometricPrimeBox_upper,roundedSupport_mono,roundedSupport_cast_lower_iff,roundedSupport_cast_upper_iff,upperSetWeight_le_normalizedUpperSet,normalizedLowerSet_le_setWeight,geometricSieveLabel_mem⟩

set_option maxHeartbeats 5000000 in
private theorem signed :
  let LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
  let normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if RoundedSupport true b D s then 1 else 0
    else
      if TightRoundedSupport true b c D s then -1 else 0
  let normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if TightRoundedSupport false b c D s then 1 else 0
    else
      if RoundedSupport false b D s then -1 else 0
  let normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
      (D : ℝ) (S : Finset ℕ) : ℝ :=
    if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
  let roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p
  let ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
    if upper then upperSetWeight D s else setWeight D s
  let roughOrdinaryDensity (upper : Bool) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p
  let RoughCollision (b : ℕ → ℝ) (s : Finset ℕ) : Prop :=
    ¬Set.InjOn b (↑s : Set ℕ)
  let RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s
  let roughCollisionSets (b : ℕ → ℝ) (R : Finset ℕ) :
      Finset (Finset ℕ) :=
    R.powerset.filter (RoughCollision b)
  let roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) : Finset (Finset ℕ) :=
    R.powerset.filter (RoughBoundaryCrossing upper b c D)
  let roughCollisionMass (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughCollisionSets b R, ∏ p ∈ s, g p
  let roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p
  (∀ (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ), RoughBoundaryCrossing upper b c D s ↔
        RoundedSupport upper b D s ∧
          (((∏ p ∈ s, b p) < D ∧ D ≤ ∏ p ∈ s, c p) ∨
            ∃ p ∈ s,
              (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) ∧
              (∏ q ∈ s.filter (fun q => p ≤ q), b q) * b p ^ 2 < D ∧
              D ≤ (∏ q ∈ s.filter (fun q => p ≤ q), c q) * c p ^ 2)) ∧
  (∀ (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ)
      (hb : ∀ p ∈ R, 0 ≤ b p)
      (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
      (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p)
      (hg : ∀ p ∈ R, 0 ≤ g p), 0 ≤ (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
        (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
          roughCollisionMass b R g + roughBoundaryMass upper b c D R g) := by
  intro LowerAdmissibleSet setWeight UpperAdmissibleSet upperSetWeight RoundedSetAdmissible RoundedSupport TightRoundedSupport normalizedUpperSet normalizedLowerSet normalizedSignedSet roughSignedDensity ordinaryRoughSet roughOrdinaryDensity RoughCollision RoughBoundaryCrossing roughCollisionSets roughBoundarySets roughCollisionMass roughBoundaryMass
  obtain ⟨_,_,_,roundedSupport_mono,roundedSupport_cast_lower_iff,roundedSupport_cast_upper_iff,upperSetWeight_le_normalizedUpperSet,normalizedLowerSet_le_setWeight,_⟩ := geometry
  have roughBoundaryCrossing_iff (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) :
      RoughBoundaryCrossing upper b c D s ↔
        RoundedSupport upper b D s ∧
          (((∏ p ∈ s, b p) < D ∧ D ≤ ∏ p ∈ s, c p) ∨
            ∃ p ∈ s,
              (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) ∧
              (∏ q ∈ s.filter (fun q => p ≤ q), b q) * b p ^ 2 < D ∧
              D ≤ (∏ q ∈ s.filter (fun q => p ≤ q), c q) * c p ^ 2) := by
    constructor
    · rintro ⟨hb, hc⟩
      refine ⟨hb, ?_⟩
      by_cases hprod : (∏ p ∈ s, c p) < D
      · have hbad : ¬RoundedSetAdmissible upper c D s :=
          fun h => hc ⟨hprod, h⟩
        simp only [RoundedSetAdmissible, not_forall, not_lt] at hbad
        obtain ⟨p, hp, hpar, hfail⟩ := hbad
        exact Or.inr ⟨p, hp, hpar, hb.2 p hp hpar, hfail⟩
      · exact Or.inl ⟨hb.1, le_of_not_gt hprod⟩
    · rintro ⟨hb, hbad⟩
      refine ⟨hb, ?_⟩
      intro hc
      rcases hbad with hprod | ⟨p, hp, hpar, _, hfail⟩
      · exact (not_lt_of_ge hprod.2) hc.1
      · exact (not_lt_of_ge hfail) (hc.2 p hp hpar)
  have ordinaryRoughSet_eq_support (upper : Bool) (D : ℝ) (s : Finset ℕ) :
      ordinaryRoughSet upper D s =
        if RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s then
          (if Even s.card then 1 else -1) else 0 := by
    have h (u : Bool) : RoundedSupport u (fun p : ℕ => (p : ℝ)) D s ↔
        ((s.prod id : ℕ) : ℝ) < D ∧ (if u then UpperAdmissibleSet D s else LowerAdmissibleSet D s) := by
      cases u
      · exact roundedSupport_cast_lower_iff D s
      · exact roundedSupport_cast_upper_iff D s
    cases upper <;>
      simp only [ordinaryRoughSet, setWeight, upperSetWeight, h, Bool.false_eq_true, if_false, if_true]
  have normalizedSignedSet_eq_ordinaryRoughSet_of_good
      {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
      (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
      (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p)
      (hcollision : ¬RoughCollision b s)
      (hboundary : ¬RoughBoundaryCrossing upper b c D s) :
      normalizedSignedSet upper b c D s = ordinaryRoughSet upper D s := by
    have hinj : Set.InjOn b (↑s : Set ℕ) := not_not.mp hcollision
    have hbc : RoundedSupport upper b D s ↔ RoundedSupport upper c D s :=
      ⟨fun h => Classical.byContradiction (fun hc => hboundary ⟨h, hc⟩),
        roundedSupport_mono hb (fun p hp => (hbp p hp).trans (hpc p hp))⟩
    have hcast : RoundedSupport upper (fun p : ℕ => (p : ℝ)) D s ↔
        RoundedSupport upper b D s :=
      ⟨roundedSupport_mono hb hbp,
        fun h => roundedSupport_mono (fun p _ => Nat.cast_nonneg p) hpc (hbc.mp h)⟩
    simp only [ordinaryRoughSet_eq_support, hcast]
    cases upper <;>
      simp only [normalizedSignedSet, Bool.false_eq_true, if_false, if_true,
        normalizedUpperSet, normalizedLowerSet, TightRoundedSupport, hinj, true_and,
        ← hbc] <;> split_ifs <;> rfl
  have normalizedSignedSet_abs_sub_le_one (upper : Bool) (b c : ℕ → ℝ)
      (D : ℝ) (s : Finset ℕ) :
      |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤ 1 := by
    cases upper <;> by_cases heven : Even s.card <;>
      simp only [normalizedSignedSet, normalizedUpperSet, normalizedLowerSet,
        ordinaryRoughSet, upperSetWeight, setWeight,
        Bool.false_eq_true, if_false, if_true, heven] <;> split_ifs <;> norm_num
  have normalizedSignedSet_directed_nonneg
      {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
      (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
      (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
      0 ≤ (if upper then 1 else -1) *
        (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) := by
    cases upper <;>
      simp only [normalizedSignedSet, ordinaryRoughSet, Bool.false_eq_true,
        if_false, if_true, one_mul, neg_one_mul]
    · linarith [normalizedLowerSet_le_setWeight hb hbp hpc (D := D)]
    · exact sub_nonneg.mpr (upperSetWeight_le_normalizedUpperSet hb hbp hpc)
  have normalizedSignedSet_abs_sub_le_bad
      {upper : Bool} {b c : ℕ → ℝ} {D : ℝ} {s : Finset ℕ}
      (hb : ∀ p ∈ s, 0 ≤ b p)
      (hbp : ∀ p ∈ s, b p ≤ (p : ℝ))
      (hpc : ∀ p ∈ s, (p : ℝ) ≤ c p) :
      |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| ≤
        (if RoughCollision b s then 1 else 0) +
          (if RoughBoundaryCrossing upper b c D s then 1 else 0) := by
    have hunit := normalizedSignedSet_abs_sub_le_one upper b c D s
    by_cases hc : RoughCollision b s <;>
      by_cases hx : RoughBoundaryCrossing upper b c D s <;>
      simp only [hc, hx, if_true, if_false]
    · linarith
    · linarith
    · linarith
    · rw [normalizedSignedSet_eq_ordinaryRoughSet_of_good hb hbp hpc hc hx]
      norm_num
  have roughSignedDensity_comparison
      (upper : Bool) (b c : ℕ → ℝ) (D : ℝ) (R : Finset ℕ) (g : ℕ → ℝ)
      (hb : ∀ p ∈ R, 0 ≤ b p)
      (hbp : ∀ p ∈ R, b p ≤ (p : ℝ))
      (hpc : ∀ p ∈ R, (p : ℝ) ≤ c p)
      (hg : ∀ p ∈ R, 0 ≤ g p) :
      0 ≤ (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
        (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
          roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
    have hid :
        (if upper then (1 : ℝ) else -1) *
            (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) =
          ∑ s ∈ R.powerset, ((if upper then 1 else -1) *
            (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s)) *
            ∏ p ∈ s, g p := by
      simp only [roughSignedDensity, roughOrdinaryDensity, ← Finset.sum_sub_distrib,
        Finset.mul_sum, sub_mul, mul_assoc]
    rw [hid]
    have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
      fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
    constructor
    · apply Finset.sum_nonneg
      intro s hs
      exact mul_nonneg
        (normalizedSignedSet_directed_nonneg
          (fun p hp => hb p (mem_powerset.mp hs hp))
          (fun p hp => hbp p (mem_powerset.mp hs hp))
          (fun p hp => hpc p (mem_powerset.mp hs hp))) (hprod s hs)
    · simp only [roughCollisionMass, roughBoundaryMass, roughCollisionSets,
        roughBoundarySets, Finset.sum_filter, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro s hs
      have hbad := normalizedSignedSet_abs_sub_le_bad
        (upper := upper) (D := D)
        (fun p hp => hb p (mem_powerset.mp hs hp))
        (fun p hp => hbp p (mem_powerset.mp hs hp))
        (fun p hp => hpc p (mem_powerset.mp hs hp))
      have hsign : (if upper then (1 : ℝ) else -1) *
          (normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s) ≤
          |normalizedSignedSet upper b c D s - ordinaryRoughSet upper D s| := by
        cases upper <;> simp only [Bool.false_eq_true, if_false, if_true,
          one_mul, neg_one_mul]
        · exact neg_le_abs _
        · exact le_abs_self _
      convert mul_le_mul_of_nonneg_right (hsign.trans hbad) (hprod s hs) using 1
      simp only [add_mul, ite_mul, one_mul, zero_mul]
  exact ⟨roughBoundaryCrossing_iff,roughSignedDensity_comparison⟩

set_option maxHeartbeats 5000000 in
private theorem collisionSets :
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
  let normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if RoundedSupport true b D s then 1 else 0
    else
      if TightRoundedSupport true b c D s then -1 else 0
  let normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if TightRoundedSupport false b c D s then 1 else 0
    else
      if RoundedSupport false b D s then -1 else 0
  let normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
      (D : ℝ) (S : Finset ℕ) : ℝ :=
    if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  let roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p
  let ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
    if upper then upperSetWeight D s else setWeight D s
  let roughOrdinaryDensity (upper : Bool) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p
  let RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s
  let roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) : Finset (Finset ℕ) :=
    R.powerset.filter (RoughBoundaryCrossing upper b c D)
  let roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p
  let roughCollisionPairMass (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) : ℝ :=
    ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g p * g q
  ∀ (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
      (hg : ∀ p ∈ P \ smallPrimes P D ε, 0 ≤ g p), let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      let c := fun p => b p ^ (1 + ε ^ 9)
      0 ≤ (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
        (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
          (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g +
            roughBoundaryMass upper b c D R g := by
  intro boxLower smallPrimes LowerAdmissibleSet setWeight UpperAdmissibleSet upperSetWeight RoundedSetAdmissible RoundedSupport TightRoundedSupport normalizedUpperSet normalizedLowerSet normalizedSignedSet boxIndex roughSignedDensity ordinaryRoughSet roughOrdinaryDensity RoughBoundaryCrossing roughBoundarySets roughBoundaryMass roughCollisionPairMass
  obtain ⟨geometricLower_one_le,mem_geometricPrimeBox,geometricPrimeBox_upper,_,_,_,_,_,geometricSieveLabel_mem⟩ := geometry
  obtain ⟨_,roughSignedDensity_comparison⟩ := signed
  let RoughCollision (b : ℕ → ℝ) (s : Finset ℕ) : Prop :=
    ¬Set.InjOn b (↑s : Set ℕ)
  let roughCollisionSets (b : ℕ → ℝ) (R : Finset ℕ) :
      Finset (Finset ℕ) :=
    R.powerset.filter (RoughCollision b)
  let roughCollisionMass (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughCollisionSets b R, ∏ p ∈ s, g p
  have roughCollision_iff_exists_pair (b : ℕ → ℝ) (s : Finset ℕ) :
      RoughCollision b s ↔ ∃ p ∈ s, ∃ q ∈ s, p < q ∧ b p = b q := by
    constructor
    · intro hc
      by_contra hn
      apply hc
      intro p hp q hq heq
      by_contra hpq
      rcases lt_or_gt_of_ne hpq with hlt | hgt
      · exact hn ⟨p, hp, q, hq, hlt, heq⟩
      · exact hn ⟨q, hq, p, hp, hgt, heq.symm⟩
    · rintro ⟨p, hp, q, hq, hpq, heq⟩ hinj
      exact (ne_of_lt hpq) (hinj hp hq heq)
  have roughCollisionMass_le_pair_euler (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) (hg : ∀ p ∈ R, 0 ≤ g p) :
      roughCollisionMass b R g ≤
        (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
    have hprod : ∀ s ∈ R.powerset, 0 ≤ ∏ p ∈ s, g p :=
      fun s hs => Finset.prod_nonneg (fun p hp => hg p (mem_powerset.mp hs hp))
    calc
      roughCollisionMass b R g =
          ∑ s ∈ R.powerset, if RoughCollision b s then ∏ p ∈ s, g p else 0 := by
        simp only [roughCollisionMass, roughCollisionSets, Finset.sum_filter]
      _ ≤ ∑ s ∈ R.powerset, ∑ p ∈ R,
          ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
            if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0 := by
        apply Finset.sum_le_sum
        intro s hs
        have hw := hprod s hs
        have hterm : ∀ p q : ℕ,
            0 ≤ (if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0) :=
          fun _ _ => by split_ifs <;> positivity
        by_cases hc : RoughCollision b s
        · rw [if_pos hc]
          obtain ⟨p, hp, q, hq, hpq, heq⟩ :=
            (roughCollision_iff_exists_pair b s).mp hc
          have hqR : q ∈ R.filter (fun q => p < q ∧ b p = b q) :=
            mem_filter.mpr ⟨mem_powerset.mp hs hq, hpq, heq⟩
          have hinner := Finset.single_le_sum (fun q _ => hterm p q) hqR
          have houter := Finset.single_le_sum
            (f := fun p => ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
              if p ∈ s ∧ q ∈ s then ∏ r ∈ s, g r else 0)
            (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q)) (mem_powerset.mp hs hp)
          apply le_trans _ houter
          simpa only [hp, hq, and_self, if_true] using hinner
        · rw [if_neg hc]
          exact Finset.sum_nonneg
            (fun p _ => Finset.sum_nonneg (fun q _ => hterm p q))
      _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
          ∑ s ∈ R.powerset.filter (fun s => p ∈ s ∧ q ∈ s), ∏ r ∈ s, g r := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro p _
        rw [Finset.sum_comm]
        simp only [Finset.sum_filter]
      _ = ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
          g p * g q * ∏ r ∈ R \ {p, q}, (1 + g r) := by
        apply Finset.sum_congr rfl
        intro p hp
        apply Finset.sum_congr rfl
        intro q hq
        exact sum_powerset_contains_pair_prod R g hp (mem_filter.mp hq).1
          (ne_of_lt (mem_filter.mp hq).2.1)
      _ ≤ ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q),
          (∏ r ∈ R, (1 + g r)) * (g p * g q) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro q hq
        have hE : (∏ r ∈ R \ {p, q}, (1 + g r)) ≤ ∏ r ∈ R, (1 + g r) :=
          Finset.prod_le_prod_of_subset_of_one_le sdiff_subset
            (fun r hr => by linarith [hg r (mem_sdiff.mp hr).1])
            (fun r hr _ => by linarith [hg r hr])
        simpa only [mul_comm] using
          mul_le_mul_of_nonneg_left hE (mul_nonneg (hg p hp) (hg q (mem_filter.mp hq).1))
      _ = (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g := by
        simp only [roughCollisionPairMass, Finset.mul_sum]
  have roughSignedDensity_canonical_comparison
      (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
      (hg : ∀ p ∈ P \ smallPrimes P D ε, 0 ≤ g p) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      let c := fun p => b p ^ (1 + ε ^ 9)
      0 ≤ (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
        (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
          roughCollisionMass b R g + roughBoundaryMass upper b c D R g := by
    dsimp only
    apply roughSignedDensity_comparison
    · intro p _
      exact (by norm_num : (0 : ℝ) ≤ 1).trans
        (geometricLower_one_le hD.le (pow_nonneg hε.le _) _)
    · intro p hp
      exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
        (geometricSieveLabel_mem P hP hD hε p hp)).2.2.1
    · intro p hp
      exact (geometricPrimeBox_upper P (by linarith) _ p
        (geometricSieveLabel_mem P hP hD hε p hp)).le
    · exact hg
  have roughSignedDensity_canonical_pair_bound
      (upper : Bool) (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε : ℝ} (hD : 1 < D) (hε : 0 < ε) (g : ℕ → ℝ)
      (hg : ∀ p ∈ P \ smallPrimes P D ε, 0 ≤ g p) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      let c := fun p => b p ^ (1 + ε ^ 9)
      0 ≤ (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ∧
        (if upper then 1 else -1) *
          (roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g) ≤
          (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g +
            roughBoundaryMass upper b c D R g := by
    dsimp only
    obtain ⟨h0, h1⟩ := roughSignedDensity_canonical_comparison upper P hP hD hε g hg
    exact ⟨h0, h1.trans (add_le_add (roughCollisionMass_le_pair_euler _ _ g hg) le_rfl)⟩
  exact roughSignedDensity_canonical_pair_bound

set_option maxHeartbeats 5000000 in
private theorem collisionProducts :
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  let DimensionOne (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
    ∀ w z : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
  let roughCollisionPairMass (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) : ℝ :=
    ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g p * g q
  (∀ (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K), (∏ p ∈ P \ smallPrimes P D ε, (1 + g p)) ≤
        (∏ p ∈ P \ smallPrimes P D ε, (1 - g p)) *
          ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 2) ∧
  (∀ (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (D ε : ℝ) {p : ℕ} (hp : p ∈ P \ smallPrimes P D ε), D ^ (ε ^ 2) ≤ (p : ℝ)) ∧
  (∀ (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K), let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      roughCollisionPairMass b R g ≤
        (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
          ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2)) ∧
  (∀ (P S : Finset ℕ) {g : ℕ → ℝ}
      {K t l r δ : ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) (hK : 0 ≤ K)
      (ht : 1 ≤ t) (hl : t ≤ l) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
      (hwidth : r - l ≤ δ * t)
      (hS : ∀ p ∈ S, p ∈ P ∧ p.Prime ∧ l ≤ Real.log p ∧ Real.log p < r), (∑ p ∈ S, g p) ≤ δ + 2 * K / t) := by
  intro boxLower smallPrimes boxIndex DimensionOne roughCollisionPairMass
  obtain ⟨geometricLower_one_le,mem_geometricPrimeBox,geometricPrimeBox_upper,_,_,_,_,_,geometricSieveLabel_mem⟩ := geometry
  have roughEulerProduct_le_normalized (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      (∏ p ∈ P \ smallPrimes P D ε, (1 + g p)) ≤
        (∏ p ∈ P \ smallPrimes P D ε, (1 - g p)) *
          ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 2 := by
    let u := D ^ (ε ^ 2)
    have hD0 : 0 < D := by linarith
    have hlogD : 0 < Real.log D := Real.log_pos (by linarith)
    have hu0 : 0 < u := Real.rpow_pos_of_pos hD0 _
    have hlogu : Real.log u = ε ^ 2 * Real.log D := Real.log_rpow hD0 _
    have hu2 : 2 ≤ u := by
      have hexp : Real.exp 1 ≤ u := by
        apply (Real.log_le_log_iff (Real.exp_pos _) hu0).mp
        simpa only [Real.log_exp, hlogu] using hlarge
      have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      exact htwo.trans hexp
    have hε2 : ε ^ 2 < 1 := by nlinarith
    have huD : u < D := by
      calc
        u < D ^ (1 : ℝ) :=
          Real.rpow_lt_rpow_of_exponent_lt (by linarith) hε2
        _ = D := Real.rpow_one _
    have hsqrt : Real.sqrt D ≤ D := by
      nlinarith [Real.sq_sqrt hD0.le, Real.sqrt_nonneg D]
    have heq : P \ smallPrimes P D ε =
        P.filter (fun p : ℕ => p.Prime ∧ u ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
      ext p
      constructor
      · intro hp
        obtain ⟨hpP, hpB⟩ := Finset.mem_sdiff.mp hp
        have hlow : u ≤ (p : ℝ) := by
          by_contra hn
          exact hpB (Finset.mem_filter.mpr ⟨hpP, hP p hpP, lt_of_not_ge hn⟩)
        exact Finset.mem_filter.mpr
          ⟨hpP, hP p hpP, hlow, (hcut p hp).trans_le hsqrt⟩
      · intro hp
        obtain ⟨hpP, _, hlow, _⟩ := Finset.mem_filter.mp hp
        exact Finset.mem_sdiff.mpr ⟨hpP, fun hpB =>
          (not_lt_of_ge hlow) (Finset.mem_filter.mp hpB).2.2⟩
    apply plusProduct_le_euler_mul_square _
      (fun p hp => hg p (Finset.mem_sdiff.mp hp).1)
    rw [heq, ← Finset.prod_inv_distrib]
    have h := hdim u D hu2 huD
    rw [hlogu] at h
    convert h using 1
    field_simp
  have interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ} {K w z : ℝ}
      (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) (hw : 2 ≤ w) (hwz : w < z)
      (hS : S ⊆ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z)) :
      (∑ p ∈ S, g p) ≤ Real.log z / Real.log w * (1 + K / Real.log w) - 1 := by
    have hs := sum_le_inverseProduct_sub_one S g
      (fun p hp => hg p (mem_filter.mp (hS hp)).1)
    apply hs.trans
    apply sub_le_sub_right
    apply le_trans _ (hdim w z hw hwz)
    apply Finset.prod_le_prod_of_subset_of_one_le hS
    · intro p hp
      exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hS hp)).1).2.le)
    · intro p hp _
      exact (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
        (by linarith [(hg p (mem_filter.mp hp).1).1])
  have rough_prime_lower (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      (D ε : ℝ) {p : ℕ} (hp : p ∈ P \ smallPrimes P D ε) :
      D ^ (ε ^ 2) ≤ (p : ℝ) := by
    by_contra h
    exact (mem_sdiff.mp hp).2
      (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1, lt_of_not_ge h⟩)
  have sameBox_partner_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
      {D ε K : ℝ} (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K)
      {p : ℕ} (hp : p ∈ P \ smallPrimes P D ε) :
      let R := P \ smallPrimes P D ε
      let b := fun q => boxLower D ε (ε ^ 9) (boxIndex D ε q)
      (∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g q) ≤
        ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D) := by
    dsimp only
    have hpar := rough_parameters hD hε hεsmall hlarge
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p (mem_sdiff.mp hp).1).two_le
    have hp0 : (0 : ℝ) < p := by linarith
    have hp1 : (1 : ℝ) < p := by linarith
    have hθ : 0 < ε ^ 9 := pow_pos hε 9
    have hθ1 : ε ^ 9 ≤ 1 := by
      simpa using pow_le_pow_left₀ hε.le (by linarith : ε ≤ 1) 9
    have hwidth : (p : ℝ) < (p : ℝ) ^ (1 + ε ^ 9) := by
      conv_lhs => rw [← Real.rpow_one (p : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hp1 (by linarith)
    have hsum := interval_sum_le P
      ((P \ smallPrimes P D ε).filter (fun q => p < q ∧
        boxLower D ε (ε ^ 9) (boxIndex D ε p) =
          boxLower D ε (ε ^ 9) (boxIndex D ε q)))
      hg hdim hp2 hwidth (by
        intro q hq
        obtain ⟨hqR, hpq, heq⟩ := mem_filter.mp hq
        have hbp := ((mem_geometricPrimeBox _ _ _ _ _ _).mp
          (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
        have hqu := geometricPrimeBox_upper P (by linarith) _ q
          (geometricSieveLabel_mem P hP (by linarith) hε q hqR)
        change (q : ℝ) < (boxLower D ε (ε ^ 9) (boxIndex D ε q)) ^ (1 + ε ^ 9) at hqu
        rw [← heq] at hqu
        refine mem_filter.mpr ⟨(mem_sdiff.mp hqR).1, hP q (mem_sdiff.mp hqR).1,
          ?_, hqu.trans_le ?_⟩
        · exact_mod_cast hpq.le
        · exact Real.rpow_le_rpow
            ((by norm_num : (0 : ℝ) ≤ 1).trans
              (geometricLower_one_le (by linarith) hθ.le _))
            hbp (by positivity))
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    have hloglow : ε ^ 2 * Real.log D ≤ Real.log (p : ℝ) := by
      rw [← hpar.2.2.2]
      exact Real.log_le_log (by positivity)
        (rough_prime_lower P hP D ε hp)
    have ht0 : 0 < ε ^ 2 * Real.log D := by positivity
    have hdiv : K / Real.log (p : ℝ) ≤ K / (ε ^ 2 * Real.log D) :=
      div_le_div_of_nonneg_left hK ht0 hloglow
    rw [Real.log_rpow hp0, mul_div_cancel_right₀ _ (ne_of_gt hlogp)] at hsum
    have hm := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 1 + ε ^ 9)
    have hn := mul_le_mul_of_nonneg_right (show 1 + ε ^ 9 ≤ 2 by linarith)
      (div_nonneg hK ht0.le)
    apply hsum.trans
    calc
      (1 + ε ^ 9) * (1 + K / Real.log (p : ℝ)) - 1 =
          ε ^ 9 + (1 + ε ^ 9) * (K / Real.log (p : ℝ)) := by ring
      _ ≤ ε ^ 9 + 2 * (K / (ε ^ 2 * Real.log D)) := add_le_add le_rfl (hm.trans hn)
      _ = _ := by ring
  have roughCollisionPairMass_le_dimensionOne (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      roughCollisionPairMass b R g ≤
        (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
          ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) := by
    dsimp only
    have hpar := rough_parameters hD hε hεsmall hlarge
    have hsum := interval_sum_le P (P \ smallPrimes P D ε)
      hg hdim hpar.1 hpar.2.1 (by
        intro p hp
        refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
          rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
        nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D])
    rw [hpar.2.2.2] at hsum
    have htotal : (∑ p ∈ P \ smallPrimes P D ε, g p) ≤
        (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      have hid : Real.log D / (ε ^ 2 * Real.log D) *
          (1 + K / (ε ^ 2 * Real.log D)) =
            (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
        field_simp [ne_of_gt hpar.2.2.1]
      rw [hid] at hsum
      linarith
    calc
      _ ≤ ∑ p ∈ P \ smallPrimes P D ε,
          g p * (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) := by
        unfold roughCollisionPairMass
        apply sum_le_sum
        intro p hp
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left
          (sameBox_partner_sum_le P hP hD hε hεsmall hlarge hK hg hdim hp)
          (hg p (mem_sdiff.mp hp).1).1
      _ = (ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)) *
          ∑ p ∈ P \ smallPrimes P D ε, g p := by rw [← sum_mul]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left htotal (by positivity)
  have log_interval_sum_le (P S : Finset ℕ) {g : ℕ → ℝ}
      {K t l r δ : ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) (hK : 0 ≤ K)
      (ht : 1 ≤ t) (hl : t ≤ l) (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
      (hwidth : r - l ≤ δ * t)
      (hS : ∀ p ∈ S, p ∈ P ∧ p.Prime ∧ l ≤ Real.log p ∧ Real.log p < r) :
      (∑ p ∈ S, g p) ≤ δ + 2 * K / t := by
    have ht0 : 0 < t := by linarith
    have hl0 : 0 < l := lt_of_lt_of_le ht0 hl
    by_cases hlr : l < r
    · have htwo : (2 : ℝ) ≤ Real.exp l := by
        calc
          2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
          _ ≤ Real.exp l := Real.exp_le_exp.mpr (ht.trans hl)
      have hs := interval_sum_le P S hg hdim htwo
        (Real.exp_lt_exp.mpr hlr) (by
          intro p hp
          obtain ⟨hpP, hprime, hpL, hpR⟩ := hS p hp
          have hp0 : (0 : ℝ) < p := by exact_mod_cast hprime.pos
          refine mem_filter.mpr ⟨hpP, hprime, ?_, ?_⟩
          · simpa only [Real.exp_log hp0] using Real.exp_le_exp.mpr hpL
          · simpa only [Real.exp_log hp0] using Real.exp_lt_exp.mpr hpR)
      simp only [Real.log_exp] at hs
      have hratio : r / l ≤ 1 + δ := by
        apply (div_le_iff₀ hl0).mpr
        have hm := mul_le_mul_of_nonneg_left hl hδ
        nlinarith
      have hquot : K / l ≤ K / t := div_le_div_of_nonneg_left hK ht0 hl
      have hprod := mul_le_mul hratio (show 1 + K / l ≤ 1 + K / t by linarith)
        (by positivity : 0 ≤ 1 + K / l) (by positivity : 0 ≤ 1 + δ)
      have htwo' := mul_le_mul_of_nonneg_right (show 1 + δ ≤ 2 by linarith)
        (div_nonneg hK ht0.le)
      rw [mul_div_assoc]
      nlinarith
    · have hzero : S = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro p hp
        have hs := hS p hp
        exact (not_lt_of_ge (le_of_not_gt hlr)) (hs.2.2.1.trans_lt hs.2.2.2)
      rw [hzero, sum_empty]
      positivity
  exact ⟨roughEulerProduct_le_normalized,rough_prime_lower,roughCollisionPairMass_le_dimensionOne,log_interval_sum_le⟩

set_option maxHeartbeats 5000000 in
private theorem windows :
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  let DimensionOne (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
    ∀ w z : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
  let RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s
  let roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) : Finset (Finset ℕ) :=
    R.powerset.filter (RoughBoundaryCrossing upper b c D)
  let roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p
  ∀ (upper : Bool) (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K), let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
        2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
          (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
  intro boxLower smallPrimes RoundedSetAdmissible RoundedSupport boxIndex DimensionOne RoughBoundaryCrossing roughBoundarySets roughBoundaryMass
  obtain ⟨geometricLower_one_le,mem_geometricPrimeBox,geometricPrimeBox_upper,_,_,_,_,_,geometricSieveLabel_mem⟩ := geometry
  obtain ⟨roughBoundaryCrossing_iff,_⟩ := signed
  obtain ⟨_,rough_prime_lower,_,log_interval_sum_le⟩ := collisionProducts
  let Window (D a x k : ℝ) (b : ℕ → ℝ) (p : ℕ) : Prop :=
    Real.log D / a ≤ x + k * Real.log (b p) ∧
      x + k * Real.log (b p) < Real.log D
  let Index := ℕ × Finset ℕ × Finset ℕ × ℕ
  let reconstruct (i : Index) : Finset ℕ :=
    insert i.2.2.2 (i.2.1 ∪ i.2.2.1)
  let indices (R : Finset ℕ) : Finset Index :=
    ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R))
  let Valid (D a : ℝ) (b : ℕ → ℝ) (i : Index) : Prop :=
    Disjoint i.2.1 i.2.2.1 ∧ i.2.2.2 ∉ i.2.1 ∪ i.2.2.1 ∧
      Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2
  have window_sum_le (P R : Finset ℕ) {D ε K x k : ℝ} {b : ℕ → ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
      (hx : 0 ≤ x) (hk : 1 ≤ k)
      (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
        (p : ℝ) < b p ^ (1 + ε ^ 9))
      (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      (∑ p ∈ R.filter (Window D (1 + ε ^ 9) x k b), g p) ≤
        3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) := by
    let a := 1 + ε ^ 9
    let t := ε ^ 2 * Real.log D
    let l := max t ((Real.log D / a - x) / k)
    let r := a * (Real.log D - x) / k
    have hpar := rough_parameters hD hε hεsmall hlarge
    have he9 : 0 < ε ^ 9 := pow_pos hε _
    have ha0 : 0 < a := by dsimp [a]; positivity
    have ha1 : 1 ≤ a := by dsimp [a]; linarith
    have hk0 : 0 < k := by linarith
    have he7 : ε ^ 7 ≤ 1 / 8 := by
      calc
        ε ^ 7 ≤ ε ^ 1 := pow_le_pow_of_le_one hε.le (by linarith) (by omega)
        _ ≤ 1 / 8 := by simpa using hεsmall.le
    have hdelta : 0 ≤ 3 * ε ^ 7 := by positivity
    have hadiff : a - 1 / a ≤ 3 * ε ^ 9 := by
      have hh : 1 - 2 * ε ^ 9 ≤ 1 / a := by
        apply (le_div_iff₀ ha0).mpr
        dsimp [a]
        nlinarith [sq_nonneg (ε ^ 9)]
      dsimp [a] at *
      linarith
    have hwidth : r - l ≤ (3 * ε ^ 7) * t := by
      have hlow : Real.log D / a - x ≤ k * l := by
        have hh := le_max_right t ((Real.log D / a - x) / k)
        exact (div_le_iff₀ hk0).mp hh |>.trans_eq (mul_comm _ _)
      have hreq : k * r = a * (Real.log D - x) := by
        dsimp [r]
        field_simp
      have hd : k * (r - l) ≤ (a - 1 / a) * Real.log D := by
        have hdiv : Real.log D / a = (1 / a) * Real.log D := by ring
        rw [hdiv] at hlow
        nlinarith [mul_nonneg (sub_nonneg.mpr ha1) hx]
      have hm := mul_le_mul_of_nonneg_right hadiff hpar.2.2.1.le
      have hid : (3 * ε ^ 7) * t = 3 * ε ^ 9 * Real.log D := by dsimp [t]; ring
      rw [hid]
      by_cases hrl : 0 ≤ r - l
      · nlinarith [mul_nonneg (sub_nonneg.mpr hk) hrl]
      · exact (le_of_not_ge hrl).trans
          (mul_nonneg (by positivity) hpar.2.2.1.le)
    apply log_interval_sum_le P _ hg hdim hK hlarge (le_max_left _ _)
      hdelta (by linarith) hwidth
    intro p hp
    obtain ⟨hpR, hpw⟩ := mem_filter.mp hp
    obtain ⟨hb1, hbp, hpb⟩ := hb p hpR
    have hb0 : 0 < b p := by linarith
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hP p (hR hpR)).pos
    have hlogbp := Real.log_le_log hb0 hbp
    have hlogpb := Real.log_lt_log hp0 hpb
    rw [Real.log_rpow hb0] at hlogpb
    refine ⟨hR hpR, hP p (hR hpR), max_le ?_ ?_, ?_⟩
    · rw [← hpar.2.2.2]
      exact Real.log_le_log (by positivity) (hrough p hpR)
    · apply (div_le_iff₀ hk0).mpr
      have hmul := mul_le_mul_of_nonneg_left hlogbp hk0.le
      dsimp [Window] at hpw
      dsimp [a]
      nlinarith [hpw.1]
    · apply (lt_div_iff₀ hk0).mpr
      dsimp [Window] at hpw
      have hmul := mul_lt_mul_of_pos_left hpw.2 ha0
      have hmul' := mul_lt_mul_of_pos_left hlogpb hk0
      dsimp [a] at *
      nlinarith
  have product_crossing_window {D a : ℝ} {b : ℕ → ℝ}
      {A : Finset ℕ} {p n : ℕ} (hD : 0 < D) (ha : 0 < a)
      (hb : ∀ q ∈ A, 0 < b q) (hp : p ∈ A)
      (hlo : (∏ q ∈ A, b q) * b p ^ n < D)
      (hhi : D ≤ (∏ q ∈ A, b q ^ a) * (b p ^ a) ^ n) :
      Window D a (∑ q ∈ A.erase p, Real.log (b q)) (n + 1) b p := by
    have hbp := hb p hp
    have hprod : 0 < ∏ q ∈ A, b q := prod_pos hb
    have hprod' : 0 < ∏ q ∈ A, b q ^ a :=
      prod_pos (fun q hq => Real.rpow_pos_of_pos (hb q hq) _)
    have hl := Real.log_lt_log (mul_pos hprod (pow_pos hbp _)) hlo
    have hh := Real.log_le_log hD hhi
    rw [Real.log_mul (ne_of_gt hprod) (ne_of_gt (pow_pos hbp _)),
      Real.log_prod (fun q hq => ne_of_gt (hb q hq)), Real.log_pow] at hl
    rw [Real.log_mul (ne_of_gt hprod')
        (ne_of_gt (pow_pos (Real.rpow_pos_of_pos hbp a) _)),
      Real.log_prod (fun q hq => ne_of_gt (Real.rpow_pos_of_pos (hb q hq) a)),
      Real.log_pow, Real.log_rpow hbp] at hh
    have heq : (∑ q ∈ A, Real.log (b q ^ a)) =
        a * ∑ q ∈ A, Real.log (b q) := by
      rw [mul_sum]
      exact sum_congr rfl (fun q hq => Real.log_rpow (hb q hq) _)
    rw [heq] at hh
    have hs := sum_erase_add A (fun q => Real.log (b q)) hp
    unfold Window
    constructor
    · apply (div_le_iff₀ ha).mpr
      nlinarith
    · nlinarith
  have crossing_witness {upper : Bool} {D a : ℝ} {b : ℕ → ℝ}
      {s : Finset ℕ} (hD : 1 < D) (ha : 0 < a)
      (hb : ∀ p ∈ s, 0 < b p)
      (hc : RoughBoundaryCrossing upper b (fun p => b p ^ a) D s) :
      ∃ k ∈ ({1, 3} : Finset ℕ), ∃ A ⊆ s, ∃ p ∈ A,
        Window D a (∑ q ∈ A.erase p, Real.log (b q)) k b p := by
    obtain ⟨_, hcross⟩ := (roughBoundaryCrossing_iff _ _ _ _ _).mp hc
    rcases hcross with hfull | ⟨p, hp, _, hlo, hhi⟩
    · have hs : s.Nonempty := by
        by_contra hn
        have he := not_nonempty_iff_eq_empty.mp hn
        simp only [he, prod_empty] at hfull
        linarith
      obtain ⟨p, hp⟩ := hs
      refine ⟨1, by simp, s, subset_rfl, p, hp, ?_⟩
      simpa using product_crossing_window (n := 0) (by linarith) ha hb hp
        (by simpa using hfull.1) (by simpa using hfull.2)
    · refine ⟨3, by simp, s.filter (fun q => p ≤ q), filter_subset _ _, p,
        mem_filter.mpr ⟨hp, le_rfl⟩, ?_⟩
      convert product_crossing_window (n := 2) (by linarith) ha
        (fun q hq => hb q (mem_filter.mp hq).1) (mem_filter.mpr ⟨hp, le_rfl⟩) hlo hhi
        using 1
      norm_num
  have boundary_subset_image (R : Finset ℕ) {upper : Bool} {D a : ℝ}
      {b : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
      (hb : ∀ p ∈ R, 0 < b p) :
      roughBoundarySets upper b (fun p => b p ^ a) D R ⊆
        ((indices R).filter (Valid D a b)).image reconstruct := by
    intro s hs
    obtain ⟨hsR, hc⟩ := mem_filter.mp hs
    have hsR' := mem_powerset.mp hsR
    obtain ⟨k, hk, A, hAs, p, hp, hw⟩ :=
      crossing_witness hD ha (fun p hp => hb p (hsR' hp)) hc
    let S := A.erase p
    let T := s \ A
    have hSR : S ⊆ R := (erase_subset _ _).trans (hAs.trans hsR')
    have hTR : T ⊆ R := sdiff_subset.trans hsR'
    have hdis : Disjoint S T := by
      apply disjoint_left.mpr
      intro q hqS hqT
      exact (mem_sdiff.mp hqT).2 (mem_of_mem_erase hqS)
    have hpnot : p ∉ S ∪ T := by simp [S, T, hp]
    have hrecon : reconstruct (k, S, T, p) = s := by
      unfold reconstruct
      change insert p (A.erase p ∪ (s \ A)) = s
      rw [← insert_union, insert_erase hp, union_sdiff_of_subset hAs]
    apply mem_image.mpr
    refine ⟨(k, S, T, p), mem_filter.mpr ⟨?_, hdis, hpnot, hw⟩, hrecon⟩
    exact mem_product.mpr ⟨hk, mem_product.mpr ⟨mem_powerset.mpr hSR,
      mem_product.mpr ⟨mem_powerset.mpr hTR, hsR' (hAs hp)⟩⟩⟩
  have reconstruct_subset {R : Finset ℕ} {i : Index} (hi : i ∈ indices R) :
      reconstruct i ⊆ R := by
    obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
        i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
      obtain ⟨hk, hrest⟩ := Finset.mem_product.mp (show
        i ∈ ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R)) from hi)
      obtain ⟨hS, hrest⟩ := Finset.mem_product.mp hrest
      obtain ⟨hT, hp⟩ := Finset.mem_product.mp hrest
      exact ⟨hk, mem_powerset.mp hS, mem_powerset.mp hT, hp⟩
    exact insert_subset hp (union_subset hS hT)
  have mass_le_window_sums (upper : Bool) (R : Finset ℕ) {D a : ℝ}
      {b g : ℕ → ℝ} (hD : 1 < D) (ha : 0 < a)
      (hb : ∀ p ∈ R, 0 < b p) (hg : ∀ p ∈ R, 0 ≤ g p) :
      roughBoundaryMass upper b (fun p => b p ^ a) D R g ≤
        ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
          (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
            ∑ p ∈ R.filter (Window D a (∑ q ∈ S, Real.log (b q)) k b), g p := by
    let I := (indices R).filter (Valid D a b)
    let w := fun i : Index => g i.2.2.2 * (∏ q ∈ i.2.1, g q) *
      ∏ q ∈ i.2.2.1, g q
    have hnon : ∀ s ∈ I.image reconstruct, 0 ≤ ∏ p ∈ s, g p := by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      exact prod_nonneg (fun p hp => hg p (reconstruct_subset (mem_filter.mp hi).1 hp))
    calc
      _ ≤ ∑ s ∈ I.image reconstruct, ∏ p ∈ s, g p :=
        sum_le_sum_of_subset_of_nonneg (boundary_subset_image R hD ha hb)
          (fun s hs _ => hnon s hs)
      _ ≤ ∑ i ∈ I, ∏ p ∈ reconstruct i, g p :=
        sum_image_le_of_nonneg hnon
      _ = ∑ i ∈ I, w i := by
        apply sum_congr rfl
        intro i hi
        obtain ⟨hdis, hp, _⟩ := (mem_filter.mp hi).2
        dsimp [w, reconstruct]
        rw [prod_insert hp, prod_union hdis]
        ring
      _ ≤ ∑ i ∈ indices R,
          if Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2
          then w i else 0 := by
        rw [show I = (indices R).filter (Valid D a b) from rfl, sum_filter]
        apply sum_le_sum
        intro i hi
        have hw : 0 ≤ w i := by
          obtain ⟨_, hS, hT, hp⟩ : i.1 ∈ ({1, 3} : Finset ℕ) ∧
              i.2.1 ⊆ R ∧ i.2.2.1 ⊆ R ∧ i.2.2.2 ∈ R := by
            obtain ⟨hk, hrest⟩ := Finset.mem_product.mp (show
              i ∈ ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R)) from hi)
            obtain ⟨hS, hrest⟩ := Finset.mem_product.mp hrest
            obtain ⟨hT, hp⟩ := Finset.mem_product.mp hrest
            exact ⟨hk, mem_powerset.mp hS, mem_powerset.mp hT, hp⟩
          exact mul_nonneg (mul_nonneg (hg _ hp)
            (prod_nonneg (fun p hp => hg p (hS hp))))
            (prod_nonneg (fun p hp => hg p (hT hp)))
        change (if Valid D a b i then w i else 0) ≤ _
        by_cases hv : Valid D a b i
        · have hwin : Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2 := hv.2.2
          rw [if_pos hv, if_pos hwin]
        · rw [if_neg hv]
          split_ifs
          · exact hw
          · exact le_rfl
      _ = _ := by
        change (∑ i ∈ ({1, 3} : Finset ℕ) ×ˢ (R.powerset ×ˢ (R.powerset ×ˢ R)),
          if Window D a (∑ q ∈ i.2.1, Real.log (b q)) i.1 b i.2.2.2 then w i else 0) = _
        simp only [Finset.sum_product]
        apply sum_congr rfl
        intro k _
        apply sum_congr rfl
        intro S _
        apply sum_congr rfl
        intro T _
        rw [sum_filter, mul_sum]
        apply sum_congr rfl
        intro p _
        dsimp [w]
        split_ifs <;> ring
  have mass_le_dimensionOne (upper : Bool) (P R : Finset ℕ)
      {D ε K : ℝ} {b : ℕ → ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hR : R ⊆ P) (hP : ∀ p ∈ P, p.Prime)
      (hb : ∀ p ∈ R, 1 ≤ b p ∧ b p ≤ (p : ℝ) ∧
        (p : ℝ) < b p ^ (1 + ε ^ 9))
      (hrough : ∀ p ∈ R, D ^ (ε ^ 2) ≤ (p : ℝ))
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
        2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
          (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
    let B := 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)
    have hprod : ∀ S ∈ R.powerset, 0 ≤ ∏ p ∈ S, g p :=
      fun S hS => prod_nonneg (fun p hp => (hg p (hR (mem_powerset.mp hS hp))).1)
    calc
      _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
          (∏ q ∈ S, g q) * (∏ q ∈ T, g q) *
            ∑ p ∈ R.filter (Window D (1 + ε ^ 9)
              (∑ q ∈ S, Real.log (b q)) k b), g p :=
        mass_le_window_sums upper R (by linarith) (by positivity)
          (fun p hp => lt_of_lt_of_le zero_lt_one (hb p hp).1)
          (fun p hp => (hg p (hR hp)).1)
      _ ≤ ∑ k ∈ ({1, 3} : Finset ℕ), ∑ S ∈ R.powerset, ∑ T ∈ R.powerset,
          (∏ q ∈ S, g q) * (∏ q ∈ T, g q) * B := by
        apply sum_le_sum
        intro k hk
        apply sum_le_sum
        intro S hS
        apply sum_le_sum
        intro T hT
        apply mul_le_mul_of_nonneg_left _ (mul_nonneg (hprod S hS) (hprod T hT))
        apply window_sum_le P R hD hε hεsmall hlarge hK hR hP
          (sum_nonneg (fun p hp => Real.log_nonneg (hb p (mem_powerset.mp hS hp)).1))
          ?_ hb hrough hg hdim
        have hk' : k = 1 ∨ k = 3 := by simpa only [mem_insert, mem_singleton] using hk
        rcases hk' with rfl | rfl <;> norm_num
      _ = _ := by
        simp only [← sum_mul, ← mul_sum]
        rw [← prod_one_add]
        norm_num
        dsimp [B]
        ring
  have roughBoundaryMass_le_dimensionOne (upper : Bool) (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
        2 * (∏ p ∈ R, (1 + g p)) ^ 2 *
          (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
    dsimp only
    apply mass_le_dimensionOne upper P _ hD hε hεsmall hlarge hK
      sdiff_subset hP ?_ (fun p hp => rough_prime_lower P hP D ε hp)
      hg hdim
    intro p hp
    refine ⟨geometricLower_one_le (by linarith) (by positivity) _, ?_, ?_⟩
    · exact ((mem_geometricPrimeBox _ _ _ _ _ _).mp
        (geometricSieveLabel_mem P hP (by linarith) hε p hp)).2.2.1
    · exact geometricPrimeBox_upper P (by linarith) _ p
        (geometricSieveLabel_mem P hP (by linarith) hε p hp)
  exact roughBoundaryMass_le_dimensionOne

set_option maxHeartbeats 5000000 in
private theorem boundaryCost :
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
  let normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if RoundedSupport true b D s then 1 else 0
    else
      if TightRoundedSupport true b c D s then -1 else 0
  let normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if TightRoundedSupport false b c D s then 1 else 0
    else
      if RoundedSupport false b D s then -1 else 0
  let normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
      (D : ℝ) (S : Finset ℕ) : ℝ :=
    if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  let DimensionOne (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
    ∀ w z : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
  let roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p
  let ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
    if upper then upperSetWeight D s else setWeight D s
  let roughOrdinaryDensity (upper : Bool) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p
  (∀ (upper : Bool) (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K), let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      let c := fun p => b p ^ (1 + ε ^ 9)
      |roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g| ≤
        20 * (∏ p ∈ R, (1 - g p)) *
          (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ)))) ∧
  (∀ {P B : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
      (hBP : B ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K), DimensionOne B g K) := by
  intro boxLower smallPrimes LowerAdmissibleSet setWeight UpperAdmissibleSet upperSetWeight RoundedSetAdmissible RoundedSupport TightRoundedSupport normalizedUpperSet normalizedLowerSet normalizedSignedSet boxIndex DimensionOne roughSignedDensity ordinaryRoughSet roughOrdinaryDensity
  have roughSignedDensity_canonical_pair_bound := @collisionSets
  obtain ⟨roughEulerProduct_le_normalized,rough_prime_lower,roughCollisionPairMass_le_dimensionOne,_⟩ := collisionProducts
  have roughBoundaryMass_le_dimensionOne := @windows
  let RoughBoundaryCrossing (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    RoundedSupport upper b D s ∧ ¬RoundedSupport upper c D s
  let roughBoundarySets (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) : Finset (Finset ℕ) :=
    R.powerset.filter (RoughBoundaryCrossing upper b c D)
  let roughBoundaryMass (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ roughBoundarySets upper b c D R, ∏ p ∈ s, g p
  let roughCollisionPairMass (b : ℕ → ℝ) (R : Finset ℕ)
      (g : ℕ → ℝ) : ℝ :=
    ∑ p ∈ R, ∑ q ∈ R.filter (fun q => p < q ∧ b p = b q), g p * g q
  have roughPlusProduct_le_dimensionOne (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      (∏ p ∈ P \ smallPrimes P D ε, (1 + g p)) ≤
        (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
    have hpar := rough_parameters hD hε hεsmall hlarge
    have hsub : P \ smallPrimes P D ε ⊆
        P.filter (fun p : ℕ => p.Prime ∧ D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D) := by
      intro p hp
      refine mem_filter.mpr ⟨(mem_sdiff.mp hp).1, hP p (mem_sdiff.mp hp).1,
        rough_prime_lower P hP D ε hp, (hcut p hp).trans_le ?_⟩
      nlinarith [Real.sq_sqrt (show 0 ≤ D by linarith), Real.sqrt_nonneg D]
    have hinv : (∏ p ∈ P \ smallPrimes P D ε, (1 - g p)⁻¹) ≤
        (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
      have hdim' := hdim (D ^ (ε ^ 2)) D hpar.1 hpar.2.1
      rw [hpar.2.2.2] at hdim'
      have hprod : (∏ p ∈ P \ smallPrimes P D ε, (1 - g p)⁻¹) ≤
          ∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧
            D ^ (ε ^ 2) ≤ (p : ℝ) ∧ (p : ℝ) < D), (1 - g p)⁻¹ := by
        apply prod_le_prod_of_subset_of_one_le hsub
        · intro p hp
          exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (mem_filter.mp (hsub hp)).1).2.le)
        · intro p hp _
          apply (one_le_inv₀ (sub_pos.mpr (hg p (mem_filter.mp hp).1).2)).mpr
          linarith [(hg p (mem_filter.mp hp).1).1]
      have hid : Real.log D / (ε ^ 2 * Real.log D) *
          (1 + K / (ε ^ 2 * Real.log D)) =
            (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2 := by
        field_simp [ne_of_gt hpar.2.2.1]
      rw [hid] at hdim'
      exact hprod.trans hdim'
    apply le_trans _ hinv
    apply Finset.prod_le_prod
    · intro p hp
      linarith [(hg p (mem_sdiff.mp hp).1).1]
    · intro p hp
      have hgp := hg p (mem_sdiff.mp hp).1
      rw [inv_eq_one_div]
      apply (le_div_iff₀ (sub_pos.mpr hgp.2)).mpr
      nlinarith [sq_nonneg (g p)]
  have roughPlusProduct_square_le_normalized (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      (∏ p ∈ P \ smallPrimes P D ε, (1 + g p)) ^ 2 ≤
        (∏ p ∈ P \ smallPrimes P D ε, (1 - g p)) *
          ((1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2) ^ 3 := by
    have h1 := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
    have h2 := roughPlusProduct_le_dimensionOne P hP hD hε hεsmall hlarge hcut hg hdim
    have hm := mul_le_mul h1 h2
      (prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1]))
      (mul_nonneg
        (prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le))
        (sq_nonneg _))
    nlinarith
  have roughBoundaryMass_le_target (upper : Bool) (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      roughBoundaryMass upper b (fun p => b p ^ (1 + ε ^ 9)) D R g ≤
        10 * (∏ p ∈ R, (1 - g p)) *
          (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
    dsimp only
    have hmass := roughBoundaryMass_le_dimensionOne upper P hP hD hε hεsmall hlarge hK hg hdim
    have hnorm := roughPlusProduct_square_le_normalized P hP hD hε hεsmall hlarge
      hcut hg hdim
    have hlog : 0 < Real.log D := Real.log_pos (by linarith)
    have hscalar := boundary_scalar hε (by linarith) hlog hK hlarge
    have hV : 0 ≤ ∏ p ∈ P \ smallPrimes P D ε, (1 - g p) :=
      prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
    have hm := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hnorm (show (0 : ℝ) ≤ 2 by norm_num))
      (show 0 ≤ 3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D) by positivity)
    have hs := mul_le_mul_of_nonneg_left hscalar hV
    dsimp only at hmass
    nlinarith
  have roughCollisionPairContribution_le_target (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g ≤
        10 * (∏ p ∈ R, (1 - g p)) *
          (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
    dsimp only
    have hlog : 0 < Real.log D := Real.log_pos (by linarith)
    let A := (1 + K / (ε ^ 2 * Real.log D)) / ε ^ 2
    let d := ε ^ 9 + 2 * K / (ε ^ 2 * Real.log D)
    let V := ∏ p ∈ P \ smallPrimes P D ε, (1 - g p)
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hd : 0 ≤ d := by dsimp [d]; positivity
    have hV : 0 ≤ V :=
      prod_nonneg (fun p hp => sub_nonneg.mpr (hg p (mem_sdiff.mp hp).1).2.le)
    have hpair := roughCollisionPairMass_le_dimensionOne
      P hP hD hε hεsmall hlarge hK hcut hg hdim
    have hE := roughEulerProduct_le_normalized P hP hD hε hεsmall hlarge hcut hg hdim
    have hprod0 : 0 ≤ ∏ p ∈ P \ smallPrimes P D ε, (1 + g p) :=
      prod_nonneg (fun p hp => by linarith [(hg p (mem_sdiff.mp hp).1).1])
    have hp := mul_le_mul hpair hE hprod0 (mul_nonneg hd hA)
    have heps : ε ^ 9 ≤ ε ^ 7 :=
      pow_le_pow_of_le_one hε.le (by linarith) (by omega)
    have hdle : d ≤ 2 * (3 * ε ^ 7 + 2 * K / (ε ^ 2 * Real.log D)) := by
      dsimp [d]
      have hk0 : 0 ≤ 2 * K / (ε ^ 2 * Real.log D) := by positivity
      nlinarith [pow_nonneg hε.le 7]
    have hm := mul_le_mul_of_nonneg_left hdle (mul_nonneg hV (pow_nonneg hA 3))
    have hs := mul_le_mul_of_nonneg_left
      (boundary_scalar hε (by linarith) hlog hK hlarge) hV
    dsimp only at hpair
    change _ ≤ 10 * V * _
    change _ ≤ V * _ at hs
    change _ ≤ V * A ^ 2 at hE
    change _ ≤ (d * A) * (V * A ^ 2) at hp
    change V * A ^ 3 * d ≤ _ at hm
    dsimp [A] at hm
    dsimp [A, d, V] at hp ⊢
    dsimp [V] at hs hm
    nlinarith
  have roughSignedDensity_abs_sub_le_target (upper : Bool) (P : Finset ℕ)
      (hP : ∀ p ∈ P, p.Prime) {D ε K : ℝ}
      (hD : 2 ≤ D) (hε : 0 < ε) (hεsmall : ε < 1 / 8)
      (hlarge : 1 ≤ ε ^ 2 * Real.log D) (hK : 0 ≤ K)
      (hcut : ∀ p ∈ P \ smallPrimes P D ε, (p : ℝ) < Real.sqrt D)
      {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      let R := P \ smallPrimes P D ε
      let b := fun p => boxLower D ε (ε ^ 9) (boxIndex D ε p)
      let c := fun p => b p ^ (1 + ε ^ 9)
      |roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g| ≤
        20 * (∏ p ∈ R, (1 - g p)) *
          (ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))) := by
    intro R b c
    let δ := roughSignedDensity upper b c D R g - roughOrdinaryDensity upper D R g
    let v := ∏ p ∈ R, (1 - g p)
    let a := ε + (ε ^ 8)⁻¹ * Real.exp (6 * K + 2) * Real.log D ^ (-(1 / 3 : ℝ))
    have hp : (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g ≤ 10 * v * a :=
      roughCollisionPairContribution_le_target P hP hD hε hεsmall hlarge hK hcut hg hdim
    have hb : roughBoundaryMass upper b c D R g ≤ 10 * v * a :=
      roughBoundaryMass_le_target upper P hP hD hε hεsmall hlarge hK hcut hg hdim
    have hraw : 0 ≤ (if upper then (1 : ℝ) else -1) * δ ∧
        (if upper then (1 : ℝ) else -1) * δ ≤
          (∏ p ∈ R, (1 + g p)) * roughCollisionPairMass b R g + roughBoundaryMass upper b c D R g :=
      roughSignedDensity_canonical_pair_bound upper P hP (D := D)
        (by linarith) hε g (fun p hp => (hg p (mem_sdiff.mp hp).1).1)
    have hsign : |δ| = (if upper then (1 : ℝ) else -1) * δ := by
      cases upper
      · have hneg : 0 ≤ -δ := by simpa only [Bool.false_eq_true, if_false, neg_one_mul] using hraw.1
        simp only [Bool.false_eq_true, if_false, neg_one_mul, abs_of_nonpos (neg_nonneg.mp hneg)]
      · have hpos : 0 ≤ δ := by simpa only [if_true, one_mul] using hraw.1
        simp only [if_true, one_mul, abs_of_nonneg hpos]
    change |δ| ≤ 20 * v * a
    rw [hsign]
    exact (hraw.2.trans (add_le_add hp hb)).trans_eq (by ring)
  have dimensionOneProductBound_subset {P B : Finset ℕ} {g : ℕ → ℝ} {K : ℝ}
      (hBP : B ⊆ P) (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
      (hdim : DimensionOne P g K) :
      DimensionOne B g K := by
    intro w z hw hwz
    apply le_trans _ (hdim w z hw hwz)
    apply prod_le_prod_of_subset_of_one_le (Finset.filter_subset_filter _ hBP)
    · intro p hp
      exact inv_nonneg.mpr (sub_nonneg.mpr (hg p (hBP (mem_filter.mp hp).1)).2.le)
    · intro p hp _
      have hgp := hg p (mem_filter.mp hp).1
      apply (one_le_inv₀ (sub_pos.mpr hgp.2)).mpr
      linarith [hgp.1]
  exact ⟨roughSignedDensity_abs_sub_le_target,dimensionOneProductBound_subset⟩

set_option maxHeartbeats 5000000 in
theorem OMA.H2SieveRounded :
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
    let g (j : ℕ) := D^(e^2*(1+e^9)^j)
    let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
    let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
      let J := t.filter (p≤·)
      J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
    if Even t.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
  let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
    ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
      rho (D e Q) e (A e Q S \ B e Q S) ≤ R (D e Q) (A e Q S \ B e Q S)+V (A e Q S \ B e Q S)*t := by
  obtain ⟨roughSignedDensity_abs_sub_le_target,dimensionOneProductBound_subset⟩ := boundaryCost
  let boxLower (D ε θ : ℝ) (j : ℕ) : ℝ :=
    D ^ (ε ^ 2 * (1 + θ) ^ j)
  let smallPrimes (P : Finset ℕ) (D ε : ℝ) : Finset ℕ :=
    P.filter (fun p => p.Prime ∧ (p : ℝ) < D ^ (ε ^ 2))
  let LowerAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let setWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ LowerAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let UpperAdmissibleSet (L : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, ¬Even ((s.filter (fun q => p ≤ q)).card) →
      (((s.filter (fun q => p ≤ q)).prod id : ℕ) : ℝ) * (p : ℝ) ^ 2 < L
  let upperSetWeight (L : ℝ) (s : Finset ℕ) : ℝ :=
    if ((s.prod id : ℕ) : ℝ) < L ∧ UpperAdmissibleSet L s then
      if Even s.card then 1 else -1
    else 0
  let RoundedSetAdmissible (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    ∀ p ∈ s, (s.filter (fun q => p ≤ q)).card % 2 = (if upper then 1 else 0) →
      (∏ q ∈ s.filter (fun q => p ≤ q), b q) * (b p) ^ 2 < D
  let RoundedSupport (upper : Bool) (b : ℕ → ℝ) (D : ℝ) (s : Finset ℕ) : Prop :=
    (∏ p ∈ s, b p) < D ∧ RoundedSetAdmissible upper b D s
  let TightRoundedSupport (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : Prop :=
    Set.InjOn b (↑s : Set ℕ) ∧ RoundedSupport upper c D s
  let normalizedUpperSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if RoundedSupport true b D s then 1 else 0
    else
      if TightRoundedSupport true b c D s then -1 else 0
  let normalizedLowerSet (b c : ℕ → ℝ) (D : ℝ)
      (s : Finset ℕ) : ℝ :=
    if Even s.card then
      if TightRoundedSupport false b c D s then 1 else 0
    else
      if RoundedSupport false b D s then -1 else 0
  let normalizedSignedSet (upper : Bool) (b c : ℕ → ℝ)
      (D : ℝ) (S : Finset ℕ) : ℝ :=
    if upper then normalizedUpperSet b c D S else normalizedLowerSet b c D S
  let boxIndex (D ε : ℝ) (p : ℕ) : ℕ :=
    if h : ∃ j : ℕ, (p : ℝ) < boxLower D ε (ε ^ 9) (j + 1)
    then Nat.find h else 0
  let DimensionOne (P : Finset ℕ) (g : ℕ → ℝ) (K : ℝ) : Prop :=
    ∀ w z : ℝ, 2 ≤ w → w < z →
      (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z),
        (1 - g p)⁻¹) ≤ Real.log z / Real.log w * (1 + K / Real.log w)
  let roughSignedDensity (upper : Bool) (b c : ℕ → ℝ) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ r ∈ R.powerset, normalizedSignedSet upper b c D r * ∏ p ∈ r, g p
  let ordinaryRoughSet (upper : Bool) (D : ℝ) (s : Finset ℕ) : ℝ :=
    if upper then upperSetWeight D s else setWeight D s
  let roughOrdinaryDensity (upper : Bool) (D : ℝ)
      (R : Finset ℕ) (g : ℕ → ℝ) : ℝ :=
    ∑ s ∈ R.powerset, ordinaryRoughSet upper D s * ∏ p ∈ s, g p
  let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
      let g (j : ℕ) := D^(e^2*(1+e^9)^j)
      let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
      let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
        let J := t.filter (p≤·)
        J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
      if Even t.card then (if cut b then 1 else 0)
        else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
  let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
  let rough (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
      (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
          ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
        then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  let density (p : ℕ) : ℝ := 1/((p:ℝ)-1)
  have explicit_large (D e : ℝ) (s : Finset ℕ) :
      let b (p : ℕ) := boxLower D e (e^9) (boxIndex D e p)
      let cut (u : ℕ → ℝ) := (∏ p ∈ s, u p)<D ∧ ∀ p ∈ s,
        let J := s.filter (p≤·)
        J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
      normalizedSignedSet true b (fun p => (b p)^(1+e^9)) D s =
        if Even s.card then (if cut b then 1 else 0)
        else (if Set.InjOn b (↑s : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0) := by
    dsimp only
    by_cases h : Even s.card
    · simp only [normalizedSignedSet,normalizedUpperSet,if_true,if_pos h] <;> split <;>
        first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm
    · simp only [normalizedSignedSet,normalizedUpperSet,if_true,if_neg h] <;> split <;>
        first | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm
  have signed_eq (D e : ℝ) (S : Finset ℕ) :
      let b (p : ℕ) := boxLower D e (e^9) (boxIndex D e p)
      roughSignedDensity true b (fun p => (b p)^(1+e^9)) D S density = rho D e S := by
    apply sum_congr rfl
    intro s hs
    exact congrArg (· * ∏ p ∈ s, density p) (explicit_large D e s)
  have ordinary_eq (D : ℝ) (S : Finset ℕ) :
      roughOrdinaryDensity true D S density = rough D S := by
    apply sum_congr rfl
    intro s hs
    apply congrArg (· * ∏ p ∈ s, density p)
    change upperSetWeight D s = _
    unfold upperSetWeight
    split <;> first | rfl | exact (if_pos (by assumption)).symm | exact (if_neg (by assumption)).symm
  dsimp only
  intro K hK t ht
  refine ⟨t/40,by positivity,?_⟩
  intro e he het he8
  let c := 1+e+e^9
  have hc : 0<c := by dsimp [c]; positivity
  have hDlim := tendsto_rpow_atTop (inv_pos.mpr hc)
  have hloglim := Real.tendsto_log_atTop.comp hDlim
  let M := 20*(e^8)⁻¹*exp (6*K+2)
  have hprice : Tendsto (fun Q : ℝ => M*log (Q^c⁻¹)^(-(1/3:ℝ))) atTop (𝓝 0) := by
    simpa only [Function.comp_def,mul_zero] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/3)).comp hloglim).const_mul M)
  filter_upwards [hDlim.eventually (eventually_ge_atTop (2:ℝ)),
    hloglim.eventually (eventually_ge_atTop (1/e^2)),hprice.eventually_lt_const (half_pos ht)]
    with Q hD2 hlog hsmall
  intro S hS hi
  let D := Q^c⁻¹
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := smallPrimes A D e
  let U := A\B
  have hAS : A⊆S := filter_subset _ _
  have hprime : ∀ p ∈ A, p.Prime := fun p hp => (hS p (hAS hp)).1
  have hden (p : ℕ) (hp : p∈S) : 0≤density p ∧ density p<1 := by
    have hodd : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    exact ⟨div_nonneg zero_le_one (by linarith), (div_lt_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)⟩
  have hdim : DimensionOne A density K :=
    dimensionOneProductBound_subset hAS hden hi
  have hcut : ∀ p ∈ U, (p:ℝ)<sqrt D := by
    intro p hp
    have hpA : p ∈ S.filter (fun q : ℕ => (q:ℝ)<sqrt D) := (mem_sdiff.mp hp).1
    exact (mem_filter.mp hpA).2
  have hlarge : 1≤e^2*log D := by
    change 1/e^2≤log D at hlog
    simpa only [mul_comm] using (div_le_iff₀ (sq_pos_of_pos he)).mp hlog
  let V := ∏ p ∈ U, (1-density p)
  have hV : 0≤V := prod_nonneg (fun p hp => sub_nonneg.mpr (hden p (hAS (mem_sdiff.mp hp).1)).2.le)
  have hb := roughSignedDensity_abs_sub_le_target true A hprime hD2 he he8 hlarge hK hcut
    (fun p hp => hden p (hAS hp)) hdim
  let b (p : ℕ) := boxLower D e (e^9) (boxIndex D e p)
  change |roughSignedDensity true b (fun p => (b p)^(1+e^9)) D U density - roughOrdinaryDensity true D U density| ≤
    20*V*(e+(e^8)⁻¹*exp (6*K+2)*log D^(-(1/3:ℝ))) at hb
  rw [signed_eq D e U, ordinary_eq D U] at hb
  have hscalar : 20*(e+(e^8)⁻¹*exp (6*K+2)*log D^(-(1/3:ℝ)))≤t := by
    change 20*(e^8)⁻¹*exp (6*K+2)*log D^(-(1/3:ℝ)) < t/2 at hsmall
    nlinarith only [het,hsmall]
  have hfinal : rho D e U-rough D U≤V*t := calc
    _ ≤ _ := (le_abs_self _).trans hb
    _ = V*(20*(e+(e^8)⁻¹*exp (6*K+2)*log D^(-(1/3:ℝ)))) := by ring
    _ ≤ V*t := mul_le_mul_of_nonneg_left hscalar hV
  exact (sub_le_iff_le_add.mp hfinal).trans_eq (add_comm _ _)

end H2SieveRoundingHelpers

section H2SieveEdge

/- The Euler-product price of the small change of square-root cutoff tends uniformly to one with the dilation. -/
-- Credit: @ZJU-LAPUTA
open Filter Finset Real
open scoped Classical BigOperators Topology

-- The finite product ratio calculation is adapted from goldbach-lean, Apache-2.0.
private theorem euler_truncation_ratio (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    {g : ℕ → ℝ} (hg : ∀ p ∈ P, 0 ≤ g p ∧ g p < 1)
    {w z K : ℝ} (hw : 2 ≤ w) (hwz : w < z)
    (hcut : ∀ p ∈ P, (p : ℝ) < z)
    (hdim : ∀ x y : ℝ, 2≤x → x<y → (∏ p ∈ P.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<y), (1-g p)⁻¹) ≤ log y/log x*(1+K/log x)) :
    (∏ p ∈ P.filter (fun p : ℕ => (p : ℝ) < w), (1 - g p)) /
        (∏ p ∈ P, (1 - g p)) ≤
      Real.log z / Real.log w * (1 + K / Real.log w) := by
  let B := P.filter (fun p : ℕ => (p : ℝ) < w)
  have hB : B ⊆ P := filter_subset _ _
  have hVB : (∏ p ∈ B, (1 - g p)) ≠ 0 :=
    ne_of_gt (prod_pos (fun p hp => sub_pos.mpr (hg p (hB hp)).2))
  have hpart : (∏ p ∈ P, (1 - g p)) =
      (∏ p ∈ B, (1 - g p)) * (∏ p ∈ P \ B, (1 - g p)) := by
    rw [mul_comm, ← prod_union sdiff_disjoint, sdiff_union_of_subset hB]
  have heq : P \ B =
      P.filter (fun p : ℕ => p.Prime ∧ w ≤ (p : ℝ) ∧ (p : ℝ) < z) := by
    apply Finset.ext
    intro p
    constructor
    · intro hp
      obtain ⟨hpP,hpB⟩ := Finset.mem_sdiff.mp hp
      exact Finset.mem_filter.mpr ⟨hpP,hP p hpP,
        le_of_not_gt (fun h => hpB (Finset.mem_filter.mpr ⟨hpP,h⟩)),hcut p hpP⟩
    · intro hp
      obtain ⟨hpP,_,hw,_⟩ := Finset.mem_filter.mp hp
      exact Finset.mem_sdiff.mpr ⟨hpP,fun h => (not_lt_of_ge hw) (Finset.mem_filter.mp h).2⟩
  change (∏ p ∈ B, (1 - g p)) / _ ≤ _
  rw [hpart, div_mul_eq_div_div, div_self hVB, one_div, ← prod_inv_distrib, heq]
  exact hdim w z hw hwz

open Filter Finset Real
open scoped Classical BigOperators Topology

theorem OMA.H2SieveEdge :
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
    ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
      V (A e Q S) ≤ V S*(1+t) := by
  dsimp only
  intro K hK t ht
  refine ⟨t/4,by positivity,?_⟩
  intro e he het he8
  let c := 1+e+e^9
  have hc : 1<c := by dsimp [c]; linarith [pow_pos he 9]
  have hc0 : 0<c := zero_lt_one.trans hc
  have he1 : e≤1 := by linarith
  have h9 : e^9 ≤ e := by
    simpa using pow_le_pow_of_le_one he.le he1 (show 1≤9 by norm_num)
  have hpay : c ≤ 1+t/2 := by dsimp [c]; linarith
  have h0 : 0 < c⁻¹ := inv_pos.mpr hc0
  have hDlim : Tendsto (fun Q : ℝ => Q^c⁻¹) atTop atTop := tendsto_rpow_atTop h0
  have hlim : Tendsto (fun Q : ℝ => sqrt (Q^c⁻¹)) atTop atTop := by
    simpa only [Real.sqrt_eq_rpow,Function.comp_def] using
      (tendsto_rpow_atTop (by norm_num : (0:ℝ)<1/2)).comp hDlim
  have hloglim := Real.tendsto_log_atTop.comp hlim
  let a := t/(2+t)
  have ha : 0<a := by dsimp [a]; positivity
  filter_upwards [eventually_gt_atTop (1:ℝ),hlim.eventually (eventually_ge_atTop (2:ℝ)),
    hloglim.eventually (eventually_ge_atTop (K/a))] with Q hQ hw2 hthreshold
  intro S hS hi
  let D := Q^c⁻¹
  let w := sqrt D
  let z := sqrt Q
  have hq0 : 0<Q := zero_lt_one.trans hQ
  have hD0 : 0≤D := Real.rpow_nonneg hq0.le _
  have hwz : w<z := by
    apply Real.sqrt_lt_sqrt hD0
    calc
      D < Q^(1:ℝ) := Real.rpow_lt_rpow_of_exponent_lt hQ (inv_lt_one_of_one_lt₀ hc)
      _ = Q := Real.rpow_one _
  have hwlog : 0<log w := Real.log_pos (by dsimp only [w,D] at *; linarith)
  have hlogQ : log Q≠0 := (Real.log_pos hQ).ne'
  have hratio : log z/log w=c := by
    dsimp only [z,w,D]
    rw [Real.log_sqrt hq0.le,Real.log_sqrt (Real.rpow_nonneg hq0.le _),Real.log_rpow hq0]
    field_simp [hc0.ne',hlogQ]
  have hKdiv : K/log w ≤ a := by
    apply (div_le_iff₀ hwlog).mpr
    have h := (div_le_iff₀ ha).mp hthreshold
    simpa only [mul_comm,w,D,Function.comp_def] using h
  let den (p : ℕ) := 1/((p:ℝ)-1)
  have hpden (p : ℕ) (hp : p∈S) : 0≤den p ∧ den p<1 := by
    have hodd : (2:ℝ)<p := by exact_mod_cast (hS p hp).2.1
    constructor
    · exact div_nonneg zero_le_one (by linarith)
    · exact (div_lt_one (by linarith : 0<(p:ℝ)-1)).mpr (by linarith)
  have hV : 0 < ∏ p ∈ S, (1-den p) := prod_pos (fun p hp => sub_pos.mpr (hpden p hp).2)
  have hb := euler_truncation_ratio S (fun p hp => (hS p hp).1) hpden (w:=w) (z:=z)
    hw2 hwz (fun p hp => (hS p hp).2.2) hi
  rw [hratio] at hb
  have hpay' : (1+t/2)*(1+a)=1+t := by
    dsimp [a]
    field_simp [show 2+t≠0 by linarith]
    <;> ring
  have hprice : c*(1+K/log w) ≤ 1+t := by
    rw [←hpay']
    exact mul_le_mul hpay (by linarith) (by positivity) (by positivity)
  simpa only [mul_comm (1+t)] using (div_le_iff₀ hV).mp (hb.trans hprice)

end H2SieveEdge
end

section
/- Factor the canonical sieve mean over the small and rough prime sets. -/
-- Credit: @ZJU-LAPUTA

open Finset Filter Real
open scoped BigOperators Classical Interval Topology

private theorem h2Weight_squarefreeProduct (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    Squarefree (S.prod id) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_) fun p hp => (hS p hp).squarefree
  exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq)

private theorem h2Weight_totientProduct (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((S.prod id).totient : ℝ) = ∏ p ∈ S, ((p:ℝ)-1) := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
    have hP : p.Prime := hS p (mem_insert_self p S)
    have hS' q hq := hS q (mem_insert_of_mem hq)
    have hFactors : (S.prod id).primeFactors = S := Nat.primeFactors_prod hS'
    have hNot : ¬ p ∣ S.prod id := by
      intro h
      apply hp
      rw [← hFactors]
      exact Nat.mem_primeFactors.mpr ⟨hP,h,(h2Weight_squarefreeProduct S hS').ne_zero⟩
    rw [prod_insert hp, prod_insert hp, id_eq, Nat.totient_mul_of_prime_of_not_dvd hP hNot,
      Nat.cast_mul, Nat.cast_sub hP.one_lt.le, Nat.cast_one, ih hS']

private theorem h2Weight_sumDivisorsBySubsets (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (f : ℕ → ℝ) : (∑ d ∈ (S.prod id).divisors, f d) = ∑ U ∈ S.powerset, f (U.prod id) := by
  have hsf := h2Weight_squarefreeProduct S hS
  have hFactors : (S.prod id).primeFactors = S := Nat.primeFactors_prod hS
  refine (Finset.sum_bij (fun U _ => U.prod id) ?_ ?_ ?_ (by intros; rfl)).symm
  · intro U hU
    exact Nat.mem_divisors.mpr
      ⟨Finset.prod_dvd_prod_of_subset U S id (mem_powerset.mp hU),hsf.ne_zero⟩
  · intro U hU V hV h
    have hU' : (U.prod id).primeFactors = U := Nat.primeFactors_prod fun p hp => hS p (mem_powerset.mp hU hp)
    have hV' : (V.prod id).primeFactors = V := Nat.primeFactors_prod fun p hp => hS p (mem_powerset.mp hV hp)
    exact hU'.symm.trans ((congrArg Nat.primeFactors h).trans hV')
  · intro d hd
    have hd' := Nat.mem_divisors.mp hd
    have hdSf := hsf.squarefree_of_dvd hd'.1
    refine ⟨d.primeFactors,mem_powerset.mpr ?_,Nat.prod_primeFactors_of_squarefree hdSf⟩
    exact hFactors ▸ Nat.primeFactors_mono hd'.1 hsf.ne_zero

private theorem h2Weight_sumSubsetsPartition (A B : Finset ℕ)
    (hBA : B ⊆ A) (f : Finset ℕ → Finset ℕ → ℝ) :
    (∑ U ∈ A.powerset, f (U \ B) (U ∩ B)) =
      ∑ T ∈ (A \ B).powerset, ∑ M ∈ B.powerset, f T M := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij (fun U _ => (U \ B,U ∩ B)) ?_ ?_ ?_ ?_
  · intro U hU
    have hsub := mem_powerset.mp hU
    exact mem_product.mpr ⟨mem_powerset.mpr (sdiff_subset_sdiff_left B hsub),
      mem_powerset.mpr inter_subset_right⟩
  · intro U _ U' _ h
    have h₁ := congrArg Prod.fst h
    have h₂ := congrArg Prod.snd h
    simpa only [sdiff_union_inter] using congrArg₂ (· ∪ ·) h₁ h₂
  · rintro ⟨T,M⟩ h
    obtain ⟨hT,hM⟩ := mem_product.mp h
    refine ⟨T ∪ M,mem_powerset.mpr (union_subset ((mem_powerset.mp hT).trans sdiff_subset)
      ((mem_powerset.mp hM).trans hBA)),?_⟩
    apply Prod.ext <;> ext p <;> simp only [Finset.mem_sdiff,mem_inter,mem_union]
    · have hTr : p ∈ T → p ∉ B := fun hp => (mem_sdiff.mp (mem_powerset.mp hT hp)).2
      have hMr : p ∈ M → p ∈ B := fun hp => mem_powerset.mp hM hp
      tauto
    · have hTr : p ∈ T → p ∉ B := fun hp => (mem_sdiff.mp (mem_powerset.mp hT hp)).2
      have hMr : p ∈ M → p ∈ B := fun hp => mem_powerset.mp hM hp
      tauto
  · intro U _
    rfl

private theorem h2Weight_meanPartition (S A B : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    (hAS : A ⊆ S) (hBA : B ⊆ A) (r : Finset ℕ → ℝ) (k : Finset ℕ → ℕ → ℝ) :
    let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
    (∑ d ∈ (S.prod id).divisors,
      ((if d.primeFactors ⊆ A then r (d.primeFactors \ B) * k (d.primeFactors \ B) ((d.primeFactors ∩ B).prod id)
        else 0) : ℝ)/d.totient) =
    ∑ T ∈ (A \ B).powerset, (r T * (∏ p ∈ T, g p)) * (∑ M ∈ B.powerset, k T (M.prod id) * ∏ p ∈ M, g p) := by
  let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
  dsimp only
  rw [h2Weight_sumDivisorsBySubsets S hS]
  let coeff (U : Finset ℕ) := r (U \ B) * k (U \ B) ((U ∩ B).prod id)
  calc
    _ = ∑ U ∈ S.powerset, if U ⊆ A then coeff U * (∏ p ∈ U, g p) else 0 := by
      apply sum_congr rfl
      intro U hU
      have hpr (p : ℕ) (hp : p ∈ U) := hS p (mem_powerset.mp hU hp)
      rw [show (U.prod id).primeFactors = U from Nat.primeFactors_prod hpr, h2Weight_totientProduct U hpr]
      by_cases h : U ⊆ A <;> simp [coeff,g,h,div_eq_mul_inv,prod_inv_distrib]
    _ = ∑ U ∈ A.powerset, coeff U * (∏ p ∈ U,g p) := by
      rw [← Finset.sum_filter]
      congr 1
      ext U
      simp only [mem_filter,mem_powerset]
      exact ⟨And.right, fun h => ⟨h.trans hAS,h⟩⟩
    _ = ∑ U ∈ A.powerset, (r (U \ B) * ∏ p ∈ U \ B,g p) *
          (k (U \ B) ((U ∩ B).prod id) * ∏ p ∈ U ∩ B,g p) := by
      apply sum_congr rfl
      intro U _
      have hu : U = (U \ B) ∪ (U ∩ B) := (sdiff_union_inter U B).symm
      have hd : Disjoint (U \ B) (U ∩ B) := disjoint_left.mpr fun p hp hr => (mem_sdiff.mp hp).2 (mem_inter.mp hr).2
      conv_lhs => arg 2; rw [hu,prod_union hd]
      dsimp [coeff]
      ring
    _ = _ := by
      rw [h2Weight_sumSubsetsPartition A B hBA (fun T M =>
        (r T * (∏ p ∈ T,g p))*(k T (M.prod id)*(∏ p∈M,g p)))]
      exact sum_congr rfl fun T _ => (mul_sum _ _ _).symm

private theorem h2Weight_roughMeanClose (B R : Finset ℕ) (r : Finset ℕ → ℝ) (g : ℕ → ℝ)
    (x : Finset ℕ → ℝ) (E : ℝ)
    (hr : ∀ T ∈ R.powerset, |r T| ≤ 1) (hg : ∀ p ∈ R, 0 ≤ g p)
    (hx : ∀ T ∈ R.powerset, |x T - (∏ p ∈ B, (1-g p))| ≤ E) :
    |(∑ T ∈ R.powerset, (r T * ∏ p ∈ T, g p) * x T) -
      (∏ p ∈ B, (1-g p)) * (∑ T ∈ R.powerset, r T * ∏ p ∈ T, g p)| ≤
      E * ∏ p ∈ R, (1+g p) := by
  have hEq :
      (∑ T∈R.powerset,(r T*∏ p∈T,g p)*x T)-
        (∏ p∈B,(1-g p))*(∑ T∈R.powerset,r T*∏ p∈T,g p) =
        ∑ T∈R.powerset,(r T*∏ p∈T,g p)*(x T-(∏ p∈B,(1-g p))) := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib]
    apply sum_congr rfl
    intro T _
    ring
  rw [hEq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  rw [Finset.prod_one_add, Finset.mul_sum]
  apply sum_le_sum
  intro T hT
  have hG : 0 ≤ ∏ p ∈ T, g p := prod_nonneg fun p hp => hg p (mem_powerset.mp hT hp)
  rw [abs_mul,abs_mul,abs_of_nonneg hG]
  calc
    _ ≤ (1 * (∏ p ∈ T, g p)) * E :=
      mul_le_mul (mul_le_mul_of_nonneg_right (hr T hT) hG) (hx T hT) (abs_nonneg _)
        (mul_nonneg zero_le_one hG)
    _ = _ := by ring


private theorem h2Weight_primeDensityBounds {p : ℕ} (hp : 2<p) :
    0<(1:ℝ)/((p:ℝ)-1) ∧ (1:ℝ)/((p:ℝ)-1)<1 := by
  have hp' : (2:ℝ)<(p:ℝ) := by exact_mod_cast hp
  have hp1 : (0:ℝ)<(p:ℝ)-1 := by linarith
  exact ⟨div_pos zero_lt_one hp1,(div_lt_one hp1).mpr (by linarith)⟩

private theorem h2Weight_subsetDimension {B S : Finset ℕ} {K : ℝ} (hBS : B⊆S)
    (hS : ∀ p ∈ S, p.Prime ∧ 2<p)
    (hDim : ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹)≤
        Real.log z/Real.log x*(1+K/Real.log x)) :
    ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ B.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹)≤
        Real.log z/Real.log x*(1+K/Real.log x) := by
  intro x z hx hxz
  refine le_trans ?_ (hDim x z hx hxz)
  apply prod_le_prod_of_subset_of_one_le (Finset.filter_subset_filter _ hBS)
  · intro p hp
    exact inv_nonneg.mpr (sub_nonneg.mpr (h2Weight_primeDensityBounds (hS p (hBS (mem_filter.mp hp).1)).2).2.le)
  · intro p hp _
    have hg := h2Weight_primeDensityBounds (hS p (mem_filter.mp hp).1).2
    exact (one_le_inv₀ (sub_pos.mpr hg.2)).mpr (by linarith [hg.1])

private theorem h2Weight_expSmall {e : ℝ} (he : 0<e) : Real.exp (-(1/e))/e^4≤120*e := by
  have hpow := Real.pow_div_factorial_le_exp (1/e) (by positivity) 5
  norm_num only [Nat.factorial] at hpow
  have hm := mul_le_mul_of_nonneg_left hpow (by positivity : (0:ℝ)≤120*e^5)
  have hid : 120*e^5*((1/e)^5/(120:ℝ))=1 := by field_simp
  rw [hid] at hm
  rw [div_le_iff₀ (pow_pos he 4),Real.exp_neg]
  apply (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).mpr
  convert hm using 1
  ring

private theorem h2Weight_roughEuler {D e K : ℝ} (hD : 1<D) (he : 0<e) (he8 : e<1/8)
    (S A B : Finset ℕ) (hS : ∀ p∈S,p.Prime ∧ 2<p)
    (hA : A = S.filter (fun p : ℕ => (p:ℝ)<sqrt D))
    (hB : B = A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2)))
    (hw : 2≤D^(e^2)) (hLog : K≤Real.log (D^(e^2)))
    (hDim : ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹)≤
        Real.log z/Real.log x*(1+K/Real.log x)) :
    (∏ p∈A\B, (1+1/((p:ℝ)-1))) ≤ (∏ p∈A\B, (1-1/((p:ℝ)-1)))/e^4 := by
  let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
  let w := D^(e^2)
  let z := sqrt D
  let R := A\B
  let V := ∏ p∈R, (1-g p)
  have hRS : R ⊆ S := by
    dsimp [R]
    rw [hA]
    exact sdiff_subset.trans (filter_subset _ _)
  have hV : 0<V := prod_pos fun p hp => sub_pos.mpr (h2Weight_primeDensityBounds (hS p (hRS hp)).2).2
  have hwz : w<z := by
    dsimp [w,z]
    rw [Real.sqrt_eq_rpow]
    have he2 : e^2≤e := by
      simpa only [pow_two] using mul_le_of_le_one_right he.le (by linarith : e≤1)
    exact Real.rpow_lt_rpow_of_exponent_lt hD (he2.trans_lt (by linarith))
  have hR : R=S.filter (fun p : ℕ => p.Prime ∧ w≤(p:ℝ) ∧ (p:ℝ)<z) := by
    ext p
    by_cases h : p∈S
    · have hp := (hS p h).1
      simp only [R,hB,hA,Finset.mem_sdiff,mem_filter,h,hp,true_and,w,z]
      push Not
      tauto
    · simp [R,hB,hA,h,w,z]
  have hRatio : Real.log z/Real.log w = (1:ℝ)/(2*e^2) := by
    dsimp [w,z]
    rw [Real.log_sqrt (by linarith : 0≤D),Real.log_rpow (zero_lt_one.trans hD)]
    field_simp [ne_of_gt (Real.log_pos hD),he.ne']
  have hwLog : 0<Real.log w := Real.log_pos (by linarith)
  have hK : K/Real.log w≤1 := (div_le_iff₀ hwLog).mpr (by simpa using hLog)
  have hInv : V⁻¹≤(e^2)⁻¹ := by
    unfold V
    rw [← Finset.prod_inv_distrib,hR]
    apply (hDim w z hw hwz).trans
    rw [hRatio]
    calc
      _≤ (1/(2*e^2))*2 := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _=(e^2)⁻¹ := by field_simp [he.ne']
  have hplus : (∏ p∈R, (1+g p))≤V⁻¹ := by
    unfold V
    rw [← Finset.prod_inv_distrib]
    apply Finset.prod_le_prod
    · intro p hp
      have h := (h2Weight_primeDensityBounds (hS p (hRS hp)).2).1
      change 0<g p at h
      linarith
    · intro p hp
      have h := h2Weight_primeDensityBounds (hS p (hRS hp)).2
      change 0<g p ∧ g p<1 at h
      rw [← one_div,le_div_iff₀ (sub_pos.mpr h.2)]
      nlinarith [sq_nonneg (g p)]
  change (∏ p∈R,(1+g p))≤V/e^4
  calc
    _≤V⁻¹ := hplus
    _=V*(V⁻¹)^2 := by field_simp [hV.ne']
    _≤V*((e^2)⁻¹)^2 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (inv_nonneg.mpr hV.le) hInv 2) hV.le
    _=V/e^4 := by field_simp [he.ne']


private theorem h2Weight_meanFromSmall
    (hSmall :
    let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
    let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
    let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
      (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
        U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
        then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
    let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-g p)⁻¹)≤
        log z/log x*(1+K/log x)
    ∃ C>0, ∀ K : ℝ, 0≤K → ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ D : ℝ in atTop,
      ∀ B : Finset ℕ, (∀ p∈B,p.Prime ∧ 2<p ∧ (p:ℝ)<D^(e^2)) → dim B K →
        ∀ b : Bool, |R b B (D^e)-V B|≤V B*(C*exp (-(1/e)))) :
    let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
    let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
    let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
    let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
    let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
      let g (j : ℕ) := D^(e^2*(1+e^9)^j)
      let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
      let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
        let J := t.filter (p≤·)
        J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
      if Even t.card then (if cut b then 1 else 0)
        else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
    let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
    let mean (e Q : ℝ) (S : Finset ℕ) :=
      let A := A e Q S
      let B := B e Q S
      let D := D e Q
      ∑ d ∈ (S.prod id).divisors, (let v : ℝ :=
          let t := d.primeFactors \ B
          let m := (d.primeFactors ∩ B).prod id
          let large := C D e t
          let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
            (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
          if d.primeFactors ⊆ A then large *
            (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
        v/d.totient)
    ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
      ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
        mean e Q S ≤ V (B e Q S)*rho (D e Q) e (A e Q S \ B e Q S)+V (A e Q S)*t := by
  dsimp only at hSmall ⊢
  obtain ⟨C,hC,hApproximates⟩ := hSmall
  intro K hK τ hτ
  refine ⟨τ/(120*C),by positivity,?_⟩
  intro e he heTau he8
  let Lvl (Q : ℝ) := Q^(1+e+e^9)⁻¹
  have hLvl : Tendsto Lvl atTop atTop := tendsto_rpow_atTop (by positivity)
  have hzLim : Tendsto (fun D : ℝ => D^(e^2)) atTop atTop := tendsto_rpow_atTop (sq_pos_of_pos he)
  have hwLog := Real.tendsto_log_atTop.comp (hzLim.comp hLvl)
  filter_upwards [hLvl.eventually (hApproximates K hK e he he8),
    hLvl.eventually (eventually_gt_atTop (1:ℝ)),(hzLim.comp hLvl).eventually (eventually_ge_atTop (2:ℝ)),
    hwLog.eventually (eventually_ge_atTop K)] with Q hCanonical hLvl1 hw hLog
  intro S hS hDim
  let D := Lvl Q
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
  let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
  let V (U : Finset ℕ) := ∏ p∈U,(1-g p)
  let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
    (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
      U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
      then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
  let r (T : Finset ℕ) : ℝ :=
    let z (j : ℕ) := D^(e^2*(1+e^9)^j)
    let b (p : ℕ) := z (if h : ∃ j : ℕ,(p:ℝ)<z (j+1) then Nat.find h else 0)
    let cut (u : ℕ → ℝ) := (∏ p∈T,u p)<D ∧ ∀ p∈T,
      let J := T.filter (p≤·)
      J.card%2=1 → (∏ q∈J,u q)*(u p)^2<D
    if Even T.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑T : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
  let k (T : Finset ℕ) (m : ℕ) : ℝ :=
    let small := ∀ p∈m.primeFactors, let J := m.primeFactors.filter (p≤·)
      (if Even T.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
    if m∈(B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0
  let mean := ∑ d∈(S.prod id).divisors,
    ((if d.primeFactors⊆A then r (d.primeFactors\B)*k (d.primeFactors\B) ((d.primeFactors∩B).prod id) else 0):ℝ)/d.totient
  let rho := ∑ T∈(A\B).powerset,r T*∏ p∈T,g p
  change mean≤V B*rho+V A*τ
  have hAS : A⊆S := filter_subset _ _
  have hBA : B⊆A := filter_subset _ _
  have hBS := hBA.trans hAS
  have hS' : ∀ p∈S,p.Prime ∧ 2<p := fun p hp => ⟨(hS p hp).1,(hS p hp).2.1⟩
  have hBp (p : ℕ) (hp : p∈B) : p.Prime ∧ 2<p ∧ (p:ℝ)<D^(e^2) :=
    ⟨(hS' p (hBS hp)).1,(hS' p (hBS hp)).2,(mem_filter.mp hp).2.2⟩
  have hMeanEq : mean=
      ∑ T∈(A\B).powerset,(r T*∏ p∈T,g p)*(∑ M∈B.powerset,k T (M.prod id)*∏ p∈M,g p) :=
    h2Weight_meanPartition S A B (fun p hp => (hS' p hp).1) hAS hBA r k
  have hSplit (T : Finset ℕ) : (∑ M∈B.powerset, k T (M.prod id)*∏ p∈M,g p) =
      R (decide (Even T.card)) B (D^e) := by
    apply sum_congr rfl
    intro M hM
    have hpr (p : ℕ) (hp : p∈M) := (hBp p (mem_powerset.mp hM hp)).1
    have hFactors : (M.prod id).primeFactors=M := Nat.primeFactors_prod hpr
    have hDiv : M.prod id∈(B.prod id).divisors := by
      have hBpr (p : ℕ) (hp : p∈B) := (hBp p hp).1
      have hNonzero := (h2Weight_squarefreeProduct _ hBpr).ne_zero
      exact Nat.mem_divisors.mpr ⟨Finset.prod_dvd_prod_of_subset M B id (mem_powerset.mp hM),hNonzero⟩
    apply congrArg (· * ∏ p∈M,g p)
    dsimp [k,R]
    rw [hFactors]
    have hParity (n : ℕ) : (if Even T.card then ¬Even n else Even n) ↔
        n%2=(if decide (Even T.card) then 1 else 0) := by
      by_cases hT : Even T.card <;> simp [hT,Nat.even_iff]
    simp only [hDiv,true_and,hParity]
  have hRough (T : Finset ℕ) (_ : T∈(A\B).powerset) : |r T|≤1 := by
    dsimp [r]
    split <;> split <;> norm_num
  have hV (U : Finset ℕ) (hUS : U⊆S) : 0≤V U := prod_nonneg fun p hp =>
    sub_nonneg.mpr (h2Weight_primeDensityBounds (hS' p (hUS hp)).2).2.le
  let x (T : Finset ℕ) := ∑ M∈B.powerset,k T (M.prod id)*∏ p∈M,g p
  have hCls (T : Finset ℕ) (_ : T∈(A\B).powerset) : |x T-V B|≤V B*(C*exp (-(1/e))) := by
    rw [show x T=R (decide (Even T.card)) B (D^e) from hSplit T]
    exact hCanonical B hBp (h2Weight_subsetDimension hBS hS' hDim) (decide (Even T.card))
  have hBd : |mean - V B*rho| ≤ (V B*(C*exp (-(1/e)))) * ∏ p∈A\B, (1+g p) := by
    rw [hMeanEq]
    exact h2Weight_roughMeanClose B (A\B) r g x _
      hRough
      (fun p hp => (h2Weight_primeDensityBounds (hS' p (hAS (mem_sdiff.mp hp).1)).2).1.le) hCls
  have hEuler := h2Weight_roughEuler hLvl1 he he8 S A B hS' rfl rfl hw hLog hDim
  change (∏ p∈A\B,(1+g p))≤V (A\B)/e^4 at hEuler
  have hTot : V B*V (A\B)=V A := by
    dsimp [V]
    rw [mul_comm,← prod_union sdiff_disjoint,sdiff_union_of_subset hBA]
  have ht : C*(120*e)≤τ := by
    have ht' := (lt_div_iff₀ (by positivity : 0<120*C)).mp heTau
    nlinarith only [ht']
  have hErr : |mean - V B*rho|≤V A*τ := calc
    _≤(V B*(C*exp (-(1/e))))*(∏ p∈A\B,(1+g p)) := hBd
    _≤(V B*(C*exp (-(1/e))))*(V (A\B)/e^4) := by
      exact mul_le_mul_of_nonneg_left hEuler (mul_nonneg (hV B hBS) (by positivity))
    _=V A*C*(exp (-(1/e))/e^4) := by rw [← hTot]; ring
    _≤V A*C*(120*e) := mul_le_mul_of_nonneg_left (h2Weight_expSmall he) (mul_nonneg (hV A hAS) hC.le)
    _≤V A*τ := by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left ht (hV A hAS)
  exact (sub_le_iff_le_add.mp ((le_abs_self _).trans hErr)).trans_eq (add_comm _ _)

end

section
open Filter Finset Real
open scoped BigOperators Classical Topology

open scoped Interval

private theorem apply_majorant {ι κ : Type*} [DecidableEq ι] (I : Finset ι) (a : ι → ℕ)
    (P : ℕ) (s : Finset κ) (w : κ → ArithmeticFunction ℂ) (u : ℕ → ℝ) (bound : ℝ)
    (hcoeff : ∀ d ∈ P.divisors, (∑ i ∈ s, ((w i) d).re)=u d)
    (hpoint : ∀ n : ℕ, (if n.Coprime P then 1 else 0 : ℝ) ≤
      ∑ d ∈ P.divisors, if d ∣ n then u d else 0)
    (hmean : (∑ d ∈ P.divisors, u d/d.totient) ≤ bound) :
    (((I.filter (fun t => (a t).Coprime P)).card):ℝ) ≤ (I.card:ℝ)*bound +
      ∑ i ∈ s, ∑ d ∈ P.divisors, ((w i) d).re*
        ((((I.filter (fun t => d ∣ a t)).card):ℝ)-(I.card:ℝ)/d.totient) := by
  classical
  let N (d : ℕ) : ℝ := (I.filter (fun t => d ∣ a t)).card
  let E (d : ℕ) := N d-(I.card:ℝ)/d.totient
  have hsum (d : ℕ) : (∑ t ∈ I, if d ∣ a t then u d else 0)=u d * N d := by
    rw [show N d = ∑ t ∈ I, if d ∣ a t then (1:ℝ) else 0 from (Finset.sum_boole _ _).symm, mul_sum]
    exact sum_congr rfl (fun t _ => by by_cases h : d ∣ a t <;> simp [h])
  have hchange : (∑ d ∈ P.divisors, u d*E d) =
      ∑ i ∈ s, ∑ d ∈ P.divisors, ((w i) d).re*E d := by
    rw [sum_comm (s:=s) (t:=P.divisors)]
    apply sum_congr rfl
    intro d hd
    rw [← sum_mul,hcoeff d hd]
  calc
    _ = ∑ t ∈ I, if (a t).Coprime P then (1:ℝ) else 0 := (Finset.sum_boole _ _).symm
    _ ≤ ∑ t ∈ I, ∑ d ∈ P.divisors, if d ∣ a t then u d else 0 :=
      sum_le_sum (fun t _ => hpoint (a t))
    _ = ∑ d ∈ P.divisors, u d*N d := by rw [sum_comm]; exact sum_congr rfl (fun d _ => hsum d)
    _ = (I.card:ℝ)*(∑ d ∈ P.divisors, u d/d.totient) + ∑ d ∈ P.divisors, u d*E d := by
      rw [mul_sum,←sum_add_distrib]
      exact sum_congr rfl (fun d _ => by dsimp [E]; ring)
    _ ≤ (I.card:ℝ)*bound+∑ d ∈ P.divisors, u d*E d :=
      add_le_add (mul_le_mul_of_nonneg_left hmean (Nat.cast_nonneg _)) le_rfl
    _ = _ := congrArg ((I.card:ℝ)*bound+·) hchange


private theorem roundingAndSmallPrimes
    (small :
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
        let g (j : ℕ) := D^(e^2*(1+e^9)^j)
        let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
        let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
          let J := t.filter (p≤·)
          J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
        if Even t.card then (if cut b then 1 else 0)
          else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
      let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
      let mean (e Q : ℝ) (S : Finset ℕ) :=
        let A := A e Q S
        let B := B e Q S
        let D := D e Q
        ∑ d ∈ (S.prod id).divisors, (let v : ℝ :=
            let t := d.primeFactors \ B
            let m := (d.primeFactors ∩ B).prod id
            let large := C D e t
            let small := ∀ p ∈ m.primeFactors, let J := m.primeFactors.filter (p≤·)
              (if Even t.card then ¬Even J.card else Even J.card) → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D^e
            if d.primeFactors ⊆ A then large *
              (if m ∈ (B.prod id).divisors ∧ (m:ℝ)<D^e ∧ small then (-1:ℝ)^m.primeFactors.card else 0) else 0
          v/d.totient)
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          mean e Q S ≤ V (B e Q S)*rho (D e Q) e (A e Q S \ B e Q S)+V (A e Q S)*t)
    (rounding :
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
        let g (j : ℕ) := D^(e^2*(1+e^9)^j)
        let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
        let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
          let J := t.filter (p≤·)
          J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
        if Even t.card then (if cut b then 1 else 0)
          else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
      let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          rho (D e Q) e (A e Q S \ B e Q S) ≤ R (D e Q) (A e Q S \ B e Q S)+V (A e Q S \ B e Q S)*t)
    :
      let mean (e Q : ℝ) (S : Finset ℕ) :=
        ∑ d ∈ (S.prod id).divisors, canonicalJointWeight e Q S d/d.totient
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          mean e Q S ≤ V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) + V (A e Q S)*t := by
  dsimp only
  intro K hK t ht
  obtain ⟨a,ha,hsmall⟩ := small K hK (t/2) (half_pos ht)
  obtain ⟨b,hb,hround⟩ := rounding K hK (t/2) (half_pos ht)
  refine ⟨min a b,lt_min ha hb,?_⟩
  intro e he het he8
  filter_upwards [hsmall e he (het.trans_le (min_le_left _ _)) he8,
    hround e he (het.trans_le (min_le_right _ _)) he8] with Q hs hr
  intro S hS hi
  dsimp only [canonicalJointWeight]
  let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
  let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
  let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
  let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
  let C (D e : ℝ) (t : Finset ℕ) : ℝ :=
    let g (j : ℕ) := D^(e^2*(1+e^9)^j)
    let b (p : ℕ) := g (if h : ∃ j : ℕ, (p:ℝ)<g (j+1) then Nat.find h else 0)
    let cut (u : ℕ → ℝ) := (∏ p ∈ t, u p)<D ∧ ∀ p ∈ t,
      let J := t.filter (p≤·)
      J.card%2=1 → (∏ q ∈ J, u q)*(u p)^2<D
    if Even t.card then (if cut b then 1 else 0)
      else (if Set.InjOn b (↑t : Set ℕ) ∧ cut (fun p => (b p)^(1+e^9)) then -1 else 0)
  let rho (D e : ℝ) (T : Finset ℕ) := ∑ s ∈ T.powerset, C D e s * ∏ p ∈ s, (1/((p:ℝ)-1))
  let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
    (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
        ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
      then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
  let U := A e Q S
  let T := B e Q S
  have hTU : T⊆U := filter_subset _ _
  have hUS : U⊆S := filter_subset _ _
  have hV : 0≤V T := by
    apply prod_nonneg
    intro p hp
    have h2 : (2:ℝ)<p := by exact_mod_cast (hS p (hUS (hTU hp))).2.1
    exact sub_nonneg.mpr ((div_le_iff₀ (by linarith : 0<(p:ℝ)-1)).mpr (by linarith))
  have hpart : V T*V (U\T)=V U := by
    dsimp only [V]
    rw [mul_comm,←prod_union sdiff_disjoint,sdiff_union_of_subset hTU]
  calc
    _ ≤ V T*rho (D e Q) e (U\T)+V U*(t/2) := hs S hS hi
    _ ≤ V T*(R (D e Q) (U\T)+V (U\T)*(t/2))+V U*(t/2) :=
      add_le_add (mul_le_mul_of_nonneg_left (hr S hS hi) hV) le_rfl
    _ = V T*R (D e Q) (U\T)+V U*t := by rw [mul_add,←mul_assoc,hpart]; ring

private theorem h2SieveCountFromParts
    (W : ℝ → ℝ → Finset ℕ → ℕ → ℝ)
    (weights :
      let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
      let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
        ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
      let interval (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤
          log z/log x*(1+K/log x)
      (∀ e : ℝ, 0<e → e<1/8 → ∃ L≥(0:ℝ), ∀ᶠ Q : ℝ in atTop,
        ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) →
        (∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
          (s.card:ℝ)≤L ∧ (∀ i ∈ s, wf Q (w i)) ∧ ∀ d ∈ (S.prod id).divisors,
            (∑ i ∈ s, ((w i) d).re) = W e Q S d) ∧ (∀ n : ℕ,
        (if n.Coprime (S.prod id) then 1 else 0 : ℝ) ≤
          ∑ d ∈ (S.prod id).divisors, if d ∣ n then W e Q S d else 0)) ∧ (∃ K : ℝ, 0≤K ∧ ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p) → interval S K))
    (comparison :
      (let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
      let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
      let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
        (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
          U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
          then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
      let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
        (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-g p)⁻¹)≤
          log z/log x*(1+K/log x)
      ∃ C>0, ∀ K : ℝ, 0≤K → ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ D : ℝ in atTop,
        ∀ B : Finset ℕ, (∀ p∈B,p.Prime ∧ 2<p ∧ (p:ℝ)<D^(e^2)) → dim B K →
          ∀ b : Bool, |R b B (D^e)-V B|≤V B*(C*exp (-(1/e)))) →
      let mean (e Q : ℝ) (S : Finset ℕ) :=
        ∑ d ∈ (S.prod id).divisors, W e Q S d/d.totient
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      let R (D : ℝ) (S : Finset ℕ) := ∑ t ∈ S.powerset,
        (if ((t.prod id : ℕ):ℝ)<D ∧ (∀ p ∈ t, let J := t.filter (p≤·)
            ¬Even J.card → ((J.prod id : ℕ):ℝ)*(p:ℝ)^2<D)
          then (if Even t.card then (1:ℝ) else -1) else 0) * ∏ p ∈ t, (1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          mean e Q S ≤ V (B e Q S)*R (D e Q) (A e Q S \ B e Q S) + V (A e Q S)*t)
    (edge :
      let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
      let A (e Q : ℝ) (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
      let B (e Q : ℝ) (S : Finset ℕ) := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
      let V (S : Finset ℕ) := ∏ p ∈ S, (1-1/((p:ℝ)-1))
      ∀ K : ℝ, 0≤K → ∀ t : ℝ, 0<t → ∃ η : ℝ, 0<η ∧ ∀ e : ℝ, 0<e → e<η → e<1/8 →
        ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ, (∀ p ∈ S, p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → (∀ x z : ℝ, 2≤x → x<z → (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-1/((p:ℝ)-1))⁻¹) ≤ log z/log x*(1+K/log x)) →
          V (A e Q S) ≤ V S*(1+t)) :
    let g (p : ℕ) := (1:ℝ)/((p:ℝ)-1)
    let V (S : Finset ℕ) := ∏ p∈S,(1-g p)
    let R (b : Bool) (S : Finset ℕ) (D : ℝ) := ∑ t∈S.powerset,
      (if ((t.prod id:ℕ):ℝ)<D ∧ (∀ p∈t, let U:=t.filter (p≤·);
        U.card%2=(if b then 1 else 0) → ((U.prod id:ℕ):ℝ)*(p:ℝ)^2<D)
        then (-1:ℝ)^t.card else 0)*∏ p∈t,g p
    let dim (S : Finset ℕ) (K : ℝ) := ∀ x z : ℝ, 2≤x → x<z →
      (∏ p ∈ S.filter (fun p : ℕ => p.Prime ∧ x≤(p:ℝ) ∧ (p:ℝ)<z), (1-g p)⁻¹)≤
        log z/log x*(1+K/log x)
    let D (e Q : ℝ) := Q^(1+e+e^9)⁻¹
    let A e Q (S : Finset ℕ) := S.filter (fun p : ℕ => (p:ℝ)<sqrt (D e Q))
    let B e Q S := (A e Q S).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<(D e Q)^(e^2))
    let one (Q : ℝ) (w : ArithmeticFunction ℂ) := (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
    let wf (Q : ℝ) (w : ArithmeticFunction ℂ) := one Q w ∧ ∀ A D : ℝ, 1≤A → 1≤D → Q=A*D →
      ∃ g h : ArithmeticFunction ℂ, one A g ∧ one D h ∧ w=g*h
    (∃ C>0, ∀ K : ℝ, 0≤K → ∀ e : ℝ, 0<e → e<1/8 → ∀ᶠ D : ℝ in atTop,
      ∀ B : Finset ℕ, (∀ p∈B,p.Prime ∧ 2<p ∧ (p:ℝ)<D^(e^2)) → dim B K →
        ∀ b : Bool, |R b B (D^e)-V B|≤V B*(C*exp (-(1/e)))) →
    (∃ K≥(0:ℝ), ∀ S : Finset ℕ, (∀ p∈S,p.Prime ∧ 2<p) → dim S K) ∧
    ∀ K≥(0:ℝ), ∀ t>(0:ℝ), ∃ η>0, ∀ e : ℝ, 0<e → e<η → e<1/8 →
      ∃ L≥(0:ℝ), ∀ᶠ Q : ℝ in atTop, ∀ S : Finset ℕ,
      (∀ p∈S,p.Prime ∧ 2<p ∧ (p:ℝ)<sqrt Q) → dim S K →
      let P := S.prod id
      ∃ (s : Finset (List ℕ)) (w : List ℕ → ArithmeticFunction ℂ),
        (s.card:ℝ)≤L ∧ (∀ i∈s,wf Q (w i)) ∧ V (A e Q S)≤V S*(1+t) ∧
        ∀ (I : Finset (ℕ × ℕ × ℕ)) (a : (ℕ × ℕ × ℕ)→ℕ),
          ((I.filter (fun u => (a u).Coprime P)).card:ℝ) ≤
            (I.card:ℝ)*(V (B e Q S)*R true (A e Q S \ B e Q S) (D e Q)+V (A e Q S)*t)+
            ∑ i∈s,∑ d∈P.divisors,((w i) d).re*(((I.filter (fun u => d∣a u)).card:ℝ)-(I.card:ℝ)/d.totient) := by
  dsimp only
  intro hSmall
  obtain ⟨hBuild,hDimension⟩ := weights
  refine ⟨hDimension,?_⟩
  intro K hK t ht
  obtain ⟨ηc,hηc,hCompare⟩ := comparison hSmall K hK t ht
  obtain ⟨ηa,hηa,hEdge⟩ := edge K hK t ht
  refine ⟨min ηc ηa,lt_min hηc hηa,?_⟩
  intro e he heη he8
  obtain ⟨L,hL,hWeight⟩ := hBuild e he he8
  refine ⟨L,hL,?_⟩
  filter_upwards [hWeight,hCompare e he (heη.trans_le (min_le_left _ _)) he8,
    hEdge e he (heη.trans_le (min_le_right _ _)) he8] with Q hWeight hCompare hEdge
  intro S hS hDim
  obtain ⟨⟨s,w,hs,hWF,hCoeff⟩,hMajorant⟩ := hWeight S hS
  refine ⟨s,w,hs,hWF,hEdge S hS hDim,?_⟩
  intro I a
  have hCertified :=
    apply_majorant I a (S.prod id) s w (W e Q S) _ hCoeff hMajorant (hCompare S hS hDim)
  let D := Q^(1+e+e^9)⁻¹
  let A := S.filter (fun p : ℕ => (p:ℝ)<sqrt D)
  let B := A.filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<D^(e^2))
  have hR := OMA.h2SieveRosserUpperIdentity (A\B) D
  dsimp only [D,A,B] at hR
  rw [← hR] at hCertified
  exact hCertified

set_option maxHeartbeats 7000000 in
theorem OMA.H2SieveSignedSquareError :
  let one (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    (∀ n : ℕ, Q<n → w n=0) ∧ ∀ n : ℕ, ‖w n‖≤1
  let WellFactorableOne (Q : ℝ) (w : ArithmeticFunction ℂ) :=
    one Q w ∧ ∀ A B : ℝ, 1≤A → 1≤B → Q=A*B →
      ∃ f g : ArithmeticFunction ℂ, one A f ∧ one B g ∧ w=f*g
  ∀ {P H D : ℕ} {Q E A B : ℝ} (hP : Squarefree P)
    (hH : 0 < H) (hHD : H ≤ D) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (s : Finset ℕ) (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D)
    (weight : ArithmeticFunction ℂ) (Δ : ℕ → ℂ) (hweight : WellFactorableOne Q weight)
    (hW : ∀ f : ArithmeticFunction ℂ, WellFactorableOne Q f → ‖∑ d ∈ s, f d * Δ d‖ ≤ E)
    (hR : ∀ n : ℕ, 1 ≤ n → n ≤ D → ‖Δ n‖ ≤ A/(n:ℝ)+B),
    ‖∑ d ∈ s, (weight d * Δ d) * (if d ∣ P then (1:ℂ) else 0)‖ ≤
      (∑ b ∈ Icc 1 H, (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0))*E +
      (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ) := by
  let twist (χ : ℕ →* ℂ) (f : ArithmeticFunction ℂ) : ArithmeticFunction ℂ :=
    ⟨fun n => f n * χ n, by simp⟩
  have twist_convolution (χ : ℕ →* ℂ) (f g : ArithmeticFunction ℂ) :
      twist χ (f * g) = twist χ f * twist χ g := by
    ext n
    change (f * g) n * χ n = (twist χ f * twist χ g) n
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.mul_apply, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro a ha
    have he := (Nat.mem_divisorsAntidiagonal.mp ha).1
    change f a.1 * g a.2 * χ n = (f a.1 * χ a.1) * (g a.2 * χ a.2)
    rw [← he, map_mul]
    ring
  let OrderOneAt (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
    (∀ n : ℕ, Q < n → weight n = 0) ∧ (∀ n : ℕ, ‖weight n‖ ≤ 1)
  let WellFactorableOne (Q : ℝ) (weight : ArithmeticFunction ℂ) : Prop :=
    OrderOneAt Q weight ∧ ∀ A B : ℝ, 1 ≤ A → 1 ≤ B → Q = A*B →
      ∃ f g : ArithmeticFunction ℂ, OrderOneAt A f ∧ OrderOneAt B g ∧ weight = f*g
  have orderOne_twist {Q : ℝ} {f : ArithmeticFunction ℂ} (hf : OrderOneAt Q f)
      (χ : ℕ →* ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) : OrderOneAt Q (twist χ f) := by
    constructor
    · intro n hn
      change f n * χ n = 0
      rw [hf.1 n hn, zero_mul]
    · intro n
      change ‖f n * χ n‖ ≤ 1
      rw [norm_mul]
      simpa using mul_le_mul (hf.2 n) (hχ n) (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 1)
  have wellFactorable_twist {Q : ℝ} {weight : ArithmeticFunction ℂ} (h : WellFactorableOne Q weight)
      (χ : ℕ →* ℂ) (hχ : ∀ n, ‖χ n‖ ≤ 1) : WellFactorableOne Q (twist χ weight) := by
    refine ⟨orderOne_twist h.1 χ hχ, ?_⟩
    intro A B hA hB hAB
    obtain ⟨f,g,hf,hg,he⟩ := h.2 A B hA hB hAB
    exact ⟨twist χ f, twist χ g, orderOne_twist hf χ hχ, orderOne_twist hg χ hχ,
      he ▸ twist_convolution χ f g⟩
  let primeSupportMask (S : Finset ℕ) : ℕ →* ℂ := {
    toFun n := if n ≠ 0 ∧ n.primeFactors ⊆ S then 1 else 0
    map_one' := by simp
    map_mul' a b := by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      by_cases hA : a.primeFactors ⊆ S <;> by_cases hB : b.primeFactors ⊆ S <;>
        simp [ha, hb, mul_ne_zero ha hb, Nat.primeFactors_mul ha hb, Finset.union_subset_iff, hA, hB]
    }
  have sieve_support_iff {P d : ℕ} (hP : Squarefree P) :
      d ∣ P ↔ Squarefree d ∧ d.primeFactors ⊆ P.primeFactors := by
    constructor
    · intro h
      exact ⟨hP.squarefree_of_dvd h, Nat.primeFactors_mono h hP.ne_zero⟩
    · rintro ⟨hd, hs⟩
      simpa only [Nat.prod_primeFactors_of_squarefree hd] using
        (Nat.prod_primeFactors_dvd_iff hP.ne_zero).mpr hs
  have sieve_mask {P d : ℕ} (hP : Squarefree P) :
      (if d ∣ P then (1 : ℂ) else 0) =
        primeSupportMask P.primeFactors d * (if Squarefree d then 1 else 0) := by
    classical
    change _ = (if d ≠ 0 ∧ d.primeFactors ⊆ P.primeFactors then (1 : ℂ) else 0) * _
    simp only [sieve_support_iff hP]
    by_cases hd : Squarefree d
    · simp [hd, hd.ne_zero]
    · simp [hd]
  let valuationTwist {N : ℕ} [NeZero N] (q : ℕ) (j : ZMod N) : ℕ →* ℂ := {
    toFun n := if n = 0 then 0 else ZMod.stdAddChar (j * (n.factorization q : ZMod N))
    map_one' := by simp
    map_mul' a b := by
      by_cases ha : a = 0
      · simp [ha]
      by_cases hb : b = 0
      · simp [hb]
      simp [ha, hb, Nat.factorization_mul ha hb, mul_add, AddChar.map_add_eq_mul]
    }
  have valuationTwist_bounded {N : ℕ} [NeZero N] (q : ℕ) (j : ZMod N) (n : ℕ) :
      ‖valuationTwist q j n‖ ≤ 1 := by
    by_cases h : n = 0 <;> simp [valuationTwist, h, ZMod.stdAddChar_apply, Circle.norm_coe]
  have valuation_projection {N v k : ℕ} [NeZero N] (hv : v < N) (hk : k < N) :
      (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (j * ((v : ZMod N) - (k : ZMod N)))) =
        if v = k then 1 else 0 := by
    rw [AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar N), ZMod.card]
    have hinj : (v : ZMod N) = (k : ZMod N) ↔ v = k := by
      constructor
      · intro h
        simpa only [ZMod.val_natCast_of_lt hv, ZMod.val_natCast_of_lt hk] using congrArg ZMod.val h
      · exact fun h => congrArg (fun m : ℕ => (m : ZMod N)) h
    simp only [sub_eq_zero, hinj]
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
    by_cases he : v = k <;> simp [he, hN]
  have valuation_projection_twist {N q d k : ℕ} [NeZero N] (hd : d ≠ 0)
      (hv : d.factorization q < N) (hk : k < N) :
      (N : ℂ)⁻¹ * (∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) * valuationTwist q j d) =
        if d.factorization q = k then 1 else 0 := by
    have he (j : ZMod N) : -(j * (k : ZMod N)) + j * (d.factorization q : ZMod N) =
        j * ((d.factorization q : ZMod N) - (k : ZMod N)) := by ring
    simpa only [valuationTwist, MonoidHom.coe_mk, OneHom.coe_mk, if_neg hd,
      ← AddChar.map_add_eq_mul, he] using (valuation_projection hv hk)
  have valuation_discrepancy_bound {N q k : ℕ} [NeZero N] (s : Finset ℕ) (r : ℕ → ℂ)
      (hpos : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N) (hk : k < N)
      (E : ℝ) (h : ∀ j : ZMod N, ‖∑ d ∈ s, r d * valuationTwist q j d‖ ≤ E) :
      ‖∑ d ∈ s, r d * (if d.factorization q = k then (1:ℂ) else 0)‖ ≤ E := by
    have he :
        (∑ d ∈ s, r d * (if d.factorization q = k then (1:ℂ) else 0)) =
          (N:ℂ)⁻¹ * ∑ j : ZMod N, ZMod.stdAddChar (-(j * (k : ZMod N))) *
            (∑ d ∈ s, r d * valuationTwist q j d) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro d hd
      rw [← valuation_projection_twist (hpos d hd) (hv d hd) hk]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      ring
    have hN : 0 < (N : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero (NeZero.ne N))
    rw [he, norm_mul, norm_inv, Complex.norm_natCast]
    calc
      _ ≤ (N:ℝ)⁻¹ * (∑ _j : ZMod N, E) := by
        apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hN.le)
        apply (norm_sum_le _ _).trans
        apply Finset.sum_le_sum
        intro j _
        simpa [norm_mul, ZMod.stdAddChar_apply, Circle.norm_coe] using h j
      _ = E := by simp [ZMod.card, nsmul_eq_mul, hN.ne']
  let TwistedBound (s : Finset ℕ) (r : ℕ → ℂ) (E : ℝ) : Prop :=
    ∀ χ : ℕ →* ℂ, (∀ n, ‖χ n‖ ≤ 1) → ‖∑ d ∈ s, r d * χ d‖ ≤ E
  have twistedBound_exact {N q k : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
      (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N)
      (hk : k < N) : TwistedBound s (fun d => r d * (if d.factorization q = k then 1 else 0)) E := by
    intro χ hχ
    have hj (j : ZMod N) : ‖∑ d ∈ s, (r d * χ d) * valuationTwist q j d‖ ≤ E := by
      have hnorm (n : ℕ) : ‖(χ * valuationTwist q j) n‖ ≤ 1 := by
        rw [MonoidHom.mul_apply, norm_mul]
        simpa using mul_le_mul (hχ n) (valuationTwist_bounded q j n) (norm_nonneg _)
          (by norm_num : (0:ℝ) ≤ 1)
      simpa only [MonoidHom.mul_apply, mul_assoc] using hr (χ * valuationTwist q j) hnorm
    have h := valuation_discrepancy_bound s (fun d => r d * χ d) hd hv hk E hj
    convert h using 2
    apply Finset.sum_congr rfl
    intro d _
    ring
  have twistedBound_square {N q : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
      (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0) (hv : ∀ d ∈ s, d.factorization q < N)
      (hN : 1 < N) :
      TwistedBound s (fun d => r d * (if 2 ≤ d.factorization q then 1 else 0)) (3*E) := by
    have h0 := twistedBound_exact (q := q) (k := 0) hr hd hv (by omega)
    have h1 := twistedBound_exact (q := q) (k := 1) hr hd hv hN
    intro χ hχ
    let F (k : ℕ) := ∑ d ∈ s, (r d * (if d.factorization q = k then 1 else 0)) * χ d
    let T := ∑ d ∈ s, r d * χ d
    have he :
        (∑ d ∈ s, (r d * (if 2 ≤ d.factorization q then 1 else 0)) * χ d) = T - F 0 - F 1 := by
      dsimp only [T, F]
      simp only [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      by_cases hzero : d.factorization q = 0
      · simp [hzero]
      by_cases hone : d.factorization q = 1
      · simp [hone]
      have htwo : 2 ≤ d.factorization q := by omega
      simp [hzero, hone, htwo]
    have ht : ‖T‖ ≤ E := hr χ hχ
    have hz : ‖F 0‖ ≤ E := h0 χ hχ
    have ho : ‖F 1‖ ≤ E := h1 χ hχ
    rw [he]
    calc
      ‖T - F 0 - F 1‖ ≤ ‖T - F 0‖ + ‖F 1‖ := norm_sub_le _ _
      _ ≤ ‖T‖ + ‖F 0‖ + ‖F 1‖ := by linarith only [norm_sub_le T (F 0)]
      _ ≤ 3*E := by linarith
  let restrictSquares (ps : List ℕ) (r : ℕ → ℂ) : ℕ → ℂ :=
    ps.foldr (fun q f d => f d * (if 2 ≤ d.factorization q then 1 else 0)) r
  have square_divisor_discrepancy {N : ℕ} [NeZero N] (ps : List ℕ) {s : Finset ℕ}
      {r : ℕ → ℂ} {E : ℝ} (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0)
      (hv : ∀ q ∈ ps, ∀ d ∈ s, d.factorization q < N) (hN : 1 < N) :
      TwistedBound s (restrictSquares ps r) ((3:ℝ)^ps.length * E) := by
    induction ps with
    | nil => simpa [restrictSquares] using hr
    | cons q ps ih =>
      have ih' := ih (fun p hp d hds => hv p (List.mem_cons_of_mem q hp) d hds)
      have h := twistedBound_square ih' hd (hv q List.mem_cons_self) hN
      convert h using 1 <;> simp [restrictSquares, pow_succ]
      ring
  have square_dvd_iff {b d : ℕ} (hb : Squarefree b) (hd : d ≠ 0) :
      b^2 ∣ d ↔ ∀ p ∈ b.primeFactors, 2 ≤ d.factorization p := by
    rw [← Nat.factorization_le_iff_dvd (pow_ne_zero 2 hb.ne_zero) hd]
    have hval {p : ℕ} (hp : p ∈ b.primeFactors) : b.factorization p = 1 :=
      Nat.factorization_eq_one_of_squarefree hb (Nat.mem_primeFactors.mp hp).1
        (Nat.mem_primeFactors.mp hp).2.1
    constructor
    · intro h p hp
      simpa [Nat.factorization_pow, Finsupp.smul_apply, hval hp, two_nsmul] using h p
    · intro h p
      by_cases hp : p ∈ b.primeFactors
      · simpa [Nat.factorization_pow, Finsupp.smul_apply, hval hp, two_nsmul] using h p hp
      · have hzero : b.factorization p = 0 := Finsupp.notMem_support_iff.mp
            (by simpa only [Nat.support_factorization] using hp)
        simp [Nat.factorization_pow, Finsupp.smul_apply, hzero]
  have restrictSquares_apply (ps : List ℕ) (r : ℕ → ℂ) (d : ℕ) :
      restrictSquares ps r d = r d * (if ∀ p ∈ ps, 2 ≤ d.factorization p then 1 else 0) := by
    induction ps with
    | nil => simp [restrictSquares]
    | cons q ps ih =>
      change restrictSquares ps r d * _ = _
      rw [ih]
      by_cases hq : 2 ≤ d.factorization q <;> by_cases hs : ∀ p ∈ ps, 2 ≤ d.factorization p <;>
        simp [hq, hs]
  have squarefree_multiplier_bound {N b : ℕ} [NeZero N] {s : Finset ℕ} {r : ℕ → ℂ} {E : ℝ}
      (hb : Squarefree b) (hr : TwistedBound s r E) (hd : ∀ d ∈ s, d ≠ 0)
      (hv : ∀ q ∈ b.primeFactors, ∀ d ∈ s, d.factorization q < N) (hN : 1 < N) :
      TwistedBound s (fun d => r d * (if b^2 ∣ d then 1 else 0)) ((3:ℝ)^b.primeFactors.card * E) := by
    classical
    have h := square_divisor_discrepancy b.primeFactors.toList hr hd
      (fun q hq => hv q (by simpa using hq)) hN
    intro χ hχ
    have he : (∑ d ∈ s, (r d * (if b^2 ∣ d then 1 else 0)) * χ d) =
        ∑ d ∈ s, restrictSquares b.primeFactors.toList r d * χ d := by
      apply Finset.sum_congr rfl
      intro d hds
      simp [square_dvd_iff hb (hd d hds), restrictSquares_apply]
    rw [he]
    simpa using h χ hχ
  have restricted_wu_error {b : ℕ} {Q E : ℝ} {s : Finset ℕ}
      (S : Finset ℕ) (weight : ArithmeticFunction ℂ) (Δ : ℕ → ℂ) (hweight : WellFactorableOne Q weight)
      (hW : ∀ f : ArithmeticFunction ℂ, WellFactorableOne Q f → ‖∑ d ∈ s, f d * Δ d‖ ≤ E)
      (hb : Squarefree b) (hd : ∀ d ∈ s, d ≠ 0) :
      ‖∑ d ∈ s, ((weight d * primeSupportMask S d) * Δ d) *
          (if b^2 ∣ d then 1 else 0)‖ ≤ (3:ℝ)^b.primeFactors.card * E := by
    have hm (n : ℕ) : ‖primeSupportMask S n‖ ≤ 1 := by
      change ‖(if n ≠ 0 ∧ n.primeFactors ⊆ S then (1:ℂ) else 0)‖ ≤ 1
      split <;> norm_num
    have ht := wellFactorable_twist hweight (primeSupportMask S) hm
    have hr : TwistedBound s (fun d => (weight d * primeSupportMask S d) * Δ d) E := by
      intro χ hχ
      have he := hW _ (wellFactorable_twist ht χ hχ)
      calc
        _ = ‖∑ d ∈ s, twist χ (twist (primeSupportMask S) weight) d * Δ d‖ := by
          congr 1
          apply Finset.sum_congr rfl
          intro d _
          change (weight d * primeSupportMask S d * Δ d) * χ d =
            ((weight d * primeSupportMask S d) * χ d) * Δ d
          ring
        _ ≤ E := he
    let N := s.sup id + 2
    have hN : 1 < N := by dsimp [N]; omega
    let _ : NeZero N := ⟨by omega⟩
    have hv (q : ℕ) (_ : q ∈ b.primeFactors) (d : ℕ) (hds : d ∈ s) : d.factorization q < N := by
      have hle : d ≤ s.sup id := Finset.le_sup (f := id) hds
      have hlt := Nat.factorization_lt q (hd d hds)
      dsimp [N]
      omega
    have h := squarefree_multiplier_bound hb hr hd hv hN
    simpa using h (1 : ℕ →* ℂ) (by intro n; simp)
  have floorRoot_two_eq_one (d : ℕ) : Nat.floorRoot 2 d = 1 ↔ Squarefree d := by
    constructor
    · intro he b hb
      have hd : b ∣ Nat.floorRoot 2 d := Nat.pow_dvd_iff_dvd_floorRoot.mp (by simpa [pow_two] using hb)
      rw [he] at hd
      exact isUnit_iff_dvd_one.mpr hd
    · intro h
      apply Nat.isUnit_iff.mp
      exact h _ (by simpa [pow_two] using (Nat.floorRoot_pow_dvd (n := 2) (a := d)))
  have squarefree_moebius_sum {d D : ℕ} (hd : d ≠ 0) (hD : d ≤ D) :
      (∑ b ∈ (Icc 1 D).filter (fun b => b^2 ∣ d), ArithmeticFunction.moebius b) =
        if Squarefree d then 1 else 0 := by
    let z := Nat.floorRoot 2 d
    have hz : z ≠ 0 := Nat.floorRoot_ne_zero.mpr ⟨by decide, hd⟩
    have hzd : z ∣ d := (dvd_pow_self z (by decide : 2 ≠ 0)).trans Nat.floorRoot_pow_dvd
    have hle := (Nat.le_of_dvd (Nat.pos_of_ne_zero hd) hzd).trans hD
    have hs : (Icc 1 D).filter (fun b => b^2 ∣ d) = z.divisors := by
      ext b
      constructor
      · intro hb
        exact Nat.mem_divisors.mpr ⟨Nat.pow_dvd_iff_dvd_floorRoot.mp (mem_filter.mp hb).2, hz⟩
      · intro hb
        have h := (Nat.mem_divisors.mp hb).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.pos_of_mem_divisors hb,
          (Nat.le_of_dvd (Nat.pos_of_ne_zero hz) h).trans hle⟩, Nat.pow_dvd_iff_dvd_floorRoot.mpr h⟩
    rw [hs, ← ArithmeticFunction.coe_zeta_mul_apply, ArithmeticFunction.coe_zeta_mul_moebius,
      ArithmeticFunction.one_apply]
    simp only [z, floorRoot_two_eq_one]
  have complex_squarefree_mask {d D : ℕ} (hd : d ≠ 0) (hD : d ≤ D) :
      (if Squarefree d then (1:ℂ) else 0) = ∑ b ∈ Icc 1 D,
        (ArithmeticFunction.moebius b : ℂ) * (if b^2 ∣ d then 1 else 0) := by
    have he : ((∑ b ∈ (Icc 1 D).filter (fun b => b^2 ∣ d), ArithmeticFunction.moebius b : ℤ) : ℂ) =
        (if Squarefree d then 1 else 0) := by
      rw [squarefree_moebius_sum hd hD]
      split <;> norm_num
    rw [← he, Int.cast_sum, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro b _
    by_cases h : b^2 ∣ d <;> simp [h]
  have sieve_discrepancy_expansion {P D : ℕ} (hP : Squarefree P) (s : Finset ℕ) (r : ℕ → ℂ)
      (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D) :
      (∑ d ∈ s, r d * (if d ∣ P then (1:ℂ) else 0)) =
        ∑ b ∈ Icc 1 D, (ArithmeticFunction.moebius b : ℂ) *
          (∑ d ∈ s, (r d * primeSupportMask P.primeFactors d) * (if b^2 ∣ d then 1 else 0)) := by
    calc
      _ = ∑ d ∈ s, ∑ b ∈ Icc 1 D, (ArithmeticFunction.moebius b : ℂ) *
          ((r d * primeSupportMask P.primeFactors d) * (if b^2 ∣ d then 1 else 0)) := by
        apply Finset.sum_congr rfl
        intro d hds
        rw [sieve_mask hP, complex_squarefree_mask (hd d hds) (hD d hds), ← mul_assoc, Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro b _
        ring
      _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
  have large_square_tail {H D : ℕ} (hH : 0 < H) (hHD : H ≤ D)
      {A B : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (R : ℕ → ℝ)
      (hR : ∀ n : ℕ, 1 ≤ n → n ≤ D → R n ≤ A/(n:ℝ) + B) :
      (∑ b ∈ Ioc H D, ∑ m ∈ Icc 1 (D/b^2), R (b^2*m)) ≤
        (A*(1+log (D:ℝ))+B*(D:ℝ))/(H:ℝ) := by
    have hD : 1 ≤ D := by omega
    have hlog : 0 ≤ log (D:ℝ) := Real.log_nonneg (by exact_mod_cast hD)
    let C : ℝ := A*(1+log (D:ℝ))+B*(D:ℝ)
    have hC : 0 ≤ C := by dsimp [C]; positivity
    have hharm : (∑ m ∈ Icc 1 D, (m:ℝ)⁻¹) ≤ 1+log (D:ℝ) := by
      simpa only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] using
        harmonic_le_one_add_log D
    have hrow (b : ℕ) (hb : b ∈ Ioc H D) :
        (∑ m ∈ Icc 1 (D/b^2), R (b^2*m)) ≤ C*((b:ℝ)^2)⁻¹ := by
      have hbpos : 0 < b := hH.trans (Finset.mem_Ioc.mp hb).1
      have hbr : 0 < (b:ℝ) := by exact_mod_cast hbpos
      let M := D/b^2
      have hmul : M*b^2 ≤ D := Nat.div_mul_le_self D (b^2)
      have hM : (M:ℝ) ≤ (D:ℝ)*((b:ℝ)^2)⁻¹ := by
        rw [← div_eq_mul_inv, le_div_iff₀ (sq_pos_of_pos hbr)]
        exact_mod_cast hmul
      have hmSum : (∑ m ∈ Icc 1 M, (m:ℝ)⁻¹) ≤ 1+log (D:ℝ) := by
        refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)) hharm
        intro m hm
        exact Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hm).1,
          (Finset.mem_Icc.mp hm).2.trans (Nat.div_le_self _ _)⟩
      calc
        _ ≤ ∑ m ∈ Icc 1 M, ((A*((b:ℝ)^2)⁻¹)*(m:ℝ)⁻¹+B) := by
          apply Finset.sum_le_sum
          intro m hm
          have hm1 := (Finset.mem_Icc.mp hm).1
          have hmle := (Nat.mul_le_mul_right (b^2) (Finset.mem_Icc.mp hm).2).trans hmul
          have hr := hR (b^2*m) (Nat.mul_pos (pow_pos hbpos _) hm1) (by simpa [mul_comm] using hmle)
          simpa [div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm] using hr
        _ = (A*((b:ℝ)^2)⁻¹)*(∑ m ∈ Icc 1 M, (m:ℝ)⁻¹)+B*(M:ℝ) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
          simp [Nat.card_Icc, nsmul_eq_mul, mul_comm]
        _ ≤ (A*((b:ℝ)^2)⁻¹)*(1+log (D:ℝ))+B*((D:ℝ)*((b:ℝ)^2)⁻¹) :=
          add_le_add (mul_le_mul_of_nonneg_left hmSum (by positivity)) (mul_le_mul_of_nonneg_left hM hB)
        _ = _ := by dsimp [C]; ring
    calc
      _ ≤ ∑ b ∈ Ioc H D, C*((b:ℝ)^2)⁻¹ := Finset.sum_le_sum hrow
      _ = C*(∑ b ∈ Ioc H D, ((b:ℝ)^2)⁻¹) := (Finset.mul_sum ..).symm
      _ ≤ C*(H:ℝ)⁻¹ := by
        apply mul_le_mul_of_nonneg_left _ hC
        exact (sum_Ioc_inv_sq_le_sub (α := ℝ) hH.ne' hHD).trans (sub_le_self _ (by positivity))
      _ = _ := (div_eq_mul_inv _ _).symm
  have moebius_norm_mul_le (b : ℕ) (z : ℂ) :
      ‖(ArithmeticFunction.moebius b : ℂ) * z‖ ≤ ‖z‖ := by
    rcases ArithmeticFunction.moebius_eq_or b with h | h | h <;> simp [h]
  have square_row_le {b D : ℕ} (hb : 0 < b) (s : Finset ℕ) (r : ℕ → ℂ)
      (R : ℕ → ℝ) (hr : ∀ n, ‖r n‖ ≤ R n)
      (hd : ∀ d ∈ s, d ≠ 0) (hD : ∀ d ∈ s, d ≤ D) :
      ‖∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)‖ ≤
        ∑ m ∈ Icc 1 (D/b^2), R (b^2*m) := by
    classical
    let u := s.filter (fun d => b^2 ∣ d)
    let T := (Icc 1 (D/b^2)).image (fun m => b^2*m)
    have he : (∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)) = ∑ d ∈ u, r d := by
      dsimp only [u]
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro d _
      by_cases h : b^2 ∣ d <;> simp [h]
    have hsub : u ⊆ T := by
      intro d hdu
      obtain ⟨hds,m,rfl⟩ := Finset.mem_filter.mp hdu
      have hm : 0 < m := Nat.pos_of_ne_zero (fun h => hd _ hds (by simp [h]))
      have hmle : m ≤ D/b^2 :=
        (Nat.le_div_iff_mul_le (pow_pos hb _)).mpr (by simpa [mul_comm] using hD _ hds)
      exact Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨hm,hmle⟩, rfl⟩
    rw [he]
    calc
      _ ≤ ∑ d ∈ u, ‖r d‖ := norm_sum_le _ _
      _ ≤ ∑ d ∈ T, ‖r d‖ := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => norm_nonneg _)
      _ = ∑ m ∈ Icc 1 (D/b^2), ‖r (b^2*m)‖ :=
        Finset.sum_image (fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_left (pow_pos hb _) h)
      _ ≤ _ := Finset.sum_le_sum (fun m _ => hr _)
  dsimp only
  intro P H D Q E A B hP hH hHD hA hB s hd hD weight Δ hweight hW hR
  classical
  let r (d : ℕ) := (weight d * primeSupportMask P.primeFactors d) * Δ d
  let T (b : ℕ) := ∑ d ∈ s, r d * (if b^2 ∣ d then (1:ℂ) else 0)
  let V (b : ℕ) := (ArithmeticFunction.moebius b : ℂ) * T b
  have hr (d : ℕ) : ‖r d‖ ≤ ‖Δ d‖ := by
    have hmask : ‖primeSupportMask P.primeFactors d‖ ≤ 1 := by
      change ‖(if d ≠ 0 ∧ d.primeFactors ⊆ P.primeFactors then (1:ℂ) else 0)‖ ≤ 1
      split <;> norm_num
    dsimp only [r]
    rw [norm_mul, norm_mul]
    calc
      _ ≤ (1*1)*‖Δ d‖ := mul_le_mul_of_nonneg_right
        (mul_le_mul (hweight.1.2 d) hmask (norm_nonneg _) zero_le_one) (norm_nonneg _)
      _ = _ := by ring
  have hsmall (b : ℕ) : ‖V b‖ ≤ (if Squarefree b then (3:ℝ)^b.primeFactors.card else 0)*E := by
    by_cases hb : Squarefree b
    · rw [if_pos hb]
      exact (moebius_norm_mul_le b (T b)).trans (restricted_wu_error P.primeFactors weight Δ hweight hW hb hd)
    · simp [hb, V, ArithmeticFunction.moebius_eq_zero_of_not_squarefree hb]
  have hlarge (b : ℕ) (hb : b ∈ Ioc H D) :
      ‖V b‖ ≤ ∑ m ∈ Icc 1 (D/b^2), ‖Δ (b^2*m)‖ :=
    (moebius_norm_mul_le b (T b)).trans (square_row_le (hH.trans (mem_Ioc.mp hb).1) s r _ hr hd hD)
  have he : (∑ d ∈ s, (weight d * Δ d) * (if d ∣ P then (1:ℂ) else 0)) = ∑ b ∈ Icc 1 D, V b := by
    rw [sieve_discrepancy_expansion hP s _ hd hD]
    simp only [V,T,r]
    apply sum_congr rfl
    intro b _
    apply congrArg (fun z : ℂ => (ArithmeticFunction.moebius b : ℂ)*z)
    apply sum_congr rfl
    intro d _
    ring
  have hsplit : Icc 1 D = Icc 1 H ∪ Ioc H D := by
    ext b
    simp only [mem_union,mem_Icc,mem_Ioc]
    omega
  have hdisj : Disjoint (Icc 1 H) (Ioc H D) :=
    Finset.disjoint_left.mpr (fun _ h1 h2 => (not_lt_of_ge (mem_Icc.mp h1).2) (mem_Ioc.mp h2).1)
  rw [he, hsplit, Finset.sum_union hdisj, Finset.sum_mul]
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => hsmall b))
    ((norm_sum_le _ _).trans ((Finset.sum_le_sum hlarge).trans (large_square_tail hH hHD hA hB _ hR))))

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H2_R2_H1_R1_H1_R1_H2_R1.H1 := by
  constructor
  · exact h2SieveCountFromParts canonicalJointWeight OMA.h2SieveWeightsAndDimension
      (fun hSmall => roundingAndSmallPrimes (h2Weight_meanFromSmall hSmall) OMA.H2SieveRounded)
      OMA.H2SieveEdge
  · intro P H D Q E A B s Δ hP hH hHD hA hB hs hW hR w hw
    exact OMA.H2SieveSignedSquareError hP hH hHD hA hB s
      (fun d hd => (hs d hd).1.ne') (fun d hd => (hs d hd).2) w Δ hw hW hR

end
